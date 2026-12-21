import Target


open scoped BigOperators
open Finset


variable {I : Type*} [Fintype I]

noncomputable def pairDistance (a : I → ℝ) : ℝ :=
  (∑ p : I × I, |a p.1 ^ 2 - a p.2 ^ 2|) / 2

noncomputable def traceExcess (a : I → ℝ) : ℝ := (∑ i, a i)^2 - 1

noncomputable def giniProofUniformity (a : I → ℝ) : ℝ :=
  1 - pairDistance a / ((Fintype.card I : ℝ) - 1)

private theorem pair_square_sum (a : I → ℝ) (h : ∑ i, a i ^ 2 = 1) :
    (∑ p : I × I, (a p.1 + a p.2)^2) =
      2 * (Fintype.card I : ℝ) + 2 * (∑ i, a i)^2 := by
  classical
  have hleft : (∑ i : I, ∑ _j : I, a i ^ 2) = (Fintype.card I : ℝ) := by
    simp only [sum_const, nsmul_eq_mul, card_univ]; rw [← mul_sum, h, mul_one]
  have hright : (∑ _i : I, ∑ j : I, a j ^ 2) = (Fintype.card I : ℝ) := by
    simp [h]
  have hdouble : (∑ i : I, ∑ j : I, 2 * a i * a j) = 2 * (∑ i, a i)^2 := by
    simp only [mul_assoc, ← mul_sum]
    rw [← Finset.sum_mul, pow_two]
  rw [Fintype.sum_prod_type]
  simp only [add_sq, sum_add_distrib]
  rw [hleft, hright, hdouble]
  ring

private theorem pair_diff_square_sum (a : I → ℝ) (h : ∑ i, a i ^ 2 = 1) :
    (∑ p : I × I, (a p.1 - a p.2)^2) =
      2 * (Fintype.card I : ℝ) - 2 * (∑ i, a i)^2 := by
  classical
  have hleft : (∑ i : I, ∑ _j : I, a i ^ 2) = (Fintype.card I : ℝ) := by
    simp only [sum_const, nsmul_eq_mul, card_univ]; rw [← mul_sum, h, mul_one]
  have hright : (∑ _i : I, ∑ j : I, a j ^ 2) = (Fintype.card I : ℝ) := by
    simp [h]
  have hdouble : (∑ i : I, ∑ j : I, 2 * a i * a j) = 2 * (∑ i, a i)^2 := by
    simp only [mul_assoc, ← mul_sum]
    rw [← Finset.sum_mul, pow_two]
  rw [Fintype.sum_prod_type]
  simp only [sub_sq, sum_add_distrib, sum_sub_distrib]
  rw [hleft, hright, hdouble]
  ring

/-- The squared Schmidt-spectrum form of the pure-state lower bound. -/
theorem pure_spectral_bound (a : I → ℝ) (ha : ∀ i, 0 ≤ a i)
    (hnorm : ∑ i, a i ^ 2 = 1) :
    (pairDistance a)^2 + (traceExcess a)^2 ≤ ((Fintype.card I : ℝ) - 1)^2 := by
  classical
  let f : I × I → ℝ := fun p => if p.1 = p.2 then 0 else a p.1 + a p.2
  let g : I × I → ℝ := fun p => |a p.1 - a p.2|
  have hfg : (∑ p, f p * g p) = 2 * pairDistance a := by
    unfold pairDistance
    rw [mul_div_cancel₀ _ (by norm_num : (2:ℝ) ≠ 0)]
    apply Finset.sum_congr rfl
    intro p hp
    by_cases h : p.1 = p.2
    · simp [f, g, h]
    · simp only [f, g, h, ite_false]
      rw [← abs_of_nonneg (add_nonneg (ha p.1) (ha p.2)), ← abs_mul]
      congr 1
      ring
  have hf : (∑ p, (f p)^2) = 2 * ((Fintype.card I : ℝ) - 1) + 2 * traceExcess a := by
    have hpoint (p : I × I) : (f p)^2 = (a p.1 + a p.2)^2 -
        (if p.1 = p.2 then (a p.1 + a p.2)^2 else 0) := by
      by_cases h : p.1 = p.2 <;> simp [f, h]
    simp_rw [hpoint, sum_sub_distrib]
    rw [pair_square_sum a hnorm]
    have hdiag : (∑ p : I × I, if p.1 = p.2 then (a p.1 + a p.2)^2 else 0) = 4 := by
      rw [Fintype.sum_prod_type]
      simp only [Finset.sum_ite_eq, mem_univ, ite_true]
      calc
        (∑ i : I, (a i + a i)^2) = ∑ i : I, 4 * a i ^ 2 := by
          apply Finset.sum_congr rfl
          intro i hi
          ring
        _ = 4 := by rw [← mul_sum, hnorm, mul_one]
    rw [hdiag]
    unfold traceExcess
    ring
  have hg : (∑ p, (g p)^2) = 2 * ((Fintype.card I : ℝ) - 1) - 2 * traceExcess a := by
    simp only [g, sq_abs]
    rw [pair_diff_square_sum a hnorm]
    unfold traceExcess
    ring
  have hCS := Finset.sum_mul_sq_le_sq_mul_sq (Finset.univ : Finset (I × I)) f g
  rw [hfg, hf, hg] at hCS
  nlinarith

theorem pairDistance_nonneg (a : I → ℝ) : 0 ≤ pairDistance a := by
  unfold pairDistance
  positivity

/-- Equation (27) in the source, stated directly for Schmidt amplitudes. -/
theorem pure_uniformity_lower (a : I → ℝ) (ha : ∀ i, 0 ≤ a i)
    (hnorm : ∑ i, a i ^ 2 = 1) (hdim : 1 < Fintype.card I) :
    1 - Real.sqrt (1 - (traceExcess a / ((Fintype.card I : ℝ) - 1))^2) ≤
      giniProofUniformity a := by
  let d : ℝ := (Fintype.card I : ℝ) - 1
  have hd : 0 < d := by
    dsimp [d]
    exact sub_pos.mpr (by exact_mod_cast hdim)
  have hsq := pure_spectral_bound a ha hnorm
  change (pairDistance a)^2 + (traceExcess a)^2 ≤ d^2 at hsq
  have hb : (pairDistance a / d)^2 ≤ 1 - (traceExcess a / d)^2 := by
    apply le_sub_iff_add_le.mpr
    rw [div_pow, div_pow, ← add_div]
    exact (div_le_iff₀ (sq_pos_of_pos hd)).mpr (by simpa using hsq)
  have hroot : pairDistance a / d ≤ Real.sqrt (1 - (traceExcess a / d)^2) :=
    Real.le_sqrt_of_sq_le hb
  unfold giniProofUniformity
  change 1 - Real.sqrt (1 - (traceExcess a / d)^2) ≤ 1 - pairDistance a / d
  linarith

/-- The normalized spectral quantity is always between zero and one. -/
theorem uniformity_bounds (a : I → ℝ) (ha : ∀ i, 0 ≤ a i)
    (hnorm : ∑ i, a i ^ 2 = 1) (hdim : 1 < Fintype.card I) :
    0 ≤ giniProofUniformity a ∧ giniProofUniformity a ≤ 1 := by
  let d : ℝ := (Fintype.card I : ℝ) - 1
  have hd : 0 < d := sub_pos.mpr (by exact_mod_cast hdim)
  have hs := pure_spectral_bound a ha hnorm
  change (pairDistance a)^2 + (traceExcess a)^2 ≤ d^2 at hs
  have hD := pairDistance_nonneg a
  have hb : pairDistance a ≤ d := by
    nlinarith [sq_nonneg (traceExcess a), sq_nonneg (pairDistance a - d)]
  unfold giniProofUniformity
  change 0 ≤ 1 - pairDistance a / d ∧ 1 - pairDistance a / d ≤ 1
  constructor
  · have : pairDistance a / d ≤ 1 := (div_le_iff₀ hd).mpr (by simpa using hb)
    linarith
  · have : 0 ≤ pairDistance a / d := div_nonneg hD hd.le
    linarith



theorem wishpool_solution : wishpool_target_prop := by
  intro d hd a ha hn
  simpa only [giniSchmidtTraceExcess, giniSpectralUniformity, giniSpectralDistance,
    traceExcess, giniProofUniformity, pairDistance, Fintype.card_fin] using
    pure_uniformity_lower a ha hn (by simpa only [Fintype.card_fin] using (show 1 < d by omega))
