import Mathlib

open scoped BigOperators

noncomputable def giniSpectralDistance {d : ℕ} (a : Fin d → ℝ) : ℝ :=
  (∑ p : Fin d × Fin d, |a p.1^2 - a p.2^2|) / 2

noncomputable def giniSchmidtTraceExcess {d : ℕ} (a : Fin d → ℝ) : ℝ :=
  (∑ i, a i)^2 - 1

noncomputable def giniSpectralUniformity {d : ℕ} (a : Fin d → ℝ) : ℝ :=
  1 - giniSpectralDistance a / ((d : ℝ) - 1)

def wishpool_target_prop : Prop :=
  ∀ (d : ℕ), 2 ≤ d → ∀ (a : Fin d → ℝ),
    (∀ i, 0 ≤ a i) → (∑ i, a i^2) = 1 →
    1 - Real.sqrt (1 - (giniSchmidtTraceExcess a / ((d : ℝ) - 1))^2) ≤
      giniSpectralUniformity a
