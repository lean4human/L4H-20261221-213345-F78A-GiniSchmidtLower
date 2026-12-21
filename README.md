# Pure Schmidt-spectrum inequality for Gini uniformity

## Original statement

Let $a_i\ge0$, $\sum_{i=1}^d a_i^2=1$, and $d\ge2$. With $D=\sum_{i<j}|a_i^2-a_j^2|$ and $T=(\sum_i a_i)^2-1$, one has $1-D/(d-1)\ge1-\sqrt{1-(T/(d-1))^2}$.

## Source or original work

Xue Yang, Yun-Tong Xu, Shao-Ming Fei, Ming-Xing Luo, Quantifying Entanglement Structure via Schmidt Uniformity: A Gini-Based Approach, arXiv first version, December 18, 2026. Pages 5–6, Section III, Equations 21–28, the pure Schmidt-spectrum estimate.

## Definitions and assumptions

The amplitudes are the nonnegative square roots of Schmidt probabilities. The target replaces the unordered-pair sum with half the ordered-pair sum, which counts every unequal pair twice.

[Portal preparation and Lean input](lean/preparation/portal-publication/README.md)

## Original paper

Section III. Lower bound on the Gini-Uniformity entanglement

https://arxiv.org/pdf/2612.30566v1

Paper 6b2971476e4c0d5aa85e2327 / 22 / trace-norm-lower-bound

SHA-256: eb01477c336868de2bd72a352e32ab1c2e91d8b16478320655b9320af2c6bb65

Pages 5–6, Section III, Equations 21–28, the pure Schmidt-spectrum estimate

Using the identity $\lambda_i-\lambda_j=(\sqrt{\lambda_i}+\sqrt{\lambda_j})(\sqrt{\lambda_i}-\sqrt{\lambda_j})$, we have $E_G(|\phi\rangle)\ge1-\sqrt{1-\left[\frac{\|\rho^{T_A}\|_1-1}{d-1}\right]^2}$ (27)
