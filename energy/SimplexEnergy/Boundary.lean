import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Inverse
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity

/-!
# The boundary between five and six messages

The constants in the sign test are exact real numbers. The input hypotheses
in the last two results isolate the Gaussian moment reduction from the sign
calculation. No decimal quadrature values are hypotheses.
-/

open Real

namespace SimplexEnergy.Boundary

noncomputable def theta : ℝ := arcsin (1 / 3)
noncomputable def beta : ℝ := 1 / (2 * √2 * π)
noncomputable def dTwo : ℝ := 1 / 4 + theta / (2 * π)
noncomputable def dThree : ℝ := 1 / 8 + 3 * theta / (4 * π)

theorem theta_bounds : 1 / 3 < theta ∧ theta < 0.35 := by
  constructor
  · have hs : 0 < theta := arcsin_pos.mpr (by norm_num)
    have ht : sin theta = 1 / 3 := sin_arcsin (by norm_num) (by norm_num)
    exact ht ▸ sin_lt hs
  · apply (arcsin_lt_iff_lt_sin (by constructor <;> norm_num)
      (by constructor <;> linarith [pi_gt_d2])).mpr
    have h := sin_gt_sub_cube (x := 0.35) (by norm_num) (by norm_num)
    linarith

theorem beta_bounds : 0.11 < beta ∧ beta < 0.114 := by
  have lo : (1.41 : ℝ) < √2 := (Real.lt_sqrt (by norm_num)).mpr (by norm_num)
  have hi : √2 < (1.42 : ℝ) :=
    (Real.sqrt_lt (by norm_num) (by norm_num)).mpr (by norm_num)
  have hd : 0 < 2 * √2 * π := by positivity
  unfold beta
  constructor
  · apply (lt_div_iff₀ hd).mpr
    have h := mul_lt_mul_of_pos_right hi pi_pos
    linarith [pi_lt_d2]
  · apply (div_lt_iff₀ hd).mpr
    have h := mul_lt_mul_of_pos_right lo pi_pos
    linarith [pi_gt_d2]

theorem dThree_lower : (0.20 : ℝ) < dThree := by
  unfold dThree
  apply sub_lt_iff_lt_add'.mp
  apply (lt_div_iff₀ (by positivity)).mpr
  linarith [theta_bounds.1, pi_lt_d2]

/-- This polynomial identity yields the bound on d4 by symmetry of T and 1-T. -/
theorem fourth_moment_pointwise (x : ℝ) (h0 : 0 ≤ x) (h1 : x ≤ 1) :
    x * (1 - x) / 4 ≤ x * (1 - x) * (x^2 + (1 - x)^2) / 2 := by
  nlinarith [mul_nonneg (mul_nonneg h0 (sub_nonneg.mpr h1)) (sq_nonneg (2*x-1))]

theorem dFour_upper {d4 : ℝ}
    (h : (1 / 2 - dTwo) / 4 ≤ dThree - d4) : d4 < 0.161 := by
  have b : theta / π < (0.35 : ℝ) / 3.14 := by
    apply (div_lt_iff₀ pi_pos).mpr
    linarith [theta_bounds.2, pi_gt_d2]
  unfold dThree dTwo at h
  have h2 : theta / (2 * π) = (theta / π) / 2 := by ring
  have h3 : 3 * theta / (4 * π) = 3 * (theta / π) / 4 := by ring
  rw [h2, h3] at h
  linarith

/-- Eliminate the two integration-by-parts moments to obtain equation (21). -/
theorem eliminate_moments (m J D E zz zr : ℝ)
    (hJ : J = zz + zr - D)
    (h1 : 2 * zz = D + (m - 2) * zr)
    (h2 : 3 * zr = (m - 3) * E) :
    2 * J = -D + m * (m - 3) / 3 * E := by
  linarith [congrArg (fun z : ℝ => m*z) h2]

theorem five_negative {j5 : ℝ}
    (h5 : 2 * j5 = -dThree + (10 / 3) * beta * (1 / 2)) : j5 < 0 := by
  linarith [beta_bounds.2, dThree_lower]

theorem six_positive {j6 d4 e2 : ℝ}
    (hd : (1 / 2 - dTwo) / 4 ≤ dThree - d4)
    (he : 1 / 4 ≤ e2)
    (h6 : 2 * j6 = -d4 + 6 * beta * e2) : 0 < j6 := by
  have hb : 0.11 < beta := beta_bounds.1
  have h := mul_le_mul_of_nonneg_left he (show 0 ≤ beta by linarith)
  linarith [dFour_upper hd]

/-- j m denotes J_m(0) divided by the positive normalizer D_0.
The recurrence is the strict comparison from the monotone CDF weight. -/
theorem message_boundary (j : ℕ → ℝ) {p d4 e2 : ℝ}
    (hp : 0 < p)
    (step : ∀ k : ℕ, 3 ≤ k → p * j k < j (k+1))
    (hd : (1 / 2 - dTwo) / 4 ≤ dThree - d4)
    (he : 1 / 4 ≤ e2)
    (h5 : 2 * j 5 = -dThree + (10 / 3) * beta * (1 / 2))
    (h6 : 2 * j 6 = -d4 + 6 * beta * e2) :
    (∀ k : ℕ, 3 ≤ k → k ≤ 5 → j k < 0) ∧ (∀ k : ℕ, 6 ≤ k → 0 < j k) := by
  have down (k : ℕ) (hk : 3 ≤ k) (h : j (k+1) < 0) : j k < 0 := by
    by_contra! hn
    exact (not_lt_of_ge (mul_nonneg hp.le hn)) ((step k hk).trans h)
  have j5 := five_negative h5
  have j4 := down 4 (by decide) j5
  have j3 := down 3 (by decide) j4
  constructor
  · intro k hk hkl
    have hk' : k = 3 ∨ k = 4 ∨ k = 5 := by omega
    rcases hk' with rfl | rfl | rfl
    · exact j3
    · exact j4
    · exact j5
  · intro k hk
    induction k, hk using Nat.le_induction with
    | base => exact six_positive hd he h6
    | succ k hk ih => exact (mul_pos hp ih).trans (step k (by omega))

end SimplexEnergy.Boundary
