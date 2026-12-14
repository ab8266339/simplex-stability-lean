import Mathlib.Data.Real.Basic
import Mathlib.Algebra.BigOperators.Field
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp

/-!
# Individual energy caps

These finite-dimensional statements use Gram entries. The target matrix only
needs unit diagonal. The lower-bound theorem transfers supplied unit-signal
estimates to one joint error functional. It does not assume or prove that a
particular decoding functional satisfies the analytic estimates.
-/

open Finset

namespace SimplexEnergy.Individual

variable {m : ℕ}

def lift (G : Fin m → Fin m → ℝ) (i j : Fin m) : ℝ :=
  if j = i then 1 else G i j

noncomputable def unused (G : Fin m → Fin m → ℝ) : ℝ :=
  ∑ i, (1 - G i i)

noncomputable def total (G : Fin m → Fin m → ℝ) : ℝ :=
  ∑ i, ∑ j, G i j

noncomputable def gramError (G T : Fin m → Fin m → ℝ) : ℝ :=
  ∑ i, ∑ j, (G i j - T i j)^2

noncomputable def joint (G T : Fin m → Fin m → ℝ) : ℝ :=
  gramError G T + total G / (m : ℝ) + unused G

/-- Sum of lifted Gram entries, i.e. squared norm of the new column sum. -/
theorem lifted_total (G : Fin m → Fin m → ℝ) :
    total (lift G) = total G + unused G := by
  unfold total unused
  rw [← sum_add_distrib]
  apply sum_congr rfl
  intro i _
  calc
    _ = ∑ j, (G i j + if j = i then 1 - G i i else 0) := by
      apply sum_congr rfl
      intro j _
      by_cases h : j = i
      · subst j
        simp [lift]
      · simp [lift, h]
    _ = _ := by simp [sum_add_distrib]

/-- Replacing the diagonal by ones removes exactly the squared slacks. -/
theorem lifted_error (G T : Fin m → Fin m → ℝ) (diag : ∀ i, T i i = 1) :
    gramError (lift G) T + ∑ i, (1 - G i i)^2 = gramError G T := by
  unfold gramError
  rw [← sum_add_distrib]
  apply sum_congr rfl
  intro i _
  symm
  calc
    _ = ∑ j, ((lift G i j - T i j)^2 + if j = i then (1 - G i i)^2 else 0) := by
      apply sum_congr rfl
      intro j _
      by_cases h : j = i
      · subst j
        simp [lift, diag]
        ring
      · simp [lift, h]
    _ = _ := by simp [sum_add_distrib]

theorem slack_squares (G : Fin m → Fin m → ℝ)
    (cap : ∀ i, 0 ≤ G i i ∧ G i i ≤ 1) :
    ∑ i, (1 - G i i)^2 ≤ unused G := by
  apply sum_le_sum
  intro i _
  nlinarith [mul_nonneg (cap i).1 (sub_nonneg.mpr (cap i).2)]

/-- A lifted lower estimate with coefficient c gives a joint estimate
with coefficient c/2. The centroid term is normalized by m in joint. -/
theorem lift_lower_bound (G T : Fin m → Fin m → ℝ) (diag : ∀ i, T i i = 1)
    (cap : ∀ i, 0 ≤ G i i ∧ G i i ≤ 1)
    (hm : 1 ≤ (m : ℝ)) (hs : 0 ≤ total G)
    {c δ liftedδ : ℝ} (hc : 0 ≤ c) (mono : liftedδ ≤ δ)
    (lb : c * (gramError (lift G) T + total (lift G)) ≤ liftedδ) :
    c / 2 * joint G T ≤ δ := by
  have hd : total G / (m : ℝ) ≤ total G := div_le_self hs hm
  have hg : 0 ≤ gramError (lift G) T :=
    sum_nonneg fun _ _ => sum_nonneg fun _ _ => sq_nonneg _
  have h : joint G T ≤ 2 * (gramError (lift G) T + total (lift G)) := by
    unfold joint
    rw [lifted_total]
    linarith [lifted_error G T diag, slack_squares G cap]
  calc
    _ ≤ c / 2 * (2 * (gramError (lift G) T + total (lift G))) :=
      mul_le_mul_of_nonneg_left h (by positivity)
    _ = c * (gramError (lift G) T + total (lift G)) := by ring
    _ ≤ δ := lb.trans mono

/-- The trace deficit after centering, with C represented entrywise. -/
theorem center_trace (G : Fin m → Fin m → ℝ)
    (hm : (m : ℝ) ≠ 0) (symmG : ∀ i j, G i j = G j i) :
    (m : ℝ) - (∑ i, (G i i - (∑ j, G i j) / (m : ℝ) -
      (∑ j, G j i) / (m : ℝ) + total G / (m : ℝ)^2)) =
        unused G + total G / (m : ℝ) := by
  have hx : ∀ i, (∑ j, G j i) = ∑ j, G i j := by
    intro i
    exact sum_congr rfl fun j _ => symmG j i
  simp_rw [hx]
  unfold unused total
  simp only [sum_sub_distrib, sum_add_distrib, ← sum_div, sum_const,
    card_univ, Fintype.card_fin, nsmul_eq_mul, mul_one]
  field_simp
  ring

end SimplexEnergy.Individual
