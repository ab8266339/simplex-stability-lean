import Mathlib.Data.Real.Basic
import Mathlib.Algebra.BigOperators.Field
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

/-!
# Average energy: the finite-dimensional identities

On the zero-sum subspace, shift h is the entrywise expansion of
P diag(h) P, P = I - 11ᵀ/m. The last result counts ordered pairs twice.
-/

open Finset

namespace SimplexEnergy.Redistribution

variable {m : ℕ}

noncomputable def shift (h : Fin m → ℝ) (i j : Fin m) : ℝ :=
  (if j = i then h i else 0) - (h i + h j) / (m : ℝ)

theorem shift_symmetric (h : Fin m → ℝ) (i j : Fin m) : shift h i j = shift h j i := by
  by_cases hij : i = j
  · subst j
    rfl
  · simp [shift, hij, Ne.symm hij, add_comm]

theorem shift_centered (hm : (m : ℝ) ≠ 0) (h : Fin m → ℝ) (hh : ∑ i, h i = 0)
    (i : Fin m) : ∑ j, shift h i j = 0 := by
  simp [shift, sum_sub_distrib, ← sum_div, sum_add_distrib, hh]
  field_simp
  ring

theorem shift_diagonal (h : Fin m → ℝ) (i : Fin m) :
    shift h i i = (1 - 2 / (m : ℝ)) * h i := by
  simp only [shift, if_true, div_eq_mul_inv]
  ring

/-- Equation (15). The centered symmetric trace-free perturbation splits
into a unique energy vector and a uniquely determined hollow remainder. -/
theorem centered_split (hm : 2 < (m : ℝ)) (D : Fin m → Fin m → ℝ)
    (hs : ∀ i j, D i j = D j i) (hc : ∀ i, ∑ j, D i j = 0)
    (ht : ∑ i, D i i = 0) :
    ∃! h : Fin m → ℝ, (∑ i, h i = 0) ∧
      (∀ i, D i i - shift h i i = 0) ∧
      (∀ i, ∑ j, (D i j - shift h i j) = 0) ∧
      (∀ i j, D i j - shift h i j = D j i - shift h j i) := by
  have hm0 : (m : ℝ) ≠ 0 := by linarith
  have hm2 : (m : ℝ) - 2 ≠ 0 := by linarith
  let h := fun i => (m : ℝ) / ((m : ℝ) - 2) * D i i
  have hz : ∑ i, h i = 0 := by
    unfold h
    rw [← mul_sum, ht, mul_zero]
  have hd (i : Fin m) : D i i - shift h i i = 0 := by
    rw [shift_diagonal]
    unfold h
    field_simp
    ring
  refine ⟨h, ⟨hz, hd, ?_, ?_⟩, ?_⟩
  · intro i
    rw [sum_sub_distrib, hc, shift_centered hm0 h hz, sub_zero]
  · intro i j
    rw [hs i j, shift_symmetric h i j]
  · intro k hk
    funext i
    have hki := hk.2.1 i
    have hhi := hd i
    rw [shift_diagonal] at hki hhi
    have hcoeff : 1 - 2 / (m : ℝ) ≠ 0 := by
      exact ne_of_gt (sub_pos.mpr ((div_lt_one (by linarith)).mpr hm))
    exact mul_left_cancel₀ hcoeff (by linarith)

/-- Twice the sum over unordered pairs in the redistribution curvature. -/
theorem pair_square_sum (h : Fin m → ℝ) (hz : ∑ i, h i = 0) :
    ∑ i, ∑ j ∈ (univ.erase i), (h i + h j)^2 =
      2 * ((m : ℝ) - 2) * ∑ i, (h i)^2 := by
  have row (i : Fin m) :
      ∑ j ∈ (univ.erase i), (h i + h j)^2 =
        ((m : ℝ) - 4) * (h i)^2 + ∑ j, (h j)^2 := by
    have full : ∑ j, (h i + h j)^2 =
        (m : ℝ) * (h i)^2 + ∑ j, (h j)^2 := by
      simp_rw [add_sq]
      simp [sum_add_distrib, ← mul_sum, hz]
    have e := sum_erase_add univ (fun j => (h i + h j)^2) (mem_univ i)

    rw [full] at e
    linarith
  simp_rw [row]
  rw [sum_add_distrib, ← mul_sum, sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul]
  ring

end SimplexEnergy.Redistribution
