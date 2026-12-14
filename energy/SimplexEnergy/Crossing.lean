import Mathlib.Analysis.SpecialFunctions.Exp
import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
import Mathlib.Topology.Order.IntermediateValue
import Mathlib.Tactic.Linarith

/-!
# Exponential tilting of a single-crossing kernel

For the manuscript's equation (20) the kernel is
  g(z) = phi(z)^2 Phi(z)^(m-2) H(z) ((m-3) r(z)-z).
The results below are general. They require the one-crossing sign of g,
the stated integrability and continuity, and a negative test value for
existence of the positive zero. They do not take uniqueness as input.
-/

open Real Set MeasureTheory

namespace SimplexEnergy.Crossing

noncomputable def tilted (g : ℝ → ℝ) (c a x : ℝ) : ℝ :=
  exp (a * (x-c)) * g x

noncomputable def score (g : ℝ → ℝ) (c a : ℝ) : ℝ :=
  ∫ x : ℝ, tilted g c a x

theorem rescale (g : ℝ → ℝ) (c a : ℝ) :
    score g c a = exp (-a*c) * ∫ x : ℝ, exp (a*x) * g x := by
  unfold score tilted
  rw [← integral_const_mul]
  apply integral_congr_ae
  filter_upwards with x
  rw [← mul_assoc, ← exp_add]
  congr 2
  ring

theorem tilt_order {g : ℝ → ℝ} {c a b x : ℝ}
    (left : ∀ z, z < c → 0 < g z)
    (right : ∀ z, c < z → g z < 0)
    (hab : a < b) (hne : x ≠ c) :
    tilted g c b x < tilted g c a x := by
  unfold tilted
  rcases lt_or_gt_of_ne hne with h | h
  · exact mul_lt_mul_of_pos_right
      (exp_lt_exp.mpr (mul_lt_mul_of_neg_right hab (sub_neg.mpr h))) (left x h)
  · exact mul_lt_mul_of_neg_right
      (exp_lt_exp.mpr (mul_lt_mul_of_pos_right hab (sub_pos.mpr h))) (right x h)

theorem score_strictAnti {g : ℝ → ℝ} {c : ℝ}
    (cg : Continuous g)
    (left : ∀ z, z < c → 0 < g z)
    (right : ∀ z, c < z → g z < 0)
    (intg : ∀ a : ℝ, 0 ≤ a → Integrable (tilted g c a)) :
    StrictAntiOn (score g c) (Ici 0) := by
  intro a ha b hb hab
  have ci (t : ℝ) : Continuous (tilted g c t) :=
    (Real.continuous_exp.comp (continuous_const.mul (continuous_id.sub continuous_const))).mul cg
  have nn : 0 ≤ tilted g c a - tilted g c b := by
    intro x
    change 0 ≤ tilted g c a x - tilted g c b x
    by_cases hx : x = c
    · subst x
      simp [tilted]
    · exact sub_nonneg.mpr (tilt_order left right hab hx).le
  have ne : (tilted g c a - tilted g c b) (c+1) ≠ 0 :=
    (sub_pos.mpr (tilt_order left right hab (show c+1 ≠ c by linarith))).ne'
  have pos := integral_pos_of_integrable_nonneg_nonzero
    ((ci a).sub (ci b)) ((intg a ha).sub (intg b hb)) nn ne
  rw [integral_sub (intg a ha) (intg b hb)] at pos
  exact sub_pos.mp pos

theorem nonpositive_start {F : ℝ → ℝ} (anti : StrictAntiOn F (Ici 0))
    (start : F 0 ≤ 0) : ∀ t : ℝ, 0 < t → F t < 0 := by
  intro t ht
  exact (anti (mem_Ici.mpr le_rfl) (mem_Ici.mpr ht.le) ht).trans_le start

theorem unique_positive_zero {F : ℝ → ℝ} (anti : StrictAntiOn F (Ici 0))
    (cont : ContinuousOn F (Ici 0)) (start : 0 < F 0)
    (negative : ∃ t : ℝ, 0 < t ∧ F t < 0) :
    ∃! r : ℝ, 0 < r ∧ F r = 0 ∧
      (∀ a, 0 ≤ a → a < r → 0 < F a) ∧ (∀ b, r < b → F b < 0) := by
  obtain ⟨t, ht, hn⟩ := negative
  have onSeg : ContinuousOn F (Icc 0 t) := cont.mono fun _ h => h.1
  obtain ⟨r, hr, hzero⟩ :=
    intermediate_value_Icc' ht.le onSeg (show (0 : ℝ) ∈ Icc (F t) (F 0) from ⟨hn.le,start.le⟩)
  have hp : 0 < r := lt_of_le_of_ne hr.1 (by intro he; exact (ne_of_gt start) ((congrArg F he).trans hzero))
  refine ⟨r, ⟨hp, hzero, ?_, ?_⟩, ?_⟩
  · intro a ha har
    exact hzero ▸ anti (mem_Ici.mpr ha) (mem_Ici.mpr hp.le) har
  · intro b hb
    exact hzero ▸ anti (mem_Ici.mpr hp.le) (mem_Ici.mpr (hp.trans hb).le) hb
  · intro y hy
    exact anti.injOn (mem_Ici.mpr hy.1.le) (mem_Ici.mpr hp.le) (hy.2.1.trans hzero.symm)

/-- When f is the integrand at amplitude zero and w is the normal CDF,
this is J_{m+1}(0) > Phi(c) J_m(0). The product is pointwise
nonnegative after subtracting off the multiplier at the sign change. -/
theorem increasing_weight_step (f w : ℝ → ℝ) (c : ℝ)
    (cf : Continuous f) (cw : Continuous w) (inc : StrictMono w)
    (fi : Integrable f) (wi : Integrable (fun x => w x * f x))
    (hl : ∀ x, x < c → f x < 0) (hr : ∀ x, c < x → 0 < f x) :
    w c * (∫ x : ℝ, f x) < ∫ x : ℝ, w x * f x := by
  have pos (x : ℝ) (hx : c < x) : 0 < w x * f x - w c * f x :=
    sub_pos.mpr (mul_lt_mul_of_pos_right (inc hx) (hr x hx))
  have hn : 0 ≤ (fun x => w x * f x) - (fun x => w c * f x) := by
    intro x
    change 0 ≤ w x * f x - w c * f x
    rcases lt_trichotomy x c with l | h | r
    · exact (sub_pos.mpr (mul_lt_mul_of_neg_right (inc l) (hl x l))).le
    · subst x
      simp
    · exact (pos x r).le
  have ci : Continuous (fun x => w c * f x) := continuous_const.mul cf
  have key := integral_pos_of_integrable_nonneg_nonzero
    ((cw.mul cf).sub ci) (wi.sub (fi.const_mul (w c))) hn
    (show w (c+1) * f (c+1) - w c * f (c+1) ≠ 0 from (pos (c+1) (by linarith)).ne')
  change 0 < ∫ x : ℝ, w x * f x - w c * f x at key
  rw [integral_sub wi (fi.const_mul (w c)), integral_const_mul] at key
  exact sub_pos.mp key

end SimplexEnergy.Crossing
