import OMAStatements.S_mo_360093
import Mathlib

open OMA.S_mo_360093
noncomputable section

namespace Acceleration

variable {E : Type} [NormedAddCommGroup E] {p : Data E} {t : ℝ}

lemma parallel_iff (h : p.compatible t) : p.jacobi t ↔ p.Ds p.acc 0 t = 0 := by
  unfold Data.jacobi Data.riem Data.acc
  rw [h.1, add_sub_cancel]

/-- First variation at any regular point, without unit speed. -/
lemma variation (h : p.compatible t) (hj : p.jacobi t) (hP : p.gram p.V p.V 0 t ≠ 0) :
    let P := p.gram p.V p.V 0 t
    let H := p.gram p.V p.acc 0 t
    let W := p.gram (p.Dt p.J) p.V 0 t
    let B := p.gram (p.Dt p.J) p.acc 0 t
    HasDerivAt (p.ksq t) (-4 * p.ksq t 0 * W / P + 2 * H * (H * W - P * B) / P^4) 0 := by
  have ha := (parallel_iff h).mp hj
  obtain ⟨hs, hz, hp, hq, hh⟩ := h
  have zero (X : Field2 E) : p.gram X (p.Ds p.acc) 0 t = 0 := by
    unfold Data.gram
    rw [ha, hz]
  rw [zero, mul_zero] at hq
  rw [hs] at hp
  rw [hs, zero, add_zero] at hh
  dsimp only [Data.ksq]
  convert! ((hp.fun_mul hq).sub (hh.fun_pow 2)).fun_div (hp.fun_pow 3)
    (pow_ne_zero 3 hP) using 1
  norm_num
  field_simp
  ring

lemma unit (h : p.compatible t) (hj : p.jacobi t) (hp : p.gram p.V p.V 0 t = 1)
    (hh : p.gram p.V p.acc 0 t = 0) :
    HasDerivAt (p.ksq t) (-4 * p.ksq t 0 * p.gram (p.Dt p.J) p.V 0 t) 0 := by
  simpa only [hp, hh, div_one, mul_zero, zero_mul, zero_div, add_zero] using
    variation h hj (by rw [hp]; norm_num)

lemma actual (s t : ℝ) :
    HasDerivAt (surface s) (plane.V s t) t ∧ HasDerivAt (fun r => surface r t) (plane.J s t) s := by
  constructor
  · have ha : HasDerivAt (fun x : ℝ => (1+s)*x) (1+s) t := by
      simpa using (hasDerivAt_id' t).const_mul (1+s)
    have hb : HasDerivAt (fun x : ℝ => x^2/2) t t := by
      convert! ((hasDerivAt_id' t).fun_pow 2).div_const 2 using 1
      norm_num
    exact ha.prodMk hb
  · have ha : HasDerivAt (fun r : ℝ => (1+r)*t) t s := by
      simpa using ((hasDerivAt_id' s).const_add 1).mul_const t
    exact ha.prodMk (hasDerivAt_const s (t^2/2))

lemma aeq : plane.acc = fun _ _ => ((0,1) : ℝ × ℝ) := by
  funext s t
  exact ((hasDerivAt_const t (1+s)).prodMk (hasDerivAt_id' t)).deriv

lemma veq : plane.Ds plane.V = fun _ _ => ((1,0) : ℝ × ℝ) := by
  funext s t
  exact (((hasDerivAt_id' s).const_add 1).prodMk (hasDerivAt_const s t)).deriv

lemma jeq : plane.Dt plane.J = fun _ _ => ((1,0) : ℝ × ℝ) := by
  funext _ t
  exact ((hasDerivAt_id' t).prodMk (hasDerivAt_const t (0:ℝ))).deriv

lemma za : plane.Ds plane.acc = fun _ _ => 0 := by
  rw [aeq]
  funext s t
  simp [plane]

lemma flat (t : ℝ) : plane.compatible t := by
  unfold Data.compatible
  rw [veq, jeq, za, aeq]
  simp only [Data.gram, plane, Prod.fst_zero, Prod.snd_zero, mul_zero, add_zero, zero_mul,
    zero_add, mul_one]
  refine ⟨trivial, fun _ => trivial, ?_, hasDerivAt_const _ _, hasDerivAt_const _ _⟩
  have h := (hasDerivAt_id' (0:ℝ)).const_add 1
  convert! (h.fun_mul h).add_const (t*t) using 1
  norm_num

lemma jac (t : ℝ) : plane.jacobi t := (parallel_iff (flat t)).mpr (by rw [za])

lemma one : plane.ksq 0 0 = 1 := by
  unfold Data.ksq
  rw [aeq]
  norm_num [Data.gram, plane]

end Acceleration

open Acceleration

theorem OMA.solution : type_of% @OMA.S_mo_360093.main := by
  refine ⟨fun _ _ _ p t h => ⟨parallel_iff h, unit h⟩, actual,
    fun t => ⟨flat t, jac t⟩, one, ?_⟩
  have h := unit (flat 0) (jac 0) (by norm_num [Data.gram, plane])
    (by rw [aeq]; norm_num [Data.gram, plane])
  rw [one, jeq] at h
  have hp : plane.gram (fun _ _ => (1,0)) plane.V 0 0 = 1 := by norm_num [Data.gram, plane]
  rwa [hp, mul_one, mul_one] at h

