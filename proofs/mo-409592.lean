import OMAStatements.S_mo_409592
namespace OMA.Volt409592
open OMA.S_mo_409592
open Filter Topology Set Real MeasureTheory

private theorem integralDeriv409592 (a : ℝ) {q : ℝ → ℝ} (hq : Continuous q) (t : ℝ) :
    HasDerivAt (fun u => ∫ s in a..u, q s) (q t) t :=
  intervalIntegral.integral_hasDerivAt_right (hq.intervalIntegrable a t)
    (hq.stronglyMeasurableAtFilter _ _) hq.continuousAt

private theorem impulseDeriv (a : ℝ) {q : ℝ → ℝ} (hq : Continuous q) (t : ℝ) :
    HasDerivAt (impulse a q) (t * sin (q t)) t :=
  integralDeriv409592 a (continuous_id.mul (Real.continuous_sin.comp hq)) t

theorem impulseCont (a : ℝ) {q : ℝ → ℝ} (hq : Continuous q) : Continuous (impulse a q) :=
  continuous_iff_continuousAt.mpr (fun t => (impulseDeriv a hq t).continuousAt)

/-- Integrating the acceleration twice gives the affine input. Conversely,
differentiating the integral identity twice restores both initial data and the ODE. -/
theorem odeEquiv (a u v : ℝ) (q : ℝ → ℝ) :
    solves a u v q ↔ Continuous q ∧ transform a q = fun t => u + v*(t-a) := by
  constructor
  · rintro ⟨hu,hv,hd⟩
    have hq : Continuous q := continuous_iff_continuousAt.mpr fun t => (hd t).1.continuousAt
    have hvq : Continuous (deriv q) := continuous_iff_continuousAt.mpr fun t => (hd t).2.continuousAt
    have hI : impulse a q = fun t => deriv q t - v := by
      funext t
      rw [←hv]
      exact intervalIntegral.integral_eq_sub_of_hasDerivAt
        (fun s _ => (hd s).2) ((continuous_id.mul (Real.continuous_sin.comp hq)).intervalIntegrable a t)
    refine ⟨hq, ?_⟩
    funext t
    have hInt : (∫ s in a..t, deriv q s) = q t - q a :=
      intervalIntegral.integral_eq_sub_of_hasDerivAt (fun s _ => (hd s).1.hasDerivAt)
        (hvq.intervalIntegrable a t)
    rw [transform, hI, intervalIntegral.integral_sub (hvq.intervalIntegrable a t)
      (continuous_const.intervalIntegrable a t), hInt, intervalIntegral.integral_const, smul_eq_mul, hu]
    ring
  · rintro ⟨hq,h⟩
    have he : q = fun t => u + v*(t-a) + ∫ s in a..t, impulse a q s := by
      funext t
      exact sub_eq_iff_eq_add.mp (congrFun h t)
    have hd (t : ℝ) : HasDerivAt q (v + impulse a q t) t := by
      have hlin : HasDerivAt (fun r : ℝ => u + v*(r-a)) v t := by
        simpa using ((((hasDerivAt_id' t).sub_const a).const_mul v).const_add u)
      exact (hlin.add (integralDeriv409592 a (impulseCont a hq) t)).congr_of_eventuallyEq
        (Filter.Eventually.of_forall (congrFun he))
    refine ⟨?_, ?_, fun t => ⟨(hd t).differentiableAt, ?_⟩⟩
    · simpa using congrFun he a
    · simpa [impulse] using (hd a).deriv
    · exact ((impulseDeriv a hq t).const_add v).congr_of_eventuallyEq
        (Filter.Eventually.of_forall (fun s => (hd s).deriv))

end OMA.Volt409592

open OMA.S_mo_409592 Filter Topology Set Real MeasureTheory

namespace OMA.Volt409592

theorem weightedContinuous {a : ℝ} {f : ℕ → ℝ → Phase} {q : ℝ → Phase}
    (hc : ∀ n, Continuous (f n))
    (he : ∀ t n, dist (f n t) (q t) ≤ 2 * weight a t * (1/2:ℝ)^n) : Continuous q := by
  apply continuous_iff_continuousAt.mpr
  intro x
  apply Metric.tendsto_nhds.mpr
  intro ε hε
  have hz : Tendsto (fun n : ℕ => 2 * weight a x * (1/2:ℝ)^n) atTop (𝓝 0) := by
    simpa using (tendsto_pow_atTop_nhds_zero_of_lt_one
      (by norm_num : (0:ℝ) ≤ 1/2) (by norm_num : (1:ℝ)/2 < 1)).const_mul (2 * weight a x)
  obtain ⟨n, hn⟩ := (hz.eventually (gt_mem_nhds (half_pos hε))).exists
  have hsmall : 2 * weight a x * (1/2:ℝ)^n < ε/2 := hn
  let upper := fun y => 2 * weight a y * (1/2:ℝ)^n + dist (f n y) (q x)
  have hupper : Continuous upper := by
    unfold upper weight scale
    fun_prop
  have hx : upper x < ε := by
    unfold upper
    linarith only [he x n, hsmall]
  filter_upwards [(hupper.tendsto x).eventually (gt_mem_nhds hx)] with y hy
  exact lt_of_le_of_lt ((dist_triangle (q y) (f n y) (q x)).trans
    (add_le_add_left ((dist_comm _ _).le.trans (he y n)) _)) hy

end OMA.Volt409592
open OMA.S_mo_409592 Filter Topology Set Real MeasureTheory
noncomputable section
namespace OMA.Volt409592

theorem w1 (a t : ℝ) : 1 ≤ weight a t := by
  unfold weight
  rcases le_total 0 (2*(scale t - scale a)) with h|h
  · linarith [one_le_exp_iff.mpr h, exp_pos (-(2*(scale t - scale a)))]
  · linarith [one_le_exp_iff.mpr (neg_nonneg.mpr h), exp_pos (2*(scale t - scale a))]

theorem weighted {f : ℝ → ℝ} (a s C : ℝ) (hC : 0 ≤ C)
    (h : ∀ t, |f t| ≤ (1+t^2) * (weight a t * C)) :
    |∫ t in a..s, f t| ≤ weight a s * (C/2) := by
  let B := fun t => (exp (2*(scale t-scale a)) - exp (-(2*(scale t-scale a)))) * (C/2)
  have hb (t : ℝ) : HasDerivAt B ((1+t^2) * (weight a t * C)) t := by
    have ht : HasDerivAt (fun x => 2*(scale x-scale a)) (2*(1+t^2)) t := by
      apply ((((hasDerivAt_id' t).add (((hasDerivAt_id' t).pow 3).div_const 3)).sub_const (scale a)).const_mul 2).congr_deriv
      ring
    unfold B weight
    convert! (ht.exp.sub ht.neg.exp).mul_const (C/2) using 1
    simp only [Pi.neg_apply]
    ring
  have hi (x y : ℝ) (hxy : x ≤ y) : ‖∫ t in x..y, f t‖ ≤ B y - B x := by
    have hc : Continuous (fun t => (1+t^2) * (weight a t * C)) := by unfold weight scale; fun_prop
    rw [← intervalIntegral.integral_eq_sub_of_hasDerivAt (fun x _ => hb x)
      (hc.intervalIntegrable x y)]
    exact intervalIntegral.norm_integral_le_of_norm_le hxy
      (Eventually.of_forall fun t _ => h t) (hc.intervalIntegrable x y)
  have hz : B a = 0 := by simp [B]
  rw [←Real.norm_eq_abs]
  rcases le_total a s with hs|hs
  · apply (hi a s hs).trans
    rw [hz,sub_zero]
    unfold B weight
    nlinarith [mul_nonneg (exp_pos (-(2*(scale s-scale a)))).le hC]
  · rw [intervalIntegral.integral_symm,norm_neg]
    apply (hi s a hs).trans
    rw [hz]
    unfold B weight
    nlinarith [mul_nonneg (exp_pos (2*(scale s-scale a))).le hC]

theorem impulseBound (a s : ℝ) (q : ℝ → ℝ) : |impulse a q s| ≤ weight a s * (1/2) := by
  apply weighted a s 1 zero_le_one
  intro t
  rw [mul_one,abs_mul]
  have ht : |t| ≤ 1+t^2 := by nlinarith [sq_abs t,sq_nonneg (|t|-1)]
  exact (mul_le_of_le_one_right (abs_nonneg _) (abs_sin_le_one _)).trans
    (ht.trans (le_mul_of_one_le_right (by positivity) (w1 a t)))

theorem vIntCont (a : ℝ) {f : ℝ → ℝ} (hf : Continuous f) :
    Continuous (fun t => ∫ s in a..t, f s) := by
  apply continuous_iff_continuousAt.mpr
  intro t
  exact (intervalIntegral.integral_hasDerivAt_right (hf.intervalIntegrable a t)
    (hf.stronglyMeasurableAtFilter volume _) hf.continuousAt).continuousAt

theorem stepCont (a : ℝ) {h : ℝ → ℝ} (hh : Continuous h) {p : ℝ → Phase} (hp : Continuous p) :
    Continuous (step a h p) :=
  (hh.add (vIntCont a hp.snd)).prodMk
    (vIntCont a (continuous_id.mul (Real.continuous_sin.comp hp.fst)))

theorem contract (a : ℝ) (h : ℝ → ℝ) {p q : ℝ → Phase} (hp : Continuous p)
    (hq : Continuous q) (C : ℝ) (hC : 0 ≤ C)
    (he : ∀ t, dist (p t) (q t) ≤ weight a t * C) (s : ℝ) :
    dist (step a h p s) (step a h q s) ≤ weight a s * (C/2) := by
  simp only [step,Prod.dist_eq,dist_add_left,Real.dist_eq,impulse,max_le_iff]
  constructor
  · rw [←intervalIntegral.integral_sub (hp.snd.intervalIntegrable a s) (hq.snd.intervalIntegrable a s)]
    apply weighted a s C hC
    intro t
    have hh := he t
    rw [Prod.dist_eq,max_le_iff,Real.dist_eq,Real.dist_eq] at hh
    exact hh.2.trans (le_mul_of_one_le_left
      (mul_nonneg (zero_le_one.trans (w1 a t)) hC) (by nlinarith))
  · rw [←intervalIntegral.integral_sub (f:=fun x => x * sin (p x).1) (g:=fun x => x * sin (q x).1) (continuous_id.mul (Real.continuous_sin.comp hp.fst) |>.intervalIntegrable a s)
      (continuous_id.mul (Real.continuous_sin.comp hq.fst) |>.intervalIntegrable a s)]
    apply weighted a s C hC
    intro t
    have hh := he t
    rw [Prod.dist_eq,max_le_iff,Real.dist_eq,Real.dist_eq] at hh
    have ht : |t| ≤ 1+t^2 := by nlinarith [sq_abs t,sq_nonneg (|t|-1)]
    rw [←mul_sub,abs_mul]
    exact mul_le_mul ht ((abs_sin_sub_sin_le _ _).trans hh.1) (abs_nonneg _) (by positivity)

variable (a : ℝ) (h : ℝ → ℝ)
theorem ic (hh : Continuous h) (n : ℕ) : Continuous (iter a h n) := by
  induction n with
  | zero => rw [iter];fun_prop
  | succ n ih => rw [iter];exact stepCont a hh ih

theorem gaps (hh : Continuous h) (n : ℕ) (s : ℝ) :
    dist (iter a h n s) (iter a h (n+1) s) ≤ weight a s * (1/2:ℝ)^n := by
  induction n generalizing s with
  | zero =>
    have hp := impulseBound a s h
    have hn := w1 a s
    simp only [iter,step,Prod.dist_eq,Real.dist_eq,intervalIntegral.integral_zero,
      add_zero,sub_self,abs_zero,zero_sub,abs_neg,pow_zero,mul_one,max_le_iff]
    constructor <;> linarith
  | succ n ih =>
    rw [pow_succ,←div_eq_mul_one_div]
    exact contract a h (ic a h hh n) (ic a h hh (n+1)) _ (by positivity) ih s
end OMA.Volt409592
end

namespace OMA.Volt409592
variable (a : ℝ) (h : ℝ → ℝ)
theorem construct (hh : Continuous h) : ∃ p : ℝ → Phase,
    (∀ s, Tendsto (fun n => iter a h n s) atTop (𝓝 (p s))) ∧
    (∀ s n, dist (iter a h n s) (p s) ≤
      2 * weight a s * (1/2:ℝ)^n) ∧ Continuous p ∧ p = step a h p := by
  have hc (s : ℝ) : CauchySeq (fun n => iter a h n s) :=
    cauchySeq_of_le_geometric (1/2) (weight a s) (by norm_num)
      (fun n => gaps a h hh n s)
  choose p hp using fun s => cauchySeq_tendsto_of_complete (hc s)
  have he (s : ℝ) (n : ℕ) : dist (iter a h n s) (p s) ≤
      2 * weight a s * (1/2:ℝ)^n := by
    have hd := dist_le_of_le_geometric_of_tendsto (1/2) (weight a s)
      (by norm_num) (fun n => gaps a h hh n s) (hp s) n
    exact hd.trans_eq (by ring)
  have hcont := weightedContinuous (ic a h hh) he
  refine ⟨p, hp, he, hcont, ?_⟩
  funext s
  have ht : Tendsto (fun n : ℕ => iter a h (n+1) s) atTop
      (𝓝 (step a h p s)) := by
    apply tendsto_iff_dist_tendsto_zero.mpr
    have hz := (tendsto_pow_atTop_nhds_zero_of_lt_one
      (show (0:ℝ) ≤ 1/2 by norm_num) (by norm_num)).const_mul (weight a s)
    rw [mul_zero] at hz
    refine squeeze_zero (fun _ => dist_nonneg) (fun n => ?_) hz
    rw [iter]
    have hv := contract a h (ic a h hh n) hcont (2*(1/2:ℝ)^n)
      (by positivity) (fun t => by linarith [he t n]) s
    linarith
  exact tendsto_nhds_unique ((hp s).comp (tendsto_add_atTop_nat 1)) ht

theorem recover (hh : Continuous h) {r : ℝ → ℝ} (hr : Continuous r)
    (he : transform a r = h) (t : ℝ) :
    Tendsto (fun n => iter a h n t) atTop (𝓝 (r t, impulse a r t)) := by
  let p : ℝ → Phase := fun t => (r t, impulse a r t)
  have hp : Continuous p := hr.prodMk (impulseCont a hr)
  have eq (s : ℝ) : r s = h s + ∫ x in a..s, impulse a r x :=
    sub_eq_iff_eq_add.mp (congrFun he s)
  have hfix : step a h p = p := funext fun s => Prod.ext (eq s).symm rfl
  have hu (n : ℕ) (s : ℝ) : dist (iter a h n s) (p s) ≤ weight a s * (1/2:ℝ)^n := by
    induction n generalizing s with
    | zero =>
      have hw : |∫ t in a..s, impulse a r t| ≤ weight a s * (1/2) := by
        apply weighted a s 1 zero_le_one
        intro t
        have hh' := impulseBound a t r
        rw [mul_one]
        apply le_trans _ (le_mul_of_one_le_left (zero_le_one.trans (w1 a t)) (by nlinarith : (1:ℝ) ≤ 1+t^2))
        linarith [w1 a t]
      simp only [iter,p,Prod.dist_eq,max_le_iff,Real.dist_eq,zero_sub,abs_neg,pow_zero,mul_one]
      rw [eq s,sub_add_cancel_left,abs_neg]
      constructor <;> linarith [impulseBound a s r,w1 a s]
    | succ n ih =>
      have hc := contract a h (ic a h hh n) hp _ (by positivity : 0 ≤ (1/2:ℝ)^n) ih s
      rw [hfix] at hc
      rw [iter,pow_succ,←div_eq_mul_one_div]
      exact hc
  apply tendsto_iff_dist_tendsto_zero.mpr
  have hz := (tendsto_pow_atTop_nhds_zero_of_lt_one
    (show (0:ℝ) ≤ 1/2 by norm_num) (by norm_num)).const_mul (weight a t)
  rw [mul_zero] at hz
  exact squeeze_zero (fun _ => dist_nonneg) (fun n => hu n t) hz
end OMA.Volt409592

open OMA.Volt409592
theorem OMA.solution : type_of% @OMA.S_mo_409592.main := by
  refine ⟨?_,odeEquiv⟩
  intro a h hh
  obtain ⟨p,ht,he,hp,eq⟩ := construct a h hh
  have e (s : ℝ) : (p s).2 = impulse a (fun t => (p t).1) s :=
    congrArg Prod.snd (congrFun eq s)
  refine ⟨fun s => (p s).1,hp.fst,?_,?_,fun t => (continuous_fst.tendsto _).comp (ht t),?_⟩
  · funext t
    have hf : (p t).1 = h t + ∫ s in a..t, (p s).2 := congrArg Prod.fst (congrFun eq t)
    unfold transform
    simp_rw [←e]
    exact sub_eq_of_eq_add hf
  · intro r hr hr'
    funext t
    exact congrArg Prod.fst (tendsto_nhds_unique (recover a h hh hr hr' t) (ht t))
  · intro n t
    have hnt := he t n
    rw [Prod.dist_eq,max_le_iff,Real.dist_eq] at hnt
    exact hnt.1
