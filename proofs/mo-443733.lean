import OMAStatements.S_mo_443733
import Mathlib

noncomputable section
open Real Filter Topology OMA.S_mo_443733
open scoped ContDiff
namespace TowerProof

def U (t : ℝ) : ℝ := exp (log 2 * t)
def V (t : ℝ) : ℝ := exp (log 2 * U t)
def u (t : ℝ) : ℂ := U t
def v (t : ℝ) : ℂ := V t
def seed (a : ℂ) (t : ℝ) := u t * v t * tower a t

theorem du (t : ℝ) : HasDerivAt u (u t * (log 2 : ℂ)) t := by
  simpa only [mul_one, Complex.ofReal_mul] using! (((hasDerivAt_id' t).const_mul (log 2)).exp.ofReal_comp)

theorem dv (t : ℝ) :
    HasDerivAt v (v t * ((log 2 : ℂ) * (u t * (log 2 : ℂ)))) t := by
  simpa only [mul_one, Complex.ofReal_mul] using!
    (((((hasDerivAt_id' t).const_mul (log 2)).exp.const_mul (log 2)).exp).ofReal_comp)

theorem dh (a : ℂ) (t : ℝ) :
    HasDerivAt (tower a) (a * (log 2 : ℂ)^2 * seed a t) t := by
  convert ((dv t).const_mul a).cexp using 1
  · rfl
  change a * _ ^ 2 * (u t * v t * tower a t) = tower a t * _
  ring

theorem smooth (a : ℂ) : ContDiff ℝ ∞ (tower a) := by
  have h : ContDiff ℝ ∞ V := by unfold V U; fun_prop
  have hv : ContDiff ℝ ∞ v := Complex.ofRealCLM.contDiff.comp h
  change ContDiff ℝ ∞ (fun t => Complex.exp (a * v t))
  fun_prop

inductive Good (a : ℂ) : (ℝ → ℂ) → Prop
  | base : Good a (seed a)
  | Ux {f} : Good a f → Good a (fun t => u t * f t)
  | Vx {f} : Good a f → Good a (fun t => v t * f t)
  | mul {f} (c : ℂ) : Good a f → Good a (fun t => c * f t)
  | add {f g} : Good a f → Good a g → Good a (fun t => f t + g t)

variable {a : ℂ}

theorem Good.diff {f} (h : Good a f) : Differentiable ℝ f := by
  induction h with
  | base => exact fun t => (((du t).mul (dv t)).mul (dh a t)).differentiableAt
  | Ux _ ih => exact fun t => (du t).differentiableAt.mul (ih t)
  | Vx _ ih => exact fun t => (dv t).differentiableAt.mul (ih t)
  | mul c _ ih => exact fun t => (ih t).const_mul c
  | add _ _ ih ig => exact fun t => (ih t).add (ig t)

theorem Good.next {f} (h : Good a f) : Good a (deriv f) := by
  let L : ℂ := log 2
  induction h with
  | base =>
    have e : deriv (seed a) = fun t =>
        L * seed a t + L^2 * (u t * seed a t) +
          (a * L^2) * (u t * (v t * seed a t)) := by
      funext t
      rw [show deriv (seed a) t = _ from (((du t).mul (dv t)).mul (dh a t)).deriv]
      unfold seed L
      simp only [Pi.mul_apply]
      ring
    rw [e]
    exact .add (.add (.mul _ .base) (.mul _ (.Ux .base))) (.mul _ (.Ux (.Vx .base)))
  | @Ux f hf ih =>
    have e : (deriv fun t => u t * f t) =
        fun t => L * (u t * f t) + u t * deriv f t := by
      funext t
      rw [show deriv (fun t => u t * f t) t = _ from ((du t).mul (hf.diff t).hasDerivAt).deriv]
      unfold L
      ring
    rw [e]
    exact .add (.mul _ (.Ux hf)) (.Ux ih)
  | @Vx f hf ih =>
    have e : (deriv fun t => v t * f t) =
        fun t => L^2 * (u t * (v t * f t)) + v t * deriv f t := by
      funext t
      rw [show deriv (fun t => v t * f t) t = _ from ((dv t).mul (hf.diff t).hasDerivAt).deriv]
      unfold L
      ring
    rw [e]
    exact .add (.mul _ (.Ux (.Vx hf))) (.Vx ih)
  | @mul f c hf ih =>
    convert ih.mul c using 1
    exact funext fun t => ((hf.diff t).hasDerivAt.const_mul c).deriv
  | @add f g hf hg ih ig =>
    convert ih.add ig using 1
    exact funext fun t => ((hf.diff t).hasDerivAt.add (hg.diff t).hasDerivAt).deriv

theorem good_succ (a : ℂ) (n : ℕ) : Good a (iteratedDeriv (n+1) (tower a)) := by
  induction n with
  | zero =>
    rw [iteratedDeriv_succ, iteratedDeriv_zero, show deriv (tower a) =
      fun t => a * (log 2 : ℂ)^2 * seed a t from funext fun t => (dh a t).deriv]
    exact .mul _ .base
  | succ n ih => rw [iteratedDeriv_succ]; exact ih.next

theorem up (t : ℝ) : 0 < U t := exp_pos _
theorem vp (t : ℝ) : 0 < V t := exp_pos _
theorem uv (t : ℝ) : U t ≤ 2 * V t := by
  unfold V
  nlinarith [add_one_le_exp (log 2 * U t), log_two_gt_d9, up t]

theorem wuv (t : ℝ) : exp (log 2 * |t|) * U t ≤ 4 * V t ^ 2 := by
  rcases le_total 0 t with ht | ht
  · rw [abs_of_nonneg ht]
    change U t * U t ≤ _
    nlinarith [uv t, up t, vp t]
  · rw [abs_of_nonpos ht, mul_neg]
    unfold U
    rw [← exp_add, neg_add_cancel, exp_zero]
    have h1 : 1 ≤ V t := by
      unfold V
      exact Real.one_le_exp_iff.mpr (mul_nonneg (by linarith [log_two_gt_d9]) (up t).le)
    nlinarith

theorem vanishes (ha : a.re < 0) (k : ℕ) :
    ∃ C : ℝ, ∀ t, V t ^ k * ‖tower a t‖ ≤ C := by
  refine ⟨k.factorial / (-a.re)^k, fun t => ?_⟩
  have hp : 0 < -a.re := by linarith
  have he := Real.pow_div_factorial_le_exp _ (mul_pos hp (vp t)).le k
  rw [mul_pow, neg_mul, exp_neg] at he
  have ef : 0 < (k.factorial : ℝ) := by positivity
  rw [div_le_iff₀ ef, inv_mul_eq_div, le_div_iff₀ (exp_pos _)] at he
  change V t ^ k * ‖Complex.exp (a * (V t : ℂ))‖ ≤ _
  rw [Complex.norm_exp, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, mul_zero, sub_zero,
    le_div_iff₀ (pow_pos hp k)]
  linarith

theorem Good.bound {f} (h : Good a f) (ha : a.re < 0) (k : ℕ) :
    ∃ C : ℝ, ∀ t : ℝ, exp (log 2 * |t|) * V t ^ k * ‖f t‖ ≤ C := by
  induction h generalizing k with
  | base =>
    obtain ⟨C, hC⟩ := vanishes ha (2 + (k + 1))
    refine ⟨4 * C, fun t => ?_⟩
    simp only [seed, u, v, norm_mul, Complex.norm_real, Real.norm_eq_abs,
      abs_of_pos (up t), abs_of_pos (vp t)]
    have ht := vp t
    calc
      _ = (exp (log 2 * |t|) * U t) * (V t ^ k * V t * ‖tower a t‖) := by ring
      _ ≤ (4 * V t ^ 2) * (V t ^ k * V t * ‖tower a t‖) :=
        mul_le_mul_of_nonneg_right (wuv t) (by positivity)
      _ = 4 * (V t ^ (2 + (k + 1)) * ‖tower a t‖) := by rw [pow_add, pow_succ (V t) k]; ring
      _ ≤ _ := by gcongr; exact hC t
  | @Ux f _ ih =>
    obtain ⟨C, hC⟩ := ih (k+1)
    refine ⟨2 * C, fun t => ?_⟩
    rw [norm_mul, u, Complex.norm_real, Real.norm_eq_abs, abs_of_pos (up t)]
    have ht := vp t
    calc
      _ ≤ exp (log 2 * |t|) * V t ^ k * (2 * V t * ‖f t‖) := by gcongr; exact uv t
      _ = 2 * (exp (log 2 * |t|) * V t ^ (k+1) * ‖f t‖) := by ring
      _ ≤ _ := by gcongr; exact hC t
  | @Vx f _ ih =>
    obtain ⟨C, hC⟩ := ih (k+1)
    refine ⟨C, fun t => ?_⟩
    rw [norm_mul, v, Complex.norm_real, Real.norm_eq_abs, abs_of_pos (vp t)]
    convert hC t using 1
    ring
  | @mul f c _ ih =>
    obtain ⟨C, hC⟩ := ih k
    refine ⟨‖c‖ * C, fun t => ?_⟩
    rw [norm_mul, mul_left_comm]
    convert mul_le_mul_of_nonneg_left (hC t) (norm_nonneg c) using 1
  | @add f g _ _ ih ig =>
    obtain ⟨C, hC⟩ := ih k
    obtain ⟨D, hD⟩ := ig k
    refine ⟨C+D, fun t => ?_⟩
    have ht := vp t
    refine (mul_le_mul_of_nonneg_left (norm_add_le _ _) (show 0 ≤ exp (log 2 * |t|) * V t ^ k by positivity)).trans ?_
    rw [mul_add]
    exact add_le_add (hC t) (hD t)

theorem right (ha : a.re < 0) : Summable (fun n : ℕ => tower a n) := by
  obtain ⟨C, hC⟩ := vanishes ha 1
  apply Summable.of_norm_bounded ((summable_geometric_of_lt_one
    (show (0:ℝ) ≤ 2⁻¹ by norm_num) (by norm_num)).mul_left (2*C))
  intro n
  have e : U n = 2^n := by
    rw [U, mul_comm, exp_nat_mul, exp_log (by norm_num : (0:ℝ) < 2)]
  rw [inv_pow, ← div_eq_mul_inv, ← e, le_div_iff₀ (up n), mul_comm]
  have h := hC n
  rw [pow_one] at h
  nlinarith [mul_le_mul_of_nonneg_right (uv n) (norm_nonneg (tower a n))]

theorem left (a : ℂ) : Tendsto (fun n : ℕ => tower a (-(n : ℝ))) atTop (𝓝 (Complex.exp a)) := by
  have h : Tendsto (fun n : ℕ => log 2 * -(n : ℝ)) atTop atBot :=
    (tendsto_const_mul_atBot_of_pos (by linarith [log_two_gt_d9] : 0 < log 2)).mpr
      (tendsto_neg_atTop_atBot.comp tendsto_natCast_atTop_atTop)
  have e : Tendsto (fun n : ℕ => V (-(n : ℝ))) atTop (𝓝 1) := by
    simpa only [Function.comp_def, mul_zero, exp_zero] using!
      (Real.continuous_exp.continuousAt.tendsto.comp ((tendsto_exp_atBot.comp h).const_mul (log 2)))
  have r := (Complex.continuous_ofReal.continuousAt.tendsto.comp e).const_mul a
  simpa only [Function.comp_def, Complex.ofReal_one, mul_one] using!
    (Complex.continuous_exp.continuousAt.tendsto.comp r)

theorem difference (ha : a.re < 0) (n : ℕ) :
    ∃ C : ℝ, ∀ t : ℝ, ‖iteratedDeriv n (tower a) (2*t) -
      iteratedDeriv n (tower a) (2*t+1)‖ ≤ C * exp (-|t|) := by
  obtain ⟨C, hC⟩ := (good_succ a n).bound ha 0
  simp only [pow_zero, mul_one] at hC
  refine ⟨C * exp 1, fun t => ?_⟩
  have hf := (smooth a).differentiable_iteratedDeriv n (WithTop.coe_lt_coe.mpr (ENat.natCast_lt_top n))
  have H : ∀ y ∈ Set.Icc (2*t) (2*t+1), ‖deriv (iteratedDeriv n (tower a)) y‖ ≤
      C * exp 1 * exp (-|t|) := by
    intro y hy
    have h1 : 2 * |t| ≤ |y| + 1 := by
      rcases hy with ⟨l,u⟩
      cases le_total 0 t with
      | inl p => rw [abs_of_nonneg p]; linarith [le_abs_self y]
      | inr p => rw [abs_of_nonpos p]; linarith [neg_le_abs y]
    have he : |t|-1 ≤ log 2 * |y| := by nlinarith [log_two_gt_d9, abs_nonneg y]
    rw [← iteratedDeriv_succ, mul_assoc, ← exp_add, show 1 + -|t| = -(|t|-1) by ring,
      exp_neg, ← div_eq_mul_inv, le_div_iff₀ (exp_pos _), mul_comm]
    exact (mul_le_mul_of_nonneg_right (exp_le_exp.mpr he) (norm_nonneg _)).trans (hC y)
  have m := (convex_Icc (2*t) (2*t+1)).norm_image_sub_le_of_norm_deriv_le
    (fun y _ => hf y) H (Set.right_mem_Icc.mpr (by linarith)) (Set.left_mem_Icc.mpr (by linarith))
  simpa only [show 2*t-(2*t+1) = -1 by ring, norm_neg, norm_one, mul_one] using m

theorem decay (ha : a.re < 0) (n : ℕ) :
    ∃ C : ℝ, ∀ t : ℝ, ‖iteratedDeriv n (kernel a) t‖ ≤ C * exp (-|t|) := by
  obtain ⟨C, hC⟩ := difference ha n
  have hf : ContDiff ℝ n (tower a) := (smooth a).of_le (WithTop.coe_le_coe.mpr le_top)
  have hg : ContDiff ℝ n (fun t => tower a (t+1)) := by fun_prop
  refine ⟨2^n * C, fun t => ?_⟩
  let d := tower a - (fun t => tower a (t+1))
  change ‖iteratedDeriv n (fun s => d (2*s)) t‖ ≤ _
  rw [iteratedDeriv_comp_const_smul (show ContDiff ℝ n d from hf.sub hg) 2]
  dsimp only [d]
  rw [iteratedDeriv_sub hf.contDiffAt hg.contDiffAt, iteratedDeriv_comp_add_const, norm_smul,
    Real.norm_eq_abs, abs_of_nonneg (by positivity : 0 ≤ (2 : ℝ)^n), mul_assoc]
  exact mul_le_mul_of_nonneg_left (hC t) (by positivity)

theorem smoothK (a : ℂ) : ContDiff ℝ ∞ (kernel a) := by
  have h := smooth a
  unfold kernel
  fun_prop

def paired (a : ℂ) (ha : a.re < 0) : SchwartzMap ℝ ℂ := by
  refine ⟨kernel a, smoothK a, fun k n => ?_⟩
  obtain ⟨C,hC⟩ := decay ha n
  refine ⟨(k.factorial : ℝ) * C, fun t => ?_⟩
  rw [norm_iteratedFDeriv_eq_norm_iteratedDeriv, Real.norm_eq_abs]
  have he := (div_le_iff₀ (by positivity : (0:ℝ) < k.factorial)).mp
    (pow_div_factorial_le_exp _ (abs_nonneg t) k)
  refine (mul_le_mul he (hC t) (norm_nonneg _) (by positivity)).trans ?_
  rw [exp_neg]
  exact le_of_eq (by field_simp)

theorem samples (f : SchwartzMap ℝ ℂ) : Summable (fun n : ℤ => f (n : ℝ)) := by
  obtain ⟨C, hCp, hC⟩ := f.decay 2 0
  apply Summable.of_norm_bounded_eventually
    ((Real.summable_one_div_int_pow.mpr (show 1 < 2 by decide)).mul_left C)
  filter_upwards [Filter.eventually_cofinite_ne (0:ℤ)] with n hn
  have h := hC (n:ℝ)
  rw [norm_iteratedFDeriv_eq_norm_iteratedDeriv, iteratedDeriv_zero, Real.norm_eq_abs,
    sq_abs, mul_comm] at h
  rw [← mul_div_assoc, mul_one, le_div_iff₀ (sq_pos_of_ne_zero (by exact_mod_cast hn))]
  exact h

end TowerProof
end

open MeasureTheory Filter Topology
noncomputable section
namespace Residues

def point (m : ℤ) : ℂ := 2 * (Real.pi : ℂ) * (m : ℂ) * Complex.I

def numerator (K : ℝ → ℂ) (z : ℂ) := ∫ t : ℝ, Complex.exp (-z * (t : ℂ)) * K t

def transform (K : ℝ → ℂ) (z : ℂ) := numerator K z / (1 - Complex.exp (-z))

/-- An integrable bound for the differentiated kernel, on the central strip. -/
private theorem expHalfIntegrable :
    Integrable (fun t : ℝ => Real.exp (-|t| / 2)) := by
  have hl : IntegrableOn (fun t : ℝ => Real.exp (-|t| / 2)) (Set.Iic 0) := by
    refine (integrableOn_exp_mul_Iic (show (0:ℝ) < 1/2 by norm_num) 0).congr_fun ?_ measurableSet_Iic
    intro t ht
    dsimp only
    rw [abs_of_nonpos (Set.mem_Iic.mp ht)]
    ring_nf
  have hr : IntegrableOn (fun t : ℝ => Real.exp (-|t| / 2)) (Set.Ioi 0) := by
    refine (integrableOn_exp_mul_Ioi (show (-1:ℝ)/2 < 0 by norm_num) 0).congr_fun ?_ measurableSet_Ioi
    intro t ht
    dsimp only
    rw [abs_of_pos (Set.mem_Ioi.mp ht)]
    ring_nf
  simpa using hl.union hr

private theorem expStrip {K : ℝ → ℂ} {C : ℝ} (hC : 0 ≤ C)
    (hK : ∀ t : ℝ, ‖K t‖ ≤ C * Real.exp (-|t|)) {z : ℂ} (hz : |z.re| < 1/4) (t : ℝ) :
    ‖Complex.exp (-z * (t:ℂ)) * K t‖ ≤ C * Real.exp (-3*|t|/4) := by
  rw [norm_mul, Complex.norm_exp]
  have hp : (-z * (t:ℂ)).re ≤ |t|/4 := by
    simp only [Complex.mul_re, Complex.neg_re, Complex.ofReal_re, Complex.ofReal_im,
      mul_zero, sub_zero]
    calc
      _ ≤ |-z.re * t| := le_abs_self _
      _ = |z.re| * |t| := by rw [abs_mul, abs_neg]
      _ ≤ _ := by linarith [mul_le_mul_of_nonneg_right hz.le (abs_nonneg t)]
  calc
    _ ≤ Real.exp (-z * (t:ℂ)).re * (C * Real.exp (-|t|)) :=
      mul_le_mul_of_nonneg_left (hK t) (Real.exp_pos _).le
    _ = C * Real.exp ((-z * (t:ℂ)).re + -|t|) := by rw [Real.exp_add]; ring
    _ ≤ _ := by gcongr; linarith

private theorem numeratorAnalytic (K : ℝ → ℂ) (hc : Continuous K)
    (hex : ∃ C : ℝ, ∀ t : ℝ, ‖K t‖ ≤ C * Real.exp (-|t|)) (m : ℤ) :
    AnalyticAt ℂ (numerator K) (point m) := by
  obtain ⟨C,hK⟩ := hex
  have hC : 0 ≤ C := by simpa using (norm_nonneg _).trans (hK 0)
  let s := {z : ℂ | |z.re| < 1/4}
  have ho : IsOpen s := isOpen_lt Complex.continuous_re.abs continuous_const
  have hp : point m ∈ s := by
    simp [s, point, Complex.mul_re, Complex.mul_im]
  apply Complex.analyticAt_iff_eventually_differentiableAt.mpr
  filter_upwards [ho.mem_nhds hp] with z hz
  let F (w : ℂ) (t : ℝ) := Complex.exp (-w * (t:ℂ)) * K t
  let D (w : ℂ) (t : ℝ) := F w t * (-(t:ℂ))
  have hfc (w : ℂ) : Continuous (F w) := by unfold F; fun_prop
  have hi : Integrable (F z) := by
    apply (expHalfIntegrable.const_mul C).mono' (hfc z).aestronglyMeasurable
    apply ae_of_all
    intro t
    apply (expStrip hC hK hz t).trans
    apply mul_le_mul_of_nonneg_left _ hC
    exact Real.exp_le_exp.mpr (by linarith [abs_nonneg t])
  have hdc : Continuous (D z) := by
    exact (hfc z).mul (Complex.continuous_ofReal.neg)
  have hb (t : ℝ) (w : ℂ) (hw : w ∈ s) : ‖D w t‖ ≤ (4*C) * Real.exp (-|t|/2) := by
    have he : |t| ≤ 4 * Real.exp (|t|/4) := by linarith [Real.add_one_le_exp (|t|/4)]
    unfold D
    rw [norm_mul, norm_neg, Complex.norm_real, Real.norm_eq_abs]
    calc
      _ ≤ (C * Real.exp (-3*|t|/4)) * (4 * Real.exp (|t|/4)) :=
        mul_le_mul (expStrip hC hK hw t) he (abs_nonneg _) (by positivity)
      _ = 4*C * (Real.exp (-3*|t|/4) * Real.exp (|t|/4)) := by ring
      _ = _ := by rw [←Real.exp_add]; ring_nf
  have hd (t : ℝ) (w : ℂ) : HasDerivAt (fun v => F v t) (D w t) w := by
    have e := ((((hasDerivAt_id' w).neg).mul_const (t:ℂ)).cexp).mul_const (K t)
    apply e.congr_deriv
    unfold D F
    simp only [Pi.neg_apply]
    ring
  have hh := hasDerivAt_integral_of_dominated_loc_of_deriv_le (F := F) (F' := D)
    (ho.mem_nhds hz) (Eventually.of_forall fun w => (hfc w).aestronglyMeasurable)
    hi hdc.aestronglyMeasurable (ae_of_all _ hb)
    (expHalfIntegrable.const_mul (4*C)) (ae_of_all _ fun t w _ => hd t w)
  exact hh.2.differentiableAt

private theorem numeratorAtPoint (K : ℝ → ℂ) (m : ℤ) :
    numerator K (point m) = FourierTransform.fourier K (m : ℝ) := by
  rw [numerator, Real.fourier_eq']
  congr 1
  funext t
  rw [Real.inner_apply, smul_eq_mul, point]
  push_cast
  ring_nf

/-- Each lattice point has at most a simple pole. Its residue is the Fourier coefficient,
including the removable case where this coefficient vanishes. -/
theorem pole (K : ℝ → ℂ) (hc : Continuous K)
    (hex : ∃ C : ℝ, ∀ t : ℝ, ‖K t‖ ≤ C * Real.exp (-|t|)) (m : ℤ) :
    AnalyticAt ℂ (numerator K) (point m) ∧
    HasDerivAt (fun z : ℂ => 1 - Complex.exp (-z)) 1 (point m) ∧
    1 - Complex.exp (-point m) = 0 ∧
    Tendsto (fun z => (z - point m) * transform K z) (𝓝[≠] (point m))
      (𝓝 (FourierTransform.fourier K (m : ℝ))) := by
  have ha := numeratorAnalytic K hc hex m
  have hm : Complex.exp (-point m) = 1 := by
    rw [show -point m = ((-m:ℤ):ℂ) * (2 * (Real.pi:ℂ) * Complex.I) by
      rw [point, Int.cast_neg]; ring]
    exact Complex.exp_int_mul_two_pi_mul_I (-m)
  have he : 1 - Complex.exp (-point m) = 0 := sub_eq_zero.mpr hm.symm
  have hd : HasDerivAt (fun z : ℂ => 1 - Complex.exp (-z)) 1 (point m) := by
    simpa [hm] using (((hasDerivAt_id' (point m)).neg).cexp.const_sub 1)
  refine ⟨ha,hd,he,?_⟩
  have hn : Tendsto (numerator K) (𝓝[≠] (point m)) (𝓝 (numerator K (point m))) :=
    ha.continuousAt.continuousWithinAt
  have hl := hn.div hd.tendsto_slope one_ne_zero
  rw [div_one, numeratorAtPoint] at hl
  apply hl.congr'
  apply Eventually.of_forall
  intro z
  rw [Pi.div_apply, slope_def_field]
  dsimp only
  rw [he, sub_zero, transform, div_div_eq_mul_div]
  ring

end Residues

end


open Filter Topology Finset
namespace Residues

private theorem cesPairSum (f : ℕ → ℂ) (n : ℕ) :
    ∑ j ∈ range (2*n), f j = ∑ j ∈ range n, (f (2*j) + f (2*j+1)) := by
  induction n with
  | zero => simp
  | succ n ih =>
      rw [Nat.mul_succ, sum_range_succ, sum_range_succ, ih, sum_range_succ, add_assoc]

private theorem cesOddTop : Tendsto (fun j : ℕ => 2*j+1) atTop atTop :=
  tendsto_atTop_mono (f := fun n : ℕ => n) (fun n => by omega) tendsto_id

private theorem cesPairLimit (f : ℕ → ℂ) (a b : ℂ)
    (he : Tendsto (fun j => f (2*j)) atTop (𝓝 a))
    (ho : Tendsto (fun j => f (2*j+1)) atTop (𝓝 b)) :
    Tendsto (fun N : ℕ => (N : ℂ)⁻¹ * ∑ j ∈ range N, f j) atTop (𝓝 ((a+b)/2)) := by
  let g := fun n : ℕ => (n : ℂ)⁻¹ * ∑ j ∈ range n, f j
  have hpair : Tendsto (fun n : ℕ =>
      (n : ℂ)⁻¹ * ∑ j ∈ range n, (f (2*j) + f (2*j+1))) atTop (𝓝 (a+b)) := by
    simpa only [Complex.real_smul, Complex.ofReal_inv, Complex.ofReal_natCast]
      using (he.add ho).cesaro_smul
  have heven : Tendsto (fun j => g (2*j)) atTop (𝓝 ((a+b)/2)) := by
    apply (hpair.div_const 2).congr'
    filter_upwards with j
    dsimp [g]
    rw [cesPairSum, Nat.cast_mul, mul_inv_rev, Nat.cast_ofNat]
    ring
  have hinv : Tendsto (fun j : ℕ => (((2*j+1 : ℕ) : ℂ))⁻¹) atTop (𝓝 0) :=
    (tendsto_inv_atTop_nhds_zero_nat (𝕜 := ℂ)).comp cesOddTop
  have hodd : Tendsto (fun j => g (2*j+1)) atTop (𝓝 ((a+b)/2)) := by
    have ht := heven.add (hinv.mul (he.sub heven))
    rw [zero_mul,add_zero] at ht
    apply ht.congr'
    filter_upwards [eventually_ge_atTop 1] with j hj
    dsimp [g]
    rw [sum_range_succ, Nat.cast_add, Nat.cast_one]
    have h1 : ((2*j : ℕ) : ℂ) ≠ 0 := by exact_mod_cast (show 2*j ≠ 0 by omega)
    have h2 : ((2*j : ℕ) : ℂ) + 1 ≠ 0 := by exact_mod_cast (show 2*j+1 ≠ 0 by omega)
    field_simp
    ring
  refine tendsto_def.mpr ?_
  intro s hs
  obtain ⟨N, hN⟩ := eventually_atTop.1 (heven.eventually hs)
  obtain ⟨M, hM⟩ := eventually_atTop.1 (hodd.eventually hs)
  change ∀ᶠ j in atTop, g j ∈ s
  refine eventually_atTop.2 ⟨2 * max N M, fun n hn => ?_⟩
  obtain ⟨m, rfl | rfl⟩ := Nat.even_or_odd' n
  · exact hN m (by omega)
  · exact hM m (by omega)

theorem ces (h : ℝ → ℂ) (x : ℂ)
    (ha : Summable (fun n : ℕ => h n))
    (hl : Tendsto (fun n : ℕ => h (-(n : ℝ))) atTop (𝓝 x))
    (hp : Summable (fun m : ℤ => h (2 * (m : ℝ)) - h (2 * (m : ℝ) + 1))) :
    Summable (fun n : ℕ => (-1 : ℂ)^n * h n) ∧
    Tendsto (fun N : ℕ => (N : ℂ)⁻¹ * ∑ j ∈ range N, ∑ n ∈ range j,
      (-1 : ℂ)^(n+1) * h (-((n+1 : ℕ) : ℝ))) atTop
      (𝓝 ((∑' m : ℤ, (h (2 * (m : ℝ)) - h (2 * (m : ℝ) + 1))) - x/2 -
        (∑' n : ℕ, (-1 : ℂ)^n * h n))) := by
  let f := fun n : ℕ => (-1 : ℂ)^n * h n
  let F := fun m : ℤ => h (2 * (m : ℝ)) - h (2 * (m : ℝ) + 1)
  have hsf : Summable f := ha.norm.of_norm_bounded (fun n => by simp [f])
  refine ⟨hsf, ?_⟩
  have hpos : ∑' n : ℕ, F n = ∑' n : ℕ, f n := by
    have he : Summable (fun n : ℕ => f (2*n)) :=
      hsf.comp_injective (i := fun n : ℕ => 2*n) (by intro i j e; dsimp at e; omega)
    have ho : Summable (fun n : ℕ => f (2*n+1)) :=
      hsf.comp_injective (i := fun n : ℕ => 2*n+1) (by intro i j e; dsimp at e; omega)
    rw [← tsum_even_add_odd (f := f) he ho, ← he.tsum_add ho]
    apply tsum_congr
    intro n
    simp [F, f, pow_succ, pow_mul, sub_eq_add_neg]
  have hpf : Summable (fun n : ℕ => F n) :=
    hp.comp_injective (i := fun n : ℕ => (n : ℤ)) Nat.cast_injective
  have hnf : Summable (fun n : ℕ => F (-(n+1))) :=
    hp.comp_injective (i := fun n : ℕ => -((n : ℤ)+1)) (by intro i j e; dsimp at e; omega)
  let u := fun n : ℕ => (-1 : ℂ)^(n+1) * h (-((n+1 : ℕ) : ℝ))
  let S := fun j => ∑ n ∈ range j, u n
  let A := ∑' n : ℕ, F (-(n+1))
  have he : Tendsto (fun j => S (2*j)) atTop (𝓝 A) := by
    apply hnf.hasSum.tendsto_sum_nat.congr'
    filter_upwards with n
    dsimp [S]
    rw [cesPairSum]
    apply Finset.sum_congr rfl
    intro j _
    simp [F, u, pow_succ, pow_mul]
    ring_nf
  have ho : Tendsto (fun j => S (2*j+1)) atTop (𝓝 (A-x)) := by
    have hl' : Tendsto (fun j : ℕ => h (-((2*j+1 : ℕ) : ℝ))) atTop (𝓝 x) :=
      hl.comp cesOddTop
    apply (he.sub hl').congr'
    filter_upwards with j
    dsimp [S]
    rw [sum_range_succ]
    simp [u, pow_succ, pow_mul, sub_eq_add_neg]
  have hfinal : (A+(A-x))/2 = (∑' m : ℤ, F m) - x/2 - (∑' n : ℕ, f n) := by
    rw [← tsum_nat_add_neg_add_one (f := F) hp, hpf.tsum_add hnf, hpos]
    dsimp [A]
    ring
  have hr := cesPairLimit S A (A-x) he ho
  rw [hfinal] at hr
  exact hr

end Residues


open Filter Topology TowerProof OMA.S_mo_443733

theorem OMA.solution : type_of% @OMA.S_mo_443733.main := by
  intro a ha
  let f := paired a ha
  have hk : ∃ C : ℝ, ∀ t : ℝ, ‖kernel a t‖ ≤ C * Real.exp (-|t|) := by
    simpa only [iteratedDeriv_zero] using decay ha 0
  have hn : (fun m : ℤ => numerator a (point m)) =
      fun m : ℤ => (FourierTransform.fourier f) (m : ℝ) := by
    funext m
    rw [SchwartzMap.fourier_coe]
    exact Residues.numeratorAtPoint (kernel a) m
  have ps := SchwartzMap.tsum_eq_tsum_fourier f 0
  simp only [zero_add, AddCircle.coe_zero, fourier_eval_zero, mul_one] at ps
  have sumEq : (∑' m : ℤ, numerator a (point m)) = ∑' m : ℤ, f (m : ℝ) := by
    rw [hn]
    exact ps.symm
  obtain ⟨hs, hc⟩ := Residues.ces (tower a) (Complex.exp a) (right ha) (left a) (samples f)
  refine ⟨hs, ?_, ?_, ?_⟩
  · rw [hn]
    exact samples (FourierTransform.fourier f)
  · intro m
    have he : numerator a (point m) = FourierTransform.fourier (kernel a) (m : ℝ) :=
      Residues.numeratorAtPoint (kernel a) m
    rw [he]
    exact Residues.pole (kernel a) (smoothK a).continuous hk m
  · rw [sumEq]
    exact hc
