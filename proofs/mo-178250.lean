import OMAStatements.S_mo_178250
import Mathlib

/-! Uniform Taylor bounds in a compact parameter set, followed by a
Cauchy rectangle and exponentially integrable estimates on both rays. -/
noncomputable section
open OMA.S_mo_178250 Complex Filter Topology Set MeasureTheory
open scoped ContDiff
namespace Hankel

abbrev Param := ℂ × ℂ
def A (p : ℂ) (u : Param) (x : ℝ) := amp p u.1 (u.2*x)
def par (z : ℂ) : Param := (exp (-z/2), exp (z-z.re))

lemma parl (z : ℂ) (hz : 0 ≤ z.re) : ‖par z‖ ≤ 1 := by
  simp only [par, Prod.norm_def, Complex.norm_exp, sub_re, ofReal_re, div_ofNat_re, neg_re]
  apply max_le <;> rw [Real.exp_le_one_iff] <;> linarith

lemma slit {w : ℂ} (hw : ‖w‖ ≤ 1) : 2+w ∈ slitPlane := by
  apply Complex.mem_slitPlane_iff.mpr
  left
  simp only [add_re, re_ofNat]
  linarith [(abs_le.mp ((Complex.abs_re_le_norm w).trans hw)).1]

lemma asmooth (p : ℂ) {u : Param} (hu : ‖u‖ ≤ 1) {x : ℝ} (hx : x ∈ Icc (0:ℝ) 1) :
    ContDiffAt ℝ ∞ (Function.uncurry (A p)) (u,x) := by
  have h : 2+u.2*(x:ℂ) ∈ slitPlane := by
    apply slit
    rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg hx.1]
    exact (mul_le_of_le_one_right (norm_nonneg _) hx.2).trans ((norm_snd_le u).trans hu)
  have hr : ContDiffAt ℝ ∞ (fun v : Param × ℝ => (v.2:ℂ)) (u,x) :=
    Complex.ofRealCLM.contDiff.contDiffAt.comp (u,x) contDiffAt_snd
  have hl : ContDiffAt ℝ ∞ (fun v : Param × ℝ => log (2+v.1.2*(v.2:ℂ))) (u,x) :=
    ((Complex.contDiffAt_log (n := ∞) h).restrict_scalars ℝ).comp (u,x)
      (f := fun v : Param × ℝ => 2+v.1.2*(v.2:ℂ)) (by fun_prop)
  unfold Function.uncurry A amp
  fun_prop

lemma derivSmooth (p : ℂ) (j : ℕ) {u : Param} (hu : ‖u‖ ≤ 1) {x : ℝ} (hx : x ∈ Icc (0:ℝ) 1) :
    ContDiffAt ℝ ∞ (fun v : Param × ℝ => iteratedDeriv j (A p v.1) v.2) (u,x) := by
  induction j with
  | zero => simp only [iteratedDeriv_zero]; exact asmooth p hu hx
  | succ j ih =>
    let F := fun v : Param × ℝ => iteratedDeriv j (A p v.1) v.2
    have he : (fun v : Param × ℝ => iteratedDeriv (j+1) (A p v.1) v.2) =ᶠ[𝓝 (u,x)]
        fun v => fderiv ℝ F v ((0:Param),(1:ℝ)) := by
      have h1 : ContDiffAt ℝ 1 F (u,x) := ih.of_le (by simp)
      filter_upwards [h1.eventually (by norm_num)] with v hv
      have hg : HasDerivAt (fun y => (v.1,y)) ((0:Param),1) v.2 :=
        (hasDerivAt_const v.2 v.1).prodMk (hasDerivAt_id' _)
      rw [iteratedDeriv_succ]
      exact ((hv.differentiableAt (by norm_num)).hasFDerivAt.comp_hasDerivAt v.2 hg).deriv
    exact ((ih.fderiv_right (m := ∞) (by simp)).clm_apply contDiffAt_const).congr_of_eventuallyEq he

lemma derivB (p : ℂ) (j : ℕ) : ∃ C : ℝ, 0 < C ∧ ∀ u : Param, ‖u‖ ≤ 1 →
    ∀ x ∈ Icc (0:ℝ) 1, ‖iteratedDeriv j (A p u) x‖ ≤ C := by
  obtain ⟨C,hC⟩ := ((isCompact_closedBall (0:Param) 1).prod
    (isCompact_Icc (a := (0:ℝ)) (b := 1))).exists_bound_of_continuousOn
    (f := fun v : Param × ℝ => iteratedDeriv j (A p v.1) v.2)
    (fun v hv => (derivSmooth p j (u := v.1) (by simpa using hv.1) hv.2).continuousAt.continuousWithinAt)
  exact ⟨max C 1, by positivity, fun u hu x hx =>
    (hC (u,x) ⟨by simpa using hu,hx⟩).trans (le_max_left _ _)⟩

lemma aw (p : ℂ) (j : ℕ) {u : Param} (hu : ‖u‖ ≤ 1) {x : ℝ} (hx : x ∈ Icc (0:ℝ) 1) :
    iteratedDerivWithin j (A p u) (Icc 0 1) x = iteratedDeriv j (A p u) x := by
  apply iteratedDerivWithin_eq_iteratedDeriv (uniqueDiffOn_Icc zero_lt_one) _ hx
  exact ((asmooth p hu hx).comp x (f := fun y : ℝ => (u,y)) (by fun_prop)).of_le
    (WithTop.coe_le_coe.mpr (ENat.natCast_lt_top j).le)

def term (p : ℂ) (j : ℕ) (u : Param) : ℂ :=
  (j.factorial : ℂ)⁻¹ * iteratedDeriv j (A p u) 0

lemma taylorB (p : ℂ) (n : ℕ) :
    ∃ C : ℝ, 0 < C ∧ ∀ u : Param, ‖u‖ ≤ 1 → ∀ x ∈ Icc (0:ℝ) 1,
    ‖A p u x - ∑ j ∈ Finset.range (n+1), (x:ℂ)^j * term p j u‖ ≤ C*x^(n+1) := by
  obtain ⟨B,hB,hb⟩ := derivB p (n+1)
  refine ⟨B/n.factorial, by positivity, fun u hu x hx => ?_⟩
  have hc : ContDiffOn ℝ (↑n + 1) (A p u) (Icc 0 1) := by
    intro y hy
    apply ContDiffAt.contDiffWithinAt
    exact ((asmooth p hu hy).comp y (f := fun z : ℝ => (u,z)) (by fun_prop)).of_le
      (by exact_mod_cast (WithTop.coe_le_coe.mpr (ENat.natCast_lt_top (n+1)).le :
        (↑(n+1:ℕ) : WithTop ℕ∞) ≤ ∞))
  have he := taylor_mean_remainder_bound zero_le_one hc hx
    (C := B) (fun y hy => by rw [aw p _ hu hy]; exact hb u hu y hy)
  have ht : taylorWithinEval (A p u) n (Icc 0 1) 0 x =
      ∑ j ∈ Finset.range (n+1), (x:ℂ)^j * term p j u := by
    rw [taylor_within_apply]
    apply Finset.sum_congr rfl
    intro j _
    rw [aw p _ hu (left_mem_Icc.mpr zero_le_one), sub_zero, Complex.real_smul]
    unfold term
    push_cast
    ring
  rw [ht, sub_zero] at he
  exact he.trans_eq (by ring)

lemma kd (p : ℂ) (R : ℝ) {z : ℂ} (hz : z.re ≤ R) :
    DifferentiableAt ℂ (kernel p R) z := by
  have hlog : DifferentiableAt ℂ (fun w : ℂ => log (2 + exp (w-R))) z := by
    apply DifferentiableAt.comp z (g := Complex.log) (f := fun w : ℂ => 2 + exp (w-R))
    · apply Complex.differentiableAt_log
      apply slit
      rw [Complex.norm_exp, sub_re, ofReal_re, Real.exp_le_one_iff]
      linarith
    · fun_prop
  unfold kernel weight amp
  fun_prop

lemma deform (p : ℂ) {R : ℝ} (hr : 0 ≤ R) :
    vertical (kernel p R) R = hankel (kernel p R) R := by
  have e := Complex.integral_boundary_rect_eq_zero_of_differentiableOn (kernel p R)
    ((-Real.pi:ℝ)*I) (R+Real.pi*I) (by
      intro z hz
      apply (kd p R _).differentiableWithinAt
      have hx := hz.1
      simp only [mem_preimage, ofReal_neg, neg_mul, neg_re, add_re, mul_re, ofReal_re,
        I_re, mul_zero, ofReal_im, zero_mul, sub_zero, neg_zero, add_zero, uIcc_of_le hr] at hx
      exact hx.2)
  simp only [ofReal_neg, neg_mul, neg_re, neg_im, add_re, add_im, mul_re, mul_im, ofReal_re,
    I_re, mul_zero, ofReal_im, sub_zero, neg_zero, add_zero, zero_add, I_im, mul_one,
    ofReal_zero, smul_eq_mul] at e
  unfold hankel vertical ray
  simp only [ofReal_zero,zero_add,ofReal_neg,neg_mul]
  linear_combination e

def Path (z : ℂ) : Prop :=
  0 ≤ z.re ∧ |z.im| ≤ Real.pi ∧ (z.re = 0 ∨ z.im = Real.pi ∨ z.im = -Real.pi)

lemma wB (p : ℂ) (n : ℕ) : ∃ C : ℝ, 0 < C ∧ ∀ z, Path z →
    ‖weight p z‖ * Real.exp z.re ^ n ≤ C * Real.exp (-z.re) := by
  let b := (1-p).re + n + 1
  refine ⟨Real.exp (1+b^2+|(1-p).im| * Real.pi), by positivity, fun z hz => ?_⟩
  unfold weight
  rw [Complex.norm_exp, ← Real.exp_nat_mul, ← Real.exp_add, ← Real.exp_add,
    Real.exp_le_exp, add_re, mul_re, Complex.exp_re]
  have hm : -((1-p).im*z.im) ≤ |(1-p).im| * Real.pi :=
    (neg_le_abs _).trans (by rw [abs_mul]; exact mul_le_mul_of_nonneg_left hz.2.1 (abs_nonneg _))
  have he : Real.exp z.re * Real.cos z.im + b*z.re ≤ 1+b^2 := by
    rcases hz.2.2 with h|h|h
    · rw [h,Real.exp_zero,mul_zero,one_mul,add_zero]
      nlinarith [Real.cos_le_one z.im]
    all_goals
      have hx := Real.pow_div_factorial_le_exp z.re hz.1 2
      norm_num [Nat.factorial] at hx
      rw [h]
      simp only [Real.cos_neg, Real.cos_pi, mul_neg_one]
      nlinarith [sq_nonneg (b-z.re),sq_nonneg b]
  unfold b at he
  unfold b
  linarith

lemma mode_eq (p : ℂ) (j : ℕ) (z : ℂ) :
    mode p j z = weight p z * (Real.exp z.re : ℂ)^j * term p j (par z) := rfl

lemma mc (p : ℂ) (j : ℕ) {z : ℂ} (hz : 0 ≤ z.re) : ContinuousAt (mode p j) z := by
  have hpar : Continuous (fun z => (par z,(0:ℝ))) := by unfold par; fun_prop
  have h := (derivSmooth p j (parl z hz) (left_mem_Icc.mpr zero_le_one)).continuousAt.comp
    (f := fun z => (par z,(0:ℝ))) hpar.continuousAt
  simp only [Function.comp_def] at h
  simp only [funext (mode_eq p j)]
  unfold term weight
  fun_prop

lemma mb (p : ℂ) (j n : ℕ) : ∃ C : ℝ, 0 < C ∧ ∀ z, Path z →
    ‖mode p j z‖ ≤ C * (Real.exp (-z.re))^n * Real.exp (-z.re) := by
  obtain ⟨D,hD,hd⟩ := derivB p j
  obtain ⟨B,hB,hb⟩ := wB p (j+n)
  refine ⟨B*((j.factorial:ℝ)⁻¹*D), by positivity, fun z hz => ?_⟩
  have ht : ‖term p j (par z)‖ ≤ (j.factorial:ℝ)⁻¹ * D := by
    unfold term
    rw [norm_mul, norm_inv, Complex.norm_natCast]
    exact mul_le_mul_of_nonneg_left (hd _ (parl z hz.1) 0 (left_mem_Icc.mpr zero_le_one))
      (by positivity)
  rw [mode_eq,norm_mul,norm_mul,norm_pow,Complex.norm_real,Real.norm_eq_abs,
    abs_of_pos (Real.exp_pos _)]
  have he := hb z hz
  rw [pow_add, ← mul_assoc, Real.exp_neg, ← le_div_iff₀ (by positivity : 0 < Real.exp z.re ^ n)] at he
  refine (mul_le_mul he ht (norm_nonneg _) (by positivity)).trans_eq ?_
  rw [Real.exp_neg, inv_pow]
  ring

def approx (p : ℂ) (R : ℝ) (n : ℕ) (z : ℂ) :=
  ∑ j ∈ Finset.range (n+1), (Real.exp (-R):ℂ)^j * mode p j z

lemma remainder (p : ℂ) (n : ℕ) : ∃ C : ℝ, 0 < C ∧ ∀ R z, Path z → z.re ≤ R →
    ‖kernel p R z - approx p R n z‖ ≤ C * (Real.exp (-R))^(n+1) * Real.exp (-z.re) := by
  obtain ⟨B,hB,hb⟩ := taylorB p n
  obtain ⟨D,hD,hd⟩ := wB p (n+1)
  refine ⟨B*D, by positivity, fun R z hz hr => ?_⟩
  let x := Real.exp z.re * Real.exp (-R)
  have hx : x ∈ Icc (0:ℝ) 1 :=
    ⟨by unfold x; positivity, by unfold x; rw [← Real.exp_add,Real.exp_le_one_iff]; linarith⟩
  have he : exp (z-z.re) * (x:ℂ) = exp (z-R) := by
    unfold x
    rw [← Real.exp_add, Complex.ofReal_exp, ← Complex.exp_add]
    push_cast
    ring_nf
  have hk : kernel p R z = weight p z * A p (par z) x := by
    simp only [kernel,A,par,he]
  have ha : approx p R n z = weight p z *
      ∑ j ∈ Finset.range (n+1), (x:ℂ)^j * term p j (par z) := by
    rw [approx, Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro j _
    rw [mode_eq]
    unfold x
    rw [ofReal_mul, mul_pow]
    ring
  rw [hk, ha, ← mul_sub,norm_mul]
  apply (mul_le_mul_of_nonneg_left (hb _ (parl z hz.1) x hx) (norm_nonneg (weight p z))).trans
  unfold x
  rw [mul_pow]
  linarith only [mul_le_mul_of_nonneg_right (hd z hz)
    (show 0 ≤ B * Real.exp (-R)^(n+1) by positivity)]

def lip (y : ℝ) := y = Real.pi ∨ y = -Real.pi

lemma rp {x y : ℝ} (hx : 0 ≤ x) (hy : lip y) : Path (x+y*I) := by
  rcases hy with rfl|rfl <;> simp [Path,hx,abs_of_pos Real.pi_pos]

lemma vp {y : ℝ} (hy : y ∈ Icc (-Real.pi) Real.pi) : Path (0 + y*I) := by
  simpa [Path] using (abs_le.mpr hy)

lemma rayInt {f : ℂ → ℂ} {R : ℝ} (hr : 0 ≤ R) (y : ℝ)
    (hf : ∀ z : ℂ, 0 ≤ z.re → z.re ≤ R → ContinuousAt f z) :
    IntervalIntegrable (fun x : ℝ => f (x+y*I)) volume 0 R := by
  apply ContinuousOn.intervalIntegrable
  rw [uIcc_of_le hr]
  intro x hx
  exact ((hf (x+y*I) (by simpa using hx.1) (by simpa using hx.2)).comp
    (f := fun r : ℝ => r+y*I) (by fun_prop)).continuousWithinAt

lemma vertInt {f : ℂ → ℂ} (hf : ∀ z : ℂ, z.re = 0 → ContinuousAt f z) :
    IntervalIntegrable (fun y : ℝ => f ((0:ℂ)+y*I)) volume (-Real.pi) Real.pi := by
  apply ContinuousOn.intervalIntegrable
  intro y _
  exact ((hf (0+y*I) (by simp)).comp (f := fun r : ℝ => (0:ℂ)+r*I)
    (by fun_prop)).continuousWithinAt

lemma expInt {a b D : ℝ} {f : ℝ → ℂ} (hab : a ≤ b) (hd : 0 ≤ D)
    (hf : ∀ x ∈ Icc a b, ‖f x‖ ≤ D * Real.exp (-x)) :
    ‖∫ x in a..b, f x‖ ≤ D * Real.exp (-a) := by
  have hc : Continuous (fun x => D * Real.exp (-x)) := by fun_prop
  have h (x : ℝ) : HasDerivAt (fun y => -D * Real.exp (-y)) (D * Real.exp (-x)) x := by
    convert! ((hasDerivAt_id' x).neg.exp.const_mul (-D)) using 1
    simp
  refine (intervalIntegral.norm_integral_le_of_norm_le hab
    (Eventually.of_forall fun x hx => hf x (Ioc_subset_Icc_self hx)) (hc.intervalIntegrable a b)).trans ?_
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun x _ => h x) (hc.intervalIntegrable a b)]
  linarith [mul_nonneg hd (Real.exp_pos (-b)).le]

lemma diffRay (p : ℂ) (j n : ℕ) {C : ℝ} (hc : 0 < C)
    (h : ∀ z, Path z → ‖mode p j z‖ ≤ C * (Real.exp (-z.re))^n * Real.exp (-z.re))
    {R S y : ℝ} (hr : 0 ≤ R) (hs : R ≤ S) (hy : lip y) :
    ‖ray (mode p j) y S - ray (mode p j) y R‖ ≤ C * Real.exp (-R)^(n+1) := by
  unfold ray
  rw [intervalIntegral.integral_interval_sub_left
    (rayInt (hr.trans hs) y fun z hz _ => mc p j hz)
    (rayInt hr y fun z hz _ => mc p j hz), pow_succ, ← mul_assoc]
  apply expInt hs (by positivity)
  intro x hx
  have he := h _ (rp (hr.trans hx.1) hy)
  simp only [add_re,ofReal_re,mul_re,I_re,mul_zero,ofReal_im,zero_mul,sub_zero,add_zero] at he
  exact he.trans (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left
    (pow_le_pow_left₀ (by positivity) (Real.exp_le_exp.mpr (neg_le_neg hx.1)) n) hc.le)
    (Real.exp_pos _).le)

lemma diffBound (p : ℂ) (j n : ℕ) : ∃ C : ℝ, 0 < C ∧ ∀ R S : ℝ, 0 ≤ R → R ≤ S →
    dist (hankel (mode p j) S) (hankel (mode p j) R) ≤ C * Real.exp (-R)^(n+1) := by
  obtain ⟨B,hB,hb⟩ := mb p j n
  refine ⟨2*B, by positivity, fun R S hr hs => ?_⟩
  rw [dist_eq_norm,hankel,hankel,sub_sub_sub_comm,add_sub_add_left_eq_sub]
  apply (norm_sub_le _ _).trans
  linarith only [diffRay p j n hB hb hr hs (show lip Real.pi from Or.inl rfl),
    diffRay p j n hB hb hr hs (show lip (-Real.pi) from Or.inr rfl)]

lemma coeff (p : ℂ) (j : ℕ) : ∃ c : ℂ, Tendsto (hankel (mode p j)) atTop (𝓝 c) := by
  apply cauchy_map_iff_exists_tendsto.mp
  change CauchySeq (hankel (mode p j))
  apply Metric.cauchySeq_iff'.mpr
  intro ε hε
  obtain ⟨C,_,hc⟩ := diffBound p j 0
  have ht := (Real.tendsto_exp_atBot.comp tendsto_neg_atTop_atBot).const_mul C
  rw [mul_zero] at ht
  obtain ⟨R,hr,he⟩ := ((eventually_ge_atTop 0).and (ht.eventually (gt_mem_nhds hε))).exists
  refine ⟨R, fun S hs => ?_⟩
  simpa only [pow_one] using (show dist (hankel (mode p j) S) (hankel (mode p j) R) <
    ε from (hc R S hr hs).trans_lt (by simpa using he))

lemma trunc (p : ℂ) {c : ℕ → ℂ} (hc : ∀ j, Tendsto (hankel (mode p j)) atTop (𝓝 (c j)))
    (n : ℕ) : ∃ C : ℝ, 0 < C ∧ ∀ R : ℝ, 0 ≤ R →
    ‖(∑ j ∈ Finset.range (n+1), (Real.exp (-R):ℂ)^j * hankel (mode p j) R) -
      ∑ j ∈ Finset.range (n+1), (Real.exp (-R):ℂ)^j * c j‖ ≤ C * Real.exp (-R)^(n+1) := by
  choose B hB hb using fun j => diffBound p j n
  refine ⟨(∑ j ∈ Finset.range (n+1), B j)+1,
    by have := Finset.sum_nonneg (s := Finset.range (n+1)) (fun j _ => (hB j).le); linarith,
    fun R hr => ?_⟩
  rw [← Finset.sum_sub_distrib]
  apply (norm_sum_le _ _).trans
  refine le_trans ?_ (mul_le_mul_of_nonneg_right (le_add_of_nonneg_right zero_le_one) (by positivity))
  rw [Finset.sum_mul]
  apply Finset.sum_le_sum
  intro j _
  rw [← mul_sub,norm_mul,norm_pow,Complex.norm_real,Real.norm_eq_abs,abs_of_pos (Real.exp_pos _)]
  have e : Real.exp (-R)^j ≤ 1 :=
    pow_le_one₀ (by positivity) (Real.exp_le_one_iff.mpr (neg_nonpos.mpr hr))
  apply (mul_le_of_le_one_left (norm_nonneg _) e).trans
  rw [← dist_eq_norm,dist_comm]
  exact le_of_tendsto ((hc j).dist tendsto_const_nhds)
    ((eventually_ge_atTop R).mono (fun S hs => hb j R S hr hs))

lemma icomb (p : ℂ) (n : ℕ) (R a b : ℝ) (z : ℝ → ℂ)
    (hm : ∀ j, IntervalIntegrable (fun x => mode p j (z x)) volume a b)
    (hk : IntervalIntegrable (fun x => kernel p R (z x)) volume a b) :
    (∫ x in a..b, kernel p R (z x) - approx p R n (z x)) =
      (∫ x in a..b, kernel p R (z x)) -
        ∑ j ∈ Finset.range (n+1), (Real.exp (-R):ℂ)^j * ∫ x in a..b, mode p j (z x) := by
  let F := fun (j : ℕ) (x : ℝ) => (Real.exp (-R):ℂ)^j * mode p j (z x)
  have hi (j : ℕ) (_ : j ∈ Finset.range (n+1)) : IntervalIntegrable (F j) volume a b :=
    (hm j).const_mul _
  have hh : IntervalIntegrable (fun x => ∑ j ∈ Finset.range (n+1), F j x) volume a b := by
    simpa only [← Finset.sum_apply] using IntervalIntegrable.sum _ hi
  change (∫ x in a..b, kernel p R (z x) - ∑ j ∈ Finset.range (n+1), F j x) = _
  rw [intervalIntegral.integral_sub hk hh,
    intervalIntegral.integral_finsetSum hi]
  simp only [F,intervalIntegral.integral_const_mul]

lemma combine (p : ℂ) (n : ℕ) {R : ℝ} (hr : 0 ≤ R) :
    hankel (fun z => kernel p R z - approx p R n z) R =
      vertical (kernel p R) R -
        ∑ j ∈ Finset.range (n+1), (Real.exp (-R):ℂ)^j * hankel (mode p j) R := by
  have ev := icomb p n R (-Real.pi) Real.pi (fun y => (0:ℂ)+y*I)
    (fun j => vertInt (f := mode p j) fun z hz => mc p j hz.ge)
    (vertInt (f := kernel p R) fun z hz => (kd p R (hz.le.trans hr)).continuousAt)
  have er (y : ℝ) := icomb p n R 0 R (fun x => x+y*I)
    (fun j => rayInt (f := mode p j) hr y fun z hz _ => mc p j hz)
    (rayInt (f := kernel p R) hr y fun z _ hz => (kd p R hz).continuousAt)
  rw [deform p hr]
  unfold hankel vertical ray
  simp only [ofReal_zero,mul_sub,mul_add,Finset.sum_sub_distrib,Finset.sum_add_distrib]
  rw [ev, er Real.pi, er (-Real.pi), mul_sub, Finset.mul_sum]
  have eq : (∑ j ∈ Finset.range (n+1), I * ((Real.exp (-R):ℂ)^j *
      ∫ x in -Real.pi..Real.pi, mode p j ((0:ℂ)+x*I))) =
      ∑ j ∈ Finset.range (n+1), (Real.exp (-R):ℂ)^j *
      (I * ∫ x in -Real.pi..Real.pi, mode p j ((0:ℂ)+x*I)) := by
    apply Finset.sum_congr rfl
    intro j _
    ring
  rw [eq]
  abel

lemma hest {f : ℂ → ℂ} {D R : ℝ} (hd : 0 ≤ D) (hr : 0 ≤ R)
    (h : ∀ z, Path z → z.re ≤ R → ‖f z‖ ≤ D * Real.exp (-z.re)) :
    ‖hankel f R‖ ≤ (2*Real.pi+2)*D := by
  have et (y : ℝ) (hy : lip y) : ‖ray f y R‖ ≤ D := by
    have e := expInt (f := fun x : ℝ => f (x+y*I)) hr hd (by
      intro x hx
      simpa using h _ (rp hx.1 hy) (by simpa using hx.2))
    simpa [ray] using e
  have ev : ‖vertical f 0‖ ≤ D*(2*Real.pi) := by
    unfold vertical
    rw [norm_mul, Complex.norm_I, one_mul]
    have he : ∀ y ∈ uIoc (-Real.pi) Real.pi, ‖f (((0:ℝ):ℂ)+y*I)‖ ≤ D := by
      intro y hy
      rw [uIoc_of_le (by linarith [Real.pi_pos])] at hy
      simpa using h _ (vp (Ioc_subset_Icc_self hy)) (by simpa using hr)
    apply (intervalIntegral.norm_integral_le_of_norm_le_const he).trans_eq
    rw [sub_neg_eq_add,abs_of_pos (by positivity)]
    ring
  unfold hankel
  apply (norm_sub_le _ _).trans
  linarith only [ev, et Real.pi (Or.inl rfl), et (-Real.pi) (Or.inr rfl),
    norm_add_le (vertical f 0) (ray f Real.pi R)]

lemma prim (p : ℂ) (R : ℝ) : ∃ F : ℂ → ℂ, ∀ z : ℂ, R-2 ≤ z.re →
    z.re ≤ R → |z.im| ≤ 8 → HasDerivAt F (kernel p R z) z := by
  let c : ℂ := (R:ℂ)-200
  have hd : DifferentiableOn ℂ (kernel p R) (Metric.ball c (200+1/4)) := by
    intro z hz
    rw [Metric.mem_ball, dist_eq_norm] at hz
    have hx := (Complex.re_le_norm (z-c)).trans_lt hz
    simp [c] at hx
    have hlog : DifferentiableAt ℂ (fun w : ℂ => log (2 + exp (w-R))) z := by
      apply DifferentiableAt.comp z (g := Complex.log) (f := fun w : ℂ => 2 + exp (w-R))
      · apply Complex.differentiableAt_log
        have hl : ‖exp (z-R)‖ < 2 := by
          rw [Complex.norm_exp, sub_re, ofReal_re]
          apply lt_of_le_of_lt (Real.exp_le_exp.mpr (show z.re-R ≤ 1/4 by linarith))
          exact (Real.exp_bound_div_one_sub_of_interval (by norm_num) (by norm_num)).trans_lt
            (by norm_num)
        apply Complex.mem_slitPlane_iff.mpr
        left
        simp only [add_re,re_ofNat]
        linarith [neg_le_abs (exp (z-R)).re, Complex.abs_re_le_norm (exp (z-R))]
      · fun_prop
    apply DifferentiableAt.differentiableWithinAt
    unfold kernel weight amp
    fun_prop
  obtain ⟨F,hF⟩ := hd.isExactOn_ball
  refine ⟨F, fun z hl hr hi => hF z ?_⟩
  rw [Metric.mem_ball, dist_eq_norm]
  have h2 : ‖z-c‖^2 < (200+1/4:ℝ)^2 := by
    rw [Complex.sq_norm, Complex.normSq_apply]
    simp [c]
    obtain ⟨hm,hp⟩ := abs_le.mp hi
    nlinarith [mul_nonneg (show 0 ≤ z.re - (R-200) by linarith)
      (show 0 ≤ R-z.re by linarith)]
  nlinarith [norm_nonneg (z-c)]

lemma pathFTC (p : ℂ) (R : ℝ) (γ v : ℝ → ℂ) (a b : ℝ) (hab : a ≤ b)
    (hv : ContinuousOn v (Icc a b))
    (hg : ∀ s ∈ Icc a b, HasDerivAt γ (v s) s ∧
      R-2 ≤ (γ s).re ∧ (γ s).re ≤ R ∧ |(γ s).im| ≤ 8)
    (F : ℂ → ℂ) (hf : ∀ z : ℂ, R-2 ≤ z.re → z.re ≤ R → |z.im| ≤ 8 →
      HasDerivAt F (kernel p R z) z) :
    (∫ s in a..b, v s * kernel p R (γ s)) = F (γ b) - F (γ a) := by
  have hi : IntervalIntegrable (fun s => v s * kernel p R (γ s)) volume a b := by
    apply ContinuousOn.intervalIntegrable
    rw [uIcc_of_le hab]
    apply hv.mul
    intro s hs
    obtain ⟨hd,_,hr,_⟩ := hg s hs
    exact ((kd p R hr).continuousAt.comp hd.continuousAt).continuousWithinAt
  apply intervalIntegral.integral_eq_sub_of_hasDerivAt (f := F ∘ γ) _ hi
  rw [uIcc_of_le hab]
  intro s hs
  obtain ⟨hd,hl,hr,him⟩ := hg s hs
  exact (((hf _ hl hr him).hasFDerivAt.restrictScalars ℝ).comp_hasDerivAt s hd)

lemma straighten (p : ℂ) (R : ℝ) (γ v : ℝ → ℂ) (h0 : γ 0 = R - Real.pi*I)
    (h1 : γ 1 = R + Real.pi*I) (hv : ContinuousOn v (Icc 0 1))
    (hg : ∀ s ∈ Icc (0:ℝ) 1, HasDerivAt γ (v s) s ∧
      R-2 ≤ (γ s).re ∧ (γ s).re ≤ R ∧ |(γ s).im| ≤ 8) :
    (∫ s in (0:ℝ)..1, v s * kernel p R (γ s)) = vertical (kernel p R) R := by
  obtain ⟨F,hf⟩ := prim p R
  have ht := pathFTC p R (fun y : ℝ => R+y*I) (fun _ => I) (-Real.pi) Real.pi
    (by linarith [Real.pi_pos]) continuousOn_const (by
      intro s hs
      constructor
      · have e := (((hasDerivAt_id' (s:ℂ)).mul_const I).const_add (R:ℂ)).comp_ofReal
        simpa using e
      · simp only [add_re,ofReal_re,mul_re,I_re,mul_zero,ofReal_im,sub_zero,add_zero,
          add_im,mul_im,I_im,mul_one,zero_add]
        exact ⟨by linarith,le_rfl,(abs_le.mpr hs).trans (by linarith [Real.pi_lt_four])⟩) F hf
  rw [intervalIntegral.integral_const_mul,ofReal_neg,neg_mul,← sub_eq_add_neg] at ht
  rw [pathFTC p R γ v 0 1 zero_le_one hv hg F hf,h0,h1]
  exact ht.symm

end Hankel
open Hankel

theorem OMA.solution : type_of% @OMA.S_mo_178250.main := by
  intro η
  let p := η + 3/2
  refine ⟨straighten p, ?_⟩
  choose c hc using coeff p
  refine ⟨c,hc,fun n => ?_⟩
  obtain ⟨C,hC,hc'⟩ := trunc p hc n
  obtain ⟨D,hD,hd⟩ := remainder p n
  refine ⟨(2*Real.pi+2)*D+C,by positivity,fun R hr => ?_⟩
  have h := hest (f := fun z => kernel p R z - approx p R n z)
    (D := D * Real.exp (-R)^(n+1)) (by positivity) hr (hd R)
  rw [combine p n hr] at h
  rw [add_mul, mul_assoc]
  exact (norm_sub_le_norm_sub_add_norm_sub _ _ _).trans (add_le_add h (hc' R hr))

