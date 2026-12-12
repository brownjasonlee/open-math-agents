import OMAStatements.S_mo_433103
import Mathlib

/-! ## Logarithmic objective and test function bounds -/

section
namespace OMA.S_mo_433103
open MeasureTheory Real
open scoped FourierTransform ContDiff
noncomputable section

def target (y : ℝ) := if 0 ≤ y then exp (-(2*π)*y) else 0
def kernel (g : ℝ → ℝ) (y : ℝ) : ℂ := (y : ℂ) * (g y : ℂ)
def spectrum (g : ℝ → ℝ) : ℝ → ℂ := 𝓕 (kernel g)
def weight (T t : ℝ) := max (|t| - T) 0
def loss (g : ℝ → ℝ) := ∫ y : ℝ, |g y - target y|
def penalty (T : ℝ) (g : ℝ → ℝ) := ∫ t : ℝ, weight T t * ‖spectrum g t‖
def cost (c T : ℝ) (g : ℝ → ℝ) := loss g + c * penalty T g
def finiteCost (T : ℝ) (g : ℝ → ℝ) :=
  Integrable (fun y => |g y - target y|) ∧
  Integrable (fun t => weight T t * ‖spectrum g t‖)

end
end OMA.S_mo_433103

namespace Wick
open OMA.S_mo_433103 MeasureTheory Filter Topology Set
open scoped FourierTransform ContDiff ComplexConjugate SchwartzMap
noncomputable section

theorem wt_cont (T : ℝ) : Continuous (weight T) := by unfold weight; fun_prop
theorem wt0 (T t : ℝ) : 0 ≤ weight T t := le_max_right _ _
theorem wtBound (T t : ℝ) : weight T t ≤ |t| + |T| := by
  unfold weight
  exact max_le (by linarith [neg_le_abs T]) (by positivity)

theorem kernel_cs {v : ℝ → ℝ} (hk : HasCompactSupport v) : HasCompactSupport (kernel v) :=
  (hk.comp_left Complex.ofReal_zero).mul_left

theorem kernel_smooth {v : ℝ → ℝ} (h : ContDiff ℝ ∞ v) : ContDiff ℝ ∞ (kernel v) := by
  unfold kernel
  exact Complex.ofRealCLM.contDiff.mul (Complex.ofRealCLM.contDiff.comp h)

theorem spec_int (T : ℝ) (v : ℝ → ℝ) (h : ContDiff ℝ ∞ v) (hk : HasCompactSupport v) :
    Integrable (fun t => weight T t * ‖spectrum v t‖) := by
  let G := (kernel_cs hk).toSchwartzMap (kernel_smooth h)
  let F := 𝓕 G
  have he : spectrum v = (F : ℝ → ℂ) := (SchwartzMap.fourier_coe G).symm
  rw [he]
  have hb : Integrable (fun t => ‖t‖ * ‖F t‖) := by simpa using F.integrable_pow_mul volume 1
  refine (hb.add (F.integrable.norm.const_mul |T|)).mono' 
    ((wt_cont T).mul F.continuous.norm).aestronglyMeasurable ?_
  filter_upwards with t
  rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg (wt0 T t) (norm_nonneg _))]
  simpa [add_mul,Real.norm_eq_abs] using mul_le_mul_of_nonneg_right (wtBound T t) (norm_nonneg (F t))
end
end Wick
end

/-! ## Fourier identities and the zero set -/

section
namespace Wick
open OMA.S_mo_433103 MeasureTheory Filter Topology Set
open scoped FourierTransform ContDiff ComplexConjugate SchwartzMap
noncomputable section


def chirp (t x : ℝ) : ℂ := Complex.exp (↑(-2 * Real.pi * x * t) * Complex.I)

theorem integrable_chirp {f : ℝ → ℂ} (hf : Integrable f) (t : ℝ) :
    Integrable (fun x => chirp t x * f x) := by
  have hc : Continuous (chirp t) := by unfold chirp; fun_prop
  apply hf.norm.mono' (hc.aestronglyMeasurable.mul hf.aestronglyMeasurable)
  exact ae_of_all _ fun x => by simp only [Pi.mul_apply, chirp, norm_mul, Complex.norm_exp_ofReal_mul_I, one_mul, le_refl]

theorem linear {f g : ℝ → ℂ} (hf : Integrable f) (hg : Integrable g) (a : ℂ) (t : ℝ) :
    𝓕 (fun x => f x + a * g x) t = 𝓕 f t + a * 𝓕 g t := by
  simp only [Real.fourier_real_eq_integral_exp_smul, smul_eq_mul]
  change (∫ x, chirp t x * (f x + a * g x)) =
    (∫ x, chirp t x * f x) + a * (∫ x, chirp t x * g x)
  rw [← integral_const_mul,←integral_add (integrable_chirp hf t)
    ((integrable_chirp hg t).const_mul a)]
  apply integral_congr_ae
  exact ae_of_all _ fun x => by dsimp; ring

theorem real_linear {g v : ℝ → ℝ} (hg : Integrable (kernel g)) (hv : Integrable (kernel v))
    (r t : ℝ) : spectrum (g + r • v) t = spectrum g t + (r : ℂ) * spectrum v t := by
  have he : kernel (g + r • v) = fun x => kernel g x + (r : ℂ) * kernel v x := by
    ext x : 1
    simp [kernel]; ring
  unfold OMA.S_mo_433103.spectrum
  rw [he,linear hg hv]

theorem hermitian (g : ℝ → ℝ) (t : ℝ) : spectrum g (-t) = conj (spectrum g t) := by
  unfold OMA.S_mo_433103.spectrum
  rw [Real.fourier_real_eq_integral_exp_smul, Real.fourier_real_eq_integral_exp_smul,←integral_conj]
  apply integral_congr_ae
  filter_upwards with x
  simp [kernel,←Complex.exp_conj,smul_eq_mul,map_ofNat]

theorem spec_c {v : ℝ → ℝ} (h : ContDiff ℝ ∞ v) (hk : HasCompactSupport v) :
    Continuous (spectrum v) := by
  let G := (kernel_cs hk).toSchwartzMap (kernel_smooth h)
  have he : spectrum v = (𝓕 G : SchwartzMap ℝ ℂ) := (SchwartzMap.fourier_coe G).symm
  rw [he]
  exact (𝓕 G).continuous

theorem nontrivial {g : ℝ → ℝ} (hg : Continuous g) (hk : Integrable (kernel g))
    (ha : AnalyticOnNhd ℝ (spectrum g) univ) (hz : g ≠ 0) :
    ∀ᵐ t : ℝ, spectrum g t ≠ 0 := by
  rcases ha.eqOn_zero_or_eventually_ne_zero_of_preconnected isPreconnected_univ with he|he
  · have hh : 𝓕 (kernel g) = 0 := funext fun t => he (mem_univ t)
    have hc : Continuous (kernel g) := by unfold kernel; fun_prop
    have h0 : Integrable (𝓕 (kernel g)) := hh.symm ▸ integrable_zero _ _ _
    have hi := hc.fourierInv_fourier_eq hk h0
    rw [hh] at hi
    have hi' : kernel g = 0 := by
      rw [←hi]
      funext x
      rw [Real.fourierInv_eq_fourier_neg,Real.fourier_eq]
      simp
    exfalso
    apply hz
    apply Continuous.ext_on (dense_compl_singleton (0:ℝ)) hg continuous_zero
    intro x hx
    have hxe : (x:ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hx
    have heq : (x : ℂ) * g x = 0 := congrFun hi' x
    exact Complex.ofReal_eq_zero.mp ((mul_eq_zero.mp heq).resolve_left hxe)
  · have h := he.filter_mono (ae_restrict_le_codiscreteWithin (μ:=volume) MeasurableSet.univ)
    rw [Measure.restrict_univ] at h
    exact h
end
end Wick
end

/-! ## Differentiating the weighted norm -/

section
namespace Wick

open MeasureTheory Filter

private theorem norm_affine_slope (a b : ℂ) (ha : a ≠ 0) :
    HasDerivAt (fun r : ℝ => ‖a + (r : ℂ) * b‖) ((star a / (‖a‖ : ℂ)) * b).re 0 := by
  have hd : HasDerivAt (fun r : ℝ => a + (r : ℂ) * b) b 0 := by
    simpa only [one_smul, Complex.real_smul] using
      ((hasDerivAt_id' (0 : ℝ)).smul_const b).const_add a
  have hs := hd.norm_sq.sqrt (by simp [ha])
  have hi : inner ℝ a b = (b * star a).re := rfl
  simp only [Complex.ofReal_zero, zero_mul, add_zero, Real.sqrt_sq (norm_nonneg _),
    hi, mul_div_mul_left _ _ (show (2 : ℝ) ≠ 0 by norm_num)] at hs
  rwa [div_mul_eq_mul_div, Complex.div_ofReal_re, mul_comm (star a)]

theorem cost_slope (u v : ℝ → ℂ) (w : ℝ → ℝ) (hw : Measurable w) (hu : Measurable u)
    (hv : Measurable v) (ha : Integrable (fun t => w t * ‖u t‖))
    (hb : Integrable (fun t => w t * ‖v t‖)) (hz : ∀ᵐ t : ℝ, u t ≠ 0) :
    HasDerivAt (fun r : ℝ => ∫ t : ℝ, w t * ‖u t + (r : ℂ)*v t‖)
      (∫ t : ℝ, w t * ((star (u t) / (‖u t‖ : ℂ)) * v t).re) 0 := by
  refine (hasDerivAt_integral_of_dominated_loc_of_lip
    (F := fun (r t : ℝ) => w t * ‖u t + (r : ℂ) * v t‖)
    (F' := fun t => w t * ((star (u t) / (‖u t‖ : ℂ)) * v t).re)
    (x₀ := 0) (s := Set.univ) univ_mem ?_ ?_ ?_ ?_ hb ?_).2
  · exact Eventually.of_forall fun r =>
      (hw.mul (hu.add (measurable_const.mul hv)).norm).aestronglyMeasurable
  · simpa using ha
  · have hm : Measurable (fun t => star (u t)) := continuous_star.measurable.comp hu
    exact (hw.mul ((hm.div hu.norm.complex_ofReal).mul hv).re).aestronglyMeasurable
  · refine ae_of_all _ fun t => lipschitzOnWith_iff_dist_le_mul.mpr ?_
    intro x _ y _
    rw [Real.dist_eq, Real.dist_eq, ← mul_sub, abs_mul, Real.coe_nnabs, abs_mul,
      abs_of_nonneg (norm_nonneg _)]
    apply (mul_le_mul_of_nonneg_left (abs_norm_sub_norm_le _ _) (abs_nonneg _)).trans
    rw [add_sub_add_left_eq_sub, ← sub_mul, ← Complex.ofReal_sub, norm_mul,
      Complex.norm_real, Real.norm_eq_abs]
    exact le_of_eq (by ring)
  · filter_upwards [hz] with t ht
    exact (norm_affine_slope _ _ ht).const_mul _

end Wick
end

/-! ## Two one-sided inequalities at a minimum -/

section
namespace Wick
open OMA.S_mo_433103 MeasureTheory Filter Topology Set
open scoped FourierTransform ContDiff ComplexConjugate SchwartzMap
noncomputable section


theorem abs_slope (P : ℝ → ℝ) (D L : ℝ) (hd : HasDerivAt P D 0)
    (h : ∀ r : ℝ, P 0 ≤ |r| * L + P r) : |D| ≤ L := by
  apply abs_le.mpr
  constructor
  · apply ge_of_tendsto (hd.tendsto_slope.mono_left (nhdsGT_le_nhdsNE _))
    filter_upwards [self_mem_nhdsWithin] with r hr
    change 0 < r at hr
    rw [slope_def_field, sub_zero, le_div_iff₀ hr]
    specialize h r
    rw [abs_of_pos hr] at h
    linarith
  · apply le_of_tendsto (hd.tendsto_slope.mono_left (nhdsLT_le_nhdsNE _))
    filter_upwards [self_mem_nhdsWithin] with r hr
    change r < 0 at hr
    rw [slope_def_field, sub_zero, div_le_iff_of_neg hr]
    specialize h r
    rw [abs_of_neg hr] at h
    linarith

theorem loss_control {T : ℝ} {g v : ℝ → ℝ} (hg : Continuous g)
    (hf : finiteCost T g) (hv : Integrable v) (r : ℝ) :
    Integrable (fun x => |(g + r • v) x - target x|) ∧
    loss (g + r • v) ≤ loss g + |r| * ∫ x, ‖v x‖ := by
  have hm : Measurable target := by
    unfold target
    exact Measurable.ite measurableSet_Ici (by fun_prop) measurable_const
  have h0 := hf.1.add (hv.norm.const_mul |r|)
  have ht : ∀ x, |(g + r • v) x - target x| ≤ |g x - target x| + |r| * ‖v x‖ := by
    intro x
    simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, Real.norm_eq_abs, ←abs_mul]
    rw [add_sub_right_comm]
    exact abs_add_le _ _
  have hi : Integrable (fun x => |(g + r • v) x - target x|) := by
    apply h0.mono' ((hg.aestronglyMeasurable.add (hv.aestronglyMeasurable.const_smul r) 
      |>.sub hm.aestronglyMeasurable).norm)
    filter_upwards with x
    simpa [Real.norm_eq_abs] using ht x
  refine ⟨hi, (integral_mono hi h0 ht).trans_eq ?_⟩
  simp only [Pi.add_apply]
  rw [integral_add hf.1 (hv.norm.const_mul |r|),integral_const_mul]
  rfl

theorem pen_control {T : ℝ} {g v : ℝ → ℝ} (hk : Integrable (kernel g))
    (ha : Continuous (spectrum g)) (hf : finiteCost T g)
    (hv : ContDiff ℝ ∞ v) (hs : HasCompactSupport v) (r : ℝ) :
    Integrable (fun t => weight T t * ‖spectrum (g + r • v) t‖) := by
  have hkv : Integrable (kernel v) := (kernel_smooth hv).continuous.integrable_of_hasCompactSupport (kernel_cs hs)
  simp_rw [real_linear hk hkv]
  apply (hf.2.add ((spec_int T v hv hs).const_mul |r|)).mono'
    (((wt_cont T).mul (ha.add (continuous_const.mul (spec_c hv hs))).norm).aestronglyMeasurable)
  filter_upwards with t
  simp only [Pi.mul_apply, Pi.add_apply]
  rw [Real.norm_eq_abs,abs_of_nonneg (mul_nonneg (wt0 _ _) (norm_nonneg _))]
  refine (mul_le_mul_of_nonneg_left (norm_add_le _ _) (wt0 _ _)).trans_eq ?_
  rw [norm_mul, Complex.norm_real, Real.norm_eq_abs]
  ring

theorem necessary {c T : ℝ} {g : ℝ → ℝ} (hg : Continuous g)
    (hk : Integrable (kernel g)) (ha : Continuous (spectrum g))
    (hf : finiteCost T g) (hz : ∀ᵐ t : ℝ, spectrum g t ≠ 0)
    (hmin : ∀ w : ℝ → ℝ, ContDiff ℝ ∞ w → HasCompactSupport w →
      finiteCost T (g+w) → cost c T g ≤ cost c T (g+w))
    (v : ℝ → ℝ) (hv : ContDiff ℝ ∞ v) (hs : HasCompactSupport v) :
    |c * ∫ t, weight T t * ((star (spectrum g t) / (‖spectrum g t‖ : ℂ)) *
          spectrum v t).re| ≤ ∫ x, ‖v x‖ := by
  have hd := cost_slope _ _ _ (wt_cont T).measurable ha.measurable
    (spec_c hv hs).measurable hf.2 (spec_int T v hv hs) hz
  apply abs_slope _ _ _ (hd.const_mul c)
  intro r
  have hi : Integrable v := hv.continuous.integrable_of_hasCompactSupport hs
  have hkv : Integrable (kernel v) := (kernel_smooth hv).continuous.integrable_of_hasCompactSupport (kernel_cs hs)
  obtain ⟨hi',hl⟩ := loss_control hg hf hi r
  have h := hmin (r • v) (contDiff_const.smul hv)
    (hs.comp_left (show (fun x : ℝ => r • x) 0 = 0 from smul_zero r))
    ⟨hi',pen_control hk ha hf hv hs r⟩
  unfold cost penalty at h
  simp_rw [real_linear hk hkv] at h
  simp only [Complex.ofReal_zero, zero_mul, add_zero]
  linarith only [h,hl]
end
end Wick
end

/-! ## Extension to complex variations -/

section
namespace Wick
open OMA.S_mo_433103 MeasureTheory
open scoped FourierTransform ContDiff
noncomputable section

theorem qint (T : ℝ) (q : ℝ → ℂ) (hm : Measurable q)
    (hb : ∀ t : ℝ, ‖q t‖ ≤ weight T t) (v : ℝ → ℝ)
    (hv : ContDiff ℝ ∞ v) (hk : HasCompactSupport v) :
    Integrable (fun t => q t * spectrum v t) := by
  refine (spec_int T v hv hk).mono'
    (hm.mul (spec_c hv hk).measurable).aestronglyMeasurable ?_
  filter_upwards with t
  rw [norm_mul]
  exact mul_le_mul_of_nonneg_right (hb t) (norm_nonneg _)

theorem complexify (T : ℝ) (q : ℝ → ℂ) (hm : Measurable q)
    (hb : ∀ t : ℝ, ‖q t‖ ≤ weight T t) (C : ℝ) (hC : 0 < C)
    (h : ∀ v : ℝ → ℝ, ContDiff ℝ ∞ v → HasCompactSupport v →
      ‖∫ t : ℝ, q t * spectrum v t‖ ≤ C * ∫ x : ℝ, ‖v x‖) :
    ∃ C : ℝ, ∀ v : ℝ → ℂ, ContDiff ℝ ∞ v → HasCompactSupport v →
      ‖∫ t : ℝ, q t * 𝓕 (fun x : ℝ => (x : ℂ) * v x) t‖ ≤ C * ∫ x : ℝ, ‖v x‖ := by
  refine ⟨C+C, fun v hv hk => ?_⟩
  let r : ℝ → ℝ := fun x => (v x).re
  let i : ℝ → ℝ := fun x => (v x).im
  have hr : ContDiff ℝ ∞ r := Complex.reCLM.contDiff.comp hv
  have hi : ContDiff ℝ ∞ i := Complex.imCLM.contDiff.comp hv
  have hrk : HasCompactSupport r := hk.comp_left (g := Complex.reCLM) (map_zero _)
  have hik : HasCompactSupport i := hk.comp_left (g := Complex.imCLM) (map_zero _)
  have hkr := (kernel_smooth hr).continuous.integrable_of_hasCompactSupport
    (μ := volume) (kernel_cs hrk)
  have hki := (kernel_smooth hi).continuous.integrable_of_hasCompactSupport
    (μ := volume) (kernel_cs hik)
  have he (t : ℝ) : q t * 𝓕 (fun x : ℝ => (x : ℂ) * v x) t =
      q t * spectrum r t + Complex.I * (q t * spectrum i t) := by
    have hf : (fun x : ℝ => (x : ℂ) * v x) =
        fun x => kernel r x + Complex.I * kernel i x := by
      funext x
      calc
        _ = (x:ℂ) * (((v x).re : ℂ) + (v x).im * Complex.I) := by rw [Complex.re_add_im]
        _ = _ := by unfold kernel r i; ring
    rw [hf, linear hkr hki]
    unfold OMA.S_mo_433103.spectrum
    ring
  have hvi := (hv.continuous.integrable_of_hasCompactSupport (μ := volume) hk).norm
  have hrb : (∫ x : ℝ, ‖r x‖) ≤ ∫ x : ℝ, ‖v x‖ := by
    refine integral_mono (hr.continuous.integrable_of_hasCompactSupport hrk).norm
      hvi (fun x => ?_)
    exact Complex.abs_re_le_norm (v x)
  have hib : (∫ x : ℝ, ‖i x‖) ≤ ∫ x : ℝ, ‖v x‖ := by
    refine integral_mono (hi.continuous.integrable_of_hasCompactSupport hik).norm
      hvi (fun x => ?_)
    exact Complex.abs_im_le_norm (v x)
  simp only [he]
  rw [integral_add (qint T q hm hb r hr hrk)
    ((qint T q hm hb i hi hik).const_mul Complex.I), integral_const_mul, add_mul]
  refine (norm_add_le _ _).trans ?_
  rw [norm_mul, Complex.norm_I, one_mul]
  exact add_le_add ((h r hr hrk).trans (mul_le_mul_of_nonneg_left hrb hC.le))
    ((h i hi hik).trans (mul_le_mul_of_nonneg_left hib hC.le))

end
end Wick
end

/-! ## Testing the first difference by modulation -/

section
namespace Wick
open MeasureTheory Real Filter Topology Set
open scoped SchwartzMap ContDiff FourierTransform
noncomputable section

namespace Shift

def phase (z : ℂ) := Complex.exp ((2*π:ℂ) * z * Complex.I)
def H (x : ℝ) := dslope phase 0 (x:ℂ)

theorem smooth : ContDiff ℝ ∞ H := by
  have h : Differentiable ℂ phase := by unfold phase; fun_prop
  have hs : Differentiable ℂ (dslope phase 0) :=
    differentiableOn_univ.mp
      ((Complex.differentiableOn_dslope univ_mem).mpr h.differentiableOn)
  exact (hs.contDiff.restrict_scalars ℝ).comp Complex.ofRealCLM.contDiff

theorem mul_H (x : ℝ) : (x:ℂ) * H x = Complex.exp ((↑(2*π*x):ℂ) * Complex.I) - 1 := by
  simpa [H, phase] using sub_smul_dslope phase 0 (x:ℂ)

theorem sq_integrable : MemLp H 2 volume := by
  have h := smooth.continuous
  obtain ⟨M, hM⟩ := (isCompact_Icc (a := (-1:ℝ)) (b := 1)).exists_bound_of_continuousOn
    h.continuousOn
  rw [memLp_two_iff_integrable_sq_norm h.aestronglyMeasurable]
  refine (integrable_inv_one_add_sq.const_mul (M^2 + 8)).mono'
    (by fun_prop) (Eventually.of_forall fun x => ?_)
  have hx : |x| * ‖H x‖ ≤ 2 := by
    rw [← Real.norm_eq_abs, ← Complex.norm_real, ← norm_mul, mul_H]
    exact (norm_sub_le _ _).trans (by rw [Complex.norm_exp_ofReal_mul_I, norm_one]; norm_num)
  have hxx : x^2 * ‖H x‖^2 ≤ 4 := by
    have hw := pow_le_pow_left₀ (by positivity) hx 2
    rwa [mul_pow, sq_abs, show (2:ℝ)^2 = 4 by norm_num] at hw
  have hy : ‖H x‖^2 ≤ M^2 + 4 := by
    by_cases hs : x ∈ Icc (-1:ℝ) 1
    · exact (pow_le_pow_left₀ (norm_nonneg _) (hM x hs) 2).trans (by linarith)
    · have hx' : 1 ≤ |x| := le_of_not_gt (fun h₁ => hs ⟨(abs_lt.mp h₁).1.le, (abs_lt.mp h₁).2.le⟩)
      have hl : 1 ≤ x^2 := by simpa using pow_le_pow_left₀ zero_le_one hx' 2
      nlinarith [mul_le_mul_of_nonneg_right hl (sq_nonneg ‖H x‖)]
  rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _), ← div_eq_mul_inv,
    le_div_iff₀ (by positivity)]
  nlinarith

theorem norm_bound (f : SchwartzMap ℝ ℂ) :
    (∫ x : ℝ, ‖H x * f x‖) ≤
      Real.sqrt (∫ x : ℝ, ‖H x‖^2) * Real.sqrt (∫ x : ℝ, ‖f x‖^2) := by
  have hH : MemLp H (ENNReal.ofReal 2) volume := by simpa using sq_integrable
  have hf : MemLp (⇑f) (ENNReal.ofReal 2) volume := f.memLp _ _
  simpa [norm_mul, Real.sqrt_eq_rpow] using
    integral_mul_norm_le_Lp_mul_Lq Real.HolderConjugate.two_two hH hf

theorem modulation (f : SchwartzMap ℝ ℂ) (hf : HasCompactSupport (f : ℝ → ℂ)) (t : ℝ) :
    𝓕 (fun x : ℝ => (x:ℂ) * (H x * f x)) t = 𝓕 f (t-1) - 𝓕 f t := by
  have hm (w : ℝ) : Integrable (fun x : ℝ =>
      Complex.exp ((↑(-2*π*x*w):ℂ) * Complex.I) • f x) := by
    apply Continuous.integrable_of_hasCompactSupport
    · simp only [smul_eq_mul]
      have := f.continuous
      fun_prop
    · simp only [smul_eq_mul]
      exact hf.mul_left
  rw [SchwartzMap.fourier_coe, Real.fourier_real_eq_integral_exp_smul,
    Real.fourier_real_eq_integral_exp_smul, Real.fourier_real_eq_integral_exp_smul,
    ← integral_sub (hm (t-1)) (hm t)]
  apply integral_congr_ae
  refine Eventually.of_forall fun x => ?_
  simp only [smul_eq_mul]
  rw [← mul_assoc (x:ℂ), mul_H]
  have e : (↑(-2*π*x*(t-1)):ℂ) * Complex.I =
      (↑(-2*π*x*t):ℂ) * Complex.I + (↑(2*π*x):ℂ) * Complex.I := by
    push_cast
    ring
  rw [e, Complex.exp_add]
  ring

theorem prod_integrable (q : ℝ → ℂ) (hm : Measurable q)
    (hc : ∃ c : ℝ, 0 < c ∧ ∀ x : ℝ, ‖q x‖ ≤ c * (1 + |x|))
    (f : SchwartzMap ℝ ℂ) (a : ℝ) : Integrable (fun t => q (t+a) * f t) := by
  obtain ⟨c, hc, hb⟩ := hc
  have h₁ : Integrable (fun t : ℝ => ‖f t‖) := f.integrable.norm
  have h₂ := f.integrable_pow_mul volume 1
  have hm' : Measurable (fun t : ℝ => q (t+a)) := hm.comp (by fun_prop)
  refine (((h₁.const_mul (1 + |a|)).add h₂).const_mul c).mono'
    (hm'.mul f.continuous.measurable).aestronglyMeasurable ?_
  refine Eventually.of_forall fun t => ?_
  simp only [norm_mul, Real.norm_eq_abs, pow_one, Pi.add_apply]
  have h₃ := (hb (t+a)).trans
    (mul_le_mul_of_nonneg_left (add_le_add_right (abs_add_le t a) 1) hc.le)
  exact (mul_le_mul_of_nonneg_right h₃ (norm_nonneg (f t))).trans_eq (by ring)

theorem transport (q : ℝ → ℂ) (hm : Measurable q)
    (hc : ∃ c : ℝ, 0 < c ∧ ∀ x : ℝ, ‖q x‖ ≤ c * (1 + |x|))
    (f : SchwartzMap ℝ ℂ) (hf : HasCompactSupport (f : ℝ → ℂ)) :
    (∫ t : ℝ, (q (t+1) - q t) * 𝓕 f t) =
      ∫ t : ℝ, q t * 𝓕 (fun x : ℝ => (x:ℂ) * (H x * f x)) t := by
  have h₁ := prod_integrable q hm hc (𝓕 f) 1
  have h₀ : Integrable (fun t : ℝ => q t * 𝓕 f t) := by
    simpa using prod_integrable q hm hc (𝓕 f) 0
  have h₂ : Integrable (fun t : ℝ => q t * 𝓕 f (t-1)) := by
    simpa [sub_eq_add_neg] using h₁.comp_add_right (-1)
  simp only [modulation f hf, sub_mul, mul_sub]
  rw [integral_sub h₁ h₀, integral_sub h₂ h₀]
  congr 1
  simpa using integral_add_right_eq_self
    (fun t : ℝ => q t * 𝓕 f (t-1)) (1:ℝ) (μ := volume)

end Shift

theorem shift (q : ℝ → ℂ) (hm : Measurable q)
    (hc : ∃ c : ℝ, 0 < c ∧ ∀ x : ℝ, ‖q x‖ ≤ c * (1 + |x|))
    (h : ∃ C : ℝ, ∀ v : ℝ → ℂ, ContDiff ℝ ∞ v → HasCompactSupport v →
      ‖∫ t : ℝ, q t * 𝓕 (fun x : ℝ => (x : ℂ) * v x) t‖ ≤ C * ∫ x : ℝ, ‖v x‖) :
    ∃ C : ℝ, ∀ f : SchwartzMap ℝ ℂ, HasCompactSupport (f : ℝ → ℂ) →
      ‖∫ t : ℝ, (q (t+1) - q t) * 𝓕 f t‖ ≤ C * Real.sqrt (∫ x : ℝ, ‖f x‖^2) := by
  obtain ⟨C, hC⟩ := h
  refine ⟨|C| * Real.sqrt (∫ x : ℝ, ‖Shift.H x‖^2), fun f hf => ?_⟩
  rw [Shift.transport q hm hc f hf, mul_assoc]
  refine (hC (fun x => Shift.H x * f x) (Shift.smooth.mul (f.smooth ⊤)) hf.mul_left).trans ?_
  exact mul_le_mul (le_abs_self C) (Shift.norm_bound f)
    (integral_nonneg fun _ => norm_nonneg _) (abs_nonneg _)

end
end Wick
end

/-! ## Compactly supported tests are dense -/

section
noncomputable section
open Filter Topology ContDiff SchwartzMap
namespace Wick
namespace Cutoff

def bump : ContDiffBump (0 : ℝ) := ⟨1, 2, by norm_num, by norm_num⟩

def scaled (s : ℝ) (x : ℝ) : ℝ := bump (s*x)

theorem smooth (s : ℝ) : ContDiff ℝ ∞ (scaled s) :=
  bump.contDiff.comp (contDiff_const.mul contDiff_id)

theorem compact {s : ℝ} (hs : 0 < s) : HasCompactSupport (scaled s) := by
  apply HasCompactSupport.intro' (isCompact_closedBall (0 : ℝ) (2/s)) Metric.isClosed_closedBall
  intro x hx
  simp only [Metric.mem_closedBall, dist_zero_right, Real.norm_eq_abs, not_le] at hx
  apply bump.zero_of_le_dist
  rw [dist_zero_right, Real.norm_eq_abs, abs_mul, abs_of_pos hs]
  exact ((div_lt_iff₀' hs).mp hx).le

def approx (f : SchwartzMap ℝ ℂ) (s : ℝ) : SchwartzMap ℝ ℂ :=
  if hs : 0 < s then
    ((compact hs).smul_right (f' := ⇑f)).toSchwartzMap ((smooth s).smul (f.smooth ⊤))
  else 0

theorem approx_eq (f : SchwartzMap ℝ ℂ) {s : ℝ} (hs : 0 < s) :
    ⇑(approx f s) = scaled s • (⇑f) := by
  rw [approx, dif_pos hs]
  rfl

def rem (s : ℝ) : ℝ → ℝ := scaled s - (fun _ => 1)

theorem rem_smooth (s : ℝ) : ContDiff ℝ ∞ (rem s) := (smooth s).sub contDiff_const

theorem error_eq (f : SchwartzMap ℝ ℂ) {s : ℝ} (hs : 0 < s) :
    ⇑(approx f s - f) = fun x ↦ rem s x • f x := by
  funext x
  change approx f s x - f x = _
  rw [approx_eq f hs]
  simp [rem, sub_smul]

def B (i : ℕ) : ℝ :=
  SchwartzMap.seminorm ℝ 0 i (bump.hasCompactSupport.toSchwartzMap bump.contDiff) + 1

theorem B_nonneg (i : ℕ) : 0 ≤ B i := add_nonneg (apply_nonneg _ _) zero_le_one

theorem rem_bound {s : ℝ} (hs : 0 < s) (hs' : s ≤ 1) (i : ℕ) (x : ℝ) :
    ‖iteratedDeriv i (rem s) x‖ ≤ B i := by
  have h : ContDiff ℝ i (scaled s) := (smooth s).of_le (mod_cast le_top)
  rw [rem, iteratedDeriv_sub h.contDiffAt contDiffAt_const]
  refine (norm_sub_le _ _).trans (add_le_add ?_ ?_)
  · unfold scaled
    rw [iteratedDeriv_comp_const_mul (bump.contDiff (n := i)) s,
      norm_mul, norm_pow, Real.norm_eq_abs s, abs_of_pos hs]
    have h₀ := SchwartzMap.le_seminorm' ℝ 0 i
      (bump.hasCompactSupport.toSchwartzMap bump.contDiff) (s*x)
    rw [pow_zero, one_mul] at h₀
    exact (mul_le_of_le_one_left (norm_nonneg _) (pow_le_one₀ hs.le hs')).trans h₀
  · rw [iteratedDeriv_const]
    split <;> simp

def bil : ℝ →L[ℝ] ℂ →L[ℝ] ℂ := ContinuousLinearMap.lsmul ℝ ℝ

def C (f : SchwartzMap ℝ ℂ) (k n : ℕ) : ℝ :=
  ‖bil‖ * ∑ i ∈ Finset.range (n+1),
    (n.choose i : ℝ) * B i * SchwartzMap.seminorm ℝ (k+1) (n-i) f

theorem C_nonneg (f : SchwartzMap ℝ ℂ) (k n : ℕ) : 0 ≤ C f k n :=
  mul_nonneg (norm_nonneg bil) (Finset.sum_nonneg fun _ _ =>
    mul_nonneg (mul_nonneg (Nat.cast_nonneg _) (B_nonneg _)) (apply_nonneg _ _))

/-- The Leibniz estimate with one extra power of decay is uniform over all small scales. -/
theorem extra (f : SchwartzMap ℝ ℂ) {s : ℝ} (hs : 0 < s) (hs' : s ≤ 1) (k n : ℕ) (x : ℝ) :
    |x|^(k+1) * ‖iteratedDeriv n ⇑(approx f s - f) x‖ ≤ C f k n := by
  rw [error_eq f hs]
  have h := bil.norm_iteratedFDeriv_le_of_bilinear (rem_smooth s)
    (f.smooth ⊤) x (n := n) (mod_cast le_top)
  simp only [norm_iteratedFDeriv_eq_norm_iteratedDeriv] at h
  refine (mul_le_mul_of_nonneg_left h (show 0 ≤ |x|^(k+1) by positivity)).trans ?_
  rw [C, mul_left_comm, Finset.mul_sum]
  apply mul_le_mul_of_nonneg_left _ (norm_nonneg bil)
  refine Finset.sum_le_sum fun i _ => ?_
  rw [mul_left_comm]
  exact mul_le_mul
    (mul_le_mul_of_nonneg_left (rem_bound hs hs' i x) (Nat.cast_nonneg _))
    (SchwartzMap.le_seminorm' ℝ (k+1) (n-i) f x)
    (by positivity) (mul_nonneg (Nat.cast_nonneg _) (B_nonneg _))

/-- The cutoff error vanishes locally where s |x| < 1. Elsewhere the extra power gives an
explicit factor of s in the bound for the requested seminorm. -/
theorem estimate (f : SchwartzMap ℝ ℂ) {s : ℝ} (hs : 0 < s) (hs' : s ≤ 1) (k n : ℕ) :
    SchwartzMap.seminorm ℝ k n (approx f s - f) ≤ s * C f k n := by
  have hn := mul_nonneg hs.le (C_nonneg f k n)
  refine SchwartzMap.seminorm_le_bound' ℝ k n _ hn fun x => ?_
  by_cases hx : s * |x| < 1
  · have hv : ⇑(approx f s - f) =ᶠ[𝓝 x] (fun _ => (0 : ℂ)) := by
      rw [error_eq f hs]
      have ht : Continuous (fun y : ℝ => s * |y|) := by fun_prop
      filter_upwards [(ht.continuousAt (x := x)).eventually (gt_mem_nhds hx)] with y hy
      have hy' : bump (s*y) = 1 := by
        apply bump.one_of_mem_closedBall
        rw [Metric.mem_closedBall, dist_zero_right, Real.norm_eq_abs, abs_mul, abs_of_pos hs]
        exact le_of_lt hy
      simp [rem, scaled, hy']
    rw [hv.iteratedDeriv_eq n, iteratedDeriv_const]
    simpa using hn
  · calc
      _ ≤ s * |x| * (|x|^k * ‖iteratedDeriv n ⇑(approx f s - f) x‖) :=
        le_mul_of_one_le_left (by positivity) (not_lt.mp hx)
      _ = s * (|x|^(k+1) * ‖iteratedDeriv n ⇑(approx f s - f) x‖) := by
        rw [pow_succ']; ring
      _ ≤ _ := mul_le_mul_of_nonneg_left (extra f hs hs' k n x) hs.le

theorem tends (f : SchwartzMap ℝ ℂ) : Tendsto (approx f) (𝓝[>] 0) (𝓝 f) := by
  rw [(schwartz_withSeminorms ℝ ℝ ℂ).tendsto_nhds]
  rintro ⟨k,n⟩ ε hε
  have ht : Tendsto (fun s : ℝ => s * C f k n) (𝓝[>] 0) (𝓝 0) := by
    simpa using (tendsto_nhdsWithin_of_tendsto_nhds
      (s := Set.Ioi 0) (tendsto_id (α := ℝ) (x := 𝓝 0))).mul_const (C f k n)
  filter_upwards [eventually_mem_nhdsWithin, (eventually_lt_nhds zero_lt_one).filter_mono
    nhdsWithin_le_nhds, ht.eventually (eventually_lt_nhds hε)] with s hs hs' hsε
  exact (estimate f hs hs'.le k n).trans_lt hsε

end Cutoff

theorem dense_test : Dense {f : SchwartzMap ℝ ℂ | HasCompactSupport (f : ℝ → ℂ)} := by
  intro f
  refine mem_closure_of_tendsto (Cutoff.tends f) ?_
  filter_upwards [eventually_mem_nhdsWithin] with s hs
  rw [Cutoff.approx_eq f hs]
  exact (Cutoff.compact hs).smul_right

end Wick
end
end

/-! ## Testing for square integrability -/

section
namespace Wick
open MeasureTheory Real Filter Topology Set
open scoped SchwartzMap ComplexConjugate
noncomputable section

namespace Dual

theorem product_integrable (d : ℝ → ℂ) (hm : Measurable d)
    (hc : ∃ c : ℝ, 0 < c ∧ ∀ x : ℝ, ‖d x‖ ≤ c * (1 + |x|))
    (f : SchwartzMap ℝ ℂ) : Integrable (fun x => d x * f x) := by
  obtain ⟨c, _, hb⟩ := hc
  have h₁ : Integrable (fun x : ℝ => ‖f x‖) := f.integrable.norm
  have h₂ := f.integrable_pow_mul volume 1
  refine ((h₁.add h₂).const_mul c).mono'
    (hm.mul f.continuous.measurable).aestronglyMeasurable ?_
  refine Eventually.of_forall fun x => ?_
  simp only [norm_mul, Real.norm_eq_abs, pow_one, Pi.add_apply]
  exact (mul_le_mul_of_nonneg_right (hb x) (norm_nonneg (f x))).trans_eq (by ring)

def pairing (d : ℝ → ℂ) (hm : Measurable d)
    (hc : ∃ c : ℝ, 0 < c ∧ ∀ x : ℝ, ‖d x‖ ≤ c * (1 + |x|)) :
    SchwartzMap ℝ ℂ →ₗ[ℂ] ℂ where
  toFun f := ∫ x : ℝ, d x * f x
  map_add' f g := by
    simp only [add_apply, mul_add]
    exact integral_add (product_integrable d hm hc f) (product_integrable d hm hc g)
  map_smul' a f := by
    simp only [smul_apply, smul_eq_mul, RingHom.id_apply]
    rw [← integral_const_mul]
    congr 1
    funext x
    ring

theorem l2norm (f : SchwartzMap ℝ ℂ) :
    ‖f.toLp 2 volume‖ = Real.sqrt (∫ x : ℝ, ‖f x‖^2) := by
  rw [SchwartzMap.norm_toLp' (by norm_num) (by norm_num), Real.sqrt_eq_rpow]
  norm_num

theorem representation (A : SchwartzMap ℝ ℂ →ₗ[ℂ] ℂ) (C : ℝ)
    (hA : ∀ f : SchwartzMap ℝ ℂ, ‖A f‖ ≤ C * Real.sqrt (∫ x : ℝ, ‖f x‖^2)) :
    ∃ v : Lp ℂ 2 (volume : Measure ℝ), ∀ f : SchwartzMap ℝ ℂ,
      A f = ∫ x : ℝ, f x * conj (v x) := by
  let j : SchwartzMap ℝ ℂ →ₗ[ℂ] Lp ℂ 2 (volume : Measure ℝ) :=
    (SchwartzMap.toLpCLM ℂ ℂ 2 volume).toLinearMap
  have hj : Function.Injective j := SchwartzMap.injective_toLp 2 volume
  let e := LinearEquiv.ofInjective j hj
  let B := A.comp e.symm.toLinearMap
  have hb : ∀ z : j.range, ‖B z‖ ≤ C * ‖z‖ := by
    intro z
    have h := hA (e.symm z)
    rw [← l2norm] at h
    change ‖A (e.symm z)‖ ≤ C * ‖j (e.symm z)‖ at h
    have hjz : j (e.symm z) = z.val := LinearEquiv.ofInjective_symm_apply j z
    rw [hjz] at h
    exact h
  obtain ⟨G, hG, _⟩ := exists_extension_norm_eq j.range (B.mkContinuous C hb)
  let v := (InnerProductSpace.toDual ℂ _).symm G
  refine ⟨v, fun f => ?_⟩
  have hext : G (j f) = A f := by
    have h := hG (e f)
    change G (j f) = A (e.symm (e f)) at h
    rwa [e.symm_apply_apply] at h
  have hr : inner ℂ v (j f) = G (j f) :=
    InnerProductSpace.toDual_symm_apply
  rw [← hext, ← hr, L2.inner_def]
  apply integral_congr_ae
  have hcoe : ⇑(j f) =ᵐ[volume] ⇑f := f.coeFn_toLp 2 volume
  filter_upwards [hcoe] with x hx
  rw [hx, RCLike.inner_apply]

end Dual

theorem dual (d : ℝ → ℂ) (hm : Measurable d)
    (hc : ∃ c : ℝ, 0 < c ∧ ∀ x : ℝ, ‖d x‖ ≤ c * (1 + |x|))
    (h : ∃ C : ℝ, ∀ f : SchwartzMap ℝ ℂ, ‖∫ x : ℝ, d x * f x‖ ≤
      C * Real.sqrt (∫ x : ℝ, ‖f x‖^2)) : MemLp d 2 volume := by
  obtain ⟨C, hC⟩ := h
  obtain ⟨v, hv⟩ := Dual.representation (Dual.pairing d hm hc) C hC
  have hd : LocallyIntegrable d volume := by
    obtain ⟨c, _, hb⟩ := hc
    have hcont : Continuous (fun x : ℝ => c * (1 + |x|)) := by fun_prop
    refine hcont.locallyIntegrable.mono hm.aestronglyMeasurable ?_
    exact Eventually.of_forall fun x => (hb x).trans (le_abs_self _)
  have hmem : MemLp (fun x : ℝ => conj (v x)) 2 volume := (Lp.memLp v).star
  suffices hae : d =ᵐ[volume] (fun x : ℝ => conj (v x)) from
    (memLp_congr_ae hae).mpr hmem
  apply ae_eq_of_integral_contDiff_smul_eq hd (hmem.locallyIntegrable (by norm_num))
  intro g hg hg'
  have hs := hg'.comp_left (g := Complex.ofRealCLM) (map_zero _)
  let f := hs.toSchwartzMap (Complex.ofRealCLM.contDiff.comp hg)
  have hfv : (∫ x : ℝ, d x * f x) = ∫ x : ℝ, f x * conj (v x) := hv f
  simpa only [Complex.real_smul, f, HasCompactSupport.toSchwartzMap_toFun,
    Function.comp_apply, Complex.ofRealCLM_apply, mul_comm] using hfv

end
end Wick
end

/-! ## Plancherel transfer -/

section
namespace Wick
open MeasureTheory Filter Topology Set
open scoped FourierTransform
noncomputable section

/-- Multiplication by the coordinate is continuous on Schwartz space, so the two
L¹ bounds in this estimate give continuity even when d is just measurable. -/
theorem pairing_cont (d : ℝ → ℂ) (hm : Measurable d)
    (hc : ∃ c : ℝ, 0 < c ∧ ∀ x : ℝ, ‖d x‖ ≤ c * (1 + |x|)) :
    Continuous (Dual.pairing d hm hc) := by
  obtain ⟨c, _, hb⟩ := hc
  let M := SchwartzMap.smulLeftCLM ℂ (fun x : ℝ => x)
  let L : SchwartzMap ℝ ℂ →L[ℝ] Lp ℂ 1 (volume : Measure ℝ) :=
    SchwartzMap.toLpCLM ℝ ℂ 1 volume
  have bound (f : SchwartzMap ℝ ℂ) :
      ‖∫ x : ℝ, d x * f x‖ ≤ c * (‖L f‖ + ‖L (M f)‖) := by
    change _ ≤ c * (‖f.toLp 1 volume‖ + ‖(M f).toLp 1 volume‖)
    rw [SchwartzMap.norm_toLp_one, SchwartzMap.norm_toLp_one,
      ← integral_add f.integrable.norm (M f).integrable.norm, ← integral_const_mul]
    refine norm_integral_le_of_norm_le
      ((f.integrable.norm.add (M f).integrable.norm).const_mul c) (Eventually.of_forall fun x => ?_)
    have hx : M f x = x • f x :=
      SchwartzMap.smulLeftCLM_apply_apply (g := fun x : ℝ => x) (by fun_prop) f x
    simp only [hx, norm_smul, Real.norm_eq_abs, norm_mul]
    exact (mul_le_mul_of_nonneg_right (hb x) (norm_nonneg (f x))).trans_eq (by ring)
  apply continuous_iff_continuousAt.mpr
  intro f
  rw [ContinuousAt, tendsto_iff_norm_sub_tendsto_zero]
  have ht : Continuous (fun g => c * (‖L (g - f)‖ + ‖L (M (g - f))‖)) := by fun_prop
  refine squeeze_zero (fun _ => norm_nonneg _)
    (g := fun g => c * (‖L (g - f)‖ + ‖L (M (g - f))‖)) (fun g => ?_) ?_
  · rw [← map_sub]
    exact bound (g - f)
  · simpa using ht.tendsto f

theorem pull (d : ℝ → ℂ) (hm : Measurable d)
    (hc : ∃ c : ℝ, 0 < c ∧ ∀ x : ℝ, ‖d x‖ ≤ c * (1 + |x|))
    (h : ∃ C : ℝ, ∀ f : SchwartzMap ℝ ℂ, HasCompactSupport (f : ℝ → ℂ) →
      ‖∫ t : ℝ, d t * 𝓕 f t‖ ≤ C * Real.sqrt (∫ x : ℝ, ‖f x‖^2)) :
    ∃ C : ℝ, ∀ f : SchwartzMap ℝ ℂ,
      ‖∫ x : ℝ, d x * f x‖ ≤ C * Real.sqrt (∫ x : ℝ, ‖f x‖^2) := by
  obtain ⟨C, hC⟩ := h
  have closed : IsClosed {f : SchwartzMap ℝ ℂ |
      ‖Dual.pairing d hm hc (𝓕 f)‖ ≤ C * ‖f.toLp 2 volume‖} :=
    isClosed_le ((pairing_cont d hm hc).comp FourierTransform.continuous_fourier).norm
      (continuous_const.mul (SchwartzMap.toLpCLM ℂ ℂ 2 (volume : Measure ℝ)).continuous.norm)
  have all (f : SchwartzMap ℝ ℂ) : ‖Dual.pairing d hm hc (𝓕 f)‖ ≤ C * ‖f.toLp 2 volume‖ := by
    refine closure_minimal ?_ closed (dense_test f)
    intro g hg
    change ‖Dual.pairing d hm hc (𝓕 g)‖ ≤ C * ‖g.toLp 2 volume‖
    rw [Dual.l2norm]
    exact hC g hg
  refine ⟨C, fun f => ?_⟩
  have ht := all (𝓕⁻ f)
  rw [← SchwartzMap.norm_fourier_toL2_eq (𝓕⁻ f), FourierTransform.fourier_fourierInv_eq,
    Dual.l2norm] at ht
  exact ht

end
end Wick
end

/-! ## The contradiction at infinity -/

section
namespace Wick
open MeasureTheory OMA.S_mo_433103 Set
open scoped FourierTransform

/-- On the positive tail, translating the modulus increases it by one. Thus the
first difference cannot be square-integrable, contradicting the test estimate. -/
theorem tail (T : ℝ) (q : ℝ → ℂ) (hm : Measurable q)
    (hb : ∀ t : ℝ, ‖q t‖ ≤ weight T t)
    (hn : ∀ᵐ t : ℝ, ‖q t‖ = weight T t)
    (h : ∃ C : ℝ, ∀ f : SchwartzMap ℝ ℂ, HasCompactSupport (f : ℝ → ℂ) →
      ‖∫ t : ℝ, (q (t+1) - q t) * 𝓕 f t‖ ≤ C * Real.sqrt (∫ x : ℝ, ‖f x‖^2)) : False := by
  let d : ℝ → ℂ := fun t => q (t+1) - q t
  have hdm : Measurable d := (hm.comp (measurable_id.add measurable_const)).sub hm
  have hdc : ∃ c : ℝ, 0 < c ∧ ∀ x : ℝ, ‖d x‖ ≤ c * (1 + |x|) := by
    refine ⟨2 + 2*|T|, by positivity, fun x => ?_⟩
    refine (norm_sub_le _ _).trans ((add_le_add ((hb (x+1)).trans (wtBound T _))
      ((hb x).trans (wtBound T _))).trans ?_)
    have hx := abs_add_le x 1
    rw [abs_one] at hx
    linarith only [hx, mul_nonneg (abs_nonneg T) (abs_nonneg x)]
  have hL := dual d hdm hdc (pull d hdm hdc h)
  have hi : Integrable (fun x : ℝ => ‖d x‖^2) := by
    simpa using hL.integrable_norm_rpow (by norm_num) (by norm_num)
  have hshift : ∀ᵐ t : ℝ, ‖q (t+1)‖ = weight T (t+1) :=
    (measurePreserving_add_right volume (1 : ℝ)).quasiMeasurePreserving.ae hn
  have hfinite : volume (Ioi |T|) < ⊤ := by
    refine lt_of_le_of_lt (measure_mono_ae ?_) (hi.measure_ge_lt_top zero_lt_one)
    filter_upwards [hshift] with t ht
    intro ht'
    change |T| < t at ht'
    change 1 ≤ ‖d t‖^2
    have ht0 := lt_of_le_of_lt (abs_nonneg T) ht'
    have htT := lt_of_le_of_lt (le_abs_self T) ht'
    refine one_le_pow₀ (le_trans ?_ (norm_sub_norm_le (q (t+1)) (q t)))
    rw [ht]
    refine le_trans ?_ (sub_le_sub_left (hb t) _)
    unfold weight
    rw [abs_of_pos ht0, abs_of_pos (show 0 < t + 1 by positivity),
      max_eq_left (by linarith : 0 ≤ t + 1 - T), max_eq_left (sub_nonneg.mpr htT.le)]
    exact le_of_eq (by ring)
  rw [Real.volume_Ioi] at hfinite
  exact lt_irrefl _ hfinite

end Wick
end

/-! ## Dilating a small smooth bump -/

section
namespace Wick.ZeroCase

open OMA.S_mo_433103 MeasureTheory Real
open scoped ContDiff FourierTransform
noncomputable section

theorem spectrum_scale (f : ℝ → ℝ) {A : ℝ} (hA : 0 < A) (d t : ℝ) :
    spectrum (fun x => d * f (x/A)) t = (d*A^2) • spectrum f (A*t) := by
  unfold OMA.S_mo_433103.spectrum
  rw [Real.fourier_real_eq, Real.fourier_real_eq, show d * A^2 = d*A*|A| by
        rw [abs_of_pos hA]; ring, mul_smul, ← Measure.integral_comp_div, ← integral_smul]
  refine integral_congr_ae (ae_of_all _ fun x => ?_)
  dsimp only
  rw [show x / A * (A * t) = x*t by field_simp, smul_comm (d*A)]
  have hk : kernel (fun x => d * f (x/A)) x = (d*A) • kernel f (x/A) := by
    rw [kernel, kernel, Complex.real_smul]
    push_cast
    field_simp [Complex.ofReal_ne_zero.mpr hA.ne']
  rw [hk]

theorem penalty_scale (f : ℝ → ℝ) {A d : ℝ} (hA : 0 < A) (hd : 0 < d) :
    penalty 0 (fun x => d * f (x/A)) = d * penalty 0 f := by
  unfold penalty
  calc
    _ = ∫ t : ℝ, d*A * (weight 0 (A*t) * ‖spectrum f (A*t)‖) := by
      refine integral_congr_ae (ae_of_all _ fun t => ?_)
      dsimp only
      rw [spectrum_scale f hA d, norm_smul, Real.norm_eq_abs,
        abs_of_pos (by positivity : 0 < d * A ^ 2)]
      rw [weight, weight, sub_zero, sub_zero, max_eq_left (abs_nonneg (A*t)),
        max_eq_left (abs_nonneg t), abs_mul, abs_of_pos hA]
      ring
    _ = _ := by
      rw [integral_const_mul, Measure.integral_comp_mul_left
        (fun t => weight 0 t * ‖spectrum f t‖) A, abs_of_pos (inv_pos.mpr hA), smul_eq_mul]
      field_simp

theorem scale_support (f : ℝ → ℝ) (hf : HasCompactSupport f) {A : ℝ}
    (hA : 0 < A) (d : ℝ) : HasCompactSupport (fun x => d * f (x/A)) := by
  have h := hf.comp_homeomorph (Homeomorph.mulRight₀ A⁻¹ (inv_ne_zero hA.ne'))
  simp only [div_eq_mul_inv]
  exact h.mul_left

theorem scale_lt {A : ℝ} (hA : 0 < A) (f : ContDiffBump (2:ℝ)) (hf : f.rOut = 1)
    (x : ℝ) : exp (-(2*π)*(3*A)) * f (x/A) ≤ target x := by
  by_cases hx : f (x/A) = 0
  · rw [hx, mul_zero]
    unfold target
    split <;> positivity
  have hm : x/A ∈ Function.support f := hx
  rw [f.support_eq, hf, Metric.mem_ball, Real.dist_eq, abs_lt] at hm
  have hl := (lt_div_iff₀ hA).mp (show 1 < x/A by linarith)
  have hr := (div_lt_iff₀ hA).mp (show x/A < 3 by linarith)
  rw [target, if_pos (by linarith : 0 ≤ x)]
  exact (mul_le_of_le_one_right (exp_pos _).le f.le_one).trans
    (exp_le_exp.mpr (mul_le_mul_of_nonpos_left hr.le (by exact neg_nonpos.mpr (by positivity))))

end
end Wick.ZeroCase
end

/-! ## The zero smoothing is not optimal -/

section
namespace Wick

open OMA.S_mo_433103 MeasureTheory Real
open scoped ContDiff

theorem beat_zero (c T : ℝ) (hc : 0 < c) (hT : 0 ≤ T) (hz : finiteCost T (0 : ℝ → ℝ)) :
    ∃ v : ℝ → ℝ, ContDiff ℝ ∞ v ∧ HasCompactSupport v ∧
      finiteCost T (0 + v) ∧ cost c T (0 + v) < cost c T 0 := by
  let f : ContDiffBump (2:ℝ) := ⟨1/2, 1, by norm_num, by norm_num⟩
  have hf : ContDiff ℝ ∞ f := f.contDiff
  have hi : Integrable (fun x : ℝ => f x) :=
    hf.continuous.integrable_of_hasCompactSupport f.hasCompactSupport
  have hp : 0 < ∫ x : ℝ, f x := by
    refine integral_pos_of_integrable_nonneg_nonzero (x := 2) hf.continuous hi
      (fun x => f.nonneg) ?_
    rw [f.one_of_mem_closedBall (by simpa [Metric.mem_closedBall] using f.rIn_pos.le)]
    exact one_ne_zero
  let A := |c * penalty 0 f / (∫ x : ℝ, f x)| + 1
  have hA : 0 < A := by unfold A; positivity
  have hgain : c * penalty 0 f < A * (∫ x : ℝ, f x) := by
    apply (div_lt_iff₀ hp).mp
    exact (le_abs_self _).trans_lt (lt_add_one _)
  let d := exp (-(2*π)*(3*A))
  have hd : 0 < d := exp_pos _
  let v := fun x : ℝ => d * f (x/A)
  have hv : ContDiff ℝ ∞ v := contDiff_const.mul (hf.comp (contDiff_id.div_const A))
  have hk : HasCompactSupport v := ZeroCase.scale_support f f.hasCompactSupport hA d
  have hi' : Integrable v := hv.continuous.integrable_of_hasCompactSupport hk
  have hcost : (fun x => |v x - target x|) = (fun x => |(0 : ℝ → ℝ) x - target x| - v x) := by
    funext x
    have hvx : v x ≤ target x := ZeroCase.scale_lt hA f rfl x
    have ht : 0 ≤ target x := (mul_nonneg hd.le f.nonneg).trans hvx
    rw [Pi.zero_apply, zero_sub, abs_neg, abs_of_nonneg ht, abs_of_nonpos (sub_nonpos.mpr hvx)]
    ring
  have hpen : penalty T v ≤ d * penalty 0 f := by
    rw [← ZeroCase.penalty_scale f hA hd]
    refine integral_mono (spec_int T v hv hk) (spec_int 0 v hv hk) ?_
    intro t
    exact mul_le_mul_of_nonneg_right (max_le_max (sub_le_sub_left hT _) le_rfl) (norm_nonneg _)
  have hpen0 : 0 ≤ penalty T 0 :=
    integral_nonneg (fun t => mul_nonneg (wt0 T t) (norm_nonneg _))
  have hl : loss v = loss 0 - d * (A * (∫ x : ℝ, f x)) := by
    unfold loss
    rw [hcost, integral_sub hz.1 hi']
    dsimp only [v]
    rw [integral_const_mul, Measure.integral_comp_div f A, abs_of_pos hA, smul_eq_mul]
  refine ⟨v, hv, hk, ?_⟩
  rw [zero_add]
  refine ⟨⟨?_, spec_int T v hv hk⟩, ?_⟩
  · rw [hcost]
    exact hz.1.sub hi'
  · rw [cost, cost, hl]
    linarith [mul_lt_mul_of_pos_left hgain hd, mul_le_mul_of_nonneg_left hpen hc.le,
      mul_nonneg hc.le hpen0]

end Wick
end

/-! ## The weighted phase and strict improvement -/

section
namespace Wick
open OMA.S_mo_433103 MeasureTheory Filter Topology Set
open scoped FourierTransform ContDiff ComplexConjugate SchwartzMap
noncomputable section


def phase (T : ℝ) (g : ℝ → ℝ) (t : ℝ) : ℂ :=
  (weight T t : ℂ) * (star (spectrum g t) / (‖spectrum g t‖ : ℂ))

theorem phase_norm (T : ℝ) (g : ℝ → ℝ) (t : ℝ) (h : spectrum g t ≠ 0) :
    ‖phase T g t‖ = weight T t := by
  unfold phase
  rw [norm_mul, Complex.norm_of_nonneg (wt0 _ _), norm_div, norm_star,
    Complex.norm_of_nonneg (norm_nonneg _), div_self (norm_ne_zero_iff.mpr h), mul_one]

theorem phase_pair (T : ℝ) (g v : ℝ → ℝ) (hi : Integrable (fun t => phase T g t * spectrum v t)) :
    ‖∫ t, phase T g t * spectrum v t‖ =
      |∫ t, weight T t * ((star (spectrum g t) / (‖spectrum g t‖ : ℂ)) * spectrum v t).re| := by
  let F := fun t => phase T g t * spectrum v t
  have he : conj (∫ t, F t) = ∫ t, F t := by
    rw [← integral_conj]
    refine Eq.trans ?_ (integral_neg_eq_self F volume)
    apply integral_congr_ae
    filter_upwards with t
    simp [F,phase,hermitian,weight]
  have hn := congrArg norm (Complex.conj_eq_iff_re.mp he).symm
  rw [Complex.norm_real,Real.norm_eq_abs] at hn
  refine hn.trans ?_
  have hr : (∫ t, F t).re = ∫ t, (F t).re := (integral_re hi).symm
  rw [hr]
  simp [F,phase,mul_assoc,Complex.mul_re]

theorem impossible {c T : ℝ} (hc : 0 < c) {g : ℝ → ℝ}
    (hg : Continuous g) (hk : Integrable (kernel g))
    (ha : AnalyticOnNhd ℝ (spectrum g) univ) (hf : finiteCost T g) (hne : g ≠ 0)
    (hmin : ∀ w : ℝ → ℝ, ContDiff ℝ ∞ w → HasCompactSupport w →
      finiteCost T (g+w) → cost c T g ≤ cost c T (g+w)) : False := by
  have hz := nontrivial hg hk ha hne
  have hs := continuousOn_univ.mp ha.continuousOn
  have hm : Measurable (phase T g) :=
    (wt_cont T).measurable.complex_ofReal.mul
      ((continuous_star.measurable.comp hs.measurable).div hs.norm.measurable.complex_ofReal)
  have hb : ∀ t, ‖phase T g t‖ ≤ weight T t := by
    intro t
    by_cases ht : spectrum g t = 0
    · simpa [phase,ht] using wt0 T t
    exact (phase_norm T g t ht).le
  have hn : ∀ᵐ t : ℝ, ‖phase T g t‖ = weight T t := hz.mono fun t ht => phase_norm T g t ht
  apply tail T _ hm hb hn
  apply shift _ hm
  · refine ⟨1 + |T|, by positivity, fun t => ((hb t).trans (wtBound T t)).trans ?_⟩
    linarith [mul_nonneg (abs_nonneg T) (abs_nonneg t)]
  apply complexify T _ hm hb c⁻¹ (inv_pos.mpr hc)
  intro v hv hvk
  rw [phase_pair T g v (qint T _ hm hb v hv hvk), le_inv_mul_iff₀ hc]
  have h := necessary hg hk hs hf hz hmin v hv hvk
  rwa [abs_mul,abs_of_pos hc] at h
end
end Wick

open Wick OMA.S_mo_433103 MeasureTheory
open scoped ContDiff
theorem Wick.improve : ∀ c T : ℝ, 0 < c → 0 ≤ T →
    ∀ g : ℝ → ℝ, Continuous g → Integrable g → Integrable (kernel g) →
      AnalyticOnNhd ℝ (spectrum g) Set.univ → finiteCost T g →
      ∃ v : ℝ → ℝ, ContDiff ℝ ∞ v ∧ HasCompactSupport v ∧
        finiteCost T (g + v) ∧ cost c T (g + v) < cost c T g := by
  intro c T hc hT g hg _ hk ha hf
  by_cases h : g = 0
  · subst g
    exact beat_zero c T hc hT hf
  by_contra! hh
  exact impossible hc hg hk ha hf h hh
end

/-! ## Exponential moments and differentiation on the strip -/

section
namespace Wick
open OMA.S_mo_433103 MeasureTheory Filter Topology Set
open scoped FourierTransform
noncomputable section

namespace Strip

def width (δ : ℝ) := {z : ℂ | |z.re| < δ / 2}
def bound (δ : ℝ) (n : ℕ) := (n.factorial : ℝ) / (δ/2)^n

theorem opens (δ : ℝ) : IsOpen (width δ) :=
  isOpen_lt Complex.continuous_re.abs continuous_const

theorem estimate {δ : ℝ} (hδ : 0 < δ) {z : ℂ} (hz : z ∈ width δ)
    (n : ℕ) (y : ℝ) :
    ‖Complex.exp (z * (y:ℂ))‖ * |y|^n ≤ bound δ n * Real.exp (δ * |y|) := by
  have hp : 0 < δ/2 := by positivity
  have he : (z*(y:ℂ)).re ≤ δ/2 * |y| := by
    simp only [Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, mul_zero, sub_zero]
    apply (le_abs_self _).trans
    rw [abs_mul]
    exact mul_le_mul_of_nonneg_right (le_of_lt hz) (abs_nonneg _)
  have hf : 0 < (n.factorial:ℝ) := by positivity
  have hpow : |y|^n ≤ bound δ n * Real.exp (δ/2*|y|) := by
    unfold bound
    rw [div_mul_eq_mul_div, le_div_iff₀ (pow_pos hp n), mul_comm,
      ← mul_pow, mul_comm (n.factorial:ℝ), ← div_le_iff₀ hf]
    exact Real.pow_div_factorial_le_exp _ (by positivity) n
  rw [Complex.norm_exp]
  calc
    _ ≤ Real.exp (δ/2*|y|) * (bound δ n * Real.exp (δ/2*|y|)) :=
      mul_le_mul (Real.exp_le_exp.mpr he) hpow (by positivity) (by positivity)
    _ = _ := by
      rw [mul_left_comm, ← Real.exp_add, show δ/2*|y|+δ/2*|y| = δ*|y| by ring]

def F (g : ℝ → ℝ) (z : ℂ) (y : ℝ) := Complex.exp (z * y) * kernel g y
def D (g : ℝ → ℝ) (z : ℂ) (y : ℝ) := Complex.exp (z * y) * (y:ℂ) * kernel g y

theorem point (g : ℝ → ℝ) (z : ℂ) (y : ℝ) :
    HasDerivAt (fun w => F g w y) (D g z y) z := by
  simpa [F, D] using (((hasDerivAt_id' z).mul_const (y:ℂ)).cexp.mul_const (kernel g y))

theorem iF (g : ℝ → ℝ) (hg : Continuous g) {δ : ℝ} (hδ : 0 < δ)
    (hi : Integrable (fun y : ℝ => Real.exp (δ * |y|) * |g y|)) {z : ℂ} (hz : z ∈ width δ) :
    Integrable (F g z) := by
  have hc : Continuous (F g z) := by unfold F kernel; fun_prop
  refine (hi.const_mul (bound δ 1)).mono' hc.aestronglyMeasurable
    (Eventually.of_forall fun y => ?_)
  simpa only [F, kernel, norm_mul, Complex.norm_real, Real.norm_eq_abs, pow_one, mul_assoc]
    using mul_le_mul_of_nonneg_right (estimate hδ hz 1 y) (abs_nonneg (g y))

theorem analytic (g : ℝ → ℝ) (hg : Continuous g) {δ : ℝ} (hδ : 0 < δ)
    (hi : Integrable (fun y : ℝ => Real.exp (δ * |y|) * |g y|)) :
    AnalyticOnNhd ℂ (fun z => ∫ y : ℝ, F g z y) (width δ) := by
  apply DifferentiableOn.analyticOnNhd _ (opens δ)
  intro z hz
  have hme (w : ℂ) : Continuous (F g w) := by unfold F kernel; fun_prop
  have hmd : Continuous (D g z) := by unfold D kernel; fun_prop
  refine (hasDerivAt_integral_of_dominated_loc_of_deriv_le
    (F := F g) (F' := D g) ((opens δ).mem_nhds hz)
    (Eventually.of_forall fun w => (hme w).aestronglyMeasurable)
    (iF g hg hδ hi hz) hmd.aestronglyMeasurable ?_ (hi.const_mul (bound δ 2))
    (Eventually.of_forall fun y w _ => point g w y)).2.differentiableAt.differentiableWithinAt
  refine Eventually.of_forall fun y w hw => ?_
  simpa only [D, kernel, norm_mul, Complex.norm_real, Real.norm_eq_abs, pow_two, mul_assoc]
    using mul_le_mul_of_nonneg_right (estimate hδ hw 2 y) (abs_nonneg (g y))

end Strip

theorem spec_moments (g : ℝ → ℝ) (hg : Continuous g) (δ : ℝ) (hδ : 0 < δ)
    (hi : Integrable (fun y : ℝ => Real.exp (δ * |y|) * |g y|)) :
    Integrable g ∧ Integrable (kernel g) := by
  constructor
  · refine hi.mono' hg.aestronglyMeasurable (Eventually.of_forall fun y => ?_)
    rw [Real.norm_eq_abs]
    exact le_mul_of_one_le_left (abs_nonneg _) (Real.one_le_exp (by positivity))
  · have hz : (0:ℂ) ∈ Strip.width δ := by
      simp [Strip.width, hδ]
    have e : Strip.F g 0 = kernel g := by funext y; simp [Strip.F]
    rw [← e]
    exact Strip.iF g hg hδ hi hz

theorem spec_analytic (g : ℝ → ℝ) (hg : Continuous g) (δ : ℝ) (hδ : 0 < δ)
    (hi : Integrable (fun y : ℝ => Real.exp (δ * |y|) * |g y|)) :
    AnalyticOnNhd ℝ (OMA.S_mo_433103.spectrum g) Set.univ := by
  let z : ℝ → ℂ := fun t => (↑(-2 * Real.pi * t):ℂ) * Complex.I
  have he : spectrum g = fun t => ∫ y : ℝ, Strip.F g (z t) y := by
    funext t
    unfold OMA.S_mo_433103.spectrum
    rw [Real.fourier_real_eq_integral_exp_smul]
    apply integral_congr_ae
    refine Eventually.of_forall fun y => ?_
    have h : (↑(-2 * Real.pi * y * t):ℂ) * Complex.I = z t * y := by
      unfold z
      push_cast
      ring
    simp only [smul_eq_mul, h, Strip.F]
  rw [he]
  intro t _
  have hz : z t ∈ Strip.width δ := by simp [z, Strip.width, hδ]
  have ha : AnalyticAt ℝ z t := by
    unfold z
    exact (Complex.ofRealCLM.analyticAt _ |>.comp (analyticAt_const.mul analyticAt_id)).mul
      analyticAt_const
  exact ((Strip.analytic g hg hδ hi (z t) hz).restrictScalars (𝕜 := ℝ)).fun_comp ha

theorem bilateral (g : ℝ → ℝ) (hg : Continuous g) (δ : ℝ) (hδ : 0 < δ)
    (hi : Integrable (fun y : ℝ => Real.exp (δ * |y|) * |g y|))
    (z : ℂ) (hz : z.re = 0) :
    HasDerivAt (fun s : ℂ => ∫ y : ℝ, Complex.exp (s * y) * (g y : ℂ))
      (∫ y : ℝ, Complex.exp (z * y) * kernel g y) z := by
  let G : ℂ → ℝ → ℂ := fun s y => Complex.exp (s * y) * (g y : ℂ)
  have hz' : z ∈ Strip.width δ := by simp [Strip.width, hz, hδ]
  have hc (s : ℂ) : Continuous (G s) := by unfold G; fun_prop
  have hd : Continuous (Strip.F g z) := by unfold Strip.F kernel; fun_prop
  have hint : Integrable (G z) := by
    refine (hi.const_mul (Strip.bound δ 0)).mono' (hc z).aestronglyMeasurable
      (Eventually.of_forall fun y => ?_)
    simpa only [G, norm_mul, Complex.norm_real, Real.norm_eq_abs, pow_zero, mul_one, mul_assoc]
      using mul_le_mul_of_nonneg_right (Strip.estimate hδ hz' 0 y) (abs_nonneg (g y))
  refine (hasDerivAt_integral_of_dominated_loc_of_deriv_le
    (F := G) (F' := Strip.F g) ((Strip.opens δ).mem_nhds hz')
    (Eventually.of_forall fun w => (hc w).aestronglyMeasurable)
    hint hd.aestronglyMeasurable ?_ (hi.const_mul (Strip.bound δ 1)) ?_).2
  · refine Eventually.of_forall fun y w hw => ?_
    simpa only [Strip.F, kernel, norm_mul, Complex.norm_real, Real.norm_eq_abs, pow_one, mul_assoc]
      using mul_le_mul_of_nonneg_right (Strip.estimate hδ hw 1 y) (abs_nonneg (g y))
  · refine Eventually.of_forall fun y w _ => ?_
    simpa [G, Strip.F, kernel, mul_assoc] using
      (((hasDerivAt_id' w).mul_const (y:ℂ)).cexp.mul_const (g y:ℂ))

end
end Wick
end

/-! ## Combining the positive and negative tails -/

section
namespace Wick
open MeasureTheory OMA.S_mo_433103 Set

/-- The absolute spectral weight splits into one tail and its reflection. -/
theorem even_tail (T : ℝ) (hT : 0 ≤ T) (g : ℝ → ℝ) :
    (IntegrableOn (fun t => ‖spectrum g t‖ * (t-T)) (Set.Ioi T) ↔
      Integrable (fun t => weight T t * ‖spectrum g t‖)) ∧
    (penalty T g = 2 * ∫ t in Set.Ioi T, ‖spectrum g t‖ * (t-T)) := by
  let F := (Ioi T).indicator (fun t => ‖spectrum g t‖ * (t-T))
  let P := fun t => weight T t * ‖spectrum g t‖
  have hin : ∀ t ∈ Ioi T, P t = ‖spectrum g t‖ * (t-T) := by
    intro t ht
    have h : T < t := ht
    simp [P, weight, abs_of_pos (hT.trans_lt h), max_eq_left (sub_nonneg.mpr h.le), mul_comm]
  have heq : P = fun t => F t + F (-t) := by
    funext t
    by_cases h : T < t
    · rw [hin t h]
      simp [F, h, show ¬T < -t by linarith]
    by_cases h' : T < -t
    · have he : P t = P (-t) := by simp [P, weight, hermitian g t]
      rw [he, hin (-t) h']
      simp [F, h, h']
    have ht : |t| ≤ T := abs_le.mpr ⟨by linarith, by linarith⟩
    simp [F, h, h', P, weight, max_eq_right (sub_nonpos.mpr ht)]
  have hiff : Integrable F ↔ Integrable P := by
    constructor
    · intro hf
      rw [heq]
      exact hf.add hf.comp_neg
    · intro hp
      have hF : F = (Ioi T).indicator P := by
        funext t
        by_cases ht : t ∈ Ioi T
        · exact (indicator_of_mem ht _).trans ((hin t ht).symm.trans (indicator_of_mem ht _).symm)
        · exact (indicator_of_notMem ht _).trans (indicator_of_notMem ht _).symm
      rw [hF]
      exact hp.indicator measurableSet_Ioi
  refine ⟨(integrable_indicator_iff measurableSet_Ioi).symm.trans hiff, ?_⟩
  rw [← integral_indicator measurableSet_Ioi]
  change (∫ t : ℝ, P t) = 2 * ∫ t : ℝ, F t
  by_cases hf : Integrable F
  · rw [heq, integral_add hf hf.comp_neg, integral_neg_eq_self, two_mul]
  · rw [integral_undef (hiff.not.mp hf), integral_undef hf, mul_zero]

end Wick
end

/-! ## Change of variables on the positive ray -/

section
namespace Wick
open OMA.S_mo_433103 MeasureTheory Filter Topology Set
open scoped FourierTransform ContDiff ComplexConjugate SchwartzMap
noncomputable section

open Real

def b : ℝ := 2*π
theorem bp : 0 < b := by unfold b; positivity
def X (y : ℝ) := exp (-b*y)
def logs (f : ℝ → ℝ) (y : ℝ) := X y * f (X y)
theorem xp (y : ℝ) : 0 < X y := exp_pos _
theorem xc : Continuous X := by unfold X; fun_prop
theorem lc {f : ℝ → ℝ} (hf : ContinuousOn f (Ioi 0)) : Continuous (logs f) :=
  xc.mul (hf.comp_continuous xc xp)

theorem xr : X '' univ = Ioi 0 := by
  ext x
  constructor
  · rintro ⟨y,_,rfl⟩
    exact xp y
  intro hx
  refine ⟨log x / -b, mem_univ _, ?_⟩
  rw [X, mul_div_cancel₀ _ (neg_ne_zero.mpr bp.ne'), exp_log hx]

theorem xi : InjOn X univ := by
  intro x _ y _ h
  exact mul_left_cancel₀ (neg_ne_zero.mpr bp.ne') (exp_injective h)

theorem xd : ∀ y ∈ (univ : Set ℝ), HasDerivWithinAt X (X y * -b) univ y := by
  intro y _
  have hd := ((hasDerivAt_id' y).const_mul (-b)).exp
  rw [mul_one] at hd
  exact hd.hasDerivWithinAt

theorem x_int (F : ℝ → ℝ) :
    IntegrableOn F (Ioi 0) ↔ Integrable (fun y => X y * F (X y)) := by
  rw [←xr, integrableOn_image_iff_integrableOn_abs_deriv_smul MeasurableSet.univ xd xi,
      integrableOn_univ]
  conv_rhs => rw [←integrable_const_mul_iff (isUnit_iff_ne_zero.mpr bp.ne')]
  simp only [abs_mul,abs_of_pos (xp _),abs_neg,abs_of_pos bp,smul_eq_mul]
  simp only [mul_comm (X _) b, mul_assoc]

theorem x_subst {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] (F : ℝ → E) :
    (∫ x in Ioi (0:ℝ), F x) = b • ∫ y, X y • F (X y) := by
  rw [←xr,integral_image_eq_integral_abs_deriv_smul MeasurableSet.univ xd xi,
    Measure.restrict_univ,←integral_smul]
  simp only [abs_mul,abs_of_pos (xp _),abs_neg,abs_of_pos bp, mul_comm (X _) b, mul_smul]

theorem strip_iff (f : ℝ → ℝ) :
    strip f ↔ ∃ δ : ℝ, 0 < δ ∧ Integrable (fun y => exp (δ * |y|) * |logs f y|) := by
  have he (a : ℝ) : IntegrableOn (fun x => exp (a * |log x|) * |f x|) (Ioi 0) ↔
      Integrable (fun y => exp (a*b * |y|) * |logs f y|) := by
    rw [x_int]
    apply iff_of_eq
    congr 1
    funext y
    rw [logs, abs_mul, abs_of_pos (xp _), show log (X y) = -b*y from log_exp _,
      abs_mul, abs_neg, abs_of_pos bp, mul_assoc a b]
    ring
  constructor
  · rintro ⟨a,ha,hi⟩
    exact ⟨a*b,mul_pos ha bp,(he a).mp hi⟩
  rintro ⟨δ,hδ,hi⟩
  refine ⟨δ/b,div_pos hδ bp,(he _).mpr ?_⟩
  rwa [div_mul_cancel₀ _ bp.ne']

theorem loss_eq (f : ℝ → ℝ) : (IntegrableOn (err f) (Ioi 0) ↔
      Integrable (fun y => |logs f y - target y|)) ∧
    (∫ x in Ioi (0:ℝ), err f x) = b * loss (logs f) := by
  have he (y : ℝ) : X y * err f (X y) = |logs f y - target y| := by
    have ht : X y ≤ 1 ↔ 0 ≤ y := by
      rw [X,exp_le_one_iff,neg_mul, neg_nonpos, mul_nonneg_iff_of_pos_left bp]
    simp only [err, ht, logs]
    conv_lhs => lhs; rw [←abs_of_pos (xp y)]
    rw [←abs_mul, mul_sub]
    split <;> rename_i hy <;> simp [target,hy,X,b]
  rw [x_int,x_subst]
  simp only [smul_eq_mul, he, loss, iff_self, and_self]
end
end Wick
end

/-! ## Ordinary complex Mellin derivative and exact objective -/

section
namespace Wick
open OMA.S_mo_433103 MeasureTheory Filter Topology Set
open scoped FourierTransform ContDiff ComplexConjugate SchwartzMap
noncomputable section

open Real

theorem mellin_log (f : ℝ → ℝ) (s : ℂ) :
    mellin (fun x => (f x : ℂ)) s =
    (b : ℂ) * ∫ y : ℝ, Complex.exp ((-(b : ℂ) * (s-1)) * y) * (logs f y : ℂ) := by
  rw [mellin.eq_1, x_subst, Complex.real_smul]
  congr 1
  apply integral_congr_ae
  filter_upwards with y
  rw [smul_eq_mul,Complex.real_smul,Complex.cpow_def_of_ne_zero
    (Complex.ofReal_ne_zero.mpr (xp y).ne'), ←Complex.ofReal_log (xp y).le,
      show log (X y) = -b*y from log_exp _,logs, Complex.ofReal_mul,Complex.ofReal_neg,
      Complex.ofReal_mul]
  rw [show -(b:ℂ)*y*(s-1) = -(b:ℂ)*(s-1)*y by ring]
  ring

theorem mellin_der {f : ℝ → ℝ} (hf : ContinuousOn f (Ioi 0)) (hs : strip f) (t : ℝ) :
    deriv (mellin (fun x => (f x : ℂ))) (1 + t*Complex.I) =
      -(b : ℂ)^2 * spectrum (logs f) t := by
  obtain ⟨δ,hδ,hi⟩ := (strip_iff f).mp hs
  let s : ℂ := 1 + t * Complex.I
  let z := fun w : ℂ => -(b : ℂ) * (w - 1)
  have hp : (z s).re = 0 := by simp [s,z]
  have hd : HasDerivAt z (-(b:ℂ)) s := by
    simpa only [mul_one] using (((hasDerivAt_id' s).sub_const 1).const_mul (-(b:ℂ)))
  have hk := (((bilateral (logs f) (lc hf) δ hδ hi (z s) hp).comp s hd).const_mul (b:ℂ))
  have he : (∫ y : ℝ, Complex.exp (z s * y) * kernel (logs f) y) = spectrum (logs f) t := by
    unfold OMA.S_mo_433103.spectrum
    rw [Real.fourier_real_eq_integral_exp_smul]
    apply integral_congr_ae
    filter_upwards with y
    rw [smul_eq_mul]
    have ex : z s * y = (↑(-2 * π * y * t) : ℂ) * Complex.I := by
      simp [z,s,b]; ring
    rw [ex]
  rw [he] at hk
  rw [show mellin (fun x => (f x : ℂ)) = _ from funext (mellin_log f)]
  exact hk.deriv.trans (by ring)

theorem bridge {f : ℝ → ℝ} (hf : ContinuousOn f (Ioi 0)) (hs : strip f)
    (c T : ℝ) (hT : 0 ≤ T) :
    (OMA.S_mo_433103.finite T f ↔ finiteCost T (logs f)) ∧
      objective c T f = b * cost (c * b / 2) T (logs f) := by
  have he : tailTerm T f = fun t => b^2 * (‖spectrum (logs f) t‖ * (t-T)) := by
    funext t
    rw [tailTerm,mellin_der hf hs,norm_mul,norm_neg,norm_pow,
      Complex.norm_of_nonneg bp.le,mul_assoc]
  have hh := even_tail T hT (logs f)
  constructor
  · unfold OMA.S_mo_433103.finite finiteCost
    rw [(loss_eq f).1, he, ← hh.1]
    exact and_congr_right fun _ => integrable_const_mul_iff
      (isUnit_iff_ne_zero.mpr (pow_ne_zero 2 bp.ne')) _
  rw [objective,he,integral_const_mul,(loss_eq f).2,cost,hh.2]
  ring

end
end Wick
end

/-! ## Transporting a perturbation to the positive ray -/

section
namespace Wick
open Filter Topology Set
open scoped ContDiff

/-- Pull a compactly supported smooth perturbation back from logarithmic
coordinates. Its support stays inside the positive axis, away from zero. -/
theorem back (v : ℝ → ℝ) (hv : ContDiff ℝ ∞ v) (hs : HasCompactSupport v) :
    ∃ u : ℝ → ℝ, ContDiff ℝ ∞ u ∧ HasCompactSupport u ∧ tsupport u ⊆ Set.Ioi 0 ∧
      ∀ y : ℝ, Real.exp (-(2*Real.pi)*y) * u (Real.exp (-(2*Real.pi)*y)) = v y := by
  let c := -(2 * Real.pi)
  have hc : c ≠ 0 := neg_ne_zero.mpr (mul_ne_zero (by norm_num) Real.pi_ne_zero)
  let u : ℝ → ℝ := fun x => if 0 < x then v (Real.log x / c) / x else 0
  let K := (fun y => Real.exp (c*y)) '' tsupport v
  have hK : IsCompact K := hs.isCompact.image (by fun_prop)
  have hsub : tsupport u ⊆ K := by
    refine closure_minimal ?_ hK.isClosed
    intro x hx
    change u x ≠ 0 at hx
    have hx0 : 0 < x := by
      by_contra h
      exact hx (if_neg h)
    refine ⟨Real.log x / c, subset_tsupport v ?_, ?_⟩
    · intro hz
      exact hx (by simp [u, hx0, hz])
    · dsimp only
      rw [mul_div_cancel₀ _ hc, Real.exp_log hx0]
  have hpos : tsupport u ⊆ Ioi 0 := by
    intro x hx
    obtain ⟨y, _, rfl⟩ := hsub hx
    exact Real.exp_pos _
  refine ⟨u, ?_, hK.of_isClosed_subset (isClosed_tsupport u) hsub, hpos, ?_⟩
  · apply contDiff_iff_contDiffAt.mpr
    intro x
    by_cases hx : 0 < x
    · have hl : ContDiffAt ℝ ∞ (fun z : ℝ => Real.log z / c) x :=
        (contDiffAt_fun_id.log hx.ne').div_const c
      refine ((hv.contDiffAt.comp x hl).div contDiffAt_fun_id hx.ne').congr_of_eventuallyEq ?_
      filter_upwards [lt_mem_nhds hx] with z hz
      exact if_pos hz
    · have hout : x ∉ tsupport u := fun h => hx (hpos h)
      exact (contDiffAt_const (c := (0 : ℝ))).congr_of_eventuallyEq
        (notMem_tsupport_iff_eventuallyEq.mp hout)
  · intro y
    change Real.exp (c*y) * u (Real.exp (c*y)) = _
    unfold u
    rw [if_pos (Real.exp_pos _), Real.log_exp, mul_div_cancel_left₀ _ hc,
      mul_div_cancel₀ _ (Real.exp_pos _).ne']

end Wick
end

/-! ## No minimizer -/

section
open Wick OMA.S_mo_433103 MeasureTheory Set
open scoped ContDiff

theorem OMA.solution : type_of% @OMA.S_mo_433103.main := by
  intro c T hc hT f hf hs hfin
  have h := bridge hf hs c T hT
  obtain ⟨δ,hδ,hi⟩ := (strip_iff f).mp hs
  obtain ⟨hi₁,hi₂⟩ := spec_moments (logs f) (lc hf) δ hδ hi
  have hb := bp
  obtain ⟨v,hv,hk,hfin',hlt⟩ := improve (c*b/2) T (by positivity) hT
    (logs f) (lc hf) hi₁ hi₂ (spec_analytic (logs f) (lc hf) δ hδ hi) (h.1.mp hfin)
  obtain ⟨u,hu,hu',hu'',he⟩ := back v hv hk
  have he' : logs (f+u) = logs f + v := by
    ext y
    simp only [logs,Pi.add_apply,mul_add]
    rw [show X y * u (X y) = v y from he y]
  have hs' : strip (f+u) := by
    rw [strip_iff,he']
    refine ⟨δ,hδ,?_⟩
    have hi' : Integrable (fun y => Real.exp (δ * |y|) * |v y|) :=
      (show Continuous (fun y => Real.exp (δ * |y|) * |v y|) by
        have := hv.continuous
        fun_prop).integrable_of_hasCompactSupport (hk.norm.mul_left)
    have hc' := (lc hf).add hv.continuous
    apply (hi.add hi').mono' (Continuous.aestronglyMeasurable (by fun_prop))
    filter_upwards with y
    simp only [Real.norm_eq_abs,abs_mul,abs_of_pos (Real.exp_pos _),abs_abs,Pi.add_apply]
    rw [←mul_add]
    exact mul_le_mul_of_nonneg_left (abs_add_le _ _) (Real.exp_pos _).le
  have h' := bridge (hf.add hu.continuous.continuousOn) hs' c T hT
  rw [he'] at h'
  refine ⟨u,hu,hu',hu'',hs',h'.1.mpr hfin',?_⟩
  rw [h'.2,h.2]
  exact mul_lt_mul_of_pos_left hlt bp
end
