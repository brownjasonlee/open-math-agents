import OMAStatements.S_mo_220715
import Mathlib

/-! ## The constitutive law, the front and its flux -/

section
namespace Ice
open OMA.S_mo_220715 MeasureTheory Real Filter Topology Set
noncomputable section

def u (t x : ℝ) := if x < t then 1 + (1+t)*(t-x) else 0
def B (t s : ℝ) :=
  let w := max (s-1) 0
  (w+w^2/2)/(1+t) + w^3/(6*(1+t)^3)
def W (t x : ℝ) := (t-x) + (1+t)*(t-x)^2/2 + (t-x)^3/6
def V (t x : ℝ) := -(1+(1+t)*(t-x)+(t-x)^2/2)
def w (t x : ℝ) := if x < t then W t x else 0
def v (t x : ℝ) := if x < t then V t x else 0

end
end Ice
end

/-! ## Degeneracy, monotonicity and smooth dependence on time -/

section
noncomputable section
namespace Ice
open OMA.S_mo_220715 MeasureTheory Real Filter Topology Set
open scoped Interval

theorem material : law B := by
  refine ⟨?_,?_,?_,by norm_num [B]⟩
  · intro z hz
    have hz0 : 0 ≤ z.1 := hz.1.1
    have h0 : 1 + z.1 ≠ 0 := by positivity
    have h1 : 6*(1+z.1)^3 ≠ 0 := by positivity
    apply ContinuousAt.continuousWithinAt
    unfold Function.uncurry B
    fun_prop (disch:=assumption)
  · intro s t ht
    have ht0 : 0 ≤ t := ht.1
    have h0 : 1 + t ≠ 0 := by positivity
    have h1 : 6*(1+t)^3 ≠ 0 := by positivity
    apply ContDiffAt.contDiffWithinAt
    unfold B
    fun_prop (disch:=assumption)
  · intro t ht
    have ht0 : 0 ≤ t := ht.1
    refine ⟨?_,by norm_num [B],by norm_num [B],?_⟩
    · intro x y hxy
      have ha : max (x-1) 0 ≤ max (y-1) 0 := by gcongr
      have hc : 0 ≤ max (x-1) 0 := le_max_right _ _
      simp only [B]
      gcongr
    · norm_num [B]
      positivity

theorem substitute (t : ℝ) (ht : 0 ≤ t) (x : ℝ) : B t (u t x) = w t x := by
    by_cases h : x < t
    · have h1 : 0 < 1+t := by linarith
      have h2 : 0 ≤ (1+t)*(t-x) := mul_nonneg h1.le (sub_nonneg.mpr h.le)
      simp only [B,u,w,if_pos h,add_sub_cancel_left,max_eq_left h2,W]
      field_simp
    · simp [B,u,w,h]
end Ice
end
end

/-! ## The spatial weak derivatives -/

section
noncomputable section
namespace Ice
open OMA.S_mo_220715 MeasureTheory Real Filter Topology Set
open scoped Interval

theorem trunc (t : ℝ) (ht : t ∈ I) (f g : ℝ → ℝ) :
    (∫ x, (if x < t then f x else 0) * g x ∂μ) = ∫ x in (0:ℝ)..t, f x * g x := by
  have h : (fun x => (if x < t then f x else 0) * g x) =
      (Iio t).indicator (fun x => f x * g x) := by
    ext x
    by_cases hx : x < t <;> simp [indicator,hx]
  have hI : I ∩ Iio t = Ico 0 t := by
    ext x
    exact ⟨fun h => ⟨h.1.1,h.2⟩,fun h => ⟨⟨h.1,h.2.le.trans ht.2⟩,h.2⟩⟩
  rw [h,μ,setIntegral_indicator measurableSet_Iio,hI,integral_Ico_eq_integral_Ioc,
      intervalIntegral.integral_of_le ht.1]

theorem ibp {φ : ℝ → ℝ} (hφ : test φ) (f g : ℝ → ℝ) (hg : Continuous g)
    (hf : ∀ x, HasDerivAt f (g x) x) (t : ℝ) :
    (∫ x in (0:ℝ)..t, f x * deriv φ x) =
      f t * φ t - ∫ x in (0:ℝ)..t, g x * φ x := by
  have h := intervalIntegral.integral_mul_deriv_eq_deriv_mul (u:=f) (v:=φ)
    (u':=g) (v':=deriv φ) (fun x _ => hf x)
    (fun x _ => (hφ.1.differentiable one_ne_zero x).hasDerivAt)
    (hg.intervalIntegrable 0 t) ((hφ.1.continuous_deriv le_rfl).intervalIntegrable _ _)
  simpa only [hφ.2.1,mul_zero,sub_zero] using h

theorem derivW (t x : ℝ) : HasDerivAt (W t) (V t x) x := by
  have hd := (hasDerivAt_id' x).const_sub t
  apply ((hd.add (((hd.pow 2).const_mul (1+t)).div_const 2)).add
    ((hd.pow 3).div_const 6)).congr_deriv
  unfold V
  ring

theorem derivV (t x : ℝ) : HasDerivAt (V t) (1+2*t-x) x := by
  have hd := (hasDerivAt_id' x).const_sub t
  apply ((((hd.const_mul (1+t)).const_add 1).add
    ((hd.pow 2).div_const 2)).neg).congr_deriv
  ring

theorem weak_space (t : ℝ) (ht : t ∈ I) (φ : ℝ → ℝ) (hφ : test φ) :
    (∫ x, w t x * deriv φ x ∂μ) = -∫ x, v t x * φ x ∂μ := by
  unfold w v
  rw [trunc t ht,trunc t ht,ibp hφ (W t) (V t) (by unfold V; fun_prop) (derivW t)]
  simp [W]

theorem weak_two (t : ℝ) (ht : t ∈ I) (φ : ℝ → ℝ) (hφ : test φ) :
    -(∫ x, v t x * deriv φ x ∂μ) = φ t + ∫ x in (0:ℝ)..t, (1+2*t-x) * φ x := by
  unfold v
  rw [trunc t ht,ibp hφ (V t) (fun x => 1+2*t-x) (by fun_prop) (derivV t)]
  simp [V]
  ring
end Ice
end
end

/-! ## Measurability and the energy estimate -/

section
noncomputable section
namespace Ice
open OMA.S_mo_220715 MeasureTheory Real Filter Topology Set
open scoped Interval

theorem on_cut (f : ℝ → ℝ → ℝ) (hf : Continuous (Function.uncurry f)) :
    Measurable (Function.uncurry (fun t x => if x < t then f t x else 0)) ∧
    ∃ C : ℝ, ∀ t ∈ I, MemLp (fun x => if x < t then f t x else 0) 2 μ ∧
      ∀ x ∈ I, |if x < t then f t x else 0| ≤ C := by
  have hm : Measurable (Function.uncurry (fun t x => if x < t then f t x else 0)) :=
    Measurable.ite (measurableSet_lt measurable_snd measurable_fst) hf.measurable measurable_const
  obtain ⟨C,hC⟩ := (isCompact_Icc.prod isCompact_Icc : IsCompact (I ×ˢ I)).exists_bound_of_continuousOn
    hf.continuousOn
  refine ⟨hm,max C 0,fun t ht => ?_⟩
  have hh (x : ℝ) (hx : x ∈ I) : |if x < t then f t x else 0| ≤ max C 0 := by
    split
    · exact le_trans (by simpa using hC (t,x) ⟨ht,hx⟩) (le_max_left C 0)
    · rw [abs_zero]
      exact le_max_right _ _
  refine ⟨MemLp.of_bound (hm.comp (measurable_const.prodMk measurable_id)).aestronglyMeasurable
    (max C 0) ?_,hh⟩
  filter_upwards [ae_restrict_mem (measurableSet_Icc (a:=(0:ℝ)) (b:=1))] with x hx
  exact hh x hx

theorem weak_energy : energy (fun t x => B t (u t x)) v := by
  obtain ⟨_,C,hC⟩ := on_cut W (by unfold Function.uncurry W; fun_prop)
  obtain ⟨hv,D,hD⟩ := on_cut V (by unfold Function.uncurry V; fun_prop)
  refine ⟨?_,hv,⟨∫ _ : ℝ, C^2+D^2 ∂μ,?_⟩,?_⟩
  · have hu : Measurable (Function.uncurry u) :=
      (on_cut (fun t x => 1+(1+t)*(t-x)) (by unfold Function.uncurry; fun_prop)).1
    change Measurable (fun p : ℝ × ℝ => B p.1 (Function.uncurry u p))
    unfold B
    fun_prop
  · intro t ht
    have ht' : (fun x => B t (u t x)) = w t := funext (substitute t ht.1)
    change MemLp (fun x => B t (u t x)) 2 μ ∧ MemLp (v t) 2 μ ∧
      (∫ x, ((fun y => B t (u t y)) x)^2 + (v t x)^2 ∂μ) ≤ _
    rw [ht']
    have hw : MemLp (w t) 2 μ := (hC t ht).1
    have hv' : MemLp (v t) 2 μ := (hD t ht).1
    refine ⟨hw,hv',integral_mono_ae (hw.integrable_sq.add hv'.integrable_sq)
      (integrable_const _) ?_⟩
    filter_upwards [ae_restrict_mem (measurableSet_Icc (a:=(0:ℝ)) (b:=1))] with x hx
    have hwx : |w t x| ≤ C := (hC t ht).2 x hx
    have hvx : |v t x| ≤ D := (hD t ht).2 x hx
    change (w t x)^2 + (v t x)^2 ≤ C^2 + D^2
    nlinarith [abs_nonneg (w t x),abs_nonneg (v t x),sq_abs (w t x),sq_abs (v t x)]
  · intro t ht φ hp
    simp_rw [substitute t ht.1]
    exact weak_space t ht φ hp

end Ice
end
end

/-! ## Differentiating the spatial pairing with the moving front -/

section
noncomputable section
namespace Ice
open OMA.S_mo_220715 MeasureTheory Real Filter Topology Set
open scoped Interval

def moment (φ : ℝ → ℝ) (t : ℝ) := ∫ x in (0:ℝ)..t, φ x

theorem moment_d {φ : ℝ → ℝ} (hc : Continuous φ) (t : ℝ) :
    HasDerivAt (moment φ) (φ t) t :=
  intervalIntegral.integral_hasDerivAt_right (hc.intervalIntegrable 0 t)
    (hc.stronglyMeasurableAtFilter _ _) hc.continuousAt

theorem moments {φ : ℝ → ℝ} (hc : Continuous φ) (a b t : ℝ) :
    (∫ x in (0:ℝ)..t, (a-b*x)*φ x) = a * moment φ t - b * moment (fun x => x*φ x) t := by
  simp_rw [sub_mul,mul_assoc]
  rw [intervalIntegral.integral_sub (by exact (continuous_const.mul hc).intervalIntegrable _ _)
    (by exact (continuous_const.mul (continuous_id'.mul hc)).intervalIntegrable _ _),
    intervalIntegral.integral_const_mul,intervalIntegral.integral_const_mul]
  rfl

theorem weak_time : equation u v := by
  intro t ht φ hφ
  have hc := hφ.1.continuous
  have hd := hasDerivAt_id' t
  have h := ((((hd.const_add 1).mul hd).const_add 1).mul
    (moment_d hc t)).sub ((hd.const_add 1).mul (moment_d (continuous_id'.mul hc) t))
  have ht' : t ∈ I := ⟨ht.1.le,ht.2.le⟩
  rw [weak_two t ht' φ hφ]
  have he : (∫ x in (0:ℝ)..t, (1+2*t-x)*φ x) =
      (1+2*t) * moment φ t - moment (fun x => x*φ x) t := by
    simpa only [one_mul] using moments hc (1+2*t) 1 t
  rw [he]
  apply HasDerivAt.congr_of_eventuallyEq (h.congr_deriv (by
    simp only [Pi.mul_apply]
    rw [show ((fun x : ℝ => x) * φ) = (fun x => x*φ x) by rfl]
    ring))
  filter_upwards [Icc_mem_nhds ht.1 ht.2] with s hs
  change (∫ x, u s x * φ x ∂μ) = (1+(1+s)*s) * moment φ s - (1+s) * moment (fun x => x*φ x) s
  unfold u
  rw [trunc s hs,←moments hc]
  apply intervalIntegral.integral_congr
  intro x _
  dsimp
  ring

end Ice
end
end

/-! ## Continuity into L² and the failure of any L¹ derivative -/

section
namespace Ice
open OMA.S_mo_220715 MeasureTheory Real Filter Topology Set
noncomputable section

namespace Time

theorem bounds {t x : ℝ} (ht : t ∈ I) (hx : x ∈ I) : 0 ≤ u t x ∧ u t x ≤ 3 := by
  unfold u
  split
  · case isTrue h =>
      have h₁ := mul_nonneg (show 0 ≤ 1+t by linarith [ht.1]) (sub_nonneg.mpr h.le)
      have h₂ := mul_le_mul (show 1+t ≤ 2 by linarith [ht.2])
        (show t-x ≤ 1 by linarith [ht.2, hx.1]) (sub_nonneg.mpr h.le) (by norm_num)
      constructor <;> linarith
  · norm_num

theorem meas (t : ℝ) : Measurable (u t) := by
  unfold u
  exact Measurable.ite (measurableSet_lt measurable_id measurable_const)
    (by fun_prop) measurable_const

theorem aene (s : ℝ) : ∀ᵐ x ∂μ, x ≠ s := by
  rw [ae_iff]
  simp

theorem lim {x s : ℝ} (hx : x ≠ s) : Tendsto (fun t => u t x) (𝓝[I] s) (𝓝 (u s x)) := by
  rcases lt_or_gt_of_ne hx with h | h
  · have hc : Continuous (fun t : ℝ => 1 + (1+t)*(t-x)) := by fun_prop
    unfold u
    rw [if_pos h]
    refine hc.continuousWithinAt.tendsto.congr' ?_
    filter_upwards [eventually_nhdsWithin_of_eventually_nhds (lt_mem_nhds h)] with t ht
    exact (if_pos ht).symm
  · unfold u
    rw [if_neg (not_lt.mpr h.le)]
    refine tendsto_const_nhds.congr' ?_
    filter_upwards [eventually_nhdsWithin_of_eventually_nhds (gt_mem_nhds h)] with t ht
    exact (if_neg (not_lt.mpr ht.le)).symm

end Time

theorem solution_profile : profile u := by
  have hae : ∀ᵐ x ∂μ, x ∈ I := ae_restrict_mem measurableSet_Icc
  refine ⟨fun x hx => if_neg (not_lt.mpr hx.1), ?_, ?_⟩
  · intro t ht
    refine MemLp.of_bound (Time.meas t).aestronglyMeasurable 3 ?_
    filter_upwards [hae] with x hx
    obtain ⟨hp, hl⟩ := Time.bounds ht hx
    rwa [Real.norm_eq_abs, abs_of_nonneg hp]
  · intro s hs
    have goal := tendsto_integral_filter_of_dominated_convergence
      (l := 𝓝[I] s) (μ := μ) (F := fun t x => (u t x - u s x)^2)
      (f := fun _ => (0:ℝ)) (fun _ => 9)
      (Eventually.of_forall fun t =>
        (((Time.meas t).sub (Time.meas s)).pow_const 2).aestronglyMeasurable)
      (by
        filter_upwards [self_mem_nhdsWithin] with t ht
        filter_upwards [hae] with x hx
        rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]
        obtain ⟨ht₁, ht₂⟩ := Time.bounds ht hx
        obtain ⟨hs₁, hs₂⟩ := Time.bounds hs hx
        nlinarith [mul_nonneg (show 0 ≤ 3 + (u t x - u s x) by linarith)
          (show 0 ≤ 3 - (u t x - u s x) by linarith)])
      (integrable_const _)
      (by
        filter_upwards [Time.aene s] with x hx
        simpa using ((Time.lim hx).sub_const (u s x)).pow 2)
    simpa using goal

namespace Time

theorem jump {x : ℝ} (hx₀ : 0 < x) (hx₁ : x < 1)
    (F : ℝ → ℝ) (hc : ContinuousOn F I)
    (he : ∀ r : ℚ, (r:ℝ) ∈ I → u r x = F r) : False := by
  obtain ⟨d, hd, hw⟩ := Metric.continuousWithinAt_iff.mp (hc x ⟨hx₀.le,hx₁.le⟩)
    (1/3) (by norm_num)
  obtain ⟨r, hr, hrx⟩ := exists_rat_btwn (show max 0 (x-d) < x by
    exact max_lt hx₀ (by linarith))
  obtain ⟨s, hsx, hs⟩ := exists_rat_btwn (show x < min 1 (x+d) by
    exact lt_min hx₁ (by linarith))
  obtain ⟨hr₀, hrd⟩ := max_lt_iff.mp hr
  obtain ⟨hs₁, hsd⟩ := lt_min_iff.mp hs
  have hrI : (r:ℝ) ∈ I := ⟨hr₀.le, (hrx.trans hx₁).le⟩
  have hsI : (s:ℝ) ∈ I := ⟨(hx₀.trans hsx).le, hs₁.le⟩
  have h₁ := hw hrI (by rw [Real.dist_eq, abs_lt]; constructor <;> linarith)
  have h₂ := hw hsI (by rw [Real.dist_eq, abs_lt]; constructor <;> linarith)
  rw [← he r hrI, u, if_neg (not_lt.mpr hrx.le), Real.dist_eq, abs_lt] at h₁
  rw [← he s hsI, u, if_pos hsx, Real.dist_eq, abs_lt] at h₂
  linarith [mul_pos (show 0 < 1+(s:ℝ) by linarith) (sub_pos.mpr hsx)]

end Time

theorem no_time : ¬ integrableTimeDerivative u := by
  rintro ⟨g, hg, he⟩
  have hrat : ∀ᵐ x ∂μ, ∀ r : ℚ, (r:ℝ) ∈ I → u r x = u 0 x + ∫ s in (0:ℝ)..(r:ℝ), g s x := by
    refine ae_all_iff.mpr fun r => ?_
    by_cases hr : (r:ℝ) ∈ I
    · exact (he r hr).mono fun _ hx _ => hx
    · exact Eventually.of_forall fun _ h => (hr h).elim
  have hμ : μ univ = 1 := by simp [μ, I]
  have : NeZero μ := ⟨by intro h; simp [h] at hμ⟩
  have hae : ∀ᵐ x ∂μ, x ∈ I := ae_restrict_mem measurableSet_Icc
  obtain ⟨x, hx, hx₀, hx₁, hi, hq⟩ :=
    (hae.and ((Time.aene 0).and ((Time.aene 1).and (hg.prod_left_ae.and hrat)))).exists
  have hint : IntegrableOn (fun t => g t x) (uIcc (0:ℝ) 1) volume := by
    rw [uIcc_of_le zero_le_one]
    exact hi
  have hc := intervalIntegral.continuousOn_primitive_interval hint
  rw [uIcc_of_le zero_le_one] at hc
  exact Time.jump (lt_of_le_of_ne hx.1 (Ne.symm hx₀)) (lt_of_le_of_ne hx.2 hx₁)
    (fun t => u 0 x + ∫ s in (0:ℝ)..t, g s x) (continuousOn_const.add hc) hq

end
end Ice
end

/-! ## The counterexample -/

section
open Ice
theorem OMA.solution : type_of% @OMA.S_mo_220715.main := by
  exact ⟨B, u, v, material, solution_profile, weak_energy, weak_time, no_time⟩
end
