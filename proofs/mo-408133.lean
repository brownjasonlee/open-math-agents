import OMAStatements.S_mo_408133
import Mathlib

/-! Signed curvature integrates to the change in horizontal unit tangent
when we use height as the independent variable. Minimize the tangent on
longer and longer tail intervals to handle changes of curvature sign. -/
open OMA.S_mo_408133 Real Set Filter Topology MeasureTheory
noncomputable section
namespace Turning

def H (g : ℝ → ℝ) (y : ℝ) := g y / √(1+(g y)^2)

variable {t g d : ℝ → ℝ}

lemma dh (h : Graph t g d) {x : ℝ} (hx : 1 ≤ x) :
    HasDerivAt (H g) (-curvature g d x) x := by
  have hg := (h.1 x hx).2.1
  have hs := ((hg.fun_pow 2).const_add 1).sqrt (by positivity)
  have hp : 0 < √(1+(g x)^2) := by positivity
  unfold H curvature
  convert! hg.div hs hp.ne' using 1
  have he := Real.sq_sqrt (show 0 ≤ 1+(g x)^2 by positivity)
  norm_num
  field_simp
  rw [he]
  ring

lemma hbounds (h : Graph t g d) {x : ℝ} (hx : 1 ≤ x) :
    0 ≤ H g x ∧ H g x ≤ g x := by
  have hp := (h.1 x hx).2.2
  have hs : 1 ≤ √(1+(g x)^2) := by
    simpa using Real.sqrt_le_sqrt (show 1 ≤ 1+(g x)^2 by nlinarith)
  unfold H
  exact ⟨by positivity, div_le_self hp.le hs⟩

lemma hb (h : Graph t g d) :
    ∃ C : ℝ, 0 < C ∧ ∀ x ≥ (1:ℝ), g x ≤ C * H g x := by
  obtain ⟨R,hR⟩ := eventually_atTop.1 (h.2.2.eventually (gt_mem_nhds (show (0:ℝ)<1 by norm_num)))
  have cg : ContinuousOn g (Ici 1) := fun x hx =>
    (h.1 x hx).2.1.continuousAt.continuousWithinAt
  obtain ⟨B,hB⟩ := (show IsCompact (Icc (1:ℝ) R) from isCompact_Icc).bddAbove_image (cg.mono Icc_subset_Ici_self)
  let K := max B 1
  refine ⟨√(1+K^2), by positivity, fun x hx => ?_⟩
  have hK : g x ≤ K := by
    rcases le_total x R with hxr|hxr
    · exact le_max_of_le_left (hB ⟨x, ⟨hx,hxr⟩, rfl⟩)
    · exact le_max_of_le_right (hR x hxr).le
  have hp := (h.1 x hx).2.2
  unfold H
  rw [← mul_div_assoc, le_div_iff₀ (by positivity), mul_comm (√(1+K^2))]
  exact mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt (by nlinarith)) hp.le

lemma hi (h : Graph t g d) {a b : ℝ} (ha : 1 ≤ a) (hab : a ≤ b) :
    IntervalIntegrable (H g) volume a b := by
  apply ContinuousOn.intervalIntegrable
  rw [uIcc_of_le hab]
  exact fun x hx => (dh h (ha.trans hx.1)).continuousAt.continuousWithinAt

lemma gi (h : Graph t g d) {R : ℝ} (hr : 1 ≤ R) :
    IntervalIntegrable g volume 1 R := by
  apply ContinuousOn.intervalIntegrable
  rw [uIcc_of_le hr]
  exact fun x hx => (h.1 x hx.1).2.1.continuousAt.continuousWithinAt

lemma ft (h : Graph t g d) {R : ℝ} (hr : 1 ≤ R) :
    (∫ x in (1:ℝ)..R, g x) = t R - t 1 := by
  apply intervalIntegral.integral_eq_sub_of_hasDerivAt _ (gi h hr)
  rw [uIcc_of_le hr]
  exact fun x hx => (h.1 x hx.1).1

lemma moment (h : Graph t g d) (R : ℝ) (hr : 1 ≤ R) :
    (∫ y in (1:ℝ)..R, (y-1)*curvature g d y) =
    (∫ y in (1:ℝ)..R, H g y) - (R-1)*H g R := by
  have im : IntervalIntegrable (fun y => (y-1)*curvature g d y) volume 1 R := by
    apply ContinuousOn.intervalIntegrable
    rw [uIcc_of_le hr]
    have cg : ContinuousOn g (Icc 1 R) := fun x hx =>
      (h.1 x hx.1).2.1.continuousAt.continuousWithinAt
    have cd : ContinuousOn d (Icc 1 R) := h.2.1.mono Icc_subset_Ici_self
    unfold curvature
    fun_prop (disch := intros; positivity)
  have hd (x : ℝ) (hx : 1 ≤ x) :
      HasDerivAt (fun y => (y-1)*H g y) (H g x - (x-1)*curvature g d x) x := by
    convert! ((hasDerivAt_id' x).sub_const 1).mul (dh h hx) using 1
    ring
  have hft := intervalIntegral.integral_eq_sub_of_hasDerivAt
    (fun x hx => hd x (by rw [uIcc_of_le hr] at hx; exact hx.1))
    ((hi h le_rfl hr).sub im)
  rw [intervalIntegral.integral_sub (hi h le_rfl hr) im, sub_self, zero_mul, sub_zero] at hft
  linarith

lemma unweight (h : Graph t g d) (ht : test g d) :
    ∃ B, ∀ R ≥ (1:ℝ), (∫ x in (1:ℝ)..R, H g x) ≤ B := by
  obtain ⟨B,hB⟩ := ht
  refine ⟨B, fun R hr => ?_⟩
  have htend := (h.2.2.const_mul (R-1)).const_add B
  rw [mul_zero, add_zero] at htend
  apply ge_of_tendsto htend
  filter_upwards [eventually_ge_atTop R] with S hs
  have ch : ContinuousOn (H g) (Icc R S) := fun x hx =>
    (dh h (hr.trans hx.1)).continuousAt.continuousWithinAt
  obtain ⟨u,hu,hmin⟩ := isCompact_Icc.exists_isMinOn (nonempty_Icc.mpr hs) ch
  have hru := hr.trans hu.1
  have est := hB u hru
  rw [moment h u hru, ← intervalIntegral.integral_add_adjacent_intervals
    (hi h le_rfl hr) (hi h hr hu.1)] at est
  have hl := intervalIntegral.integral_mono_on (μ := volume) hu.1
    (intervalIntegrable_const (c := H g u)) (hi h hr hu.1)
    (fun x hx => hmin (show x ∈ Icc R S from ⟨hx.1, hx.2.trans hu.2⟩))
  rw [intervalIntegral.integral_const, smul_eq_mul] at hl
  have he : H g u ≤ g S :=
    (hmin (show S ∈ Icc R S from ⟨hs,le_rfl⟩)).trans (hbounds h (hr.trans hs)).2
  linarith only [est, hl, mul_le_mul_of_nonneg_left he (sub_nonneg.mpr hr)]

lemma sm (h : Graph t g d) : StrictMonoOn t (Ici 1) := by
  apply strictMonoOn_of_deriv_pos (convex_Ici _)
  · exact fun x hx => (h.1 x hx).1.continuousAt.continuousWithinAt
  · intro x hx
    have hx' : 1 ≤ x := interior_subset hx
    rw [(h.1 x hx').1.deriv]
    exact (h.1 x hx').2.2

lemma endpoint (h : Graph t g d) (ht : test g d) : ∃ T : ℝ, Tendsto t atTop (𝓝 T) := by
  obtain ⟨C,hC,hc⟩ := hb h
  obtain ⟨B,hB⟩ := unweight h ht
  let f := fun x => t (max 1 x)
  have hmf : Monotone f := fun _ _ hxy =>
    (sm h).monotoneOn (mem_Ici.mpr (le_max_left _ _)) (mem_Ici.mpr (le_max_left _ _)) (max_le_max_left 1 hxy)
  have hbf : BddAbove (range f) := by
    refine ⟨C*B+t 1, ?_⟩
    rintro _ ⟨x,rfl⟩
    have hr : 1 ≤ max 1 x := le_max_left _ _
    have e := intervalIntegral.integral_mono_on (μ := volume) hr (gi h hr)
      ((hi h le_rfl hr).const_mul C) (fun y hy => hc y hy.1)
    rw [ft h hr, intervalIntegral.integral_const_mul] at e
    exact sub_le_iff_le_add.mp (e.trans (mul_le_mul_of_nonneg_left (hB _ hr) hC.le))
  refine ⟨_, (tendsto_atTop_ciSup hmf hbf).congr' ?_⟩
  filter_upwards [eventually_ge_atTop (1:ℝ)] with x hx
  simp [f, max_eq_right hx]

lemma below (h : Graph t g d) {T : ℝ} (ht : Tendsto t atTop (𝓝 T)) {x : ℝ}
    (hx : 1 ≤ x) : t x < T := by
  have hl : x < x + 1 := by linarith
  apply (sm h hx (hx.trans hl.le) hl).trans_le
  apply ge_of_tendsto ht
  filter_upwards [eventually_ge_atTop (x+1)] with y hy
  exact (sm h).monotoneOn (hx.trans hl.le) (hx.trans (hl.le.trans hy)) hy

lemma check (h : Graph t g d) {T : ℝ} (ht : Tendsto t atTop (𝓝 T)) : test g d := by
  refine ⟨T-t 1, fun R hr => ?_⟩
  rw [moment h R hr]
  have hu := intervalIntegral.integral_mono_on (μ := volume) hr (hi h le_rfl hr)
    (gi h hr) (fun x hx => (hbounds h hx.1).2)
  rw [ft h hr] at hu
  linarith [below h ht hr, mul_nonneg (sub_nonneg.mpr hr) (hbounds h hr).1]

lemma linear : Graph log (fun y => y⁻¹) (fun y => -(y^2)⁻¹) := by
  refine ⟨?_, ?_, tendsto_inv_atTop_zero⟩
  · intro y hy
    have hp : 0 < y := by linarith
    refine ⟨Real.hasDerivAt_log hp.ne', ?_, by positivity⟩
    simpa [neg_div, one_div] using (hasDerivAt_id' y).fun_inv hp.ne'
  · intro x hx
    have hp : 0 < x := by change 1 ≤ x at hx; linarith
    apply ContinuousAt.continuousWithinAt
    fun_prop (disch := positivity)

lemma quad : Graph (fun y => -y⁻¹) (fun y => (y^2)⁻¹) (fun y => -2 / y^3) := by
  refine ⟨?_, ?_, tendsto_inv_atTop_zero.comp (tendsto_pow_atTop (by norm_num : 2 ≠ 0))⟩
  · intro y hy
    have hp : 0 < y := by linarith
    refine ⟨?_, ?_, by positivity⟩
    · have he := ((hasDerivAt_id' y).fun_inv hp.ne').neg
      rw [neg_div, neg_neg, one_div] at he
      exact he
    · convert! ((hasDerivAt_id' y).fun_pow 2).fun_inv (by positivity) using 1
      norm_num
      field_simp
  · intro x hx
    have hp : 0 < x := by change 1 ≤ x at hx; linarith
    apply ContinuousAt.continuousWithinAt
    fun_prop (disch := positivity)

end Turning
open Turning

theorem OMA.solution : type_of% @OMA.S_mo_408133.main := by
  have hz : Tendsto (fun y : ℝ => -y⁻¹) atTop (𝓝 0) := by
    simpa [neg_div, one_div] using (tendsto_inv_atTop_zero (𝕜 := ℝ)).neg
  refine ⟨?_, ⟨linear, ?_⟩, ⟨quad, check quad hz, ?_⟩⟩
  · intro t g d h
    constructor
    · intro ht
      obtain ⟨T,hT⟩ := endpoint h ht
      refine ⟨T,hT, fun x hx y hy hxy => sub_lt_sub_left (sm h hx hy hxy) T,
        fun a ha => ⟨sub_pos.mpr (below h hT ha), hT.sub_const _⟩⟩
    · rintro ⟨T,hT,_⟩
      exact check h hT
  · intro hp
    obtain ⟨T,hT⟩ := endpoint linear hp
    exact not_tendsto_atTop_of_tendsto_nhds hT Real.tendsto_log_atTop
  · intro a _
    simpa using hz.add_const a⁻¹

