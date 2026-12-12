import OMAStatements.S_mo_373409
namespace OMA.Cone373409
open Filter Topology Set Real
abbrev Plane := EuclideanSpace ℝ (Fin 2)

/-- A nonnegative test function which vanishes near the origin and equals one on a fixed box. -/
theorem testExists : ∃ φ : SchwartzMap Plane ℂ,
    HasCompactSupport (φ : Plane → ℂ) ∧ (0 : Plane) ∉ tsupport (φ : Plane → ℂ) ∧
    (∀ x, 0 ≤ (φ x).re) ∧ ∀ x : Plane, 1 ≤ x 0 → x 0 ≤ 2 → 0 ≤ x 1 → x 1 ≤ 1/4 → φ x = 1 := by
  let c : Plane := WithLp.toLp 2 ![(3:ℝ)/2,0]
  let b : ContDiffBump c := ⟨3/4, 1, by norm_num, by norm_num⟩
  let χ : Plane → ℂ := Complex.ofReal ∘ (b : Plane → ℝ)
  have hc : HasCompactSupport χ := b.hasCompactSupport.comp_left Complex.ofReal_zero
  refine ⟨hc.toSchwartzMap (Complex.ofRealCLM.contDiff.comp b.contDiff), hc, ?_, ?_, ?_⟩
  · intro h
    have h₀ := tsupport_comp_subset Complex.ofReal_zero (b : Plane → ℝ) h
    rw [b.tsupport_eq, Metric.mem_closedBall, dist_zero_left] at h₀
    have hh := (PiLp.norm_apply_le c 0).trans h₀
    change ‖(3:ℝ)/2‖ ≤ 1 at hh
    norm_num at hh
  · intro x
    change 0 ≤ ((b x:ℝ):ℂ).re
    exact b.nonneg
  · intro x h₀ h₀' h₁ h₁'
    have hb : x ∈ Metric.closedBall c b.rIn := by
      rw [Metric.mem_closedBall]
      change dist x c ≤ 3/4
      apply le_of_sq_le_sq _ (by norm_num)
      rw [EuclideanSpace.dist_sq_eq, Fin.sum_univ_two]
      change dist (x 0) ((3:ℝ)/2) ^ 2 + dist (x 1) (0:ℝ) ^ 2 ≤ _
      rw [Real.dist_eq, Real.dist_eq, sq_abs, sq_abs]
      nlinarith
    change ((b x:ℝ):ℂ) = 1
    rw [b.one_of_mem_closedBall hb, Complex.ofReal_one]

end OMA.Cone373409
open MeasureTheory Set

namespace OMA.Cone373409

theorem boxMeas (ε : ℝ) : MeasurableSet
    {x : EuclideanSpace ℝ (Fin 2) | 1 ≤ x 0 ∧ x 0 ≤ 2 ∧ 0 ≤ x 1 ∧ x 1 ≤ ε} := by
  have h0 : Continuous (fun x : EuclideanSpace ℝ (Fin 2) => x 0) := by fun_prop
  have h1 : Continuous (fun x : EuclideanSpace ℝ (Fin 2) => x 1) := by fun_prop
  exact ((isClosed_le continuous_const h0).inter ((isClosed_le h0 continuous_const).inter
    ((isClosed_le continuous_const h1).inter (isClosed_le h1 continuous_const)))).measurableSet

theorem boxVolume (ε : ℝ) (he : 0 < ε) : volume.real
    {x : EuclideanSpace ℝ (Fin 2) | 1 ≤ x 0 ∧ x 0 ≤ 2 ∧ 0 ≤ x 1 ∧ x 1 ≤ ε} = ε := by
  let a : Fin 2 → ℝ := ![1, 0]
  let b : Fin 2 → ℝ := ![2, ε]
  have hab : a ≤ b := by
    intro i
    fin_cases i
    · exact (by norm_num : (1:ℝ) ≤ 2)
    · exact he.le
  have hs : {x : EuclideanSpace ℝ (Fin 2) | 1 ≤ x 0 ∧ x 0 ≤ 2 ∧ 0 ≤ x 1 ∧ x 1 ≤ ε} =
      (MeasurableEquiv.toLp 2 (Fin 2 → ℝ)).symm ⁻¹' Icc a b := by
    ext x
    change (1 ≤ x 0 ∧ x 0 ≤ 2 ∧ 0 ≤ x 1 ∧ x 1 ≤ ε) ↔
      (∀ i, a i ≤ x i) ∧ ∀ i, x i ≤ b i
    rw [Fin.forall_fin_two, Fin.forall_fin_two]
    change _ ↔ (1 ≤ x 0 ∧ 0 ≤ x 1) ∧ (x 0 ≤ 2 ∧ x 1 ≤ ε)
    tauto
  rw [Measure.real_def, hs,
    (EuclideanSpace.volume_preserving_symm_measurableEquiv_toLp (Fin 2)).measure_preimage
      measurableSet_Icc.nullMeasurableSet, Real.volume_Icc_pi_toReal hab, Fin.prod_univ_two]
  change (2-1) * (ε-0) = ε
  ring

end OMA.Cone373409

open OMA.S_mo_373409 MeasureTheory Filter Topology Set
open scoped FourierTransform
namespace OMA.Cone373409

noncomputable def denom (ε : ℝ) (x : Plane) : ℝ :=
  (x 1 * (x 1 + 2*x 0))^2 + (ε * x 0)^2

theorem kerOne (ε : ℝ) (x : Plane) :
    kernel (n:=0) 1 1 ε x = ((denom ε x)⁻¹ : ℝ) := by
  rw [kernel, Complex.ofReal_one,Complex.cpow_neg,Complex.cpow_neg,Complex.cpow_one,Complex.cpow_one,
    ←mul_inv,Complex.ofReal_inv]
  congr 1
  rw [show form (n:=0) x = x 1 * (x 1 + 2*x 0) by simp [form];ring]
  rw [show ∀ a b : ℂ, (a-b)*(a+b) = a^2-b^2 from fun a b => by ring]
  unfold denom
  push_cast
  simp only [mul_pow,Complex.I_sq]
  ring

theorem strip (ε : ℝ) (he : 0 < ε) (hl : ε ≤ 1/4) (x : Plane)
    (ht : 1 ≤ x 0) (ht' : x 0 ≤ 2) (hu : 0 ≤ x 1) (hu' : x 1 ≤ ε) :
    1/(29*ε^2) ≤ (denom ε x)⁻¹ := by
  have ht0 : 0 < x 0 := by linarith
  have hpos : 0 < denom ε x := by unfold denom; positivity
  rw [←one_div]
  apply one_div_le_one_div_of_le hpos
  unfold denom
  calc
    _ ≤ (ε * 5)^2 + (ε * 2)^2 := by
      have h : 0 ≤ x 1 + 2*x 0 := by positivity
      have h' : x 1 + 2*x 0 ≤ 5 := by linarith
      gcongr
    _ = _ := by ring

theorem divergeBound (φ : SchwartzMap Plane ℂ) (hp : ∀ x, 0 ≤ (φ x).re)
    (hb : ∀ x : Plane, 1 ≤ x 0 → x 0 ≤ 2 → 0 ≤ x 1 → x 1 ≤ 1/4 → φ x = 1)
    (ε : ℝ) (he : 0 < ε) (hl : ε ≤ 1/4)
    (hi : Integrable (fun x : Plane => φ x * kernel (n:=0) 1 1 ε x)) :
    ε⁻¹ / 29 ≤ (∫ x : Plane, φ x * kernel (n:=0) 1 1 ε x).re := by
  let B := {x : Plane | 1 ≤ x 0 ∧ x 0 ≤ 2 ∧ 0 ≤ x 1 ∧ x 1 ≤ ε}
  let f := fun x : Plane => (φ x * kernel (n:=0) 1 1 ε x).re
  have hfi : Integrable f := hi.re
  have hp' (x : Plane) : 0 ≤ f x := by
    have hn : 0 ≤ denom ε x := by unfold denom; positivity
    unfold f
    rw [kerOne,Complex.mul_re,Complex.ofReal_im,Complex.ofReal_re,mul_zero,sub_zero]
    exact mul_nonneg (hp x) (by positivity)
  have hv : volume.real B = ε := boxVolume ε he
  have hfin : volume B ≠ ⊤ := by
    intro hinf
    rw [Measure.real_def,hinf,ENNReal.toReal_top] at hv
    linarith
  have hreal : (∫ x : Plane, φ x * kernel (n:=0) 1 1 ε x).re = ∫ x, f x := (integral_re hi).symm
  rw [hreal]
  calc
    _ = ∫ _ : Plane in B, 1/(29*ε^2) := by
      rw [setIntegral_const,hv,smul_eq_mul]
      field_simp
    _ ≤ ∫ x in B, f x := by
      apply setIntegral_mono_on (integrableOn_const hfin) hfi.integrableOn (boxMeas ε)
      rintro x ⟨ht,ht',hu,hu'⟩
      unfold f
      rw [hb x ht ht' hu (hu'.trans hl),one_mul,kerOne,Complex.ofReal_re]
      exact strip ε he hl x ht ht' hu hu'
    _ ≤ ∫ x, f x := setIntegral_le_integral hfi (Eventually.of_forall hp')
end OMA.Cone373409

open OMA.Cone373409
theorem OMA.solution : type_of% @OMA.S_mo_373409.main := by
  intro h
  obtain ⟨T,U,hT,hU⟩ := h 0 1 1 zero_lt_one zero_lt_one
  obtain ⟨φ,hc,ho,hp,hb⟩ := testExists
  have hz := hU (𝓕⁻ φ)
  simp only [FourierTransform.fourier_fourierInv_eq] at hz
  let L := (U (𝓕⁻ φ)).re
  have ht : Tendsto (fun ε => (T ε φ).re) (𝓝[>] (0:ℝ)) (𝓝 L) :=
    (Complex.continuous_re.tendsto _).comp hz
  have hu := ht.eventually (gt_mem_nhds (show L < L + 1 by linarith))
  have hv := (tendsto_inv_nhdsGT_zero (𝕜 := ℝ)).eventually (eventually_gt_atTop (29*(L+1)))
  have hh : ∀ᶠ ε in 𝓝[>] (0:ℝ), ε ∈ Ioo (0:ℝ) (1/4) := Ioo_mem_nhdsGT (by norm_num)
  obtain ⟨ε,⟨he,hl⟩,hv',hu'⟩ := (hh.and (hv.and hu)).exists
  obtain ⟨hi,eq⟩ := hT ε he φ hc ho
  rw [eq] at hu'
  linarith [divergeBound φ hp hb ε he hl.le hi]
