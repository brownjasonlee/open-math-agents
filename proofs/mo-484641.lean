import OMAStatements.S_mo_484641
import Mathlib

noncomputable section


open Set MeasureTheory Filter
open scoped Topology


namespace MO484641

def a : ℝ := Real.pi / 2

def kernel (z : ℝ) : ℝ := Real.sinc (z + a) + Real.sinc (z - a)

def raw (x : ℝ) : ℝ :=
  Real.cos (2 * Real.pi * x) * (1 / (x + 1 / 4) - 1 / (x - 1 / 4))

def scaledTail (z : ℝ) : ℝ := ∫ t in Ioi z, kernel t

def originalTail (x : ℝ) : ℝ := ∫ t in Ioi x, raw t

def sineIntegral (z : ℝ) : ℝ := ∫ t in (0 : ℝ)..z, Real.sinc t

def primitive (z : ℝ) : ℝ :=
  z * scaledTail z + a * (sineIntegral (z - a) - sineIntegral (z + a))

theorem a_pos : 0 < a := by unfold a; positivity

theorem kernel_continuous : Continuous kernel := by
  exact (Real.continuous_sinc.comp (continuous_id.add continuous_const)).add
    (Real.continuous_sinc.comp (continuous_id.sub continuous_const))

theorem kernel_eq {z : ℝ} (hp : z + a ≠ 0) (hm : z - a ≠ 0) :
    kernel z = -(2 * a) * Real.cos z / (z ^ 2 - a ^ 2) := by
  have hprod : z ^ 2 - a ^ 2 = (z + a) * (z - a) := by ring
  unfold kernel
  rw [Real.sinc_of_ne_zero hp, Real.sinc_of_ne_zero hm]
  change Real.sin (z + Real.pi / 2) / (z + a) + Real.sin (z - Real.pi / 2) / (z - a) = _
  rw [Real.sin_add_pi_div_two, Real.sin_sub_pi_div_two, hprod]
  field_simp
  ring

theorem sinc_mul (z : ℝ) : z * Real.sinc z = Real.sin z := by
  by_cases hz : z = 0
  · simp [hz]
  · rw [Real.sinc_of_ne_zero hz]
    field_simp

theorem kernel_rearrange (z : ℝ) :
    z * kernel z = a * (Real.sinc (z - a) - Real.sinc (z + a)) := by
  have hz : (z + a) * Real.sinc (z + a) + (z - a) * Real.sinc (z - a) = 0 := by
    rw [sinc_mul, sinc_mul]
    change Real.sin (z + Real.pi / 2) + Real.sin (z - Real.pi / 2) = 0
    rw [Real.sin_add_pi_div_two, Real.sin_sub_pi_div_two, add_neg_cancel]
  unfold kernel
  linarith only [hz]

theorem raw_eq_scaled {x : ℝ} (hp : x + 1 / 4 ≠ 0) (hm : x - 1 / 4 ≠ 0) :
    raw x = (2 * Real.pi) * kernel ((2 * Real.pi) * x) := by
  have hc : (2 : ℝ) * Real.pi ≠ 0 := by positivity
  have hs₁ : 2 * Real.pi * x + a = (2 * Real.pi) * (x + 1 / 4) := by unfold a; ring
  have hs₂ : 2 * Real.pi * x - a = (2 * Real.pi) * (x - 1 / 4) := by unfold a; ring
  unfold raw kernel
  rw [Real.sinc_of_ne_zero (hs₁ ▸ mul_ne_zero hc hp),
    Real.sinc_of_ne_zero (hs₂ ▸ mul_ne_zero hc hm)]
  change _ = (2 * Real.pi) *
    (Real.sin (2 * Real.pi * x + Real.pi / 2) / (2 * Real.pi * x + a) +
      Real.sin (2 * Real.pi * x - Real.pi / 2) / (2 * Real.pi * x - a))
  rw [Real.sin_add_pi_div_two, Real.sin_sub_pi_div_two, hs₁, hs₂]
  field_simp
  all_goals ring

theorem originalTail_eq_scaledTail (x : ℝ) :
    originalTail x = scaledTail ((2 * Real.pi) * x) := by
  have hh₁ : ∀ᵐ y : ℝ ∂volume, y ≠ -(1 / 4 : ℝ) := Measure.ae_ne volume _
  have hh₂ : ∀ᵐ y : ℝ ∂volume, y ≠ (1 / 4 : ℝ) := Measure.ae_ne volume _
  have hae : ∀ᵐ y : ℝ ∂volume, raw y = (2 * Real.pi) * kernel ((2 * Real.pi) * y) := by
    filter_upwards [hh₁, hh₂] with y h₁ h₂
    exact raw_eq_scaled (by intro h; apply h₁; linarith) (by intro h; apply h₂; linarith)
  unfold originalTail scaledTail
  rw [integral_congr_ae (ae_restrict_of_ae hae), integral_const_mul]
  exact integral_comp_mul_left_Ioi' kernel x (by positivity)

theorem objective_eq_scaled :
    (∫ x in Ioi (0 : ℝ), |originalTail x|) =
      (2 * Real.pi)⁻¹ * ∫ z in Ioi (0 : ℝ), |scaledTail z| := by
  simp_rw [originalTail_eq_scaledTail]
  have hc : 0 < 2 * Real.pi := by positivity
  have h := integral_comp_mul_left_Ioi' (fun z => |scaledTail z|) 0 hc
  rw [mul_zero, smul_eq_mul] at h
  rw [← h, ← mul_assoc, inv_mul_cancel₀ hc.ne', one_mul]

theorem kernel_bound {z : ℝ} (hz : Real.pi ≤ z) :
    |kernel z| ≤ (4 * a) * (z ^ (2 : ℕ))⁻¹ := by
  have hz' : 2 * a ≤ z := by have h := hz; unfold a at *; linarith
  have haz : a ≤ z := by linarith [a_pos]
  have hz₀ : 0 < z := a_pos.trans_le haz
  have hp : 0 < z + a := add_pos hz₀ a_pos
  have hm : 0 < z - a := by linarith [a_pos]
  have hden : z ^ 2 - a ^ 2 = (z + a) * (z - a) := by ring
  have hd : 0 < z ^ 2 - a ^ 2 := hden ▸ mul_pos hp hm
  have ha₂ : 0 < 2 * a := mul_pos two_pos a_pos
  have hza : (2 * a) ^ 2 ≤ z ^ 2 := pow_le_pow_left₀ ha₂.le hz' 2
  have h₁ : z ^ 2 ≤ 2 * (z ^ 2 - a ^ 2) := by nlinarith only [hza, sq_nonneg a, sq_nonneg z]
  rw [kernel_eq hp.ne' hm.ne', abs_div, abs_of_pos hd, abs_mul, abs_neg,
    abs_of_pos ha₂, ← div_eq_mul_inv]
  calc
    (2 * a * |Real.cos z|) / (z ^ 2 - a ^ 2) ≤ (2 * a) / (z ^ 2 - a ^ 2) := by
      apply div_le_div_of_nonneg_right _ hd.le
      exact mul_le_of_le_one_right ha₂.le (Real.abs_cos_le_one z)
    _ ≤ 4 * a / z ^ 2 := by
      apply (div_le_div_iff₀ hd (by positivity)).2
      nlinarith only [mul_le_mul_of_nonneg_left h₁ ha₂.le]

theorem kernel_integrable_Ioi (z : ℝ) : IntegrableOn kernel (Ioi z) := by
  have hrpow := integrableOn_Ioi_rpow_of_lt (a := -2) (c := Real.pi)
    (by norm_num) Real.pi_pos
  have hmajor : IntegrableOn (fun t : ℝ => (4 * a) * (t ^ (2 : ℕ))⁻¹) (Ioi Real.pi) := by
    apply (hrpow.const_mul (4 * a)).congr
    filter_upwards [ae_restrict_mem (μ := volume) measurableSet_Ioi] with t ht
    have ht₀ : 0 ≤ t := Real.pi_pos.le.trans (mem_Ioi.1 ht).le
    change 4 * a * t ^ (-2 : ℝ) = 4 * a * (t ^ (2 : ℕ))⁻¹
    rw [Real.rpow_neg ht₀, ← Nat.cast_ofNat (R := ℝ) (n := 2), Real.rpow_natCast]
  have hpi : IntegrableOn kernel (Ioi Real.pi) := by
    refine hmajor.mono' kernel_continuous.aestronglyMeasurable ?_
    filter_upwards [ae_restrict_mem (μ := volume) measurableSet_Ioi] with t ht
    rw [Real.norm_eq_abs]
    exact kernel_bound (mem_Ioi.1 ht).le
  by_cases hz : z ≤ Real.pi
  · rw [← Ioc_union_Ioi_eq_Ioi hz]
    exact ((kernel_continuous.intervalIntegrable z Real.pi).1).union hpi
  · exact hpi.mono_set (Ioi_subset_Ioi (le_of_not_ge hz))

theorem scaledTail_eq_sub_integral (z : ℝ) :
    scaledTail z = scaledTail 0 - ∫ t in (0 : ℝ)..z, kernel t := by
  have h := intervalIntegral.integral_Ioi_sub_Ioi'
    (kernel_integrable_Ioi 0) (kernel_integrable_Ioi z)
  change scaledTail 0 - scaledTail z = _ at h
  linarith

theorem scaledTail_hasDerivAt (z : ℝ) : HasDerivAt scaledTail (-kernel z) z := by
  rw [show scaledTail = (fun w => scaledTail 0 - ∫ t in (0 : ℝ)..w, kernel t) from
    funext scaledTail_eq_sub_integral]
  exact (intervalIntegral.integral_hasDerivAt_right
    (kernel_continuous.intervalIntegrable 0 z)
    kernel_continuous.aestronglyMeasurable.stronglyMeasurableAtFilter
    kernel_continuous.continuousAt).const_sub _

theorem scaledTail_continuous : Continuous scaledTail :=
  continuous_iff_continuousAt.mpr fun z => (scaledTail_hasDerivAt z).continuousAt

theorem sineIntegral_hasDerivAt (z : ℝ) :
    HasDerivAt sineIntegral (Real.sinc z) z :=
  intervalIntegral.integral_hasDerivAt_right
    (Real.continuous_sinc.intervalIntegrable 0 z)
    Real.continuous_sinc.aestronglyMeasurable.stronglyMeasurableAtFilter
    Real.continuous_sinc.continuousAt

theorem primitive_hasDerivAt (z : ℝ) : HasDerivAt primitive (scaledTail z) z := by
  have hp := (hasDerivAt_id z).mul (scaledTail_hasDerivAt z)
  have h₁ := (sineIntegral_hasDerivAt (z - a)).comp z ((hasDerivAt_id z).sub_const a)
  have h₂ := (sineIntegral_hasDerivAt (z + a)).comp z ((hasDerivAt_id z).add_const a)
  have h := hp.add ((h₁.sub h₂).const_mul a)
  change HasDerivAt primitive
    (1 * scaledTail z + z * -kernel z + a * (Real.sinc (z - a) * 1 - Real.sinc (z + a) * 1)) z at h
  simp only [one_mul, mul_one, mul_neg] at h
  rwa [kernel_rearrange, add_assoc, neg_add_cancel, add_zero] at h

theorem integral_scaledTail_eq_sub {u v : ℝ} :
    (∫ z in u..v, scaledTail z) = primitive v - primitive u :=
  intervalIntegral.integral_eq_sub_of_hasDerivAt
    (fun z _ => primitive_hasDerivAt z) (scaledTail_continuous.intervalIntegrable u v)

theorem kernel_a : kernel a = 1 := by
  have hh : a + a = Real.pi := by unfold a; ring
  rw [kernel, hh, sub_self, Real.sinc_zero, Real.sinc_of_ne_zero Real.pi_ne_zero,
    Real.sin_pi, zero_div, zero_add]

theorem kernel_nonneg_first {z : ℝ} (h₀ : 0 ≤ z) (h₁ : z ≤ 3 * a) :
    0 ≤ kernel z := by
  have hp : 0 < z + a := add_pos_of_nonneg_of_pos h₀ a_pos
  have hfactor : z ^ 2 - a ^ 2 = (z + a) * (z - a) := by ring
  rcases lt_trichotomy z a with hlt | rfl | hgt
  · have hm : z - a < 0 := sub_neg.mpr hlt
    have hd : z ^ 2 - a ^ 2 < 0 := hfactor ▸ mul_neg_of_pos_of_neg hp hm
    have hc : 0 ≤ Real.cos z := by
      apply Real.cos_nonneg_of_mem_Icc
      change -a ≤ z ∧ z ≤ a
      exact ⟨by linarith [a_pos], hlt.le⟩
    rw [kernel_eq hp.ne' hm.ne]
    exact div_nonneg_of_nonpos
      (mul_nonpos_of_nonpos_of_nonneg (by linarith [a_pos]) hc) hd.le
  · simp [kernel_a]
  · have hm : 0 < z - a := sub_pos.mpr hgt
    have hd : 0 < z ^ 2 - a ^ 2 := hfactor ▸ mul_pos hp hm
    have hc : Real.cos z ≤ 0 := by
      exact Real.cos_nonpos_of_pi_div_two_le_of_le hgt.le (by unfold a at h₁; linarith)
    rw [kernel_eq hp.ne' hm.ne']
    exact div_nonneg (mul_nonneg_of_nonpos_of_nonpos (by linarith [a_pos]) hc) hd.le

theorem scaledTail_differentiable : Differentiable ℝ scaledTail :=
  fun z => (scaledTail_hasDerivAt z).differentiableAt

theorem scaledTail_antitone_first : AntitoneOn scaledTail (Icc 0 (3 * a)) := by
  refine antitoneOn_of_deriv_nonpos (convex_Icc ..) scaledTail_continuous.continuousOn
    scaledTail_differentiable.differentiableOn fun z hz => ?_
  have hz' := interior_subset hz
  rw [(scaledTail_hasDerivAt z).deriv]
  exact neg_nonpos.mpr (kernel_nonneg_first hz'.1 hz'.2)

theorem scaledTail_deriv_eq {z : ℝ} (hz : a < z) :
    deriv scaledTail z = ((2 * a) / (z ^ 2 - a ^ 2)) * Real.cos z := by
  have hp : 0 < z + a := by linarith [a_pos]
  rw [(scaledTail_hasDerivAt z).deriv, kernel_eq hp.ne' (sub_pos.mpr hz).ne']
  ring

def grid : ℕ → ℝ
  | 0 => 0
  | n + 1 => ((n + 1 : ℕ) : ℝ) * Real.pi + a

@[simp] theorem grid_zero : grid 0 = 0 := rfl

theorem grid_succ (n : ℕ) : grid (n + 1) = (n + 1 : ℝ) * Real.pi + a := by
  simp [grid]

theorem grid_one : grid 1 = 3 * a := by
  simp [grid, a]
  ring

theorem grid_strictMono : StrictMono grid := by
  refine strictMono_nat_of_lt_succ ?_
  intro n
  cases n with
  | zero => rw [grid_zero, grid_one]; linarith [a_pos]
  | succ n =>
    rw [grid_succ, grid_succ, Nat.cast_add, Nat.cast_one]
    linarith [Real.pi_pos]

theorem grid_tendsto : Tendsto grid atTop atTop := by
  refine tendsto_atTop_atTop.mpr fun b => ?_
  obtain ⟨n, hn⟩ := exists_nat_gt (b / Real.pi)
  refine ⟨n + 1, fun m hm => ?_⟩
  apply le_trans _ (grid_strictMono.monotone hm)
  rw [grid_succ]
  have hm' := (div_lt_iff₀ Real.pi_pos).1 hn
  linarith [Real.pi_pos, a_pos]

theorem grid_deriv_sign (n : ℕ) {z : ℝ} (hz : z ∈ Icc (grid (n + 1)) (grid (n + 2))) :
    0 ≤ (-1 : ℝ) ^ (n + 2) * deriv scaledTail z := by
  let c : ℝ := ((n + 2 : ℕ) : ℝ) * Real.pi
  have hlo : grid (n + 1) = c - a := by
    have hc : c = ((n : ℝ) + 2) * Real.pi := by simp [c, Nat.cast_add]
    rw [grid_succ, hc]
    unfold a
    ring
  have hhi : grid (n + 2) = c + a := rfl
  have hza : a < z := by
    have h := hz.1
    rw [grid_succ] at h
    have hn : (0 : ℝ) ≤ n := Nat.cast_nonneg n
    nlinarith [Real.pi_pos, mul_nonneg hn Real.pi_pos.le]
  have hp : 0 < z + a := by linarith [a_pos]
  have hd : 0 < z ^ 2 - a ^ 2 := by
    rw [show z ^ 2 - a ^ 2 = (z + a) * (z - a) by ring]
    exact mul_pos hp (sub_pos.mpr hza)
  have hc : 0 ≤ Real.cos (z - c) := by
    apply Real.cos_nonneg_of_mem_Icc
    change -a ≤ z - c ∧ z - c ≤ a
    have hl : c - a ≤ z := hlo ▸ hz.1
    have hu : z ≤ c + a := hhi ▸ hz.2
    exact ⟨by linarith, by linarith⟩
  have hc' : Real.cos (z - c) = (-1 : ℝ) ^ (n + 2) * Real.cos z :=
    Real.cos_sub_nat_mul_pi z (n + 2)
  rw [scaledTail_deriv_eq hza, mul_left_comm, ← hc']
  exact mul_nonneg (div_nonneg (by linarith [a_pos]) hd.le) hc

theorem grid_oriented_antitone (n : ℕ) :
    AntitoneOn (fun t => (-1 : ℝ) ^ n * scaledTail t) (Icc (grid n) (grid (n + 1))) := by
  cases n with
  | zero =>
    simpa only [pow_zero, one_mul, grid_zero, Nat.zero_add, grid_one]
      using scaledTail_antitone_first
  | succ n =>
    have hdiff : Differentiable ℝ (fun z : ℝ => (-1 : ℝ) ^ (n + 1) * scaledTail z) :=
      fun z => ((scaledTail_hasDerivAt z).const_mul _).differentiableAt
    refine antitoneOn_of_deriv_nonpos (convex_Icc ..)
      (continuous_const.mul scaledTail_continuous).continuousOn
      hdiff.differentiableOn fun z hz => ?_
    let hz' : z ∈ Icc (grid (n + 1)) (grid (n + 2)) := interior_subset hz
    have hs := grid_deriv_sign n hz'
    have hderiv := ((scaledTail_hasDerivAt z).const_mul ((-1 : ℝ) ^ (n + 1))).deriv
    rw [hderiv]
    rw [(scaledTail_hasDerivAt z).deriv] at hs
    have hs' : 0 ≤ (-1 : ℝ) ^ (n + 1) * (-1) * -kernel z := by
      simpa only [show n + 2 = (n + 1) + 1 by omega, pow_succ] using hs
    linarith only [show (-1 : ℝ) ^ (n + 1) * (-1) * -kernel z =
        -((-1 : ℝ) ^ (n + 1) * -kernel z) by ring, hs']

theorem sineIntegral_neg (z : ℝ) : sineIntegral (-z) = -sineIntegral z := by
  have h := intervalIntegral.integral_comp_neg (f := Real.sinc) (a := (0 : ℝ)) (b := z)
  simp only [Real.sinc_neg, neg_zero] at h
  rw [intervalIntegral.integral_symm 0 (-z)] at h
  change sineIntegral z = -sineIntegral (-z) at h
  linarith only [h]

theorem primitive_zero : primitive 0 = -(2 * a) * sineIntegral a := by
  simp [primitive, sineIntegral_neg]
  ring

theorem integral_kernel_eq_sineIntegral {u v : ℝ} :
    (∫ z in u..v, kernel z) =
      (sineIntegral (v + a) + sineIntegral (v - a)) -
        (sineIntegral (u + a) + sineIntegral (u - a)) := by
  refine intervalIntegral.integral_eq_sub_of_hasDerivAt
    (f := fun z => sineIntegral (z + a) + sineIntegral (z - a))
    (fun z _ => ?_) (kernel_continuous.intervalIntegrable u v)
  have h₁ := (sineIntegral_hasDerivAt (z + a)).comp z ((hasDerivAt_id z).add_const a)
  have h₂ := (sineIntegral_hasDerivAt (z - a)).comp z ((hasDerivAt_id z).sub_const a)
  have h := h₁.add h₂
  simp only [mul_one] at h
  exact h

end MO484641


open Real Set Filter MeasureTheory
open scoped Topology Interval

namespace Tail484641

/-- A Dirichlet bound with the constant retained, for any positive decreasing smooth weight. -/
theorem cos_weight_bound {x y : ℝ} (hxy : x ≤ y) (w dw : ℝ → ℝ)
    (hw : ∀ t ∈ [[x,y]], HasDerivAt w (dw t) t)
    (hdw : ContinuousOn dw [[x,y]])
    (hp : ∀ t ∈ [[x,y]], 0 ≤ w t) (hd : ∀ t ∈ [[x,y]], dw t ≤ 0) :
    |∫ t in x..y, w t * cos t| ≤ 2 * w x := by
  have hb := intervalIntegral.integral_mul_deriv_eq_deriv_mul hw
    (fun t _ => Real.hasDerivAt_sin t) (hdw.intervalIntegrable) (continuous_cos.intervalIntegrable _ _)
  rw [hb]
  have hmass : (∫ t in x..y, -dw t) = w x - w y := by
    rw [intervalIntegral.integral_neg, intervalIntegral.integral_eq_sub_of_hasDerivAt hw hdw.intervalIntegrable]
    ring
  have hosc : |∫ t in x..y, dw t * sin t| ≤ w x - w y := by
    rw [← hmass]
    apply (intervalIntegral.abs_integral_le_integral_abs hxy).trans
    apply intervalIntegral.integral_mono_on hxy
    · exact (hdw.mul continuous_sin.continuousOn).abs.intervalIntegrable
    · exact hdw.neg.intervalIntegrable
    · intro t ht
      have h := hd t (by simpa [uIcc_of_le hxy] using ht)
      rw [abs_mul, abs_of_nonpos h]
      exact mul_le_of_le_one_right (by linarith) (abs_sin_le_one t)
  have bound (t) (ht : t ∈ [[x,y]]) : |w t * sin t| ≤ w t := by
    rw [abs_mul, abs_of_nonneg (hp t ht)]
    exact mul_le_of_le_one_right (hp t ht) (abs_sin_le_one t)
  calc
    _ ≤ |w y * sin y - w x * sin x| + |∫ t in x..y, dw t * sin t| := abs_sub _ _
    _ ≤ |w y * sin y| + |w x * sin x| + |∫ t in x..y, dw t * sin t| := by gcongr; exact abs_sub _ _
    _ ≤ 2 * w x := by linarith [bound x (left_mem_uIcc), bound y (right_mem_uIcc)]

noncomputable def weight (a t : ℝ) : ℝ := 2 * a / (t ^ 2 - a ^ 2)
noncomputable def slope (a t : ℝ) : ℝ := -(4 * a * t) / (t ^ 2 - a ^ 2)^2

theorem finite_tail {a x y : ℝ} (ha : 0 < a) (hx : 2*a ≤ x) (hxy : x ≤ y) :
    |∫ t in x..y, weight a t * cos t| ≤ (16 * a / 3) / x ^ 2 := by
  have pos {t : ℝ} (ht : t ∈ [[x,y]]) : 0 < t ^ 2 - a ^ 2 := by
    rw [uIcc_of_le hxy] at ht
    nlinarith [mul_pos (show 0 < t-a by linarith [ht.1]) (show 0 < t+a by linarith [ht.1])]
  have h := cos_weight_bound hxy (weight a) (slope a)
    (fun t ht => by
      unfold weight slope
      convert! (hasDerivAt_const t (2*a)).div
        (((hasDerivAt_id t).pow 2).sub_const (a^2)) (pos ht).ne' using 1 <;> simp <;> ring)
    (by unfold slope; fun_prop (disch := intro t ht; exact (pow_ne_zero _ (pos ht).ne')))
    (fun t ht => div_nonneg (by linarith) (pos ht).le)
    (fun t ht => by
      have hxt := (uIcc_of_le hxy ▸ ht).1
      unfold slope
      exact div_nonpos_of_nonpos_of_nonneg (by nlinarith [mul_pos ha (show 0 < t by linarith)]) (sq_nonneg _))
  apply h.trans
  have hpos := pos (left_mem_uIcc : x ∈ [[x,y]])
  have hxpos : 0 < x := by linarith
  unfold weight
  field_simp
  nlinarith [mul_nonneg ha.le (mul_nonneg (show 0 ≤ x-2*a by linarith) (show 0 ≤ x+2*a by linarith))]

end Tail484641

namespace Tail484641

noncomputable def kernel (t : ℝ) : ℝ := sinc (t + π/2) + sinc (t - π/2)

lemma kernel_eq {t : ℝ} (ht : π ≤ t) : kernel t = -(weight (π/2) t * cos t) := by
  unfold kernel weight
  rw [sinc_of_ne_zero (by linarith [pi_pos] : t + π/2 ≠ 0),
    sinc_of_ne_zero (by linarith [pi_pos] : t - π/2 ≠ 0),
    sin_add, sin_sub, sin_pi_div_two, cos_pi_div_two]
  have h : t^2 - (π/2)^2 = (t-π/2)*(t+π/2) := by ring
  rw [h]
  have h1 : t - π/2 ≠ 0 := by linarith [pi_pos]
  have h2 : t + π/2 ≠ 0 := by linarith [pi_pos]
  simp only [mul_zero, zero_add, mul_one, zero_sub]
  generalize π/2 = a at h1 h2 ⊢
  field_simp [h1,h2] <;> ring

lemma compare_inv_sq {a t : ℝ} (ha : 0 < a) (ht : 2*a ≤ t) :
    weight a t ≤ (8*a/3) / t^2 := by
  have h : 0 < t^2-a^2 := by
    nlinarith [mul_pos (show 0<t-a by linarith) (show 0<t+a by linarith)]
  have ht' : 0 < t := by linarith
  unfold weight
  field_simp
  nlinarith [mul_nonneg ha.le (mul_nonneg (show 0 ≤ t-2*a by linarith)
    (show 0 ≤ t+2*a by linarith))]

lemma integrable_inv_sq (x C : ℝ) (hx : 0 < x) :
    IntegrableOn (fun t : ℝ => C / t^2) (Ioi x) := by
  have h := (integrableOn_Ioi_rpow_of_lt (by norm_num : (-2 : ℝ) < -1) hx).const_mul C
  apply h.congr
  filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
  simp [rpow_neg (show 0 ≤ t from (hx.trans ht).le), Real.rpow_two, div_eq_mul_inv]

lemma integral_inv_sq (x C : ℝ) (hx : 0 < x) :
    (∫ t in Ioi x, C / t^2) = C / x := by
  have h : (∫ t in Ioi x, C / t^2) = ∫ t in Ioi x, C * t^(-2:ℝ) := by
    refine setIntegral_congr_fun measurableSet_Ioi (fun t ht => ?_)
    simp [rpow_neg (show 0 ≤ t from (hx.trans ht).le), Real.rpow_two, div_eq_mul_inv]
  rw [h, integral_const_mul, integral_Ioi_rpow_of_lt (by norm_num : (-2:ℝ)< -1) hx]
  norm_num [rpow_neg hx.le, div_eq_mul_inv]

lemma kernel_integrable_tail {x : ℝ} (hx : π ≤ x) : IntegrableOn kernel (Ioi x) := by
  refine (integrable_inv_sq x (8*(π/2)/3) (pi_pos.trans_le hx)).mono' ?_ ?_
  · exact (by unfold kernel; fun_prop : Continuous kernel).aestronglyMeasurable
  · filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
    have h := hx.trans ht.le
    have hw : 0 ≤ weight (π / 2) t := by
        unfold weight
        have := mul_pos (show 0<t-π/2 by linarith [pi_pos]) (show 0<t+π/2 by linarith [pi_pos])
        apply div_nonneg (by linarith [pi_pos]); nlinarith
    rw [Real.norm_eq_abs, kernel_eq h, abs_neg, abs_mul, abs_of_nonneg hw]
    exact (mul_le_of_le_one_right hw (abs_cos_le_one _)).trans
      (compare_inv_sq (by linarith [pi_pos]) (by linarith))

theorem tail_bound {x : ℝ} (hx : π ≤ x) :
    |∫ t in Ioi x, kernel t| ≤ (8*π/3) / x^2 := by
  have limit := (intervalIntegral_tendsto_integral_Ioi x (kernel_integrable_tail hx)
    (tendsto_id : Tendsto (fun y : ℝ => y) atTop atTop)).abs
  apply le_of_tendsto limit
  filter_upwards [eventually_ge_atTop x] with y hy
  have eq : (∫ t in x..y, kernel t) = -(∫ t in x..y, weight (π/2) t * cos t) := by
    rw [← intervalIntegral.integral_neg]
    exact intervalIntegral.integral_congr (fun t ht => kernel_eq (hx.trans ((uIcc_of_le hy ▸ ht).1)))
  change |∫ t in x..y, kernel t| ≤ _
  rw [eq, abs_neg]
  convert! finite_tail (half_pos pi_pos) (by linarith : 2*(π/2)≤x) hy using 1 <;> ring

end Tail484641

open MeasureTheory Set
open scoped Interval

namespace MO484641.Grid

private theorem antitone_split (F : ℝ → ℝ) {u v : ℝ} (huv : u ≤ v)
    (hF : ContinuousOn F (Icc u v)) (hanti : AntitoneOn F (Icc u v)) :
    ∃ c ∈ Icc u v,
      (∀ x ∈ Ioc u c, 0 ≤ F x) ∧ (∀ x ∈ Ioc c v, F x ≤ 0) := by
  have hu : u ∈ Icc u v := ⟨le_rfl, huv⟩
  have hv : v ∈ Icc u v := ⟨huv, le_rfl⟩
  by_cases hleft : F u ≤ 0
  · refine ⟨u, hu, ?_, ?_⟩
    · intro x hx
      exact ((not_lt_of_ge hx.2) hx.1).elim
    · intro x hx
      exact (hanti hu ⟨hx.1.le, hx.2⟩ hx.1.le).trans hleft
  by_cases hright : 0 ≤ F v
  · refine ⟨v, hv, ?_, ?_⟩
    · intro x hx
      exact hright.trans (hanti ⟨hx.1.le, hx.2⟩ hv hx.2)
    · intro x hx
      exact ((not_lt_of_ge hx.2) hx.1).elim
  obtain ⟨c, hc, hzero⟩ := intermediate_value_Icc' huv hF
    (show (0 : ℝ) ∈ Icc (F v) (F u) from ⟨le_of_lt (lt_of_not_ge hright), le_of_lt (lt_of_not_ge hleft)⟩)
  refine ⟨c, hc, ?_, ?_⟩
  · intro x hx
    rw [← hzero]
    exact hanti ⟨hx.1.le, hx.2.trans hc.2⟩ hc hx.2
  · intro x hx
    rw [← hzero]
    exact hanti hc ⟨hc.1.trans hx.1.le, hx.2⟩ hx.1.le

/-- The primitive of an antitone integrand reaches its maximum where the sign switches. -/
theorem antitone_absIntegral_attained (F J : ℝ → ℝ) {u v : ℝ} (huv : u ≤ v)
    (hF : ContinuousOn F (Icc u v)) (hanti : AntitoneOn F (Icc u v))
    (hprimitive : ∀ a ∈ Icc u v, ∀ b ∈ Icc u v, a ≤ b →
      (∫ x in a..b, F x) = J b - J a) :
    ∃ c ∈ Icc u v, (∀ x ∈ Icc u v, J x ≤ J c) ∧
      (∫ x in u..v, |F x|) = 2 * J c - J u - J v := by
  obtain ⟨c, hc, hleft, hright⟩ := antitone_split F huv hF hanti
  refine ⟨c, hc, ?_, ?_⟩
  · intro x hx
    rcases le_total x c with hxc | hcx
    · have hnonneg : 0 ≤ ∫ t in Ioc x c, F t := setIntegral_nonneg measurableSet_Ioc
        (fun t ht => hleft t ⟨hx.1.trans_lt ht.1, ht.2⟩)
      rw [← intervalIntegral.integral_of_le hxc, hprimitive x hx c hc hxc] at hnonneg
      exact sub_nonneg.mp hnonneg
    · have hnonneg : 0 ≤ ∫ t in Ioc c x, -F t := setIntegral_nonneg measurableSet_Ioc
        (fun t ht => neg_nonneg.mpr (hright t ⟨ht.1, ht.2.trans hx.2⟩))
      rw [← intervalIntegral.integral_of_le hcx, intervalIntegral.integral_neg,
        hprimitive c hc x hx hcx] at hnonneg
      linarith
  · have hu : u ∈ Icc u v := ⟨le_rfl, huv⟩
    have hv : v ∈ Icc u v := ⟨huv, le_rfl⟩
    have hIntLeft : IntervalIntegrable (fun t => |F t|) volume u c := by
      apply ContinuousOn.intervalIntegrable
      rw [uIcc_of_le hc.1]
      exact hF.abs.mono (fun _ ht => ⟨ht.1, ht.2.trans hc.2⟩)
    have hIntRight : IntervalIntegrable (fun t => |F t|) volume c v := by
      apply ContinuousOn.intervalIntegrable
      rw [uIcc_of_le hc.2]
      exact hF.abs.mono (fun _ ht => ⟨hc.1.trans ht.1, ht.2⟩)
    have hAbsLeft : (∫ t in u..c, |F t|) = ∫ t in u..c, F t := by
      rw [intervalIntegral.integral_of_le hc.1, intervalIntegral.integral_of_le hc.1]
      exact setIntegral_congr_fun measurableSet_Ioc (fun t ht => abs_of_nonneg (hleft t ht))
    have hAbsRight : (∫ t in c..v, |F t|) = ∫ t in c..v, -F t := by
      rw [intervalIntegral.integral_of_le hc.2, intervalIntegral.integral_of_le hc.2]
      exact setIntegral_congr_fun measurableSet_Ioc (fun t ht => abs_of_nonpos (hright t ht))
    rw [← intervalIntegral.integral_add_adjacent_intervals hIntLeft hIntRight,
      hAbsLeft, hAbsRight, intervalIntegral.integral_neg,
      hprimitive u hu c hc hc.1, hprimitive c hc v hv hc.2]
    ring

/-- The absolute integral of an antitone function in terms of its primitive. -/
theorem antitone_absIntegral_eq_sup (F J : ℝ → ℝ) {u v : ℝ} (huv : u ≤ v)
    (hF : ContinuousOn F (Icc u v)) (hanti : AntitoneOn F (Icc u v))
    (hprimitive : ∀ a ∈ Icc u v, ∀ b ∈ Icc u v, a ≤ b →
      (∫ x in a..b, F x) = J b - J a) :
    (∫ x in u..v, |F x|) = 2 * sSup (J '' Icc u v) - J u - J v := by
  obtain ⟨c, hc, hc_max, heq⟩ := antitone_absIntegral_attained F J huv hF hanti hprimitive
  have hGreatest : IsGreatest (J '' Icc u v) (J c) :=
    ⟨⟨c, hc, rfl⟩, fun _ ⟨x, hx, he⟩ => he ▸ hc_max x hx⟩
  rw [hGreatest.csSup_eq]
  exact heq

/-- The absolute integral of a monotone function in terms of its primitive. -/
theorem monotone_absIntegral_eq_inf (F J : ℝ → ℝ) {u v : ℝ} (huv : u ≤ v)
    (hF : ContinuousOn F (Icc u v)) (hmono : MonotoneOn F (Icc u v))
    (hprimitive : ∀ a ∈ Icc u v, ∀ b ∈ Icc u v, a ≤ b →
      (∫ x in a..b, F x) = J b - J a) :
    (∫ x in u..v, |F x|) = J u + J v - 2 * sInf (J '' Icc u v) := by
  have hneg : ∀ a ∈ Icc u v, ∀ b ∈ Icc u v, a ≤ b →
      (∫ x in a..b, -F x) = -J b - -J a := by
    intro a ha b hb hab
    rw [intervalIntegral.integral_neg, hprimitive a ha b hb hab]
    ring
  obtain ⟨c, hc, hc_max, heq⟩ :=
    antitone_absIntegral_attained (fun x => -F x) (fun x => -J x) huv hF.neg hmono.neg hneg
  have hLeast : IsLeast (J '' Icc u v) (J c) := by
    refine ⟨⟨c, hc, rfl⟩, ?_⟩
    rintro _ ⟨x, hx, rfl⟩
    exact neg_le_neg_iff.mp (hc_max x hx)
  rw [hLeast.csInf_eq]
  simp only [abs_neg] at heq
  calc
    _ = 2 * (-J c) - (-J u) - (-J v) := heq
    _ = _ := by ring

end MO484641.Grid

open Real Set Filter MeasureTheory
open scoped Interval Topology

namespace MO484641

def clippedTail (X z : ℝ) : ℝ := ∫ t in z..X, kernel t

/-- This finite primitive uses only bounded signed integrals. -/
def clippedPrimitive (X z : ℝ) : ℝ :=
  z * clippedTail X z + a * (sineIntegral (z-a) - sineIntegral (z+a))

theorem clippedTail_eq (X z : ℝ) : clippedTail X z = scaledTail z - scaledTail X := by
  exact (intervalIntegral.integral_Ioi_sub_Ioi' (kernel_integrable_Ioi z)
    (kernel_integrable_Ioi X)).symm

theorem clippedPrimitive_eq (X z : ℝ) : clippedPrimitive X z = primitive z - z * scaledTail X := by
  unfold clippedPrimitive primitive
  rw [clippedTail_eq]; ring

theorem integral_clipped (X u v : ℝ) :
    (∫ t in u..v, clippedTail X t) = clippedPrimitive X v - clippedPrimitive X u := by
  simp_rw [clippedTail_eq, clippedPrimitive_eq]
  rw [intervalIntegral.integral_sub (scaledTail_continuous.intervalIntegrable u v)
    (intervalIntegrable_const), integral_scaledTail_eq_sub, intervalIntegral.integral_const]
  simp only [smul_eq_mul]; ring

theorem scaled_norm_bound {x : ℝ} (hx : π ≤ x) :
    |scaledTail x| ≤ (8*π/3)/x^2 := Tail484641.tail_bound hx

theorem scaled_abs_int {x : ℝ} (hx : π ≤ x) : IntegrableOn (fun t => |scaledTail t|) (Ioi x) := by
  refine (Tail484641.integrable_inv_sq x (8*π/3) (pi_pos.trans_le hx)).mono'
    scaledTail_continuous.abs.aestronglyMeasurable ?_
  filter_upwards [ae_restrict_mem (μ := volume) measurableSet_Ioi] with t ht
  simpa only [Real.norm_eq_abs, abs_abs] using scaled_norm_bound (hx.trans ht.le)

theorem global_abs_int : IntegrableOn (fun t => |scaledTail t|) (Ioi 0) := by
  rw [← Ioc_union_Ioi_eq_Ioi pi_pos.le]
  exact (scaledTail_continuous.abs.intervalIntegrable 0 π).1.union (scaled_abs_int le_rfl)

theorem outer_tail_bound {X : ℝ} (hX : π ≤ X) :
    |(∫ t in Ioi X, |scaledTail t|)| ≤ (8*π/3)/X := by
  have hx := pi_pos.trans_le hX
  rw [abs_of_nonneg (integral_nonneg (fun _ => abs_nonneg _)),
    ← Tail484641.integral_inv_sq X (8*π/3) hx]
  apply setIntegral_mono_on (scaled_abs_int hX) (Tail484641.integrable_inv_sq X _ hx) measurableSet_Ioi
  intro t ht
  exact scaled_norm_bound (hX.trans ht.le)

theorem truncation {X : ℝ} (hX : π ≤ X) :
    |(∫ t in Ioi (0 : ℝ), |originalTail t|) -
       (2*π)⁻¹ * (∫ t in (0 : ℝ)..X, |clippedTail X t|)| ≤ 8/(3*X) := by
  have hx := pi_pos.trans_le hX
  have hF := scaledTail_continuous.abs.intervalIntegrable (μ := volume) 0 X
  have hc : Continuous (fun z => clippedTail X z) := by
    simp_rw [clippedTail_eq]; exact scaledTail_continuous.sub continuous_const
  have hmissing : (∫ t in (0:ℝ)..X, |scaledTail t|) + (∫ t in Ioi X, |scaledTail t|) =
      ∫ t in Ioi (0:ℝ), |scaledTail t| :=
    intervalIntegral.integral_interval_add_Ioi global_abs_int (scaled_abs_int hX)
  have err : |(∫ t in (0:ℝ)..X, |scaledTail t|) - (∫ t in (0:ℝ)..X, |clippedTail X t|)| ≤
      |scaledTail X| * X := by
    rw [← intervalIntegral.integral_sub hF (hc.abs.intervalIntegrable 0 X)]
    simpa [Real.norm_eq_abs, abs_of_nonneg hx.le, sub_zero] using
      (intervalIntegral.norm_integral_le_of_norm_le_const (a := (0:ℝ)) (b := X)
        (f := fun t => |scaledTail t| - |clippedTail X t|) (C := |scaledTail X|) (fun t _ => by
          rw [Real.norm_eq_abs, clippedTail_eq]
          simpa using (abs_abs_sub_abs_le_abs_sub (scaledTail t) (scaledTail t-scaledTail X))))
  have err' : |scaledTail X| * X ≤ (8*π/3)/X := by
    convert! mul_le_mul_of_nonneg_right (scaled_norm_bound hX) hx.le using 1
    field_simp
  rw [objective_eq_scaled, ← mul_sub, abs_mul, abs_of_pos (by positivity : 0 < (2*π)⁻¹), ← hmissing]
  have hparts := abs_add_le ((∫ t in (0:ℝ)..X, |scaledTail t|) -
      ∫ t in (0:ℝ)..X, |clippedTail X t|) (∫ t in Ioi X, |scaledTail t|)
  rw [show (∫ t in (0:ℝ)..X, |scaledTail t|)+(∫ t in Ioi X, |scaledTail t|)-
      (∫ t in (0:ℝ)..X, |clippedTail X t|) =
      ((∫ t in (0:ℝ)..X, |scaledTail t|)-(∫ t in (0:ℝ)..X, |clippedTail X t|))+
      (∫ t in Ioi X, |scaledTail t|) by ring]
  calc
    _ ≤ (2*π)⁻¹ * ((8*π/3)/X + (8*π/3)/X) :=
      mul_le_mul_of_nonneg_left (hparts.trans (add_le_add (err.trans err') (outer_tail_bound hX))) (by positivity)
    _ = _ := by field_simp; ring

end MO484641

open Set Filter MeasureTheory
open scoped Interval Topology BigOperators


namespace MO484641

def finitePrimitive (X z : ℝ) : ℝ :=
  z * ((sineIntegral (X + a) - sineIntegral (z + a)) +
    (sineIntegral (X - a) - sineIntegral (z - a))) +
    a * (sineIntegral (z - a) - sineIntegral (z + a))

theorem finitePrimitive_eq (X z : ℝ) : finitePrimitive X z = clippedPrimitive X z := by
  unfold finitePrimitive clippedPrimitive clippedTail
  rw [integral_kernel_eq_sineIntegral]
  ring

def orientedPrimitive (X : ℝ) (n : ℕ) (z : ℝ) : ℝ :=
  (-1 : ℝ) ^ n * finitePrimitive X z

def cellValue (X : ℝ) (n : ℕ) : ℝ :=
  2 * sSup (orientedPrimitive X n '' Icc (grid n) (grid (n + 1))) -
    orientedPrimitive X n (grid n) - orientedPrimitive X n (grid (n + 1))

def finiteApprox (N : ℕ) : ℝ :=
  (2 * Real.pi)⁻¹ * ∑ n ∈ Finset.range N, cellValue (grid N) n

theorem clippedTail_continuous (X : ℝ) : Continuous (clippedTail X) := by
  change Continuous (fun z => clippedTail X z)
  simp_rw [clippedTail_eq]
  exact scaledTail_continuous.sub continuous_const

theorem cellValue_eq (X : ℝ) (n : ℕ) :
    (∫ t in grid n..grid (n + 1), |clippedTail X t|) = cellValue X n := by
  let F : ℝ → ℝ := fun t => (-1 : ℝ) ^ n * clippedTail X t
  have hF : Continuous F := continuous_const.mul (clippedTail_continuous X)
  have hanti : AntitoneOn F (Icc (grid n) (grid (n + 1))) := by
    intro x hx y hy hxy
    dsimp [F]
    simp only [clippedTail_eq, mul_sub]
    exact sub_le_sub_right (grid_oriented_antitone n hx hy hxy) _
  have hprim (u v : ℝ) :
      (∫ t in u..v, F t) = orientedPrimitive X n v - orientedPrimitive X n u := by
    dsimp [F, orientedPrimitive]
    rw [intervalIntegral.integral_const_mul, integral_clipped, finitePrimitive_eq,
      finitePrimitive_eq, mul_sub]
  have h := Grid.antitone_absIntegral_eq_sup F (orientedPrimitive X n)
    (grid_strictMono.monotone (Nat.le_succ n)) hF.continuousOn hanti
    (fun u _ v _ _ => hprim u v)
  simpa only [F, abs_mul, abs_pow, abs_neg, abs_one, one_pow, one_mul, cellValue] using h

theorem finiteApprox_eq (N : ℕ) :
    finiteApprox N =
      (2 * Real.pi)⁻¹ * (∫ t in (0 : ℝ)..grid N, |clippedTail (grid N) t|) := by
  simp_rw [finiteApprox, ← cellValue_eq]
  congr 1
  simpa only [grid_zero] using
    (intervalIntegral.sum_integral_adjacent_intervals
      (a := grid) (n := N) (f := fun t => |clippedTail (grid N) t|)
      (fun k _ => (clippedTail_continuous (grid N)).abs.intervalIntegrable _ _))

theorem main_bound (N : ℕ) (hN : 0 < N) :
    |(∫ t in Ioi (0 : ℝ), |originalTail t|) - finiteApprox N| ≤ 8 / (3 * grid N) := by
  have hgrid : Real.pi ≤ grid N := by
    rw [show Real.pi = 2 * a by unfold a; ring]
    exact (by linarith [a_pos] : 2 * a ≤ 3 * a) |>.trans
      (grid_one ▸ grid_strictMono.monotone hN)
  rw [finiteApprox_eq]
  exact truncation hgrid

theorem main_tendsto :
    Tendsto finiteApprox atTop (𝓝 (∫ t in Ioi (0 : ℝ), |originalTail t|)) := by
  have hlim : Tendsto (fun n : ℕ => (8 : ℝ) / (3 * grid n)) atTop (𝓝 0) := by
    have hinv : Tendsto (fun n : ℕ => (grid n)⁻¹) atTop (𝓝 0) :=
      tendsto_inv_atTop_zero.comp grid_tendsto
    convert (hinv.const_mul ((8 : ℝ) / 3)) using 1
    · funext n
      simp only [div_eq_mul_inv, mul_inv_rev]
      ring
    · rw [mul_zero]
  apply tendsto_iff_dist_tendsto_zero.2
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hlim
    (Eventually.of_forall (fun _ => dist_nonneg)) ?_
  filter_upwards [eventually_ge_atTop (1 : ℕ)] with n hn
  rw [dist_comm, Real.dist_eq]
  exact main_bound n hn

end MO484641


open Set MeasureTheory
open scoped Interval


namespace MO484641

def meshPoint (l r : ℝ) (N i : ℕ) : ℝ :=
  l + (i : ℝ) * ((r - l) / (N : ℝ))

def meshMax (f : ℝ → ℝ) (l r : ℝ) (N : ℕ) : ℝ :=
  (Finset.range (N + 1)).sup' ⟨0, Finset.mem_range.2 (Nat.zero_lt_succ N)⟩
    (fun i => f (meshPoint l r N i))

theorem meshPoint_mem {l r : ℝ} (hlr : l ≤ r) {N i : ℕ} (hN : 0 < N) (hi : i ≤ N) :
    meshPoint l r N i ∈ Icc l r := by
  have hN' : 0 < (N : ℝ) := Nat.cast_pos.2 hN
  have hδ : 0 ≤ (r - l) / (N : ℝ) := div_nonneg (sub_nonneg.2 hlr) hN'.le
  have hi' : (i : ℝ) ≤ N := Nat.cast_le.2 hi
  have hbase : (N : ℝ) * ((r - l) / (N : ℝ)) = r - l := by field_simp
  refine ⟨le_add_of_nonneg_right (mul_nonneg (Nat.cast_nonneg i) hδ), ?_⟩
  change l + (i : ℝ) * ((r - l) / (N : ℝ)) ≤ r
  linarith only [mul_le_mul_of_nonneg_right hi' hδ, hbase]

theorem exists_meshPoint_left {l r x : ℝ} (hx : x ∈ Icc l r) {N : ℕ} (hN : 0 < N) :
    ∃ i ≤ N, 0 ≤ x - meshPoint l r N i ∧
      x - meshPoint l r N i ≤ (r - l) / (N : ℝ) := by
  rcases eq_or_lt_of_le (hx.1.trans hx.2) with rfl | hlr
  · have hxl := le_antisymm hx.2 hx.1
    subst x
    exact ⟨0, Nat.zero_le N, by simp [meshPoint]⟩
  · let δ : ℝ := (r - l) / (N : ℝ)
    have hN' : 0 < (N : ℝ) := Nat.cast_pos.2 hN
    have hδ : 0 < δ := div_pos (sub_pos.2 hlr) hN'
    let q : ℝ := (x - l) / δ
    have hq₀ : 0 ≤ q := div_nonneg (sub_nonneg.2 hx.1) hδ.le
    have hbase : (N : ℝ) * δ = r - l := by dsimp [δ]; field_simp
    have hq₁ : q ≤ N := (div_le_iff₀ hδ).2 (by linarith [hx.2])
    let i : ℕ := ⌊q⌋₊
    have hi : i ≤ N := by simpa [i] using Nat.floor_le_floor hq₁
    have hlo := (le_div_iff₀ hδ).1 (Nat.floor_le hq₀)
    have hhi := (div_lt_iff₀ hδ).1 (Nat.lt_floor_add_one q)
    change (i : ℝ) * δ ≤ x - l at hlo
    change x - l < ((i : ℝ) + 1) * δ at hhi
    refine ⟨i, hi, ?_, ?_⟩
    · change 0 ≤ x - (l + (i : ℝ) * δ)
      linarith only [hlo]
    · change x - (l + (i : ℝ) * δ) ≤ δ
      linarith only [hhi]

theorem meshMax_error {f : ℝ → ℝ} {l r C x : ℝ} {N : ℕ} (hN : 0 < N)
    (hC : 0 ≤ C) (hx : x ∈ Icc l r) (hmax : ∀ y ∈ Icc l r, f y ≤ f x)
    (hLip : ∀ y ∈ Icc l r, ∀ z ∈ Icc l r, |f y - f z| ≤ C * |y - z|) :
    meshMax f l r N ≤ f x ∧ f x ≤ meshMax f l r N + C * ((r - l) / (N : ℝ)) := by
  have hlr : l ≤ r := hx.1.trans hx.2
  obtain ⟨i, hi, hix, hnear⟩ := exists_meshPoint_left hx hN
  have him : i ∈ Finset.range (N + 1) := Finset.mem_range.2 (Nat.lt_succ_of_le hi)
  constructor
  · unfold meshMax
    exact (Finset.sup'_le_iff _ _).2 fun j hj =>
      hmax _ (meshPoint_mem hlr hN (Nat.le_of_lt_succ (Finset.mem_range.1 hj)))
  · have hval : f (meshPoint l r N i) ≤ meshMax f l r N := by
      unfold meshMax
      exact Finset.le_sup' (fun j => f (meshPoint l r N j)) him
    have hLip' := hLip x hx (meshPoint l r N i) (meshPoint_mem hlr hN hi)
    rw [abs_of_nonneg hix] at hLip'
    linarith only [hval, (abs_le.1 hLip').2, mul_le_mul_of_nonneg_left hnear hC]

def truncatedPrimitive (X z : ℝ) : ℝ :=
  primitive z - z * scaledTail X

theorem truncatedPrimitive_hasDerivAt (X z : ℝ) :
    HasDerivAt (truncatedPrimitive X) (∫ t in z..X, kernel t) z := by
  have hd := (primitive_hasDerivAt z).sub ((hasDerivAt_id z).mul_const (scaledTail X))
  simp only [one_mul] at hd
  rw [← intervalIntegral.integral_Ioi_sub_Ioi' (kernel_integrable_Ioi z) (kernel_integrable_Ioi X)]
  exact hd

theorem abs_kernel_le_two (z : ℝ) : |kernel z| ≤ 2 := by
  unfold kernel
  have h := add_le_add (Real.abs_sinc_le_one (z + a)) (Real.abs_sinc_le_one (z - a))
  exact (abs_add_le ..).trans (by norm_num at h ⊢; exact h)

theorem truncatedTail_bound {X z : ℝ} (hz : z ∈ Icc 0 X) :
    |∫ t in z..X, kernel t| ≤ 2 * X := by
  have h := intervalIntegral.norm_integral_le_of_norm_le_const
    (a := z) (b := X) (C := 2) (f := kernel) fun t _ => by
      simpa only [Real.norm_eq_abs] using abs_kernel_le_two t
  rw [Real.norm_eq_abs, abs_of_nonneg (sub_nonneg.2 hz.2)] at h
  linarith only [h, hz.1]

theorem truncatedPrimitive_lipschitz {X u v : ℝ} (hu : u ∈ Icc 0 X) (hv : v ∈ Icc 0 X) :
    |truncatedPrimitive X v - truncatedPrimitive X u| ≤ (2 * X) * |v - u| := by
  have hc : Continuous (fun z => ∫ t in z..X, kernel t) := by
    have he : (fun z => ∫ t in z..X, kernel t) = fun z => scaledTail z - scaledTail X := by
      funext z
      exact (intervalIntegral.integral_Ioi_sub_Ioi' (kernel_integrable_Ioi z)
        (kernel_integrable_Ioi X)).symm
    rw [he]
    exact scaledTail_continuous.sub continuous_const
  rw [← intervalIntegral.integral_eq_sub_of_hasDerivAt
    (fun z _ => truncatedPrimitive_hasDerivAt X z) (hc.intervalIntegrable u v)]
  simpa only [Real.norm_eq_abs] using
    (intervalIntegral.norm_integral_le_of_norm_le_const (a := u) (b := v) (C := 2 * X)
      (f := fun z => ∫ t in z..X, kernel t) fun z hz => by
        rw [Real.norm_eq_abs]
        exact truncatedTail_bound (uIcc_subset_Icc hu hv (uIoc_subset_uIcc hz)))

end MO484641


open Set Filter MeasureTheory
open scoped Topology BigOperators

namespace MO484641

def sampledCell (X : ℝ) (n m : ℕ) : ℝ :=
  2 * meshMax (orientedPrimitive X n) (grid n) (grid (n+1)) m -
    orientedPrimitive X n (grid n) - orientedPrimitive X n (grid (n+1))

def sampledApprox (N m : ℕ) : ℝ :=
  (2 * Real.pi)⁻¹ * ∑ n ∈ Finset.range N, sampledCell (grid N) n m

private theorem finite_eq_truncated (X z : ℝ) : finitePrimitive X z = truncatedPrimitive X z := by
  rw [finitePrimitive_eq, clippedPrimitive_eq]
  rfl

private theorem sampledCell_gap (N n m : ℕ) (hn : n < N) (hm : 0 < m) :
    0 ≤ cellValue (grid N) n - sampledCell (grid N) n m ∧
    cellValue (grid N) n - sampledCell (grid N) n m ≤
      (4 * grid N / m) * (grid (n+1) - grid n) := by
  let X := grid N
  let J := orientedPrimitive X n
  have hx0 : 0 ≤ X := grid_zero ▸ grid_strictMono.monotone (Nat.zero_le N)
  have hmono := grid_strictMono.monotone (Nat.le_succ n)
  have hsub : Icc (grid n) (grid (n+1)) ⊆ Icc 0 X :=
    Icc_subset_Icc (grid_zero ▸ grid_strictMono.monotone (Nat.zero_le n))
      (grid_strictMono.monotone hn)
  have hJ : Continuous J := by
    change Continuous (fun z => (-1:ℝ)^n * finitePrimitive X z)
    simp_rw [finite_eq_truncated]
    exact continuous_const.mul (continuous_iff_continuousAt.mpr fun z =>
      (truncatedPrimitive_hasDerivAt X z).continuousAt)
  obtain ⟨c,hc,hmax⟩ := isCompact_Icc.exists_isMaxOn (nonempty_Icc.mpr hmono) hJ.continuousOn
  have hs : sSup (J '' Icc (grid n) (grid (n+1))) = J c := by
    apply IsGreatest.csSup_eq
    refine ⟨mem_image_of_mem J hc, ?_⟩
    rintro _ ⟨z,hz,rfl⟩
    exact hmax hz
  have h := meshMax_error (f := J) hm (by positivity : 0 ≤ 2*X) hc
      (fun y hy => hmax hy) (by
        intro y hy z hz
        change |(-1:ℝ)^n * finitePrimitive X y - (-1:ℝ)^n * finitePrimitive X z| ≤ _
        rw [← mul_sub, abs_mul, abs_pow, abs_neg, abs_one, one_pow, one_mul,
          finite_eq_truncated, finite_eq_truncated]
        exact truncatedPrimitive_lipschitz (hsub hz) (hsub hy))
  unfold cellValue sampledCell
  change 0 ≤ 2*sSup (J '' _) - _ - _ - (2*meshMax J _ _ _ - _ - _) ∧
    2*sSup (J '' _) - _ - _ - (2*meshMax J _ _ _ - _ - _) ≤ _
  rw [hs]
  constructor
  · linarith only [h.1]
  · calc _ ≤ 2 * (2 * X * ((grid (n+1) - grid n) / (m:ℝ))) := by linarith only [h.2]
         _ = _ := by dsimp [X]; ring

private theorem width_sum (N : ℕ) :
    ∑ n ∈ Finset.range N, (grid (n+1)-grid n) = grid N := by
  induction N with
  | zero => simp
  | succ n ih => rw [Finset.sum_range_succ, ih]; ring

private theorem sum_gap (N m : ℕ) (hm : 0 < m) :
    |finiteApprox N - sampledApprox N m| ≤ 2 * grid N ^ 2 / (Real.pi * m) := by
  let d := fun n => cellValue (grid N) n - sampledCell (grid N) n m
  have hpos : 0 ≤ ∑ n ∈ Finset.range N, d n := Finset.sum_nonneg fun n hn =>
    (sampledCell_gap _ _ _ (Finset.mem_range.mp hn) hm).1
  have hle : ∑ n ∈ Finset.range N, d n ≤ (4 * grid N / m) * grid N := by
    calc _ ≤ ∑ n ∈ Finset.range N, (4 * grid N / m) * (grid (n+1)-grid n) :=
           Finset.sum_le_sum fun n hn => (sampledCell_gap _ _ _ (Finset.mem_range.mp hn) hm).2
         _ = _ := by rw [← Finset.mul_sum, width_sum]
  unfold finiteApprox sampledApprox
  rw [← mul_sub, ← Finset.sum_sub_distrib, abs_of_nonneg (mul_nonneg (by positivity) hpos)]
  calc _ ≤ (2*Real.pi)⁻¹ * ((4 * grid N / m) * grid N) :=
         mul_le_mul_of_nonneg_left hle (by positivity)
       _ = _ := by ring

theorem sampled_bound (N m : ℕ) (hN : 0 < N) (hm : 0 < m) :
    |(∫ t in Ioi (0:ℝ), |originalTail t|) - sampledApprox N m| ≤
       8/(3*grid N) + 2*grid N^2/(Real.pi*m) :=
  (abs_sub_le _ (finiteApprox N) _).trans (add_le_add (main_bound N hN) (sum_gap N m hm))

def meshSize (N : ℕ) : ℕ := ⌈grid N ^ 3⌉₊ + 1

theorem sampled_tendsto :
    Tendsto (fun n => sampledApprox n (meshSize n)) atTop
      (𝓝 (∫ t in Ioi (0:ℝ), |originalTail t|)) := by
  have hinv : Tendsto (fun n : ℕ => (grid n)⁻¹) atTop (𝓝 0) :=
    tendsto_inv_atTop_zero.comp grid_tendsto
  have lim := hinv.const_mul ((8:ℝ)/3 + 2/Real.pi)
  rw [mul_zero] at lim
  apply tendsto_iff_dist_tendsto_zero.2
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds lim
    (Eventually.of_forall fun _ => dist_nonneg) ?_
  filter_upwards [eventually_ge_atTop (1:ℕ)] with n hn
  have hx : 0 < grid n := grid_zero ▸ grid_strictMono (show 0 < n from hn)
  have hm : 0 < meshSize n := Nat.zero_lt_succ _
  have hc : grid n^3 ≤ (meshSize n : ℝ) := by
    exact (Nat.le_ceil _).trans (by simp [meshSize])
  have e : 2*grid n^2/(Real.pi*meshSize n) ≤ 2*grid n^2/(Real.pi*grid n^3) := by
    apply div_le_div_of_nonneg_left (by positivity) (by positivity)
    exact mul_le_mul_of_nonneg_left hc Real.pi_pos.le
  rw [dist_comm, Real.dist_eq]
  calc _ ≤ 8/(3*grid n) + 2*grid n^2/(Real.pi*meshSize n) := sampled_bound n _ hn hm
       _ ≤ 8/(3*grid n) + 2*grid n^2/(Real.pi*grid n^3) := add_le_add le_rfl e
       _ = _ := by field_simp [hx.ne',Real.pi_ne_zero]

end MO484641
theorem OMA.solution : type_of% @OMA.S_mo_484641.main := by
  exact ⟨MO484641.sampled_tendsto, MO484641.sampled_bound⟩
