import OMAStatements.S_mo_479608
import Mathlib

/-! ## Finiteness of the chord integrals -/

section
namespace CircTest
open OMA.S_mo_479608 MeasureTheory Real

/-- Bounded measurable kernels are integrable on every slice and on the square. -/
theorem kernelFinite (u : Wave) (hu : Measurable u) (B : ℝ)
    (hB : ∀ t r, ‖kernel u t r‖ ≤ B) :
    (∀ t, IntervalIntegrable (kernel u t) volume 0 (2 * π)) ∧
    IntervalIntegrable (fun t => ∫ r in (0 : ℝ)..2 * π, kernel u t r) volume 0 (2 * π) := by
  let μ : Measure ℝ := volume.restrict (Set.Ioc (0:ℝ) (2*π))
  have : IsFiniteMeasure μ := isFiniteMeasure_restrict.mpr measure_Ioc_lt_top.ne
  have h : (0:ℝ) ≤ 2 * π := by positivity
  have hm : Measurable (fun p : ℝ × ℝ => kernel u p.1 p.2) := by
    exact (((hu.comp measurable_fst).sub (hu.comp measurable_snd)).pow_const 2).div
      ((((measurable_cos.comp measurable_fst).sub (measurable_cos.comp measurable_snd)).pow_const 2).add
        (((measurable_sin.comp measurable_fst).sub (measurable_sin.comp measurable_snd)).pow_const 2))
  constructor
  · intro t
    apply (intervalIntegrable_iff_integrableOn_Ioc_of_le h).mpr
    have hmt : Measurable (kernel u t) :=
      hm.comp (measurable_const.prodMk measurable_id)
    exact (integrable_const (μ := μ) B).mono' hmt.aestronglyMeasurable
      (Filter.Eventually.of_forall (hB t))
  · apply (intervalIntegrable_iff_integrableOn_Ioc_of_le h).mpr
    simp only [intervalIntegral.integral_of_le h]
    have hprod : Integrable (fun p : ℝ × ℝ => kernel u p.1 p.2) (μ.prod μ) :=
      (integrable_const B).mono' hm.aestronglyMeasurable
        (Filter.Eventually.of_forall fun p => hB p.1 p.2)
    exact hprod.integral_prod_left

/-- Each coordinate projection is 1-Lipschitz for the chord distance. -/
theorem chordFinite (f : Wave) (hf : Measurable f) (a : ℝ)
    (h : ∀ t r, (f t - f r)^2 ≤ (cos t - cos r)^2 + (sin t - sin r)^2) :
    (∀ t, IntervalIntegrable (kernel (fun z => a * f z) t) volume 0 (2 * π)) ∧
    IntervalIntegrable (fun t => ∫ r in (0 : ℝ)..2 * π,
      kernel (fun z => a * f z) t r) volume 0 (2 * π) := by
  apply kernelFinite (fun z => a * f z) (measurable_const.mul hf) (a^2)
  intro t r
  unfold kernel
  rw [Real.norm_of_nonneg (by positivity), ← mul_sub, mul_pow]
  rcases (show 0 ≤ (cos t - cos r)^2 + (sin t - sin r)^2 by positivity).eq_or_lt with he|hp
  · rw [← he, div_zero]
    exact sq_nonneg a
  · exact (div_le_iff₀ hp).mpr (mul_le_mul_of_nonneg_left (h t r) (sq_nonneg a))

theorem sineFinite (a : ℝ) :
    (∀ t, IntervalIntegrable (kernel (fun z => a * sin z) t) volume 0 (2 * π)) ∧
    IntervalIntegrable (fun t => ∫ r in (0 : ℝ)..2 * π,
      kernel (fun z => a * sin z) t r) volume 0 (2 * π) :=
  chordFinite sin measurable_sin a fun _ _ => le_add_of_nonneg_left (sq_nonneg _)

theorem cosineFinite (a : ℝ) :
    (∀ t, IntervalIntegrable (kernel (fun z => a * cos z) t) volume 0 (2 * π)) ∧
    IntervalIntegrable (fun t => ∫ r in (0 : ℝ)..2 * π,
      kernel (fun z => a * cos z) t r) volume 0 (2 * π) :=
  chordFinite cos measurable_cos a fun _ _ => le_add_of_nonneg_right (sq_nonneg _)



end CircTest
end

/-! ## The spectral norm of the first cosine mode -/

section
namespace CircTest
open OMA.S_mo_479608 Real MeasureTheory

namespace Modes

theorem cos_avg (n : ℕ) :
    (∫ t in (0 : ℝ)..2*π, cos (n*t)) = if n = 0 then 2*π else 0 := by
  by_cases h : n = 0
  · simp [h, intervalIntegral.integral_const]
  have h' : (n : ℝ) ≠ 0 := by exact_mod_cast h
  have he : (n : ℝ) * (2*π) = ((n*2 : ℕ) : ℝ) * π := by push_cast; ring
  rw [if_neg h, intervalIntegral.integral_comp_mul_left cos h',
    integral_cos, he, sin_nat_mul_pi, mul_zero, sin_zero, sub_zero, smul_zero]

theorem sin_avg (n : ℕ) :
    (∫ t in (0 : ℝ)..2*π, sin (n*t)) = 0 := by
  by_cases h : n = 0
  · simp [h]
  have h' : (n : ℝ) ≠ 0 := by exact_mod_cast h
  rw [intervalIntegral.integral_comp_mul_left sin h', integral_sin,
    cos_nat_mul_two_pi, mul_zero, cos_zero, sub_self, smul_zero]

theorem cos_coeff (n : ℕ) :
    (∫ t in (0 : ℝ)..2*π, cos t * cos ((n+1 : ℕ) * t)) = if n = 0 then π else 0 := by
  have e : (fun t : ℝ => cos t * cos ((n+1 : ℕ) * t)) =
      fun t : ℝ => (cos ((n+2 : ℕ) * t) + cos (n*t)) / 2 := by
    funext t
    rw [Real.cos_add_cos]
    push_cast
    rw [show (((n:ℝ)+2)*t + n*t)/2 = (n+1)*t by ring,
      show (((n:ℝ)+2)*t - n*t)/2 = t by ring]
    ring
  rw [e, intervalIntegral.integral_div, intervalIntegral.integral_add
    (Continuous.intervalIntegrable (by fun_prop) _ _)
    (Continuous.intervalIntegrable (by fun_prop) _ _), cos_avg, cos_avg]
  by_cases h : n = 0 <;> simp [h]

theorem sin_coeff (n : ℕ) :
    (∫ t in (0 : ℝ)..2*π, cos t * sin ((n+1 : ℕ) * t)) = 0 := by
  have e : (fun t : ℝ => cos t * sin ((n+1 : ℕ) * t)) =
      fun t : ℝ => (sin ((n+2 : ℕ) * t) + sin (n*t)) / 2 := by
    funext t
    rw [Real.sin_add_sin]
    push_cast
    rw [show (((n:ℝ)+2)*t + n*t)/2 = (n+1)*t by ring,
      show (((n:ℝ)+2)*t - n*t)/2 = t by ring]
    ring
  rw [e, intervalIntegral.integral_div, intervalIntegral.integral_add
    (Continuous.intervalIntegrable (by fun_prop) _ _)
    (Continuous.intervalIntegrable (by fun_prop) _ _), sin_avg, sin_avg, add_zero, zero_div]

end Modes

theorem firstMode : Summable (fun n : ℕ => modeSq cos (n+1)) ∧
    spectral cos = π * (Real.sqrt 2)^3 := by
  have h (n : ℕ) : modeSq cos (n+1) = if n = 0 then π * (Real.sqrt 2)^3 else 0 := by
    unfold modeSq
    rw [Modes.cos_coeff, Modes.sin_coeff]
    by_cases hn : n = 0
    · subst n
      norm_num [Real.pi_ne_zero]
    · simp [hn]
  have he : HasSum (fun n : ℕ => modeSq cos (n+1)) (π * (Real.sqrt 2)^3) := by
    simp_rw [h]
    exact hasSum_ite_eq 0 _
  refine ⟨he.summable, ?_⟩
  rw [spectral, he.tsum_eq, integral_cos, sin_two_pi, sin_zero]
  simp

end CircTest
end

/-! ## Exact evaluation of the fractional energy -/

section
namespace CircTest
open OMA.S_mo_479608 MeasureTheory Filter Topology Set Real
noncomputable section
open scoped ContDiff

/-- The only exceptional points in each slice differ by whole turns. -/
lemma chord_ae (t : ℝ) : ∀ᵐ r : ℝ,
    kernel (deriv cos) t r = (1 + cos (t+r)) / 2 := by
  filter_upwards [(countable_range (fun n : ℤ => t - n * (2 * π))).ae_notMem volume] with r hr
  have hd : (cos t - cos r)^2 + (sin t - sin r)^2 = 2 * (1 - cos (t-r)) := by
    rw [Real.cos_sub]
    nlinarith [sin_sq_add_cos_sq t, sin_sq_add_cos_sq r]
  have hp : 1 - cos (t-r) ≠ 0 := by
    intro hh
    obtain ⟨n,hn⟩ := (Real.cos_eq_one_iff (t-r)).mp (sub_eq_zero.mp hh).symm
    exact hr ⟨n, by dsimp; linarith⟩
  unfold kernel
  rw [Real.deriv_cos, Real.deriv_cos, hd,
    div_eq_div_iff (mul_ne_zero (by norm_num) hp) (by norm_num), Real.cos_add, Real.cos_sub]
  have hh : (cos t * cos r)^2 = (1 - sin t ^ 2) * (1 - sin r ^ 2) := by
    rw [mul_pow, Real.cos_sq', Real.cos_sq']
  linear_combination 2 * hh

lemma slice (t : ℝ) : (∫ r in (0:ℝ)..2 * π, kernel (deriv cos) t r) = π := by
  have ee : (∫ r in (0:ℝ)..2 * π, kernel (deriv cos) t r) =
      ∫ r in (0:ℝ)..2 * π, (1 + cos (t+r)) / 2 := by
    apply intervalIntegral.integral_congr_ae
    filter_upwards [chord_ae t] with r hr using fun _ => hr
  rw [ee, intervalIntegral.integral_div, intervalIntegral.integral_add
    (by exact continuous_const.intervalIntegrable _ _)
    (by exact (show Continuous (fun r => cos (t+r)) by fun_prop).intervalIntegrable _ _),
    intervalIntegral.integral_const, intervalIntegral.integral_comp_add_left,
    integral_cos, sin_add_two_pi, add_zero, smul_eq_mul]
  ring

lemma exactEnergy : semin (deriv cos) = 2 * π^2 := by
  unfold semin
  simp_rw [slice]
  rw [intervalIntegral.integral_const, smul_eq_mul]
  ring

end
end CircTest
end

/-! ## The two obstructions -/

section
namespace CircTest
open OMA.S_mo_479608 MeasureTheory Filter Topology Set Real
noncomputable section
open scoped ContDiff

lemma nonnegPart (u : Wave) : 0 ≤ semin u := by
  unfold semin
  refine intervalIntegral.integral_nonneg (by positivity) fun t _ =>
    intervalIntegral.integral_nonneg (by positivity) fun r _ => ?_
  unfold kernel
  positivity

lemma scale_cos : ltwo (fun t => 2 * cos t) = 4 * π := by
  unfold ltwo
  simp only [mul_pow, intervalIntegral.integral_const_mul, integral_cos_sq,
    sin_two_pi, sin_zero]
  ring

lemma scale_sin : ltwo (fun t => 2 * sin t) = 4 * π := by
  unfold ltwo
  simp only [mul_pow, intervalIntegral.integral_const_mul, integral_sin_sq,
    sin_two_pi, sin_zero]
  ring

def radial (p : ℝ × ℝ) := p.1^2 + p.2^2 - 1

lemma radial_x : dx radial = fun t => 2 * cos t := by
  funext t
  unfold dx radial
  simp

lemma radial_y : dy radial = fun t => 2 * sin t := by
  funext t
  unfold dy radial
  simp

theorem extension :
    ¬ ∃ N : Wave → ℝ, ∀ f : PlaneFn, ContDiff ℝ ∞ f → N (restriction f) = ambient f := by
  rintro ⟨N, hN⟩
  have he : restriction radial = restriction 0 := by
    funext t
    change cos t ^ 2 + sin t ^ 2 - 1 = 0
    linarith [sin_sq_add_cos_sq t]
  have hf : ContDiff ℝ ∞ radial := by unfold radial; fun_prop
  have h := hN radial hf
  have h0 := hN 0 contDiff_const
  have z : half 0 = 0 := by simp [half, ltwo, semin, kernel]
  have hx : dx 0 = 0 := by ext; simp [dx]
  have hy : dy 0 = 0 := by ext; simp [dy]
  unfold ambient at h h0
  rw [he, radial_x, radial_y, half, half, scale_cos, scale_sin] at h
  rw [hx, hy, z] at h0
  linarith [nonnegPart (fun t => 2 * cos t), nonnegPart (fun t => 2 * sin t), pi_pos]

lemma tangent : π * (Real.sqrt 2)^3 < oneSq cos + half (deriv cos) := by
  have hc : ltwo cos = π := by
    unfold ltwo
    rw [integral_cos_sq, sin_zero, sin_two_pi]
    ring
  have hs : ltwo (deriv cos) = π := by
    unfold ltwo
    simp only [Real.deriv_cos, neg_sq, integral_sin_sq, sin_zero, sin_two_pi]
    ring
  rw [oneSq, half, hc, hs, exactEnergy]
  have h : Real.sqrt 2 < 3/2 := by
    nlinarith [Real.sq_sqrt (by norm_num : (0:ℝ) ≤ 2)]
  have hi : (Real.sqrt 2)^3 < 3 := by
    rw [pow_succ, Real.sq_sqrt (by norm_num : (0:ℝ) ≤ 2)]
    linarith
  linarith [mul_lt_mul_of_pos_left hi pi_pos, sq_nonneg π]
end
end CircTest
end

/-! ## Verification of the witnesses and conclusion -/

section
open OMA.S_mo_479608 CircTest MeasureTheory Real

/-- The witnesses use finite fractional integrals, including the iterated integral. -/
theorem CircTest.finiteWitness : ∀ u ∈ ({dx radial, dy radial, deriv cos} : Set Wave),
    (∀ t, IntervalIntegrable (kernel u t) volume 0 (2 * π)) ∧
    IntervalIntegrable (fun t => ∫ r in (0 : ℝ)..2 * π, kernel u t r) volume 0 (2 * π) := by
  intro u hu
  simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hu
  rcases hu with rfl|rfl|rfl
  · rw [radial_x]
    exact cosineFinite 2
  · rw [radial_y]
    exact sineFinite 2
  · rw [show deriv cos = fun t => -1 * sin t by funext t; rw [Real.deriv_cos, neg_one_mul]]
    exact sineFinite (-1)

theorem OMA.solution : type_of% @OMA.S_mo_479608.main := by
  refine ⟨extension, cos, Real.cos_periodic, Real.contDiff_cos, firstMode.1, ?_⟩
  rw [firstMode.2]
  exact tangent
end
