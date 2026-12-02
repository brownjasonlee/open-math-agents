import OMAStatements.S_mo_402676
import Mathlib
/-!
# Certified discretization of the k-th pairwise distance

Moving all points by at most r moves each pair distance by at most 2r.
Counting the pairs below a threshold transfers the same bound to their
order statistic, including ties. Equal-mass coordinate cells then identify
the mean and centered tails on the finite grid. The endpoint 1 is included
in the deterministic bound and has zero mass in the uniform sampling law.

Source: MathOverflow 402676. Registered formulation by davidNbreslauer.
-/
open Set MeasureTheory Real Filter
open scoped ENNReal Topology
open OMA.S_mo_402676
namespace DistanceGrid
noncomputable section

private theorem order_shift {ι : Type*} (s : Finset ι) (f g : ι → ℝ) (k : ℕ) (b : ℝ)
    (hf : ∀ i, 0 ≤ f i) (hg : ∀ i, 0 ≤ g i) (hb : 0 ≤ b)
    (h : ∀ i, f i ≤ g i + b) : kth s f k ≤ kth s g k + b := by
  classical
  by_cases hk : k < s.card
  · have lower (u : ι → ℝ) (hu : ∀ i, 0 ≤ u i) :
        BddBelow {t : ℝ | k < (s.filter (fun i => u i ≤ t)).card} := by
      refine ⟨0, fun t ht => ?_⟩
      obtain ⟨i,hi⟩ := Finset.card_pos.mp (Nat.zero_lt_of_lt ht)
      exact (hu i).trans (Finset.mem_filter.mp hi).2
    have upper : ∀ i ∈ s, g i ≤ ∑ j ∈ s, g j := fun i hi =>
      Finset.single_le_sum (fun j _ => hg j) hi
    have ne : ({t : ℝ | k < (s.filter (fun i => g i ≤ t)).card}).Nonempty := by
      refine ⟨∑ j ∈ s, g j,?_⟩
      simpa [Finset.filter_true_of_mem upper] using hk
    apply sub_le_iff_le_add.mp
    apply le_csInf ne
    intro t ht
    apply sub_le_iff_le_add.mpr
    apply csInf_le (lower f hf)
    change k < (s.filter (fun i => f i ≤ t+b)).card
    change k < (s.filter (fun i => g i ≤ t)).card at ht
    apply lt_of_lt_of_le ht
    apply Finset.card_le_card
    intro i hi
    obtain ⟨hi,hit⟩ := Finset.mem_filter.mp hi
    exact Finset.mem_filter.mpr ⟨hi, (h i).trans (by linarith)⟩
  · have empty (u : ι → ℝ) : {t : ℝ | k < (s.filter (fun i => u i ≤ t)).card} = ∅ := by
      apply Set.eq_empty_iff_forall_notMem.mpr
      intro t ht
      exact hk (lt_of_lt_of_le ht (Finset.card_filter_le ..))
    simpa [kth,empty] using hb

theorem order_close {n : ℕ} (x y : Sample n) (k : ℕ) (r : ℝ) (hr : 0 ≤ r)
    (hp : ∀ i, dist (point x i) (point y i) ≤ r) :
    |distanceOrder k x - distanceOrder k y| ≤ 2*r := by
  have bound (u v : Sample n) (hh : ∀ i, dist (point u i) (point v i) ≤ r) :
      distanceOrder k u ≤ distanceOrder k v + 2*r := by
    apply order_shift _ _ _ _ _ (fun _ => dist_nonneg) (fun _ => dist_nonneg) (by positivity)
    intro ⟨i,j⟩
    have a := dist_dist_dist_le (point u i) (point u j) (point v i) (point v j)
    rw [Real.dist_eq] at a
    linarith [le_abs_self (dist (point u i) (point u j) - dist (point v i) (point v j)),hh i,hh j]
  exact abs_sub_le_iff.mpr ⟨by linarith [bound x y hp],by linarith [bound y x (fun i => (dist_comm (point y i) (point x i)) ▸ hp i)]⟩

theorem order_cont {n : ℕ} (k : ℕ) : Continuous (distanceOrder (n := n) k) := by
  apply continuous_iff_continuousAt.mpr
  intro x
  apply Metric.tendsto_nhds.mpr
  intro ε hε
  have h (i : Fin n) : ∀ᶠ y in 𝓝 x, dist (point y i) (point x i) < ε/3 := by
    have hc : Continuous (fun y : Sample n => point y i) := by
      have e : (fun y : Sample n => point y i) = (fun y => (y (i,0):ℂ) + (y (i,1):ℂ)*Complex.I) := by funext y; apply Complex.ext <;> simp [point]
      rw [e]; fun_prop
    exact Metric.tendsto_nhds.mp hc.continuousAt (ε/3) (by positivity)
  filter_upwards [Filter.eventually_all.mpr h] with y hy
  rw [Real.dist_eq]
  linarith [order_close y x k (ε/3) (by positivity) (fun i => (hy i).le)]

theorem index_bounds (q : ℕ) (hq : 0 < q) {x : ℝ} (hx : x ∈ Icc (0:ℝ) 1) :
    (gridIndex q hq x : ℝ) ≤ (q:ℝ)*x ∧ (q:ℝ)*x ≤ (gridIndex q hq x : ℝ)+1 := by
  have l := Nat.floor_le (mul_nonneg (Nat.cast_nonneg q) hx.1)
  have u := Nat.lt_floor_add_one ((q:ℝ)*x)
  change (min (q-1) ⌊(q:ℝ)*x⌋₊ : ℕ) ≤ (q:ℝ)*x ∧ _
  unfold gridIndex
  simp only [Nat.cast_min, Nat.cast_sub (by omega : 1 ≤ q), Nat.cast_one]
  constructor
  · exact le_trans (min_le_right ..) l
  · rw [← min_add_add_right]
    exact le_min (by nlinarith [mul_nonneg (Nat.cast_nonneg q) (sub_nonneg.mpr hx.2)]) u.le

theorem point_error {n q : ℕ} (hq : 0 < q) (x : Sample n) (hx : ∀ j, x j ∈ Icc (0:ℝ) 1) (i : Fin n) :
    dist (point x i) (point (centers (encode q hq x)) i) ≤ √2/(2*q) := by
  have hq' : (0:ℝ) < q := by exact_mod_cast hq
  have coord (j : Coordinates n) :
      |x j - centers (encode q hq x) j| ≤ 1/(2*q) := by
    obtain ⟨hl,hu⟩ := index_bounds q hq (hx j)
    rw [abs_le]
    change _ ≤ x j - ((gridIndex q hq (x j) : ℝ)+1/2)/q ∧ _
    unfold centers encode
    constructor <;> field_simp <;> linarith
  rw [Complex.dist_eq_re_im]
  apply Real.sqrt_le_iff.mpr
  refine ⟨by positivity,?_⟩
  have sq (j : Coordinates n) := sq_le_sq.mpr ((coord j).trans_eq (abs_of_pos (by positivity)).symm)
  change (x (i,0)-_)^2 + (x (i,1)-_)^2 ≤ _
  calc _ ≤ (1/(2*q:ℝ))^2 + (1/(2*q:ℝ))^2 := add_le_add (sq (i,0)) (sq (i,1))
       _ = _ := by simp only [div_pow,Real.sq_sqrt (by norm_num : (0:ℝ) ≤ 2)]; ring
end
end DistanceGrid

namespace DistanceGrid
noncomputable section

abbrev intervalLaw : Measure ℝ := volume.restrict (Icc (0:ℝ) 1)
instance probInterval : IsProbabilityMeasure intervalLaw := ⟨by simp [intervalLaw]⟩
instance probCube (n : ℕ) : IsProbabilityMeasure (cube n) := by unfold cube; infer_instance

theorem index_meas (q : ℕ) (hq : 0 < q) : Measurable (gridIndex q hq) := by
  let clip (i : ℕ) : Fin q := ⟨min (q-1) i, lt_of_le_of_lt (min_le_left ..) (by omega)⟩
  exact (measurable_of_countable (f := clip)).comp (by fun_prop : Measurable (fun x : ℝ => ⌊(q:ℝ)*x⌋₊))

theorem encode_meas {n q : ℕ} (hq : 0 < q) : Measurable (encode (n:=n) q hq) :=
  measurable_pi_lambda _ fun j => (index_meas q hq).comp (measurable_pi_apply j)

theorem cell_mass {q : ℕ} (hq : 0 < q) (a : Fin q) :
    intervalLaw (gridIndex q hq ⁻¹' {a}) = (q:ℝ≥0∞)⁻¹ := by
  have hp : (0:ℝ) < q := by exact_mod_cast hq
  have box : Ico (0:ℝ) 1 =ᵐ[volume] Icc 0 1 := Ico_ae_eq_Icc
  have e : gridIndex q hq ⁻¹' {a} ∩ Ico 0 1 = Ico ((a:ℝ)/q) (((a:ℝ)+1)/q) := by
    ext x
    have ha : (a:ℝ) + 1 ≤ q := by exact_mod_cast a.isLt
    have ha0 : 0 ≤ (a:ℝ) := by positivity
    have same (hx : x ∈ Ico (0:ℝ) 1) :
        gridIndex q hq x = a ↔ (a:ℝ) ≤ (q:ℝ)*x ∧ (q:ℝ)*x < (a:ℝ)+1 := by
      have hn := mul_nonneg hp.le hx.1
      have hlt : ⌊(q:ℝ)*x⌋₊ < q := (Nat.floor_lt hn).mpr (by nlinarith [hx.2])
      rw [← Nat.floor_eq_iff hn,Fin.ext_iff]
      simp [gridIndex,min_eq_right (show ⌊(q:ℝ)*x⌋₊ ≤ q-1 by omega)]
    constructor
    · rintro ⟨h,hx⟩
      obtain ⟨hl,hu⟩ := (same hx).mp h
      exact ⟨(div_le_iff₀ hp).mpr (by linarith), (lt_div_iff₀ hp).mpr (by linarith)⟩
    · rintro ⟨hl,hu⟩
      have hx : x ∈ Ico (0:ℝ) 1 := ⟨(div_nonneg ha0 hp.le).trans hl,
        lt_of_lt_of_le hu ((div_le_one hp).mpr ha)⟩
      exact ⟨(same hx).mpr ⟨by linarith [(div_le_iff₀ hp).mp hl],
        by linarith [(lt_div_iff₀ hp).mp hu]⟩,hx⟩
  rw [show intervalLaw = volume.restrict (Ico (0:ℝ) 1) from Measure.restrict_congr_set box.symm,
    Measure.restrict_apply ((index_meas q hq) (measurableSet_singleton _)), e,Real.volume_Ico]
  rw [show ((a:ℝ)+1)/q-(a:ℝ)/q = (q:ℝ)⁻¹ by ring,ENNReal.ofReal_inv_of_pos hp]
  simp

abbrev gridLaw (n q : ℕ) (hq : 0 < q) := (cube n).map (encode q hq)
theorem mass_single {n q : ℕ} (hq : 0 < q) (a : Grid n q) :
    gridLaw n q hq {a} = (Fintype.card (Grid n q) : ℝ≥0∞)⁻¹ := by
  rw [gridLaw,Measure.map_apply (encode_meas hq) (measurableSet_singleton _)]
  have pre : encode q hq ⁻¹' {a} = pi univ fun i => gridIndex q hq ⁻¹' {a i} := by
    ext x
    simp [encode,funext_iff]
  rw [pre,cube,Measure.pi_pi]
  change (∏ i : Coordinates n, intervalLaw (gridIndex q hq ⁻¹' {a i})) = _
  simp only [cell_mass hq]
  simp [Grid,Fintype.card_pi,ENNReal.inv_pow]

theorem supports (n : ℕ) : ∀ᵐ x ∂cube n, ∀ i, x i ∈ Icc (0:ℝ) 1 := by
  apply Filter.eventually_all.mpr
  intro i
  have h := (MeasureTheory.measurePreserving_eval (fun _ : Coordinates n => intervalLaw) i).quasiMeasurePreserving
  exact h.ae (ae_restrict_mem measurableSet_Icc)

end
end DistanceGrid

namespace DistanceGrid
noncomputable section

theorem finite_mean {n k q : ℕ} (hq : 0 < q) :
    ∫ x, distanceOrder k (centers (encode q hq x)) ∂cube n = gridMean n k q := by
  let f := fun a : Grid n q => distanceOrder k (centers a)
  have hf : Integrable f (gridLaw n q hq) := Integrable.of_finite
  rw [← integral_map (encode_meas hq).aemeasurable hf.aestronglyMeasurable]
  rw [integral_fintype hf]
  simp only [Measure.real,mass_single,ENNReal.toReal_inv,ENNReal.toReal_natCast,smul_eq_mul]
  rw [← Finset.mul_sum]
  simp [gridMean, f, div_eq_inv_mul]

theorem finite_tail {n k q : ℕ} (hq : 0 < q) (t : ℝ) :
    cube n {x | t ≤ |distanceOrder k (centers (encode q hq x))-gridMean n k q|} = gridTail n k q t := by
  classical
  let a : Finset (Grid n q) := Finset.univ.filter (fun j => t ≤ |distanceOrder k (centers j)-gridMean n k q|)
  have e : {x : Sample n | t ≤ |distanceOrder k (centers (encode q hq x))-gridMean n k q|} =
      encode q hq ⁻¹' (a : Set (Grid n q)) := by ext; simp [a]
  rw [e,← Measure.map_apply (encode_meas hq) a.measurableSet]
  change gridLaw n q hq (a : Set _) = _
  rw [← sum_measure_singleton]
  simp [mass_single,gridTail,a,div_eq_mul_inv]

end
end DistanceGrid

open DistanceGrid in
theorem OMA.solution : type_of% @OMA.S_mo_402676.main := by
  intro n k q _ _ hq
  dsimp only
  let μ := cube n
  let X := distanceOrder (n:=n) k
  let Y := fun x : Sample n => X (centers (encode q hq x))
  let e := √2/(q:ℝ)
  have error (x : Sample n) (hx : ∀ i, x i ∈ Icc (0:ℝ) 1) : |X x-Y x| ≤ e := by
    have h := order_close x (centers (encode q hq x)) k (√2/(2*q)) (by positivity) (point_error hq x hx)
    convert h using 1 <;> dsimp [e] <;> ring
  have hae : ∀ᵐ x ∂μ, |X x-Y x| ≤ e := (supports n).mono error
  have gy : Integrable Y μ := by
    have hi : Integrable (fun a : Grid n q => X (centers a)) (gridLaw n q hq) := Integrable.of_finite
    exact hi.comp_measurable (encode_meas hq)
  have diff : Integrable (fun x => X x - Y x) μ := by
    exact (integrable_const e).mono' ((order_cont k).aestronglyMeasurable.sub gy.aestronglyMeasurable) hae
  have gx : Integrable X μ := by
    change Integrable (X - Y) μ at diff
    simpa using diff.add gy
  have mY : (∫ x, Y x ∂μ) = gridMean n k q := finite_mean hq
  have mean : |(∫ x, X x ∂μ) - gridMean n k q| ≤ e := by
    rw [← mY,← integral_sub gx gy]
    simpa only [Real.norm_eq_abs,probReal_univ,mul_one] using
      norm_integral_le_of_norm_le_const (μ := μ) (f := fun x => X x-Y x) hae
  refine ⟨error,mean,fun t => ?_⟩
  have shift : ∀ᵐ x ∂μ, abs (|X x-(∫ z,X z ∂μ)| - |Y x-gridMean n k q|) ≤ 2*e := by
    filter_upwards [hae] with x hx
    calc
      _ ≤ |(X x-(∫ z,X z ∂μ))-(Y x-gridMean n k q)| := abs_abs_sub_abs_le_abs_sub ..
      _ = |(X x-Y x)-((∫ z,X z ∂μ)-gridMean n k q)| := by congr 1; ring
      _ ≤ _ := by linarith [abs_sub (X x-Y x) ((∫ z,X z ∂μ)-gridMean n k q)]
  constructor
  · rw [← finite_tail hq]
    apply measure_mono_ae
    filter_upwards [shift] with x hx
    change t+2*e ≤ |Y x-gridMean n k q| → t ≤ |X x-(∫ z,X z ∂μ)|
    intro ht
    linarith only [ht,(abs_le.mp hx).1]
  · rw [← finite_tail hq]
    apply measure_mono_ae
    filter_upwards [shift] with x hx
    change t ≤ |X x-(∫ z,X z ∂μ)| → t-2*e ≤ |Y x-gridMean n k q|
    intro ht
    linarith only [ht,(abs_le.mp hx).2]
