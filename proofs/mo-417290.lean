import OMAStatements.S_mo_417290
import Mathlib

open Set MeasureTheory Real Metric
open scoped ENNReal Pointwise RealInnerProductSpace
namespace SampleDiameter
noncomputable section
abbrev Space (d : ℕ) := EuclideanSpace ℝ (Fin (d+1))
abbrev Sphere (d : ℕ) := Metric.sphere (0 : Space d) 1
variable {d : ℕ}
def north (d : ℕ) : Sphere d := ⟨EuclideanSpace.single 0 1,by simp [mem_sphere_zero_iff_norm]⟩
def direction (x : Space d) : Sphere d :=
  if hx : x = 0 then north d else ⟨‖x‖⁻¹ • x,by simp [mem_sphere_zero_iff_norm,norm_smul,hx]⟩

theorem direction_meas : Measurable (@direction d) := by
  apply Measurable.subtype_mk
  change Measurable (fun x : Space d => ((direction x : Sphere d) : Space d))
  have e : (fun x : Space d => ((direction x : Sphere d) : Space d)) =
      (fun x => if x = 0 then (north d : Space d) else ‖x‖⁻¹ • x) := by
    funext x; by_cases h : x = 0 <;> simp [direction,h]
  rw [e]
  exact Measurable.ite (measurableSet_singleton 0) measurable_const (by fun_prop)

theorem cone (s : Set (Sphere d)) :
    Ioo (0:ℝ) 1 • (Subtype.val '' s) =
      (direction ⁻¹' s ∩ ball (0:Space d) 1) \ {0} := by
  ext x
  constructor
  · rintro ⟨r,hr,_,⟨u,hu,rfl⟩,rfl⟩
    have hn : ‖(u : Space d)‖ = 1 := mem_sphere_zero_iff_norm.mp u.property
    have hl : ‖r • (u : Space d)‖ = r := by rw [norm_smul,Real.norm_eq_abs,abs_of_pos hr.1,hn,mul_one]
    have hne : r • (u : Space d) ≠ 0 := by intro h; rw [h,norm_zero] at hl; linarith [hr.1]
    refine ⟨⟨?_,by simpa [mem_ball,dist_zero_right,hl] using hr.2⟩,hne⟩
    suffices direction (r • (u:Space d)) = u by simpa [this] using hu
    apply Subtype.ext
    simp [direction,hne,hl,smul_smul,hr.1.ne']
  · rintro ⟨⟨hs,hx⟩,hne⟩
    have hn : x ≠ 0 := hne
    have hp : 0 < ‖x‖ := norm_pos_iff.mpr hn
    refine ⟨‖x‖,⟨hp,by simpa [mem_ball] using hx⟩,_,⟨direction x,hs,rfl⟩,?_⟩
    simp [direction,hn,smul_smul]

theorem radial_measure (s : Set (Sphere d)) (hs : MeasurableSet s) :
    (volume : Measure (Space d)).toSphere s =
      Module.finrank ℝ (Space d) * (volume.restrict (ball 0 1)).map direction s := by
  rw [Measure.toSphere_apply' _ hs, cone,measure_sdiff_null (measure_singleton _),
    Measure.map_apply direction_meas hs,Measure.restrict_apply (direction_meas hs)]

end
end SampleDiameter

open Set MeasureTheory Real Filter
open scoped ENNReal Topology
namespace SampleDiameter
noncomputable section

abbrev coordinateLaw : Measure ℝ := volume.restrict (Icc (-1:ℝ) 1)
def slot {q : ℕ} (hq : 0 < q) (x : ℝ) : Fin q :=
  ⟨min (q-1) ⌊(q:ℝ)*((x+1)/2)⌋₊,lt_of_le_of_lt (min_le_left ..) (by omega)⟩
def midpoint {q : ℕ} (i : Fin q) : ℝ := (2*(i:ℝ)+1)/q - 1
theorem slot_meas {q : ℕ} (hq : 0 < q) : Measurable (slot hq) := by
  let clip (i : ℕ) : Fin q := ⟨min (q-1) i, lt_of_le_of_lt (min_le_left ..) (by omega)⟩
  exact (measurable_of_countable (f := clip)).comp (by fun_prop :
    Measurable (fun x : ℝ => ⌊(q:ℝ)*((x+1)/2)⌋₊))

theorem cell_mass {q : ℕ} (hq : 0 < q) (i : Fin q) :
    coordinateLaw (slot hq ⁻¹' {i}) = ENNReal.ofReal (2 / (q:ℝ)) := by
  have hp : (0:ℝ) < q := by exact_mod_cast hq
  have box : Ico (-1:ℝ) 1 =ᵐ[volume] Icc (-1) 1 := Ico_ae_eq_Icc
  have eqn : slot hq ⁻¹' {i} ∩ Ico (-1:ℝ) 1 =
      Ico (2*(i:ℝ)/q-1) (2*((i:ℝ)+1)/q-1) := by
    ext x
    have hi : (i:ℝ) + 1 ≤ q := by exact_mod_cast i.isLt
    have hi0 : 0 ≤ (i:ℝ) := by positivity
    have local_cell (hx : x ∈ Ico (-1:ℝ) 1) :
        slot hq x = i ↔ (i:ℝ) ≤ (q:ℝ)*((x+1)/2) ∧ (q:ℝ)*((x+1)/2) < (i:ℝ)+1 := by
      have h0 : 0 ≤ (q:ℝ)*((x+1)/2) := mul_nonneg hp.le (by linarith [hx.1])
      have h1 : (q:ℝ)*((x+1)/2) < q := by nlinarith [mul_pos hp (sub_pos.mpr hx.2)]
      have hf := (Nat.floor_lt h0).mpr h1
      rw [← Nat.floor_eq_iff h0,Fin.ext_iff]
      simp [slot,min_eq_right (show ⌊(q:ℝ)*((x+1)/2)⌋₊ ≤ q-1 by omega)]
    constructor
    · rintro ⟨hx,hb⟩
      obtain ⟨hl,hu⟩ := (local_cell hb).mp hx
      constructor
      · apply sub_le_iff_le_add.mpr; apply (div_le_iff₀ hp).mpr; linarith
      · apply lt_sub_iff_add_lt.mpr; apply (lt_div_iff₀ hp).mpr; linarith
    · rintro ⟨hl,hu⟩
      have a := (div_le_iff₀ hp).mp (sub_le_iff_le_add.mp hl)
      have b := (lt_div_iff₀ hp).mp (lt_sub_iff_add_lt.mp hu)
      have hb : x ∈ Ico (-1:ℝ) 1 := by
        constructor
        · by_contra! hh; nlinarith [mul_neg_of_neg_of_pos (show x+1 < 0 by linarith) hp]
        · by_contra! hh; nlinarith [mul_nonneg (show 0 ≤ x-1 by linarith) hp.le]
      exact ⟨(local_cell hb).mpr ⟨by linarith,by linarith⟩,hb⟩
  rw [show coordinateLaw = volume.restrict (Ico (-1:ℝ) 1) from Measure.restrict_congr_set box.symm,
    Measure.restrict_apply ((slot_meas hq) (measurableSet_singleton _)),eqn,Real.volume_Ico]
  congr 1
  ring

abbrev Coordinates (d : ℕ) := Fin (d+1) → ℝ
abbrev Grid (d q : ℕ) := Fin (d+1) → Fin q
abbrev cube (d : ℕ) := Measure.pi fun _ : Fin (d+1) => coordinateLaw
def encode {d q : ℕ} (hq : 0 < q) (x : Coordinates d) : Grid d q := fun j => slot hq (x j)
theorem encode_meas {d q : ℕ} (hq : 0 < q) : Measurable (encode (d:=d) hq) :=
  measurable_pi_lambda _ fun j => (slot_meas hq).comp (measurable_pi_apply j)
theorem vector_mass {d q : ℕ} (hq : 0 < q) (a : Grid d q) :
    cube d (encode hq ⁻¹' {a}) = (ENNReal.ofReal (2 / (q:ℝ)))^(d+1) := by
  have pre : encode hq ⁻¹' {a} = pi univ fun j => slot hq ⁻¹' {a j} := by
    ext x; simp [encode,funext_iff]
  rw [pre,Measure.pi_pi]
  simp [cell_mass hq]

abbrev sampleCube (n d : ℕ) := Measure.pi fun _ : Fin n => cube d
def encodeAll {n d q : ℕ} (hq : 0 < q) (x : Fin n → Coordinates d) : Fin n → Grid d q :=
  fun i => encode hq (x i)
theorem sample_mass {n d q : ℕ} (hq : 0 < q) (a : Fin n → Grid d q) :
    sampleCube n d (encodeAll hq ⁻¹' {a}) = ((ENNReal.ofReal (2 / (q:ℝ)))^(d+1))^n := by
  have pre : encodeAll hq ⁻¹' {a} = pi univ fun i => encode hq ⁻¹' {a i} := by
    ext x; simp only [mem_preimage, mem_singleton_iff, mem_univ_pi, funext_iff,encodeAll]
  rw [pre,Measure.pi_pi]
  simp [vector_mass hq]

end
end SampleDiameter

open Set MeasureTheory Real Filter
open scoped ENNReal Topology InnerProductSpace
namespace SampleDiameter
noncomputable section

theorem midpoint_close {q : ℕ} (hq : 0 < q) {x : ℝ} (hx : x ∈ Icc (-1:ℝ) 1) :
    |x - midpoint (slot hq x)| ≤ 1/(q:ℝ) := by
  have hp : (0:ℝ) < q := by exact_mod_cast hq
  let z := (q:ℝ)*((x+1)/2)
  have hz : 0 ≤ z := mul_nonneg hp.le (by linarith [hx.1])
  have hz' : z ≤ q := by dsimp [z]; nlinarith [mul_nonneg hp.le (sub_nonneg.mpr hx.2)]
  have b : (slot hq x : ℝ) ≤ z ∧ z ≤ (slot hq x : ℝ)+1 := by
    unfold slot
    simp only [Nat.cast_min, Nat.cast_sub (by omega : 1 ≤ q), Nat.cast_one]
    constructor
    · exact (min_le_right ..).trans (Nat.floor_le hz)
    · rw [← min_add_add_right]; exact le_min (by linarith) (Nat.lt_floor_add_one z).le
  rcases b with ⟨hl,hu⟩
  dsimp [z] at hl hu
  rw [abs_le]; unfold midpoint; constructor <;> field_simp <;> linarith

theorem midpoint_range {q : ℕ} (a : Fin q) : midpoint a ∈ Icc (-1:ℝ) 1 := by
  have hp : (0:ℝ) < q := by exact_mod_cast (Nat.zero_lt_of_lt a.isLt)
  have hi : (a:ℝ)+1 ≤ q := by exact_mod_cast a.isLt
  constructor <;> dsimp [midpoint]
  · linarith [div_nonneg (show 0 ≤ 2*(a:ℝ)+1 by positivity) hp.le]
  · apply sub_le_iff_le_add.mpr; apply (div_le_iff₀ hp).mpr; linarith

def vec {d : ℕ} (x : Coordinates d) : Space d := WithLp.toLp 2 x
def center {d q : ℕ} (a : Grid d q) : Space d := vec fun j => midpoint (a j)
abbrev radius (d : ℕ) : ℝ := √(d+1:ℝ)

theorem norm_coords {d : ℕ} {x : Space d} {c : ℝ} (hc : 0 ≤ c)
    (h : ∀ j, |x j| ≤ c) : ‖x‖ ≤ radius d * c := by
  have bound : ∑ j, (x j)^2 ≤ ∑ _ : Fin (d+1), c^2 :=
    Finset.sum_le_sum fun j _ => sq_le_sq.mpr ((h j).trans_eq (abs_of_nonneg hc).symm)
  rw [← EuclideanSpace.real_norm_sq_eq] at bound
  simp only [Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul,Nat.cast_add,Nat.cast_one] at bound
  have hh := Real.sq_sqrt (show 0 ≤ (d:ℝ)+1 by positivity)
  apply le_of_sq_le_sq _ (by positivity : 0 ≤ radius d * c)
  simpa only [mul_pow,radius,hh] using bound

theorem vec_norm {d : ℕ} {x : Coordinates d} (hx : ∀ j, x j ∈ Icc (-1:ℝ) 1) :
    ‖vec x‖ ≤ radius d := by
  simpa using norm_coords (x:=vec x) zero_le_one (fun j => abs_le.mpr (hx j))

theorem center_norm {d q : ℕ} (a : Grid d q) : ‖center a‖ ≤ radius d :=
  vec_norm fun j => midpoint_range (a j)

theorem vec_error {d q : ℕ} (hq : 0 < q) {x : Coordinates d} (hx : ∀ j, x j ∈ Icc (-1:ℝ) 1) :
    ‖vec x - center (encode hq x)‖ ≤ radius d * (1/(q:ℝ)) :=
  norm_coords (by positivity) fun j => midpoint_close hq (hx j)

theorem bilinear_errors {d : ℕ} {x y u v : Space d} {R e : ℝ}
    (hx : ‖x‖ ≤ R) (hv : ‖v‖ ≤ R) (hu : ‖x-u‖ ≤ e) (hy : ‖y-v‖ ≤ e) :
    |⟪x,y⟫_ℝ-⟪u,v⟫_ℝ| ≤ 2*R*e ∧ |‖x‖*‖y‖-‖u‖*‖v‖| ≤ 2*R*e := by
  have hR := (norm_nonneg x).trans hx
  have he := (norm_nonneg (x-u)).trans hu
  have a := mul_le_mul hx hy (norm_nonneg _) hR
  have b := mul_le_mul hu hv (norm_nonneg _) he
  constructor
  · rw [show ⟪x,y⟫_ℝ-⟪u,v⟫_ℝ = ⟪x,y-v⟫_ℝ + ⟪x-u,v⟫_ℝ by rw [inner_sub_right,inner_sub_left]; ring]
    linarith [abs_add_le ⟪x,y-v⟫_ℝ ⟪x-u,v⟫_ℝ,abs_real_inner_le_norm x (y-v),abs_real_inner_le_norm (x-u) v]
  · rw [show ‖x‖*‖y‖-‖u‖*‖v‖ = ‖x‖*(‖y‖-‖v‖)+(‖x‖-‖u‖)*‖v‖ by ring]
    refine (abs_add_le ..).trans ?_
    rw [abs_mul,abs_mul,abs_of_nonneg (norm_nonneg x),abs_of_nonneg (norm_nonneg v)]
    linarith [mul_le_mul_of_nonneg_left (abs_norm_sub_norm_le y v) (norm_nonneg x),
      mul_le_mul_of_nonneg_right (abs_norm_sub_norm_le x u) (norm_nonneg v)]

end
end SampleDiameter

open Set MeasureTheory Real Filter
open scoped ENNReal Topology InnerProductSpace
namespace SampleDiameter
noncomputable section

theorem measure_converges {X : Type*} [MeasurableSpace X] (μ : Measure X) [IsFiniteMeasure μ]
    (S : Set X) (T : ℕ → Set X) (hs : MeasurableSet S) (ht : ∀ q, MeasurableSet (T q))
    (h : ∀ᵐ x ∂μ, ∀ᶠ q in atTop, x ∈ T q ↔ x ∈ S) :
    Tendsto (fun q => μ.real (T q)) atTop (𝓝 (μ.real S)) := by
  let one : X → ℝ := fun _ => 1
  have dc := tendsto_integral_of_dominated_convergence (μ:=μ)
    (F:=fun q => (T q).indicator one) (f:=S.indicator one) one
    (fun q => (stronglyMeasurable_const.indicator (ht q)).aestronglyMeasurable)
    (integrable_const 1)
    (fun q => ae_of_all _ fun x => by by_cases hx : x ∈ T q <;> simp [hx,one])
    (by
      filter_upwards [h] with x hx
      apply tendsto_const_nhds.congr'
      filter_upwards [hx] with q hq
      by_cases hsx : x ∈ S <;> simp [hsx,hq,Set.indicator_apply])
  simpa [one,integral_indicator_const,ht,hs] using dc

theorem test_eventually {ι : Type*} (v : ι → ℝ) (w : ℕ → ι → ℝ) (e : ℕ → ℝ)
    (he : Tendsto e atTop (𝓝 0))
    (err : ∀ q i, |v i - w q i| ≤ e q) :
    ∀ᶠ q in atTop, (∀ i, w q i ≤ e q) ↔ (∀ i, v i ≤ 0) := by
  by_cases good : ∀ i, v i ≤ 0
  · exact Eventually.of_forall fun q => ⟨fun _ => good, fun _ i => by
      linarith [(abs_le.mp (err q i)).1,good i]⟩
  · obtain ⟨i,hi⟩ := not_forall.mp good
    have hp : 0 < v i := lt_of_not_ge hi
    filter_upwards [he.eventually (gt_mem_nhds (show 0 < v i / 2 by linarith))] with q hq
    refine ⟨fun all => ?_,fun hh => (good hh).elim⟩
    exfalso
    linarith [(abs_le.mp (err q i)).2,all i]

def score {d : ℕ} (t : ℝ) (x y : Space d) := t * (‖x‖*‖y‖) - ⟪x,y⟫_ℝ
def slack (d q : ℕ) : ℝ := 2*((d:ℝ)+1)/q

theorem score_error {d q : ℕ} {t : ℝ} (ht : |t| ≤ 1) (hq : 0 < q)
    {x y : Coordinates d} (hx : ∀ j, x j ∈ Icc (-1:ℝ) 1) (hy : ∀ j, y j ∈ Icc (-1:ℝ) 1) :
    |score t (vec x) (vec y) - score t (center (encode hq x)) (center (encode hq y))| ≤ 2*slack d q := by
  obtain ⟨hi,hn⟩ := bilinear_errors (vec_norm hx) (center_norm (encode hq y))
    (vec_error hq hx) (vec_error hq hy)
  have eqn : 2*radius d*(radius d*(1/(q:ℝ))) = slack d q := by
    unfold slack; rw [show 2*radius d*(radius d*(1/(q:ℝ))) = 2*(radius d)^2/q by ring,
      radius,Real.sq_sqrt (by positivity)]
  rw [eqn] at hi hn
  unfold score
  rw [show t*(‖vec x‖*‖vec y‖) - _ - (t*(_*_) - _) =
    t*(‖vec x‖*‖vec y‖-‖center (encode hq x)‖*‖center (encode hq y)‖) -
    (⟪vec x,vec y⟫_ℝ-⟪center (encode hq x),center (encode hq y)⟫_ℝ) by ring]
  refine (abs_sub ..).trans ?_
  rw [abs_mul]
  linarith [mul_le_mul_of_nonneg_right ht (abs_nonneg (‖vec x‖*‖vec y‖-‖center (encode hq x)‖*‖center (encode hq y)‖))]

theorem ball_error {d q : ℕ} (hq : 0 < q) {x : Coordinates d} (hx : ∀ j, x j ∈ Icc (-1:ℝ) 1) :
    |‖vec x‖ ^ 2 - ‖center (encode hq x)‖ ^ 2| ≤ slack d q := by
  have h := (bilinear_errors (vec_norm hx) (center_norm (encode hq x))
    (vec_error hq hx) (vec_error hq hx)).2
  rw [show 2*radius d*(radius d*(1/(q:ℝ))) = 2*(radius d)^2/q by ring, radius,
    Real.sq_sqrt (by positivity)] at h
  simpa only [pow_two,slack] using h

end
end SampleDiameter

open Set MeasureTheory Real Filter
open scoped ENNReal Topology InnerProductSpace
namespace SampleDiameter
noncomputable section

abbrev Sample (n d : ℕ) := Fin n → Coordinates d
def passes {n d : ℕ} (t ε : ℝ) (x : Fin n → Space d) : Prop :=
  (∀ i, ‖x i‖^2-1 ≤ ε) ∧ (∀ i j, score t (x i) (x j) ≤ 2*ε)
def accepted {n d : ℕ} (t : ℝ) : Set (Sample n d) := {x | passes t 0 fun i => vec (x i)}
def nodes (n d q : ℕ) (t : ℝ) : Finset (Fin n → Grid d q) := by
  classical
  exact Finset.univ.filter (fun a => passes t (slack d q) fun i => center (a i))

theorem accepted_meas {n d : ℕ} (t : ℝ) : MeasurableSet (accepted (n:=n) (d:=d) t) := by
  change MeasurableSet {x : Sample n d | (∀ i, _) ∧ (∀ i j, _)}
  apply MeasurableSet.inter
  · have hm (i : Fin n) : MeasurableSet {x : Sample n d | ‖vec (x i)‖^2-1 ≤ 0} :=
      measurableSet_le (by unfold vec; fun_prop) measurable_const
    exact (show (fun x : Sample n d => ∀ i, ‖vec (x i)‖^2-1 ≤ 0) =
      ⋂ i, {x : Sample n d | ‖vec (x i)‖^2-1 ≤ 0} by apply Set.ext; intro x; simp only [Set.mem_iInter, Set.mem_setOf_eq] <;> rfl).symm ▸ MeasurableSet.iInter hm
  · have hm (i j : Fin n) : MeasurableSet {x : Sample n d | score t (vec (x i)) (vec (x j)) ≤ 2*0} :=
      measurableSet_le (by unfold score vec; fun_prop) measurable_const
    exact (show (fun x : Sample n d => ∀ i j, score t (vec (x i)) (vec (x j)) ≤ 2*0) =
      ⋂ i, ⋂ j, {x : Sample n d | score t (vec (x i)) (vec (x j)) ≤ 2*0} by apply Set.ext; intro x; simp only [Set.mem_iInter, Set.mem_setOf_eq] <;> rfl).symm ▸
      MeasurableSet.iInter fun i => MeasurableSet.iInter (hm i)

theorem sample_support (n d : ℕ) : ∀ᵐ x ∂sampleCube n d, ∀ i j, x i j ∈ Icc (-1:ℝ) 1 := by
  have h : ∀ᵐ y ∂cube d, ∀ j, y j ∈ Icc (-1:ℝ) 1 := by
    apply eventually_all.mpr; intro j
    exact (Measure.quasiMeasurePreserving_eval (fun _ : Fin (d+1) => coordinateLaw) j).ae
      (ae_restrict_mem measurableSet_Icc)
  apply eventually_all.mpr; intro i
  exact (Measure.quasiMeasurePreserving_eval (fun _ : Fin n => cube d) i).ae h

theorem count_mass {n d q : ℕ} (hq : 0 < q) (A : Finset (Fin n → Grid d q)) :
    (sampleCube n d).real (encodeAll hq ⁻¹' (A : Set _)) =
      A.card * ((2 / (q:ℝ))^(d+1))^n := by
  classical
  have hm : Measurable (encodeAll (n:=n) (d:=d) hq) :=
    measurable_pi_lambda _ fun i => (encode_meas hq).comp (measurable_pi_apply i)
  have mass (a : Fin n → Grid d q) :
      ((sampleCube n d).map (encodeAll hq)) {a} = ((ENNReal.ofReal (2 / (q:ℝ)))^(d+1))^n := by
    rw [Measure.map_apply hm (measurableSet_singleton a), sample_mass]
  rw [Measure.real, ← Measure.map_apply hm A.measurableSet,← sum_measure_singleton]
  simp [mass, ENNReal.toReal_ofReal (by positivity : 0 ≤ 2 / (q:ℝ))]

theorem grid_volume (n d : ℕ) (t : ℝ) (ht : |t| ≤ 1) :
    Tendsto (fun k : ℕ => ((nodes n d (k+1) t).card : ℝ)*((2/((k+1:ℕ):ℝ))^(d+1))^n)
      atTop (𝓝 ((sampleCube n d).real (accepted t))) := by
  let T (k : ℕ) : Set (Sample n d) :=
    encodeAll (Nat.zero_lt_succ k) ⁻¹' (nodes n d (k+1) t : Set _)
  have he : Tendsto (fun k : ℕ => slack d (k+1)) atTop (𝓝 0) :=
    (tendsto_const_div_atTop_nhds_zero_nat (2*((d:ℝ)+1))).comp (tendsto_add_atTop_nat 1)
  have he2 : Tendsto (fun k : ℕ => 2*slack d (k+1)) atTop (𝓝 0) := by simpa using he.const_mul 2
  have hm (k : ℕ) : MeasurableSet (T k) :=
    (measurable_pi_lambda _ fun i => (encode_meas (Nat.zero_lt_succ k)).comp (measurable_pi_apply i))
      (nodes n d (k+1) t).measurableSet
  have h := measure_converges (sampleCube n d) (accepted t) T (accepted_meas t) hm (by
    filter_upwards [sample_support n d] with x hx
    have hb := test_eventually (fun i => ‖vec (x i)‖^2-1)
      (fun k i => ‖center (encode (Nat.zero_lt_succ k) (x i))‖^2-1) _ he
      (fun k i => by simpa using ball_error (Nat.zero_lt_succ k) (hx i))
    have ha := test_eventually (fun p : Fin n × Fin n => score t (vec (x p.1)) (vec (x p.2)))
      (fun k p => score t (center (encode (Nat.zero_lt_succ k) (x p.1)))
        (center (encode (Nat.zero_lt_succ k) (x p.2)))) _ he2
      (fun k p => score_error ht (Nat.zero_lt_succ k) (hx p.1) (hx p.2))
    filter_upwards [hb,ha] with k hk hl
    simpa [T,nodes,accepted,passes,encodeAll,Prod.forall] using and_congr hk hl)
  simpa only [T,count_mass] using h

end
end SampleDiameter

open Set MeasureTheory Real Filter Metric
open scoped ENNReal Topology InnerProductSpace
namespace SampleDiameter
noncomputable section
variable {d n : ℕ}
def region (d : ℕ) : Set (Coordinates d) := vec ⁻¹' closedBall (0:Space d) 1
def ballMass (d : ℕ) := (cube d).restrict (region d)
def ray {d : ℕ} (x : Coordinates d) := direction (vec x)
def area (d : ℕ) : Measure (Sphere d) := (volume : Measure (Space d)).toSphere
theorem vec_meas : Measurable (@vec d) := (PiLp.volume_preserving_toLp (Fin (d+1))).measurable
theorem region_meas (d : ℕ) : MeasurableSet (region d) := vec_meas measurableSet_closedBall
theorem ray_meas : Measurable (@ray d) := direction_meas.comp vec_meas

theorem ball_pushforward (d : ℕ) :
    (ballMass d).map vec = (volume : Measure (Space d)).restrict (ball 0 1) := by
  have sub : region d ⊆ pi univ fun _ : Fin (d+1) => Icc (-1:ℝ) 1 := by
    intro x hx
    have h : ‖vec x‖ ≤ 1 := by simpa [region,mem_closedBall,dist_zero_right] using hx
    exact mem_univ_pi.mpr fun j => abs_le.mp ((PiLp.norm_apply_le (vec x) j).trans h)
  have eqLaw : ballMass d = (volume : Measure (Coordinates d)).restrict (region d) := by
    unfold ballMass cube coordinateLaw
    rw [← Measure.restrict_pi_pi, Measure.restrict_restrict (region_meas d), inter_eq_left.mpr sub]
    rfl
  have ae : (closedBall (0:Space d) 1 : Set _) =ᵐ[volume] ball 0 1 := by
    apply ae_eq_set.mpr
    exact ⟨by rw [closedBall_sdiff_ball]; exact Measure.addHaar_sphere _ _ _,
      by rw [sdiff_eq_empty.mpr ball_subset_closedBall,measure_empty]⟩
  rw [eqLaw,region,← Measure.restrict_map vec_meas measurableSet_closedBall,
    show Measure.map (@vec d) volume = volume from (PiLp.volume_preserving_toLp (Fin (d+1))).map_eq]
  exact Measure.restrict_congr_set ae

theorem area_ray (d : ℕ) : area d =
    (Module.finrank ℝ (Space d) : ℝ≥0∞) • (ballMass d).map ray := by
  have comp : (ballMass d).map ray = ((ballMass d).map vec).map direction :=
    (Measure.map_map direction_meas vec_meas).symm
  rw [comp,ball_pushforward]
  exact Measure.ext fun s hs => (radial_measure s hs)

theorem pair_iff {x y : Space d} (hx : x ≠ 0) (hy : y ≠ 0) {r : ℝ} (hr : 0 ≤ r) :
    dist (direction x) (direction y) ≤ r ↔ score (1-r^2/2) x y ≤ 0 := by
  have px := norm_pos_iff.mpr hx
  have py := norm_pos_iff.mpr hy
  have hn (z : Sphere d) : ‖(z : Space d)‖ = 1 := mem_sphere_zero_iff_norm.mp z.property
  have ip : ⟪((direction x : Sphere d) : Space d), ((direction y : Sphere d) : Space d)⟫_ℝ =
      ⟪x,y⟫_ℝ/(‖x‖*‖y‖) := by simp [direction,hx,hy,real_inner_smul_left,real_inner_smul_right]; ring
  have eqn : dist (direction x) (direction y)^2 = 2 - 2*(⟪x,y⟫_ℝ/(‖x‖*‖y‖)) := by
    change ‖((direction x : Sphere d) : Space d)-((direction y : Sphere d) : Space d)‖^2 = _
    rw [norm_sub_sq_real,ip,hn,hn]; ring
  have equiv : dist (direction x) (direction y) ≤ r ↔ dist (direction x) (direction y)^2 ≤ r^2 :=
    (sq_le_sq₀ dist_nonneg hr).symm
  rw [equiv,eqn]; unfold score
  have prodpos := mul_pos px py
  constructor
  · intro h
    have b : 1-r^2/2 ≤ ⟪x,y⟫_ℝ/(‖x‖*‖y‖) := by linarith
    linarith [(le_div_iff₀ prodpos).mp b]
  · intro h
    have b : 1-r^2/2 ≤ ⟪x,y⟫_ℝ/(‖x‖*‖y‖) := (le_div_iff₀ prodpos).mpr (by linarith)
    linarith

end
end SampleDiameter

open Set MeasureTheory Real Filter Metric
open scoped ENNReal Topology InnerProductSpace
namespace SampleDiameter
noncomputable section
variable {d n : ℕ}
abbrev sphericalProduct (n d : ℕ) := Measure.pi fun _ : Fin n => area d
def diameterEvent (n d : ℕ) (r : ℝ) : Set (Fin n → Sphere d) := {u | ∀ i j, dist (u i) (u j) ≤ r}
theorem diameter_meas (r : ℝ) : MeasurableSet (diameterEvent n d r) := by
  have h (i j : Fin n) : MeasurableSet {x : Fin n → Sphere d | dist (x i) (x j) ≤ r} :=
    measurableSet_le (by fun_prop) measurable_const
  have eqn : diameterEvent n d r = ⋂ i, ⋂ j, {x : Fin n → Sphere d | dist (x i) (x j) ≤ r} := by
    apply Set.ext; intro x; simp only [diameterEvent,mem_iInter,mem_setOf_eq]
  rw [eqn]; exact MeasurableSet.iInter fun i => MeasurableSet.iInter (h i)
instance ball_finite : IsFiniteMeasure (ballMass d) := by unfold ballMass; infer_instance
instance area_finite : IsFiniteMeasure (area d) := by unfold area; infer_instance

theorem product_ray (n d : ℕ) :
    sphericalProduct n d = (Module.finrank ℝ (Space d) : ℝ≥0∞)^n •
      (Measure.pi fun _ : Fin n => ballMass d).map (fun x i => ray (x i)) := by
  rw [Measure.pi_map_pi (fun _ : Fin n => ray_meas.aemeasurable)]
  apply Measure.pi_eq
  intro s hs
  simp only [Measure.smul_apply,smul_eq_mul,Measure.pi_pi,area_ray,Finset.prod_mul_distrib,
    Finset.prod_const,Finset.card_univ,Fintype.card_fin]

theorem balls_ae : ∀ᵐ x ∂Measure.pi (fun _ : Fin n => ballMass d), ∀ i, vec (x i) ≠ 0 := by
  have h : ∀ᵐ x ∂(ballMass d).map vec, x ≠ 0 := by
    rw [ball_pushforward]; exact ae_restrict_of_ae (volume.ae_ne 0)
  exact eventually_all.mpr fun i =>
    (Measure.quasiMeasurePreserving_eval (fun _ : Fin n => ballMass d) i).ae
      (ae_of_ae_map vec_meas.aemeasurable h)

theorem joint_mass {r : ℝ} (hr : 0 ≤ r) :
    sphericalProduct n d (diameterEvent n d r) = (Module.finrank ℝ (Space d) : ℝ≥0∞)^n *
      sampleCube n d (accepted (1-r^2/2)) := by
  let B : Set (Sample n d) := univ.pi (fun _ => region d)
  let A : Set (Sample n d) := {x | ∀ i j, score (1-r^2/2) (vec (x i)) (vec (x j)) ≤ 0}
  have hmA : MeasurableSet A := by
    have h (i j : Fin n) : MeasurableSet {x : Sample n d | score (1-r^2/2) (vec (x i)) (vec (x j)) ≤ 0} :=
      measurableSet_le (by unfold score vec; fun_prop) measurable_const
    have eqn : A = ⋂ i, ⋂ j, {x : Sample n d | score (1-r^2/2) (vec (x i)) (vec (x j)) ≤ 0} := by
      apply Set.ext; intro; simp only [A,mem_iInter,mem_setOf_eq]
    rw [eqn]; exact MeasurableSet.iInter fun i => MeasurableSet.iInter (h i)
  have eqn : A ∩ B = accepted (1-r^2/2) := by
    ext x
    simp [A,B,accepted,passes,region,mem_closedBall,dist_zero_right,and_comm]
  have hm : Measurable (fun (x : Sample n d) i => ray (x i)) :=
    measurable_pi_lambda _ fun i => ray_meas.comp (measurable_pi_apply i)
  rw [product_ray,Measure.smul_apply,smul_eq_mul,Measure.map_apply hm (diameter_meas r)]
  congr 1
  calc
    _ = (Measure.pi fun _ : Fin n => ballMass d) A := by
      apply measure_congr
      filter_upwards [balls_ae (n:=n) (d:=d)] with x hx
      apply propext
      change (∀ i j, dist (direction (vec (x i))) (direction (vec (x j))) ≤ r) ↔ _
      exact forall_congr' fun i => forall_congr' fun j => pair_iff (hx i) (hx j) hr
    _ = _ := by
      rw [show (Measure.pi fun _ : Fin n => ballMass d) = (sampleCube n d).restrict B from
        (Measure.restrict_pi_pi _ _).symm,Measure.restrict_apply hmA,eqn]

end
end SampleDiameter

open Set MeasureTheory Real Filter Metric
open scoped ENNReal Topology InnerProductSpace
namespace SampleDiameter
noncomputable section
variable {n d : ℕ}

def uniform (d : ℕ) : Measure (Sphere d) := ((area d) univ)⁻¹ • area d
theorem area_nonzero (d : ℕ) : area d univ ≠ 0 := by
  rw [Ne,Measure.measure_univ_eq_zero]; exact Measure.toSphere_ne_zero _
instance uniform_prob : IsProbabilityMeasure (uniform d) :=
  ⟨by simp [uniform,ENNReal.inv_mul_cancel (area_nonzero d) (measure_ne_top _ _)]⟩

theorem normalize_joint (S : Set (Fin n → Sphere d)) :
    (Measure.pi fun _ : Fin n => uniform d).real S =
    (sphericalProduct n d).real S / (sphericalProduct n d).real univ := by
  have h : Measure.pi (fun _ : Fin n => uniform d) =
      (((area d) univ)⁻¹)^n • sphericalProduct n d := by
    apply Measure.pi_eq
    intro s hs
    simp [uniform,Measure.pi_pi,Finset.prod_mul_distrib]
  rw [h]
  simp [sphericalProduct,Measure.pi_univ,Measure.real,ENNReal.toReal_mul,ENNReal.toReal_inv,ENNReal.toReal_pow,div_eq_inv_mul]

theorem dist_le_two (x y : Sphere d) : dist x y ≤ 2 := by
  have a := norm_sub_le (x : Space d) (y : Space d)
  rw [mem_sphere_zero_iff_norm.mp x.property,mem_sphere_zero_iff_norm.mp y.property] at a
  change ‖(x : Space d) - (y : Space d)‖ ≤ 2
  linarith
theorem diameter_two (n d : ℕ) : diameterEvent n d 2 = univ := by
  apply eq_univ_of_forall; intro x i j; exact dist_le_two _ _
theorem diameter_clamp (r : ℝ) : diameterEvent n d (min r 2) = diameterEvent n d r := by
  ext x; exact ⟨fun h i j => (h i j).trans (min_le_left ..), fun h i j => le_min (h i j) (dist_le_two _ _)⟩

theorem sphere_answer (n d : ℕ) {r : ℝ} (hr : 0 ≤ r) :
    Tendsto (fun k : ℕ => ((nodes n d (k+1) (1-(min r 2)^2/2)).card : ℝ) /
        (nodes n d (k+1) (-1)).card) atTop
      (𝓝 ((Measure.pi fun _ : Fin n => uniform d).real (diameterEvent n d r))) := by
  let t := 1-(min r 2)^2/2
  have hmin : 0 ≤ min r 2 := le_min hr (by norm_num)
  have ht : |t| ≤ 1 := by
    rw [abs_le]; dsimp [t]; constructor
    · nlinarith [sq_nonneg (min r 2),mul_nonneg (sub_nonneg.mpr (min_le_right r 2)) (show 0 ≤ 2+min r 2 by linarith)]
    · nlinarith [sq_nonneg (min r 2)]
  let P := sphericalProduct n d
  let V := sampleCube n d
  let c : ℝ := Module.finrank ℝ (Space d)
  have hc : c ≠ 0 := by dsimp only [c]; exact_mod_cast (Module.finrank_pos (R:=ℝ) (M:=Space d)).ne'
  have eqnum : P.real (diameterEvent n d r) = c^n * V.real (accepted t) := by
    rw [← diameter_clamp r,Measure.real,joint_mass hmin]
    simp only [Measure.real,c,V,t,ENNReal.toReal_mul,ENNReal.toReal_pow,ENNReal.toReal_natCast]
  have eqden : P.real univ = c^n * V.real (accepted (-1)) := by
    rw [← diameter_two n d,Measure.real,joint_mass (by norm_num : (0:ℝ) ≤ 2)]
    norm_num only [Measure.real,c,V,ENNReal.toReal_mul,ENNReal.toReal_pow,ENNReal.toReal_natCast]
  have htotal : P.real univ ≠ 0 := by
    simp only [P,sphericalProduct,Measure.real,Measure.pi_univ,Finset.prod_const,Finset.card_univ,Fintype.card_fin,ENNReal.toReal_pow]
    exact pow_ne_zero _ (ENNReal.toReal_ne_zero.mpr ⟨area_nonzero d,measure_ne_top _ _⟩)
  have hv : V.real (accepted (-1)) ≠ 0 := fun h => htotal (by rw [eqden,h,mul_zero])
  have h := (grid_volume n d t ht).div (grid_volume n d (-1) (by norm_num)) hv
  rw [normalize_joint]
  change Tendsto _ _ (𝓝 (P.real _ / P.real _))
  rw [eqnum,eqden,mul_div_mul_left _ _ (pow_ne_zero _ hc)]
  apply h.congr
  intro k
  exact mul_div_mul_right _ _ (by positivity)
end
end SampleDiameter

theorem SampleDiameter.count_eq (n d q : ℕ) (t : ℝ) :
    OMA.S_mo_417290.count n d q t = (SampleDiameter.nodes n d q t).card := by
  classical
  unfold OMA.S_mo_417290.count SampleDiameter.nodes
  apply congrArg (Finset.card (α := Fin n → SampleDiameter.Grid d q))
  apply Finset.ext
  intro a
  constructor
  · intro h
    apply Finset.mem_filter.mpr
    exact ⟨Finset.mem_univ _, (Finset.mem_filter.mp h).2⟩
  · intro h
    apply Finset.mem_filter.mpr
    exact ⟨Finset.mem_univ _, (Finset.mem_filter.mp h).2⟩

theorem OMA.solution : type_of% @OMA.S_mo_417290.main := by
  intro n d _ r hr
  simp only [SampleDiameter.count_eq]
  exact SampleDiameter.sphere_answer n d hr.le
