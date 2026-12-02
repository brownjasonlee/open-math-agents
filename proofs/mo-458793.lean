import OMAStatements.S_mo_458793
import Mathlib

/-!
# Almost-sure simultaneous coverage by shrinking random disks

At time N = 4^j use nested finite covers with slack proportional to 1/√N.
The miss probability for one representative is O(1/√N) on the circle and
O_r(1/N) on each closed inner disk. Each mesh consequently has uniformly
bounded expected gap count. Fresh independent groups give a positive
probability, depending only on K, of repairing any observed set of at most
K gaps. Monotonicity forces the survival probability to tend to zero.

Sources: MathOverflow 458793 and its affirmative answer (jvvk, answer 516236).
The interior/rim decomposition also appears in registry reduction PR 169741.
-/

open MeasureTheory ProbabilityTheory Metric Set Filter
open scoped Topology RealInnerProductSpace ENNReal
namespace RandomDiskRim

abbrev Plane := EuclideanSpace ℝ (Fin 2)
abbrev disk : Set Plane := closedBall 0 1

/-- Given a bound on the expected number of outstanding cells, a positive chance of
clearing any bounded number per scale suffices, even when that chance depends on K. -/
theorem extinction (p : ℕ → ℝ) (hanti : Antitone p) (hnonneg : ∀ j, 0 ≤ p j)
    (C : ℝ) (hloss : ∀ K : ℕ, 0 < K → ∃ ε : ℝ, 0 < ε ∧
      ∀ᶠ j in atTop, ε * (p j - C / K) ≤ p j - p (j+1)) :
    Tendsto p atTop (𝓝 0) := by
  let q := ⨅ j, p j
  have hlim : Tendsto p atTop (𝓝 q) :=
    tendsto_atTop_ciInf hanti ⟨0, by simpa [lowerBounds] using hnonneg⟩
  have hshift := (tendsto_add_atTop_iff_nat 1).mpr hlim
  have hq : 0 ≤ q := le_of_tendsto_of_tendsto' tendsto_const_nhds hlim hnonneg
  have hK (K : ℕ) (h : 0 < K) : q ≤ C / K := by
    obtain ⟨ε, he, hε⟩ := hloss K h
    have hle := le_of_tendsto_of_tendsto
      (tendsto_const_nhds.mul (hlim.sub (tendsto_const_nhds (x := C / (K : ℝ)))))
      (hlim.sub hshift) hε
    nlinarith
  have hdiv : Tendsto (fun K : ℕ => C / (K : ℝ)) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop tendsto_natCast_atTop_atTop
  have hzero : q ≤ 0 := le_of_tendsto_of_tendsto tendsto_const_nhds hdiv
    ((eventually_gt_atTop 0).mono hK)
  rwa [le_antisymm hzero hq] at hlim

/-- An inward half-ball supplies the correct leading coefficient at a rim point. -/
theorem inward_hit (p u : Plane) (hp : ‖p‖ = 1) {s : ℝ} (hs : 0 ≤ s) (hs' : s ≤ 1)
    (hu : ‖u‖ < s - s^2) (hin : ⟪p, u⟫ ≤ 0) :
    (1-s^2) • p + u ∈ disk ∩ ball p s := by
  have ha : 0 ≤ 1-s^2 := by nlinarith [mul_nonneg hs (sub_nonneg.mpr hs')]
  have hnorm : ‖(1-s^2) • p‖ = 1-s^2 := by
    rw [norm_smul, Real.norm_of_nonneg ha, hp, mul_one]
  constructor
  · rw [mem_closedBall, dist_zero_right]
    have hh := norm_add_sq_real ((1-s^2) • p) u
    rw [hnorm, real_inner_smul_left] at hh
    have hu' : ‖u‖ ≤ s := by nlinarith [sq_nonneg s]
    have hsq := sq_le_sq' (by linarith [norm_nonneg u] : -s ≤ ‖u‖) hu'
    have hfac := mul_nonneg (sq_nonneg s) ha
    nlinarith [mul_nonpos_of_nonneg_of_nonpos ha hin, norm_nonneg ((1-s^2) • p + u)]
  · rw [mem_ball, dist_eq_norm]
    have hid : (1-s^2) • p + u - p = u - (s^2) • p := by
      rw [sub_smul, one_smul]; abel
    rw [hid]
    have hb := norm_sub_le u (s^2 • p)
    rw [norm_smul, Real.norm_of_nonneg (sq_nonneg s), hp, mul_one] at hb
    linarith

theorem boundary_probability (p : Plane) (hp : ‖p‖ = 1) {s : ℝ} (hs : 0 ≤ s) (hs' : s ≤ 1) :
    (s - s^2)^2 / 2 ≤ (cond volume disk).real (ball p s) := by
  let c := (1-s^2) • p
  let H := (fun u => c + u) ⁻¹' (disk ∩ ball p s)
  have hcover : ball (0 : Plane) (s-s^2) ⊆ H ∪ (fun u => -u) ⁻¹' H := by
    intro u hu
    rw [mem_ball, dist_zero_right] at hu
    by_cases h : ⟪p, u⟫ ≤ 0
    · exact Or.inl (inward_hit p u hp hs hs' hu h)
    · exact Or.inr (inward_hit p (-u) hp hs hs' (by simpa using hu) (by simp; linarith))
  have hvol : volume (ball (0 : Plane) (s-s^2)) ≤
      volume (disk ∩ ball p s) + volume (disk ∩ ball p s) := by
    calc
      _ ≤ volume (H ∪ (fun u => -u) ⁻¹' H) := measure_mono hcover
      _ ≤ volume H + volume ((fun u => -u) ⁻¹' H) := measure_union_le _ _
      _ = _ := by rw [Measure.measure_preimage_neg, show volume H = _ from measure_preimage_add volume c (disk ∩ ball p s)]
  have hfin : volume (disk ∩ ball p s) ≠ ⊤ :=
    ne_top_of_le_ne_top measure_closedBall_lt_top.ne (measure_mono inter_subset_left)
  have hnonneg : 0 ≤ s - s^2 := by nlinarith [mul_nonneg hs (sub_nonneg.mpr hs')]
  have hh := ENNReal.toReal_mono (ENNReal.add_ne_top.mpr ⟨hfin, hfin⟩) hvol
  rw [EuclideanSpace.volume_ball_fin_two, ENNReal.toReal_add hfin hfin] at hh
  simp [ENNReal.toReal_ofReal hnonneg, Real.pi_pos.le] at hh
  rw [Measure.real_def, cond_apply measurableSet_closedBall, ENNReal.toReal_mul,
    ENNReal.toReal_inv]
  simp [EuclideanSpace.volume_closedBall_fin_two, Real.pi_pos.le]
  calc
    _ ≤ (volume (disk ∩ ball p s)).toReal / Real.pi := by
      apply (le_div_iff₀ Real.pi_pos).mpr
      linarith
    _ = _ := by ring

/-- Allow d units of slack to cover an entire cell around its representative. -/
theorem early_hit (p : Plane) (hp : ‖p‖ = 1) {r d : ℝ} (hd : 0 ≤ d) (hdr : d ≤ r)
    (hr : r ≤ 1) :
    r^2 / 2 - r*d - r^3 ≤ (cond volume disk).real (ball p (r-d)) := by
  let s := r-d
  have hs : 0 ≤ s := sub_nonneg.mpr hdr
  have hsr : s ≤ r := by dsimp [s]; linarith
  have hcube : s^3 ≤ r^3 := pow_le_pow_left₀ hs hsr _
  have hpoly : s^2 / 2 - s^3 ≤ (s - s^2)^2 / 2 := by nlinarith [sq_nonneg (s^2)]
  refine le_trans ?_ (hpoly.trans (boundary_probability p hp hs (hsr.trans hr)))
  dsimp [s] at *
  nlinarith [sq_nonneg d]

/-- Exponential miss bound in the arbitrary probability space of the registered problem. -/
theorem miss_block {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω) [IsProbabilityMeasure μ]
    (X : ℕ → Ω → Plane) (hm : ∀ i, Measurable (X i)) (hi : iIndepFun X μ)
    (law : ∀ i, μ.map (X i) = cond volume disk) (I : Finset ℕ)
    (A : ℕ → Set Plane) (hA : ∀ i ∈ I, MeasurableSet (A i)) (b : ℕ → ℝ)
    (hb : ∀ i ∈ I, b i ≤ (cond volume disk).real (A i)) :
    μ.real (⋂ i ∈ I, X i ⁻¹' (A i)ᶜ) ≤ Real.exp (-(∑ i ∈ I, b i)) := by
  rw [Measure.real_def, hi.measure_inter_preimage_eq_mul I (fun i h => (hA i h).compl),
    ENNReal.toReal_prod, ← Finset.sum_neg_distrib, Real.exp_sum]
  apply Finset.prod_le_prod (fun _ _ => ENNReal.toReal_nonneg)
  intro i h
  change μ.real ((X i ⁻¹' A i)ᶜ) ≤ _
  rw [probReal_compl_eq_one_sub ((hA i h).preimage (hm i))]
  have hlaw : μ.real (X i ⁻¹' A i) = (cond volume disk).real (A i) := by
    simp only [← law i, Measure.real_def, Measure.map_apply (hm i) (hA i h)]
  rw [hlaw]
  linarith [hb i h, Real.add_one_le_exp (-b i)]

noncomputable def radius (i : ℕ) : ℝ := 1 / Real.sqrt ((i : ℝ) + 1)

private theorem radius_sum (N : ℕ) :
    (∑ i ∈ Finset.range N, radius i) ≤ 2 * Real.sqrt N := by
  induction N with
  | zero => simp
  | succ N ih =>
    rw [Finset.sum_range_succ, Nat.cast_succ]
    have hp : 0 < Real.sqrt ((N:ℝ)+1) := Real.sqrt_pos.2 (by positivity)
    have hm := Real.sqrt_le_sqrt (by linarith : (N:ℝ) ≤ N+1)
    have hsq := Real.sq_sqrt (show 0 ≤ (N:ℝ)+1 by positivity)
    have hs := Real.sq_sqrt (Nat.cast_nonneg (α := ℝ) N)
    have ha : radius N ≤ 2 * (Real.sqrt ((N:ℝ)+1) - Real.sqrt N) := by
      apply (div_le_iff₀ hp).2
      nlinarith [sq_nonneg (Real.sqrt ((N:ℝ)+1) - Real.sqrt N)]
    linarith

private theorem cubic_step {x y : ℝ} (hx : 0 < x) (hy : 0 < y) (hxy : x ≤ y)
    (hd : y^2 - x^2 = 1) : (1/y)^3 ≤ 2/x - 2/y := by
  have h : x*(y+x) ≤ 2*y^2 := by nlinarith [mul_nonneg (sub_nonneg.mpr hxy) (by linarith : 0 ≤ x+2*y)]
  have hid : (y+x)*(y-x) = 1 := by nlinarith
  have hmul := mul_le_mul_of_nonneg_right h (sub_nonneg.mpr hxy)
  have hid' : x*(y+x)*(y-x) = x := by rw [mul_assoc, hid, mul_one]
  rw [hid'] at hmul
  field_simp
  nlinarith

private theorem cube_sum_aux (N : ℕ) :
    (∑ i ∈ Finset.range (N+1), (radius i)^3) ≤ 3 - 2 * radius N := by
  induction N with
  | zero => norm_num [radius]
  | succ N ih =>
    rw [Finset.sum_range_succ]
    let x := Real.sqrt ((N:ℝ)+1)
    let y := Real.sqrt ((N:ℝ)+1+1)
    have hx : 0 < x := Real.sqrt_pos.2 (by positivity)
    have hy : 0 < y := Real.sqrt_pos.2 (by positivity)
    have hxy : x ≤ y := Real.sqrt_le_sqrt (by linarith)
    have hd : y^2-x^2 = 1 := by
      dsimp [x,y]; rw [Real.sq_sqrt (by positivity), Real.sq_sqrt (by positivity)]; ring
    have hh := cubic_step hx hy hxy hd
    change (∑ i ∈ Finset.range (N+1), radius i ^ 3) + radius (N+1)^3 ≤
      3 - 2 * radius (N+1)
    have h1 : radius N = 1/x := rfl
    have h2 : radius (N+1) = 1/y := by simp [radius, y]
    rw [h2]; rw [h1] at ih
    simp only [div_eq_mul_inv, one_mul] at hh ih ⊢
    linarith

theorem cube_sum (N : ℕ) : (∑ i ∈ Finset.range N, (radius i)^3) ≤ 3 := by
  cases N with
  | zero => simp
  | succ n =>
    have hp : 0 ≤ radius n := by unfold radius; positivity
    linarith [cube_sum_aux n]

private theorem square_sum (N : ℕ) :
    Real.log ((N : ℝ)+1) ≤ ∑ i ∈ Finset.range N, (radius i)^2 := by
  have h := log_add_one_le_harmonic N
  simp only [Nat.cast_succ, harmonic, Rat.cast_sum, Rat.cast_inv] at h
  apply h.trans
  apply Finset.sum_le_sum
  intro i _
  simp [radius, Real.sq_sqrt (show 0 ≤ (i:ℝ)+1 by positivity), one_div]

theorem total_hit_lower (N : ℕ) (d : ℝ) (hd : 0 ≤ d) (hscale : d * Real.sqrt N ≤ 1/16) :
    Real.log ((N:ℝ)+1)/2 - 25/8 ≤
      ∑ i ∈ Finset.range N, ((radius i)^2 / 2 - (radius i)*d - (radius i)^3) := by
  simp only [Finset.sum_sub_distrib, ← Finset.sum_div, ← Finset.sum_mul]
  have h := mul_le_mul_of_nonneg_right (radius_sum N) hd
  linarith [square_sum N, cube_sum N]

/-- Uniform probability bound for a rim cell to receive no sufficient certificate
from the first N disks. Actual containment can only make the miss probability smaller. -/
theorem first_batch_miss {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω) [IsProbabilityMeasure μ]
    (X : ℕ → Ω → Plane) (hm : ∀ i, Measurable (X i)) (hi : iIndepFun X μ)
    (law : ∀ i, μ.map (X i) = cond volume disk) (p : Plane) (hp : ‖p‖ = 1)
    (N : ℕ) {d : ℝ} (hd : 0 ≤ d) (hscale : d * Real.sqrt N ≤ 1/16) :
    μ.real (⋂ i ∈ Finset.range N, X i ⁻¹' (ball p (radius i - d))ᶜ) ≤
      Real.exp (25/8) / Real.sqrt ((N : ℝ)+1) := by
  have hb (i : ℕ) (h : i ∈ Finset.range N) : d ≤ radius i ∧ radius i ≤ 1 := by
    have hn : i + 1 ≤ N := Finset.mem_range.mp h
    have hsq := Real.sqrt_le_sqrt (show (i:ℝ)+1 ≤ (N:ℝ) by exact_mod_cast hn)
    have h1 := Real.sqrt_le_sqrt (show (1:ℝ) ≤ (i:ℝ)+1 by linarith [Nat.cast_nonneg (α := ℝ) i])
    rw [Real.sqrt_one] at h1
    unfold radius
    constructor
    · apply (le_div_iff₀ (Real.sqrt_pos.2 (by positivity))).2
      linarith [mul_le_mul_of_nonneg_left hsq hd]
    · exact (div_le_iff₀ (Real.sqrt_pos.2 (by positivity))).2 (by linarith)
  have h := miss_block μ X hm hi law (Finset.range N) (fun i => ball p (radius i-d))
    (fun _ _ => measurableSet_ball) _ (fun i h => early_hit p hp hd (hb i h).1 (hb i h).2)
  refine h.trans ?_
  have herr := total_hit_lower N d hd hscale
  have hs : Real.exp (Real.log ((N:ℝ)+1)/2) = Real.sqrt ((N:ℝ)+1) := by
    have hh := Real.exp_add (Real.log ((N:ℝ)+1)/2) (Real.log ((N:ℝ)+1)/2)
    rw [show Real.log ((N:ℝ)+1)/2 + Real.log ((N:ℝ)+1)/2 = Real.log ((N:ℝ)+1) by ring,
        Real.exp_log (by positivity)] at hh
    have hp' := Real.exp_pos (Real.log ((N:ℝ)+1)/2)
    nlinarith [Real.sq_sqrt (show 0 ≤ (N:ℝ)+1 by positivity), Real.sqrt_nonneg ((N:ℝ)+1)]
  rw [← hs, ← Real.exp_sub]
  exact Real.exp_le_exp.mpr (by linarith)

def missed {Ω : Type*} (X : ℕ → Ω → Plane) (N : ℕ) (d : ℝ) (p : Plane) : Set Ω :=
  ⋂ i ∈ Finset.range N, X i ⁻¹' (ball p (radius i - d))ᶜ

open Classical in
noncomputable def gapCount {Ω : Type*} (X : ℕ → Ω → Plane) (N : ℕ) (d : ℝ)
    {M : ℕ} (p : Fin M → Plane) (ω : Ω) : ℝ :=
  ∑ t, (missed X N d (p t)).indicator (1 : Ω → ℝ) ω

/-- Exact factorization for a finite family of hit events on disjoint groups of draws. -/
theorem grouped_hits {Ω ι : Type*} [MeasurableSpace Ω] (μ : Measure Ω) [IsProbabilityMeasure μ]
    (X : ℕ → Ω → Plane) (hm : ∀ i, Measurable (X i)) (hi : iIndepFun X μ)
    (blocks : ι → Finset ℕ) (disj : Pairwise (fun i j => Disjoint (blocks i) (blocks j)))
    (A : ι → Set Plane) (hA : ∀ t, MeasurableSet (A t)) (T : Finset ι) :
    μ (⋂ t ∈ T, ⋃ i ∈ blocks t, X i ⁻¹' A t) =
      ∏ t ∈ T, μ (⋃ i ∈ blocks t, X i ⁻¹' A t) := by
  classical
  let m (i : ℕ) := MeasurableSpace.comap (X i) inferInstance
  let H (t : ι) := ⋃ i ∈ blocks t, X i ⁻¹' A t
  have hH (t : ι) (S : Set ℕ) (hs : (blocks t : Set ℕ) ⊆ S) :
      MeasurableSet[⨆ i ∈ S, m i] (H t) := by
    apply (blocks t).measurableSet_biUnion
    intro i h
    have hle : m i ≤ ⨆ k ∈ S, m k := le_iSup_of_le i (le_iSup_of_le (hs h) le_rfl)
    exact hle _ (show MeasurableSet[m i] (X i ⁻¹' A t) from ⟨A t, hA t, rfl⟩)
  change μ (⋂ t ∈ T, H t) = ∏ t ∈ T, μ (H t)
  induction T using Finset.induction_on with
  | empty => simp
  | @insert t T ht ih =>
    let U : Set ℕ := ⋃ v ∈ T, (blocks v : Set ℕ)
    have hsep : Disjoint (blocks t : Set ℕ) U := by
      simp only [U, disjoint_iUnion_right]
      intro v hv
      exact Finset.disjoint_coe.mpr (disj (fun he => ht (he ▸ hv)))
    have hind := indep_iSup_of_disjoint (m := m) (fun i => (hm i).comap_le) hi.iIndep hsep
    have hmeas : MeasurableSet[⨆ i ∈ U, m i] (⋂ v ∈ T, H v) := by
      apply T.measurableSet_biInter
      intro v hv
      apply hH
      exact subset_iUnion₂_of_subset v hv Subset.rfl
    rw [Finset.set_biInter_insert, Finset.prod_insert ht,
      (hind.indepSet_of_measurableSet (hH t _ Subset.rfl) hmeas).measure_inter_eq_mul, ih]

def width (j : ℕ) := 2^j
def time (j : ℕ) := width j * width j
def slots (j : ℕ) := 128 * width j
noncomputable def scale (j : ℕ) : ℝ := 1 / width j
noncomputable def slack (j : ℕ) : ℝ := scale j / 16
theorem width_pos (j : ℕ) : 0 < width j := pow_pos (by decide) _
theorem width_succ (j : ℕ) : width (j+1) = 2 * width j := by simp [width, pow_succ, Nat.mul_comm]
theorem time_succ (j : ℕ) : time (j+1) = 4 * time j := by simp [time, width_succ]; ring
theorem slack_pos (j : ℕ) : 0 < slack j := by
  have := width_pos j
  unfold slack scale
  positivity
theorem slack_succ (j : ℕ) : slack (j+1) = slack j / 2 := by
  simp [slack, scale, width_succ]; ring
noncomputable def pointAt (θ : ℝ) : Plane :=
  Complex.orthonormalBasisOneI.repr (Complex.exp (θ * Complex.I))
theorem norm_pointAt (θ : ℝ) : ‖pointAt θ‖ = 1 := by simp [pointAt]
theorem dist_pointAt (x y : ℝ) : dist (pointAt x) (pointAt y) ≤ |x-y| := by
  rw [pointAt, pointAt, LinearIsometryEquiv.dist_map, dist_eq_norm]
  have h := @Real.norm_exp_I_mul_ofReal_sub_one_le (x-y)
  have eqn : Complex.exp ((x:ℂ)*Complex.I) - Complex.exp ((y:ℂ)*Complex.I) =
      (Complex.exp (Complex.I * ((x-y:ℝ):ℂ)) - 1) * Complex.exp ((y:ℂ)*Complex.I) := by
    rw [sub_mul, one_mul, ← Complex.exp_add]
    push_cast
    congr 2; ring
  rw [eqn, norm_mul, Complex.norm_exp_ofReal_mul_I, mul_one]
  exact h

noncomputable def mesh (j : ℕ) (t : Fin (slots j)) : Plane :=
  pointAt (-4 + t.val * slack j)

theorem mesh_covers (j : ℕ) {z : Plane} (hz : z ∈ sphere 0 1) :
    ∃ t, dist z (mesh j t) ≤ slack j := by
  let w := Complex.orthonormalBasisOneI.repr.symm z
  have hw : ‖w‖ = 1 := by
    rw [show ‖w‖ = ‖z‖ from Complex.orthonormalBasisOneI.repr.symm.norm_map z]
    simpa only [mem_sphere, dist_zero_right] using hz
  have he : pointAt w.arg = z := by
    have hh := Complex.norm_mul_exp_arg_mul_I w
    rw [hw] at hh
    simp only [Complex.ofReal_one, one_mul] at hh
    exact (congrArg Complex.orthonormalBasisOneI.repr hh).trans (Complex.orthonormalBasisOneI.repr.apply_symm_apply z)
  let v := (w.arg + 4) / slack j
  have hd := slack_pos j
  have hbounds := abs_le.mp (Complex.abs_arg_le_pi w)
  have hπ := Real.pi_lt_four
  have hv : 0 ≤ v := div_nonneg (by linarith) hd.le
  have hwidth : (slots j : ℝ) * slack j = 8 := by
    have hw' : (width j : ℝ) ≠ 0 := by exact_mod_cast (width_pos j).ne'
    simp [slots, slack, scale]; field_simp; ring
  have hlt : v < (slots j : ℝ) := (div_lt_iff₀ hd).mpr (by linarith)
  let t : Fin (slots j) := ⟨⌊v⌋₊, (Nat.floor_lt hv).mpr hlt⟩
  refine ⟨t, ?_⟩
  rw [← he]
  apply (dist_pointAt _ _).trans
  have lo := (le_div_iff₀ hd).mp (Nat.floor_le hv)
  have hi := (div_lt_iff₀ hd).mp (Nat.lt_floor_add_one v)
  change |w.arg - (-4 + (⌊v⌋₊:ℝ)*slack j)| ≤ slack j
  rw [abs_le]
  constructor <;> linarith

def parent (j : ℕ) (t : Fin (slots (j+1))) : Fin (slots j) :=
  ⟨t.val / 2, by
    have ht := t.isLt
    simp [slots, width_succ] at ht ⊢
    omega⟩

theorem dist_parent (j : ℕ) (t : Fin (slots (j+1))) :
    dist (mesh (j+1) t) (mesh j (parent j t)) ≤ slack j - slack (j+1) := by
  refine (dist_pointAt _ _).trans ?_
  have h₁ : 2*(t.val/2) ≤ t.val := by omega
  have h₂ : t.val ≤ 2*(t.val/2)+1 := by omega
  have h₁' : 2*((t.val/2:ℕ):ℝ) ≤ t.val := by exact_mod_cast h₁
  have h₂' : (t.val:ℝ) ≤ 2*((t.val/2:ℕ):ℝ)+1 := by exact_mod_cast h₂
  change |(-4 + (t.val:ℝ)*slack (j+1)) - (-4 + ((t.val/2:ℕ):ℝ)*slack j)| ≤ _
  rw [slack_succ, abs_le]
  constructor <;> nlinarith [slack_pos j, mul_le_mul_of_nonneg_right h₁' (slack_pos j).le,
    mul_le_mul_of_nonneg_right h₂' (slack_pos j).le]

section
variable {Ω : Type*} [MeasurableSpace Ω]
abbrev drawSpace (X : ℕ → Ω → Plane) (S : Set ℕ) : MeasurableSpace Ω :=
  ⨆ i ∈ S, MeasurableSpace.comap (X i) inferInstance

omit [MeasurableSpace Ω] in
theorem draw_meas (X : ℕ → Ω → Plane) {S : Set ℕ} {i : ℕ} (hi : i ∈ S)
    {B : Set Plane} (hB : MeasurableSet B) :
    MeasurableSet[drawSpace X S] (X i ⁻¹' B) :=
  (le_iSup_of_le i (le_iSup_of_le hi le_rfl) :
    MeasurableSpace.comap (X i) inferInstance ≤ drawSpace X S) _ ⟨B, hB, rfl⟩

theorem draw_le (X : ℕ → Ω → Plane) (hm : ∀ i, Measurable (X i)) (S : Set ℕ) :
    drawSpace X S ≤ ‹MeasurableSpace Ω› :=
  iSup_le (fun i => iSup_le (fun _ => (hm i).comap_le))

end

/-- Consecutive groups with strictly more than N/K draws. -/
def batch (N K b : ℕ) := Finset.Ico (N+b*(N/K+1)) (N+(b+1)*(N/K+1))

theorem batch_disjoint (N K : ℕ) {b c : ℕ} (h : b ≠ c) :
    Disjoint (batch N K b) (batch N K c) := by
  rw [Finset.disjoint_left]
  intro i hi hj
  obtain ⟨hl, hu⟩ := Finset.mem_Ico.mp hi
  obtain ⟨hl', hu'⟩ := Finset.mem_Ico.mp hj
  rcases lt_or_gt_of_ne h with hc | hc
  · have := Nat.mul_le_mul_right (N/K+1) (show b+1 ≤ c from hc)
    omega
  · have := Nat.mul_le_mul_right (N/K+1) (show c+1 ≤ b from hc)
    omega

theorem batch_mem {N K b i : ℕ} (hK : K ≤ N) (hb : b < K) (hi : i ∈ batch N K b) :
    N ≤ i ∧ i < 4*N := by
  obtain ⟨hl, hu⟩ := Finset.mem_Ico.mp hi
  have hh := Nat.mul_le_mul_right (N/K+1) (show b+1 ≤ K from hb)
  have hh' := Nat.div_mul_le_self N K
  rw [Nat.mul_add K, Nat.mul_one, Nat.mul_comm K (N/K)] at hh
  omega

theorem batch_card (N K b : ℕ) : (batch N K b).card = N/K+1 := by
  let q := N/K+1
  change (Finset.Ico (N+b*q) (N+(b+1)*q)).card = q
  rw [Nat.card_Ico, show N+(b+1)*q = (N+b*q)+q by ring, Nat.add_sub_cancel_left]

theorem sqrt_time (j : ℕ) : Real.sqrt (time j) = width j := by
  simp [time, ← sq, Real.sqrt_sq]
theorem radius_fresh {i j : ℕ} (hi : i < 4 * time j) : scale j/2 ≤ radius i := by
  have h : (i:ℝ)+1 ≤ (2*(width j:ℝ))^2 := by
    have hh : i+1 ≤ 4 * (width j * width j) := hi
    exact_mod_cast (show i+1 ≤ (2 * width j)^2 by nlinarith only [hh])
  have hh := Real.sqrt_le_sqrt h
  rw [Real.sqrt_sq (by positivity)] at hh
  have hw : (0:ℝ) < width j := by exact_mod_cast width_pos j
  unfold scale radius
  rw [div_div, mul_comm (width j : ℝ)]
  exact one_div_le_one_div_of_le (Real.sqrt_pos.mpr (by positivity)) hh

noncomputable def rank {α : Type*} (s : Finset α) (t : s) : ℕ := (Fintype.equivFin s t).val

theorem rank_lt {α : Type*} (s : Finset α) (t : s) : rank s t < s.card := by
  simpa [rank] using (Fintype.equivFin s t).isLt

def small {α : Type*} [Fintype α] (K : ℕ) : Finset (Finset α) := by
  classical
  exact Finset.univ.filter (fun s => s.Nonempty ∧ s.card ≤ K)

theorem mem_small {α : Type*} [Fintype α] (K : ℕ) (s : Finset α) :
    s ∈ small K ↔ s.Nonempty ∧ s.card ≤ K := by classical simp [small]

noncomputable def chance (K : ℕ) : ℝ := (1 - Real.exp (-(1/(64*(K:ℝ)))))^K

theorem chance_pos {K : ℕ} (hK : 0 < K) : 0 < chance K := by
  apply pow_pos
  apply sub_pos.mpr
  apply Real.exp_lt_one_iff.mpr
  exact neg_neg_of_pos (by positivity)

/-- Away from the edge, a ball of possible centers has its full Euclidean area. -/
theorem full_area (p : Plane) {s : ℝ} (hs : 0 ≤ s) (hp : ‖p‖ + s ≤ 1) :
    (cond volume disk).real (ball p s) = s^2 := by
  have hsub : ball p s ⊆ disk := by
    intro x hx
    rw [mem_closedBall, dist_zero_right]
    have h := dist_triangle x p 0
    simp only [dist_zero_right] at h
    exact le_of_lt (by linarith [mem_ball.mp hx])
  rw [Measure.real_def, cond_apply measurableSet_closedBall, inter_eq_right.mpr hsub,
    ENNReal.toReal_mul, ENNReal.toReal_inv]
  simp [EuclideanSpace.volume_ball_fin_two, EuclideanSpace.volume_closedBall_fin_two,
    hs, Real.pi_pos.le, Real.pi_ne_zero, mul_comm]

theorem interior_hit (p : Plane) {δ r d : ℝ} (hδ : 0 < δ) (hp : ‖p‖ + δ ≤ 1)
    (hr : 0 ≤ r) (hd : 0 ≤ d) :
    r^2 - 2*r*d - (1/δ)*r^3 ≤ (cond volume disk).real (ball p (r-d)) := by
  have hpos : 0 ≤ (1/δ)*r^3 := by positivity
  by_cases h : r ≤ δ
  · by_cases h' : d ≤ r
    · rw [full_area p (sub_nonneg.mpr h') (by linarith)]
      nlinarith [sq_nonneg d]
    · apply le_trans _ ENNReal.toReal_nonneg
      nlinarith [mul_nonneg hr (sub_nonneg.mpr (le_of_not_ge h')), sq_nonneg r]
  · have hh := mul_le_mul_of_nonneg_right (le_of_not_ge h) (sq_nonneg r)
    have hc : r^2 ≤ (1/δ)*r^3 := by
      field_simp
      nlinarith only [hh]
    apply le_trans _ ENNReal.toReal_nonneg
    nlinarith [mul_nonneg hr hd]

noncomputable def missConstant (δ : ℝ) := Real.exp (25/4 + 3/δ)

theorem interior_miss {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω) [IsProbabilityMeasure μ]
    (X : ℕ → Ω → Plane) (hm : ∀ i, Measurable (X i)) (hi : iIndepFun X μ)
    (law : ∀ i, μ.map (X i) = cond volume disk) (p : Plane) {δ : ℝ}
    (hδ : 0 < δ) (hp : ‖p‖ + δ ≤ 1) (N : ℕ) {d : ℝ} (hd : 0 ≤ d)
    (hscale : d * Real.sqrt N ≤ 1/16) :
    μ.real (missed X N d p) ≤ missConstant δ / ((N:ℝ)+1) := by
  let b (i : ℕ) := (radius i)^2 - 2*(radius i)*d - (1/δ)*(radius i)^3
  have hb (i : ℕ) : b i ≤ (cond volume disk).real (ball p (radius i-d)) :=
    interior_hit p hδ hp (by unfold radius; positivity) hd
  have h := miss_block μ X hm hi law (Finset.range N) _ (fun _ _ => measurableSet_ball)
    b (fun i _ => hb i)
  apply h.trans
  have hs := total_hit_lower N d hd hscale
  have hc := mul_le_mul_of_nonneg_left (cube_sum N) (by positivity : 0 ≤ 1/δ)
  have hb' : ∑ i ∈ Finset.range N, b i =
      2 * (∑ i ∈ Finset.range N, ((radius i)^2/2 - radius i*d - (radius i)^3)) +
      2 * (∑ i ∈ Finset.range N, (radius i)^3) - (1/δ)*(∑ i ∈ Finset.range N, (radius i)^3) := by
    simp only [Finset.mul_sum, ← Finset.sum_add_distrib, ← Finset.sum_sub_distrib]
    exact Finset.sum_congr rfl (fun i _ => by dsimp [b]; ring)
  have hpos : 0 ≤ ∑ i ∈ Finset.range N, (radius i)^3 := by unfold radius; positivity
  have he : 0 < (N:ℝ)+1 := by positivity
  change _ ≤ Real.exp _ / _
  rw [← Real.exp_log he, ← Real.exp_sub]
  apply Real.exp_le_exp.mpr
  linarith [show (1/δ)*3 = 3/δ by ring]

/-- A ball pulled towards the origin gives a uniform repair bound throughout the disk. -/
theorem disk_fresh_hit (p : Plane) (hp : ‖p‖ ≤ 1) {a : ℝ} (ha : 0 ≤ a) (ha' : a ≤ 1) :
    a^2/64 ≤ (cond volume disk).real (ball p (a/2-a/16)) := by
  let c := (1-a/8) • p
  have hc : ‖c‖ ≤ 1-a/8 := by
    dsimp [c]
    rw [norm_smul, Real.norm_of_nonneg (by linarith)]
    simpa using mul_le_mul_of_nonneg_left hp (by linarith : 0 ≤ 1-a/8)
  have hd : dist c p ≤ a/8 := by
    rw [dist_eq_norm, show c-p = -((a/8) • p) by dsimp [c]; rw [sub_smul, one_smul]; abel,
      norm_neg, norm_smul, Real.norm_of_nonneg (by linarith)]
    simpa using mul_le_mul_of_nonneg_left hp (by linarith : 0 ≤ a/8)
  have hsub : ball c (a/8) ⊆ ball p (a/2-a/16) := by
    intro x hx
    exact (dist_triangle x c p).trans_lt (by linarith [mem_ball.mp hx])
  calc
    _ = (a/8)^2 := by ring
    _ = _ := (full_area c (by linarith) (by linarith : ‖c‖ + a/8 ≤ 1)).symm
    _ ≤ _ := measureReal_mono hsub

abbrev PolarIndex (j : ℕ) := Fin (slots (j+1)) × Fin (slots (j+1))
noncomputable def ringRadius (r : ℝ) (j : ℕ) (k : Fin (slots (j+1))) :=
  min r ((k.val:ℝ) * slack (j+1))
noncomputable def polar (r : ℝ) (j : ℕ) (u : PolarIndex j) : Plane :=
  ringRadius r j u.1 • mesh (j+1) u.2
def polarParent (j : ℕ) (u : PolarIndex (j+1)) : PolarIndex j :=
  (parent (j+1) u.1, parent (j+1) u.2)

theorem ring_nonneg {r : ℝ} (hr : 0 ≤ r) (j : ℕ) (k : Fin (slots (j+1))) :
    0 ≤ ringRadius r j k := le_min hr (mul_nonneg (by positivity) (slack_pos _).le)

theorem polar_norm {r : ℝ} (hr : 0 ≤ r) (j : ℕ) (u : PolarIndex j) : ‖polar r j u‖ ≤ r := by
  rw [polar, norm_smul, Real.norm_of_nonneg (ring_nonneg hr _ _), show ‖mesh _ _‖ = 1 from norm_pointAt _, mul_one]
  exact min_le_left _ _

private theorem polar_dist {a b : ℝ} {u v : Plane} (ha : 0 ≤ a) (ha' : a ≤ 1) (hv : ‖v‖ = 1) :
    dist (a • u) (b • v) ≤ dist u v + |a-b| := by
  apply (dist_triangle _ (a • v) _).trans
  rw [dist_eq_norm (a • u), ← smul_sub, norm_smul, Real.norm_of_nonneg ha,
    dist_eq_norm (a • v), ← sub_smul, norm_smul, hv, mul_one, Real.norm_eq_abs, dist_eq_norm]
  linarith [mul_le_mul_of_nonneg_right ha' (norm_nonneg (u-v))]

theorem polar_parent_dist {r : ℝ} (hr : 0 ≤ r) (hr' : r ≤ 1) (j : ℕ) (u : PolarIndex (j+1)) :
    dist (polar r (j+1) u) (polar r j (polarParent j u)) ≤ slack j - slack (j+1) := by
  apply (polar_dist (ring_nonneg hr _ _) ((min_le_left _ _).trans hr') (norm_pointAt _)).trans
  have hangle := dist_parent (j+1) u.2
  let n := u.1.val
  have h₁ : 2*((n/2:ℕ):ℝ) ≤ (n:ℝ) := by exact_mod_cast (show 2*(n/2) ≤ n by omega)
  have h₂ : (n:ℝ) ≤ 2*((n/2:ℕ):ℝ)+1 := by exact_mod_cast (show n ≤ 2*(n/2)+1 by omega)
  have hh : |(n:ℝ)*slack (j+1+1) - ((n/2:ℕ):ℝ)*slack (j+1)| ≤ slack (j+1)/2 := by
    rw [slack_succ (j+1), abs_le]
    constructor <;> nlinarith [slack_pos (j+1),mul_le_mul_of_nonneg_right h₁ (slack_pos (j+1)).le,
      mul_le_mul_of_nonneg_right h₂ (slack_pos (j+1)).le]
  have hrad := abs_min_sub_min_le_max r ((n:ℝ)*slack (j+1+1)) r (((n/2:ℕ):ℝ)*slack (j+1))
  simp only [sub_self, abs_zero] at hrad
  change dist (mesh _ u.2) (mesh _ (parent _ u.2)) + |min r _ - min r _| ≤ _
  apply (add_le_add hangle (hrad.trans (max_le (by linarith [slack_pos (j+1)]) hh))).trans
  linarith [slack_succ (j+1), slack_succ j]

theorem polar_cover {r : ℝ} (_hr : 0 ≤ r) (hr' : r ≤ 1) (j : ℕ) {z : Plane}
    (hz : z ∈ closedBall 0 r) : ∃ u, dist z (polar r j u) ≤ slack j := by
  have hnorm : ‖z‖ ≤ r := by simpa using hz
  have hunit : ∃ v : Plane, ‖v‖ = 1 ∧ ‖z‖ • v = z := by
    by_cases h : z = 0
    · exact ⟨pointAt 0, norm_pointAt 0, by simp [h]⟩
    · exact ⟨‖z‖⁻¹ • z, by rw [norm_smul, Real.norm_of_nonneg (by positivity), inv_mul_cancel₀ (norm_ne_zero_iff.mpr h)],
        by rw [smul_smul, mul_inv_cancel₀ (norm_ne_zero_iff.mpr h), one_smul]⟩
  obtain ⟨v, hv, heq⟩ := hunit
  obtain ⟨t, ht⟩ := mesh_covers (j+1) (z := v) (by simpa using hv)
  let d := slack (j+1)
  have hd : 0 < d := slack_pos _
  have hwidth : (slots (j+1) : ℝ)*d = 8 := by
    have hw : (width (j+1):ℝ) ≠ 0 := by exact_mod_cast (width_pos _).ne'
    simp [slots, d, slack, scale]; field_simp; ring
  have hn := norm_nonneg z
  let k : Fin (slots (j+1)) := ⟨⌊‖z‖/d⌋₊, (Nat.floor_lt (div_nonneg hn hd.le)).mpr
    ((div_lt_iff₀ hd).mpr (by linarith))⟩
  have hlo := (le_div_iff₀ hd).mp (Nat.floor_le (div_nonneg hn hd.le))
  have hhi := (div_lt_iff₀ hd).mp (Nat.lt_floor_add_one (‖z‖/d))
  have hk : ringRadius r j k = (⌊‖z‖/d⌋₊:ℝ)*d := min_eq_right (hlo.trans hnorm)
  have hrd : |‖z‖-ringRadius r j k| ≤ d := by rw [hk, abs_of_nonneg (sub_nonneg.mpr hlo)]; linarith
  refine ⟨(k,t), ?_⟩
  calc
    dist z _ = dist (‖z‖ • v) (ringRadius r j k • mesh (j+1) t) := by rw [heq]; rfl
    _ ≤ _ := (polar_dist hn (hnorm.trans hr') (norm_pointAt _)).trans
      (by change dist v (mesh (j+1) t) + |‖z‖-ringRadius r j k| ≤ slack j
          dsimp [d] at hrd; linarith [slack_succ j])

theorem disk_batch_miss {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω) [IsProbabilityMeasure μ]
    (X : ℕ → Ω → Plane) (hm : ∀ i, Measurable (X i)) (hi : iIndepFun X μ)
    (law : ∀ i, μ.map (X i) = cond volume disk) (p : Plane) (hp : ‖p‖ ≤ 1)
    (I : Finset ℕ) {a : ℝ} (ha : 0 ≤ a) (ha' : a ≤ 1) :
    μ.real (⋂ i ∈ I, X i ⁻¹' (ball p (a/2 - a/16))ᶜ) ≤
      Real.exp (-(I.card * (a^2/64))) := by
  simpa using miss_block μ X hm hi law I (fun _ => ball p (a/2 - a/16))
    (fun _ _ => measurableSet_ball) (fun _ => a^2/64) (fun _ _ => disk_fresh_hit p hp ha ha')

theorem disk_group_repair {Ω ι : Type*} [MeasurableSpace Ω] (μ : Measure Ω) [IsProbabilityMeasure μ]
    (X : ℕ → Ω → Plane) (hm : ∀ i, Measurable (X i)) (hi : iIndepFun X μ)
    (law : ∀ i, μ.map (X i) = cond volume disk)
    (T : Finset ι) (p : ι → Plane) (hp : ∀ t ∈ T, ‖p t‖ ≤ 1)
    (blocks : ι → Finset ℕ) (disj : Pairwise (fun i j => Disjoint (blocks i) (blocks j)))
    {a L : ℝ} (ha : 0 ≤ a) (ha' : a ≤ 1) (hL : 0 ≤ L)
    (hsize : ∀ t ∈ T, L ≤ (blocks t).card * (a^2/64)) :
    (1 - Real.exp (-L)) ^ T.card ≤
      μ.real (⋂ t ∈ T, ⋃ i ∈ blocks t, X i ⁻¹' ball (p t) (a/2-a/16)) := by
  classical
  let B (t : ι) := ball (p t) (a/2-a/16)
  let H (t : ι) := ⋃ i ∈ blocks t, X i ⁻¹' B t
  have hH (t : ι) : MeasurableSet (H t) :=
    (blocks t).measurableSet_biUnion (fun i _ => (hm i) measurableSet_ball)
  rw [Measure.real_def, grouped_hits μ X hm hi blocks disj B (fun _ => measurableSet_ball),
    ENNReal.toReal_prod, ← Finset.prod_const]
  apply Finset.prod_le_prod
  · intro _ _
    exact sub_nonneg.mpr (Real.exp_le_one_iff.mpr (by linarith))
  intro t ht
  have hmiss := disk_batch_miss μ X hm hi law (p t) (hp t ht) (blocks t) ha ha'
  have hh : μ.real (H t)ᶜ ≤ Real.exp (-L) := by
    refine le_trans ?_ (Real.exp_le_exp.mpr (neg_le_neg (hsize t ht)))
    simpa only [H, B, compl_iUnion, preimage_compl] using hmiss
  rw [probReal_compl_eq_one_sub (hH t)] at hh
  change _ ≤ μ.real (H t)
  linarith

theorem count_tail {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω) [IsProbabilityMeasure μ]
    (X : ℕ → Ω → Plane) (hm : ∀ i, Measurable (X i))
    (N M : ℕ) (p : Fin M → Plane)
    {d b : ℝ} (hmiss : ∀ t, μ.real (missed X N d (p t)) ≤ b) (K : ℝ) :
    K * μ.real {ω | K ≤ gapCount X N d p ω} ≤ M*b := by
  classical
  let A (t : Fin M) := missed X N d (p t)
  have hA (t : Fin M) : MeasurableSet (A t) :=
    (Finset.range N).measurableSet_biInter (fun i _ => (hm i) measurableSet_ball.compl)
  have hI (t : Fin M) : Integrable ((A t).indicator (1 : Ω → ℝ)) μ :=
    (integrable_const (1:ℝ)).indicator (hA t)
  have hnon : 0 ≤ᵐ[μ] gapCount X N d p := by
    filter_upwards with ω
    exact Finset.sum_nonneg (fun t _ => Set.indicator_nonneg (fun _ _ => zero_le_one) _)
  have hInt : Integrable (gapCount X N d p) μ := integrable_finsetSum _ (fun t _ => hI t)
  apply (mul_meas_ge_le_integral_of_nonneg hnon hInt K).trans
  change (∫ ω, ∑ t, (A t).indicator (1 : Ω → ℝ) ω ∂μ) ≤ _
  rw [integral_finsetSum _ (fun t _ => hI t)]
  simp_rw [integral_indicator_one (hA _)]
  simpa using (Finset.sum_le_sum (s := Finset.univ) (fun t _ => hmiss t))

/-- A nested finite cover with points at distance at most slack j from their representatives. -/
structure Net where
  target : Set Plane
  count : ℕ → ℕ
  point : (j : ℕ) → Fin (count j) → Plane
  inside : ∀ j t, ‖point j t‖ ≤ 1
  cover : ∀ j z, z ∈ target → ∃ t, dist z (point j t) ≤ slack j
  parent : (j : ℕ) → Fin (count (j+1)) → Fin (count j)
  refinement : ∀ j t, dist (point (j+1) t) (point j (parent j t)) ≤ slack j - slack (j+1)

namespace Net
variable (G : Net)
section
variable {Ω : Type*} (X : ℕ → Ω → Plane)

open Classical in
noncomputable def gaps (j : ℕ) (ω : Ω) : Finset (Fin (G.count j)) :=
  Finset.univ.filter (fun t => ω ∈ missed X (time j) (slack j) (G.point j t))

def survives (j : ℕ) : Set Ω := {ω | (gaps G X j ω).Nonempty}

theorem gap_iff (j : ℕ) (t : Fin (G.count j)) (ω : Ω) :
    t ∈ gaps G X j ω ↔ ∀ i < time j, radius i - slack j ≤ dist (X i ω) (G.point j t) := by
  classical
  simp [gaps, missed, mem_ball]

theorem gap_card (j : ℕ) (ω : Ω) : ((gaps G X j ω).card : ℝ) =
    gapCount X (time j) (slack j) (G.point j) ω := by
  classical
  simp [gaps, gapCount, Set.indicator_apply]

theorem covered_of_clear (j : ℕ) (ω : Ω) (h : ω ∉ survives G X j) :
    G.target ⊆ ⋃ i, ball (X i ω) (radius i) := by
  intro z hz
  obtain ⟨t, ht⟩ := G.cover j z hz
  have hnot : t ∉ gaps G X j ω := fun hmem => h ⟨t, hmem⟩
  rw [gap_iff] at hnot
  push Not at hnot
  obtain ⟨i, _, hi⟩ := hnot
  exact mem_iUnion.mpr ⟨i, (dist_triangle z (G.point j t) (X i ω)).trans_lt
    (by rw [dist_comm (G.point j t)]; linarith)⟩

theorem parent_gap {j : ℕ} {t : Fin (G.count (j+1))} {ω : Ω}
    (ht : t ∈ gaps G X (j+1) ω) : G.parent j t ∈ gaps G X j ω := by
  rw [gap_iff] at ht ⊢
  intro i hi
  have h := ht i (by rw [time_succ]; omega)
  have hh := dist_triangle (X i ω) (G.point j (G.parent j t)) (G.point (j+1) t)
  rw [dist_comm (G.point j _)] at hh
  linarith [G.refinement j t]

theorem survives_succ (j : ℕ) : survives G X (j+1) ⊆ survives G X j :=
  fun _ ⟨t, ht⟩ => ⟨G.parent j t, parent_gap G X ht⟩

end

variable {Ω : Type*} [MeasurableSpace Ω]
omit [MeasurableSpace Ω] in
set_option maxHeartbeats 1200000 in
theorem measured_fiber (X : ℕ → Ω → Plane) (j : ℕ) (s : Finset (Fin (G.count j))) :
    MeasurableSet[drawSpace X (Iio (time j))] (gaps G X j ⁻¹' {s}) := by
  classical
  let A (t : Fin (G.count j)) := missed X (time j) (slack j) (G.point j t)
  have hA (t) : MeasurableSet[drawSpace X (Iio (time j))] (A t) :=
    (Finset.range (time j)).measurableSet_biInter (fun i hi =>
      draw_meas X (S := Iio (time j)) (i := i) (Finset.mem_range.mp hi) (measurableSet_ball.compl))
  have hset : gaps G X j ⁻¹' {s} = ⋂ t, if t ∈ s then A t else (A t)ᶜ := by
    ext ω
    simp only [mem_preimage, mem_singleton_iff, mem_iInter]
    rw [Finset.ext_iff]
    constructor
    · intro h t
      specialize h t
      by_cases ht : t ∈ s <;> simpa [ht, gaps, A] using h
    · intro h t
      specialize h t
      by_cases ht : t ∈ s <;> simpa [ht, gaps, A] using h
  rw [hset]
  exact MeasurableSet.iInter (fun t => by split <;> first | exact hA t | exact (hA t).compl)

theorem measured_survives (X : ℕ → Ω → Plane) (hm : ∀ i, Measurable (X i)) (j : ℕ) :
    MeasurableSet (survives G X j) := by
  have h : survives G X j = (gaps G X j ⁻¹' {∅})ᶜ := by
    ext ω; exact Finset.nonempty_iff_ne_empty
  rw [h]
  exact ((draw_le X hm _) _ (measured_fiber G X j ∅)).compl

def aim (j : ℕ) (t : Fin (G.count j)) := ball (G.point j t) (scale j/2 - slack j)

def repairs {Ω : Type*} (X : ℕ → Ω → Plane) (j K : ℕ) (s : Finset (Fin (G.count j))) : Set Ω :=
  ⋂ t : s, ⋃ i ∈ batch (time j) K (rank s t), X i ⁻¹' aim G j t

theorem repair_mass {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω) [IsProbabilityMeasure μ]
    (X : ℕ → Ω → Plane) (hm : ∀ i, Measurable (X i)) (hi : iIndepFun X μ)
    (law : ∀ i, μ.map (X i) = cond volume disk) (j K : ℕ) (hk : 0 < K)
    (s : Finset (Fin (G.count j))) (hs : s.card ≤ K) :
    chance K ≤ μ.real (repairs G X j K s) := by
  classical
  have hw : (0:ℝ) < width j := by exact_mod_cast width_pos j
  have hk' : (0:ℝ) < K := by exact_mod_cast hk
  let L : ℝ := 1 / (64 * (K:ℝ))
  have hL : 0 < L := by dsimp [L]; positivity
  have ha : 0 ≤ scale j := by unfold scale; positivity
  have ha' : scale j ≤ 1 := by
    apply (div_le_iff₀ hw).mpr
    exact_mod_cast (show 1 ≤ 1 * width j by rw [one_mul]; exact width_pos j)
  have hdis : Pairwise (fun (a b : s) =>
      Disjoint (batch (time j) K (rank s a)) (batch (time j) K (rank s b))) := by
    intro a b hab
    apply batch_disjoint
    exact fun h => hab ((Fintype.equivFin s).injective (Fin.ext h))
  have hsize (t : s) : L ≤ (batch (time j) K (rank s t)).card * (scale j^2/64) := by
    rw [batch_card]
    have hh := (Nat.lt_mul_div_succ (time j) hk).le
    have hh' : (width j : ℝ) * width j ≤ (K:ℝ) * ((time j / K : ℕ) + 1 : ℝ) := by
      exact_mod_cast hh
    dsimp [L, scale]
    push_cast
    field_simp
    nlinarith only [hh']
  have h := disk_group_repair μ X hm hi law (Finset.univ : Finset s)
    (fun t => G.point j t) (fun _ _ => G.inside _ _) _ hdis ha ha' hL.le (fun t _ => hsize t)
  have hprod : (1-Real.exp (-L))^s.card ≤ μ.real (repairs G X j K s) := by
    simpa only [Finset.card_univ, Fintype.card_coe, Finset.mem_univ, iInter_true, repairs, aim, slack] using h
  apply le_trans _ hprod
  exact pow_le_pow_of_le_one (by linarith [Real.exp_lt_one_iff.mpr (neg_lt_zero.mpr hL)])
    (by linarith [Real.exp_pos (-L)]) hs

theorem measured_repair {Ω : Type*} [MeasurableSpace Ω] (X : ℕ → Ω → Plane)
    (j K : ℕ) (hk : K ≤ time j) (s : Finset (Fin (G.count j))) (hs : s.card ≤ K) :
    MeasurableSet[drawSpace X (Ici (time j))] (repairs G X j K s) := by
  apply MeasurableSet.iInter
  intro t
  apply Finset.measurableSet_biUnion
  intro i hi
  exact draw_meas X (S := Ici (time j)) (batch_mem hk ((rank_lt s t).trans_le hs) hi).1 measurableSet_ball

theorem repair_clears {Ω : Type*} (X : ℕ → Ω → Plane) (j K : ℕ) (hk : K ≤ time j)
    (s : Finset (Fin (G.count j))) (hs : s.card ≤ K) {ω : Ω}
    (hp : gaps G X j ω = s) (hr : ω ∈ repairs G X j K s) : ω ∉ survives G X (j+1) := by
  intro ⟨t, ht⟩
  have hpar := parent_gap G X ht
  rw [hp] at hpar
  let u : s := ⟨G.parent j t, hpar⟩
  obtain ⟨i, hi⟩ := mem_iUnion.mp (mem_iInter.mp hr u)
  obtain ⟨hb, hh⟩ := mem_iUnion.mp hi
  have hb' := batch_mem hk ((rank_lt s u).trans_le hs) hb
  have hr' := radius_fresh hb'.2
  have hgap := (gap_iff G X _ t ω).mp ht i (by rw [time_succ]; exact hb'.2)
  change dist (X i ω) (G.point j (G.parent j t)) < scale j/2-slack j at hh
  have hd := dist_triangle (X i ω) (G.point j (G.parent j t)) (G.point (j+1) t)
  rw [dist_comm (G.point j _)] at hd
  linarith [G.refinement j t]

theorem loss {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω) [IsProbabilityMeasure μ]
    (X : ℕ → Ω → Plane) (hm : ∀ i, Measurable (X i)) (hi : iIndepFun X μ)
    (law : ∀ i, μ.map (X i) = cond volume disk)
    (C : ℝ) (tail : ∀ j (k : ℝ), k * μ.real {ω | k ≤ gapCount X (time j) (slack j) (G.point j) ω} ≤ C) (j K : ℕ) (hk : 0 < K) (hN : K ≤ time j) :
    chance K * (μ.real (survives G X j) - C / K) ≤
      μ.real (survives G X j) - μ.real (survives G X (j+1)) := by
  classical
  let T : Finset (Finset (Fin (G.count j))) := small K
  let P (s : Finset (Fin (G.count j))) := gaps G X j ⁻¹' {s}
  let R := repairs G X j K
  let U := ⋃ s ∈ T, P s
  let bad := {ω | (K:ℝ) ≤ gapCount X (time j) (slack j) (G.point j) ω}
  have hcover : survives G X j ⊆ U ∪ bad := by
    intro ω h
    by_cases hh : (gaps G X j ω).card ≤ K
    · exact Or.inl (mem_iUnion₂.mpr ⟨gaps G X j ω, (mem_small _ _).mpr ⟨h, hh⟩, rfl⟩)
    · apply Or.inr
      change (K:ℝ) ≤ _
      rw [← gap_card]
      exact_mod_cast (le_of_lt (lt_of_not_ge hh))
  have htail := tail j K
  have ht' : μ.real bad ≤ C/K := by
    apply (le_div_iff₀ (by exact_mod_cast hk)).mpr
    simpa [bad, mul_comm] using htail
  have hlow : μ.real (survives G X j) - C/K ≤ μ.real U := by
    linarith [(measureReal_mono (μ := μ) hcover).trans (measureReal_union_le U bad)]
  have hP (s) : MeasurableSet (P s) := draw_le X hm _ _ (measured_fiber G X j s)
  have hR (s) (hs : s ∈ T) : MeasurableSet (R s) :=
    draw_le X hm _ _ (measured_repair G X j K hN s ((mem_small K s).mp hs).2)
  have indep : Indep (drawSpace X (Iio (time j))) (drawSpace X (Ici (time j))) μ :=
    indep_iSup_of_disjoint (fun i => (hm i).comap_le) hi.iIndep (Set.Iio_disjoint_Ici le_rfl)
  have hmass (s) (hs : s ∈ T) : μ.real (P s) * μ.real (R s) = μ.real (P s ∩ R s) := by
    have hf := indep.indepSet_of_measurableSet (measured_fiber G X j s)
      (measured_repair G X j K hN s ((mem_small K s).mp hs).2)
    exact ((congrArg ENNReal.toReal hf.measure_inter_eq_mul).trans ENNReal.toReal_mul).symm
  have hd := pairwiseDisjoint_fiber (gaps G X j) T
  have hd' : PairwiseDisjoint (T : Set _) (fun s => P s ∩ R s) :=
    fun _ hi _ hj hij => (hd hi hj hij).mono inter_subset_left inter_subset_left
  have hclear : (⋃ s ∈ T, P s ∩ R s) ⊆ survives G X j \ survives G X (j+1) := by
    intro ω h
    obtain ⟨s, hs, hP', hR'⟩ := mem_iUnion₂.mp h
    have hstate : gaps G X j ω = s := hP'
    exact ⟨(show (gaps G X j ω).Nonempty by rw [hstate]; exact ((mem_small K s).mp hs).1),
      repair_clears G X j K hN s ((mem_small K s).mp hs).2 hstate hR'⟩
  calc
    _ ≤ chance K * μ.real U := mul_le_mul_of_nonneg_left hlow (chance_pos hk).le
    _ = ∑ s ∈ T, chance K * μ.real (P s) := by
      have hsum : μ.real U = ∑ s ∈ T, μ.real (P s) :=
        measureReal_biUnion_finset (μ := μ) hd (fun s _ => hP s)
      rw [hsum, Finset.mul_sum]
    _ ≤ ∑ s ∈ T, μ.real (P s ∩ R s) := by
      apply Finset.sum_le_sum
      intro s hs
      rw [← hmass s hs, mul_comm (chance K)]
      exact mul_le_mul_of_nonneg_left (repair_mass G μ X hm hi law j K hk s
        ((mem_small K s).mp hs).2) ENNReal.toReal_nonneg
    _ = μ.real (⋃ s ∈ T, P s ∩ R s) :=
      (measureReal_biUnion_finset hd' (fun s hs => (hP s).inter (hR s hs))).symm
    _ ≤ _ := (measureReal_mono hclear).trans_eq
      (measureReal_sdiff (survives_succ G X j) (measured_survives G X hm (j+1)))

/-- A uniform bound on the gap count suffices to cover the target almost surely. -/
theorem ae_cover {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω) [IsProbabilityMeasure μ]
    (X : ℕ → Ω → Plane) (hm : ∀ i, Measurable (X i)) (hi : iIndepFun X μ)
    (law : ∀ i, μ.map (X i) = cond volume disk)
    (C : ℝ) (tail : ∀ j (k : ℝ), k * μ.real {ω | k ≤ gapCount X (time j) (slack j) (G.point j) ω} ≤ C) :
    ∀ᵐ ω ∂μ, G.target ⊆ ⋃ i : ℕ, ball (X i ω) (1 / Real.sqrt ((i:ℝ)+1)) := by
  let p (j : ℕ) := μ.real (survives G X j)
  have hanti : Antitone p := antitone_nat_of_succ_le (fun j => measureReal_mono (survives_succ G X j))
  have hlim := extinction p hanti (fun _ => ENNReal.toReal_nonneg) C (by
    intro K hK
    refine ⟨chance K, chance_pos hK, ?_⟩
    filter_upwards [eventually_ge_atTop K] with j hj
    have hw : j < width j := Nat.lt_two_pow_self
    have ht : width j ≤ time j := Nat.le_mul_of_pos_right _ (width_pos j)
    exact loss G μ X hm hi law C tail j K hK (hj.trans (hw.le.trans ht)))
  let F := ⋂ j, survives G X j
  have hzero : μ.real F ≤ 0 := le_of_tendsto_of_tendsto' tendsto_const_nhds hlim
    (fun j => measureReal_mono (iInter_subset _ j))
  have hnull : μ F = 0 := by
    have h := le_antisymm hzero ENNReal.toReal_nonneg
    exact (ENNReal.toReal_eq_zero_iff _).mp h |>.resolve_right (measure_ne_top μ F)
  have hae : ∀ᵐ ω ∂μ, ω ∉ F := by simpa only [ae_iff, not_not, ofPred_mem_eq] using hnull
  filter_upwards [hae] with ω h
  change ω ∉ ⋂ j, survives G X j at h
  simp only [mem_iInter, not_forall] at h
  obtain ⟨j, hj⟩ := h
  exact covered_of_clear G X j ω hj

end Net

noncomputable def innerNet (r : ℝ) (hr : 0 ≤ r) (hr' : r ≤ 1) : Net where
  target := closedBall 0 r
  count j := Fintype.card (PolarIndex j)
  point j t := polar r j ((Fintype.equivFin _).symm t)
  inside j t := (polar_norm hr j _).trans hr'
  cover j z hz := by
    obtain ⟨u, hu⟩ := polar_cover hr hr' j hz
    exact ⟨Fintype.equivFin _ u, by simpa using hu⟩
  parent j t := Fintype.equivFin _ (polarParent j ((Fintype.equivFin _).symm t))
  refinement j t := by simpa using polar_parent_dist hr hr' j ((Fintype.equivFin _).symm t)

noncomputable def rimNet : Net where
  target := sphere 0 1
  count := slots
  point := mesh
  inside _ _ := (norm_pointAt _).le
  cover j _ hz := mesh_covers j hz
  parent := parent
  refinement := dist_parent

theorem interior_cover {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω) [IsProbabilityMeasure μ]
    (X : ℕ → Ω → Plane) (hm : ∀ i, Measurable (X i)) (hi : iIndepFun X μ)
    (law : ∀ i, μ.map (X i) = cond volume disk) (r : ℝ) (hr : 0 ≤ r) (hr' : r < 1) :
    ∀ᵐ ω ∂μ, closedBall 0 r ⊆ ⋃ i, ball (X i ω) (radius i) := by
  let G := innerNet r hr hr'.le
  let δ := 1-r
  have hδ : 0 < δ := sub_pos.mpr hr'
  apply G.ae_cover μ X hm hi law (65536 * missConstant δ)
  intro j k
  have hw : (0:ℝ) < width j := by exact_mod_cast width_pos j
  have hs : slack j * Real.sqrt (time j) ≤ 1/16 := by
    rw [sqrt_time]; unfold slack scale; field_simp; norm_num
  have hmiss (t) := interior_miss μ X hm hi law (G.point j t) hδ
    (by have h := polar_norm hr j ((Fintype.equivFin _).symm t)
        change ‖polar r j _‖ + (1-r) ≤ 1; linarith)
    (time j) (slack_pos j).le hs
  apply (count_tail μ X hm (time j) (G.count j) (G.point j) hmiss k).trans
  have hcount : (G.count j : ℝ) = 65536 * (time j : ℝ) := by
    simp [G, innerNet, slots, width_succ, time]; ring
  rw [hcount, ← mul_div_assoc, div_le_iff₀ (by positivity)]
  have hc : 0 < missConstant δ := Real.exp_pos _
  nlinarith only [hc]

theorem rim_cover {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω) [IsProbabilityMeasure μ]
    (X : ℕ → Ω → Plane) (hm : ∀ i, Measurable (X i)) (hi : iIndepFun X μ)
    (law : ∀ i, μ.map (X i) = cond volume disk) :
    ∀ᵐ ω ∂μ, sphere (0:Plane) 1 ⊆ ⋃ i, ball (X i ω) (radius i) := by
  apply rimNet.ae_cover μ X hm hi law (128 * Real.exp (25/8))
  intro j k
  have hw : (0:ℝ) < width j := by exact_mod_cast width_pos j
  have hs : slack j * Real.sqrt (time j) ≤ 1/16 := by
    rw [sqrt_time]; unfold slack scale; field_simp; norm_num
  have hmiss (t : Fin (slots j)) := first_batch_miss μ X hm hi law (mesh j t)
    (norm_pointAt _) (time j) (slack_pos j).le hs
  apply (count_tail μ X hm (time j) (slots j) (mesh j) hmiss k).trans
  rw [← mul_div_assoc, div_le_iff₀ (Real.sqrt_pos.mpr (by positivity))]
  have hs' := Real.sqrt_le_sqrt (show (time j : ℝ) ≤ time j + 1 by linarith)
  rw [sqrt_time] at hs'
  simp only [slots, Nat.cast_mul, Nat.cast_ofNat]
  nlinarith [mul_le_mul_of_nonneg_right hs' (Real.exp_pos (25/8)).le]

end RandomDiskRim

/-- Exhaust the interior by countably many closed disks and include the boundary on
the same probability-one event. This is the decomposition in reduction PR 169741. -/
theorem OMA.solution : type_of% @OMA.S_mo_458793.main := by
  intro Ω _ μ _ X hm hi law
  have hinner (m : ℕ) := RandomDiskRim.interior_cover μ X hm hi law (1-1/((m:ℝ)+1))
    (by have h : (1:ℝ) ≤ (m:ℝ)+1 := by linarith [Nat.cast_nonneg (α := ℝ) m]
        exact sub_nonneg.mpr ((div_le_one (by positivity)).mpr h))
    (sub_lt_self _ (by positivity))
  filter_upwards [ae_all_iff.mpr hinner, RandomDiskRim.rim_cover μ X hm hi law] with ω hω hc
  intro z hz
  have hle : dist z 0 ≤ 1 := mem_closedBall.mp hz
  rcases lt_or_eq_of_le hle with hlt | heq
  · obtain ⟨m, h⟩ := exists_nat_one_div_lt (sub_pos.mpr hlt)
    exact hω m (mem_closedBall.mpr (by linarith))
  · exact hc (mem_sphere.mpr heq)
