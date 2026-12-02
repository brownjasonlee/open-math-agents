import OMAStatements.S_mo_265431
import Mathlib

namespace OMA.S_mo_265431
open Set Filter Real MeasureTheory ProbabilityTheory
open scoped ENNReal Topology
noncomputable section

theorem turn_polar (θ r t : ℝ) : turn θ (polar r t) = polar r (θ+t) := by
  simp only [turn, polar, Circle.exp_add, Circle.coe_mul]
  ring

theorem polar_eq {r s t u : ℝ} (hr : 0 < r) (hs : 0 < s)
    (h : polar r t = polar s u) :
    r = s ∧ ∃ k : ℤ, t = u + k * (2*π) := by
  have hn := congrArg norm h
  simp [polar, Complex.norm_real, abs_of_pos hr, abs_of_pos hs] at hn
  subst s
  have he : Circle.exp t = Circle.exp u := by
    apply Subtype.ext
    exact mul_left_cancel₀ (Complex.ofReal_ne_zero.mpr hr.ne') h
  exact ⟨rfl,Circle.exp_eq_exp.mp he⟩

theorem ribbon_no_overlap {w θ : ℝ} (hw : w < θ) (hθ : θ < 2*π - w) :
    Disjoint (ribbon w) (turn θ '' ribbon w) := by
  rw [Set.disjoint_left]
  rintro z ⟨t,ht,r,hr,hlo,hhi,hz⟩ ⟨y,⟨u,hu,s,hs,klo,khi,rfl⟩,hy⟩
  rw [turn_polar,hz] at hy
  obtain ⟨rfl,k,hk⟩ := polar_eq hs hr hy
  by_cases hh : k ≤ 0
  · have : (k:ℝ) * (2*π) ≤ 0 := mul_nonpos_of_nonpos_of_nonneg (by exact_mod_cast hh) (by positivity)
    linarith
  · have : 1 ≤ k := by omega
    have hp : 2*π ≤ (k:ℝ) * (2*π) := by
      calc 2*π = 1*(2*π) := by ring
           _ ≤ _ := mul_le_mul_of_nonneg_right (by exact_mod_cast this) (by positivity)
    linarith

theorem hits_small {w θ : ℝ} (ht : θ ∈ Icc 0 (2*π)) (h : θ ≤ w) :
    ¬ Disjoint (ribbon w) (turn θ '' ribbon w) := by
  let r : ℝ := (1+θ) ^ (3:ℝ)⁻¹
  have hr : 0 < r := Real.rpow_pos_of_pos (by linarith [ht.1]) _
  have hc : r^3 = 1+θ := Real.rpow_inv_natCast_pow (by linarith [ht.1]) (by decide)
  apply Set.not_disjoint_iff.mpr
  refine ⟨polar r (-π+θ), ⟨-π+θ,⟨by linarith [ht.1],by linarith [ht.2]⟩,
    r,hr,by linarith,by linarith [ht.1],rfl⟩, polar r (-π),?_,?_⟩
  · exact ⟨-π,⟨le_rfl,by linarith [Real.pi_pos]⟩,r,hr,by linarith [ht.1],by linarith,rfl⟩
  · rw [turn_polar, add_comm θ]

theorem hits_wrap {w θ : ℝ} (ht : θ ∈ Icc 0 (2*π)) (h : 2*π-θ ≤ w) :
    ¬ Disjoint (ribbon w) (turn θ '' ribbon w) := by
  let r : ℝ := (1+(2*π-θ)) ^ (3:ℝ)⁻¹
  have hr : 0 < r := Real.rpow_pos_of_pos (by linarith [ht.2]) _
  have hc : r^3 = 1+(2*π-θ) := Real.rpow_inv_natCast_pow (by linarith [ht.2]) (by decide)
  apply Set.not_disjoint_iff.mpr
  refine ⟨polar r (-π),⟨-π,⟨le_rfl, by linarith [Real.pi_pos]⟩,r,hr,
    by linarith [ht.2],by linarith,rfl⟩,polar r (π-θ),?_,?_⟩
  · exact ⟨π-θ,⟨by linarith [ht.2],by linarith [ht.1]⟩,r,hr,by linarith,by linarith [ht.2],rfl⟩
  · rw [turn_polar, show θ + (π - θ) = -π + 2*π by ring, polar, Circle.exp_add_two_pi]
    rfl

theorem disjoint_iff {w θ : ℝ} (ht : θ ∈ Icc 0 (2*π)) :
    Disjoint (ribbon w) (turn θ '' ribbon w) ↔ θ ∈ Ioo w (2*π-w) := by
  constructor
  · intro h
    exact ⟨lt_of_not_ge (fun k => hits_small ht k h),
      lt_of_not_ge (fun k => hits_wrap ht (by linarith) h)⟩
  · exact fun h => ribbon_no_overlap h.1 h.2

theorem exact_empty_angle_measure {w : ℝ} (hw : 0 ≤ w) (hπ : w ≤ π) :
    volume.real {θ ∈ Icc 0 (2*π) | Disjoint (ribbon w) (turn θ '' ribbon w)} /
      volume.real (Icc 0 (2*π)) = 1-w/π := by
  have he : {θ ∈ Icc 0 (2*π) | Disjoint (ribbon w) (turn θ '' ribbon w)} = Ioo w (2*π-w) := by
    ext θ
    constructor
    · rintro ⟨ht,h⟩
      exact (disjoint_iff ht).mp h
    · intro h
      have ht : θ ∈ Icc 0 (2*π) := ⟨by linarith [h.1],by linarith [h.2]⟩
      exact ⟨ht,(disjoint_iff ht).mpr h⟩
  rw [he, Real.volume_real_Ioo_of_le (by linarith), Real.volume_real_Icc_of_le (by positivity)]
  field_simp [ne_of_gt Real.pi_pos]
  ring

def root (x : ℝ) := x ^ (3:ℝ)⁻¹

theorem root_cube {x : ℝ} (hx : 0 ≤ x) : root x ^ 3 = x :=
  Real.rpow_inv_natCast_pow hx (by decide)

def chart (p : ℝ × ℝ) := polar (root (1 + π + p.1 + p.2)) p.1

theorem continuous_chart : Continuous chart := by
  unfold chart polar root
  fun_prop (disch := norm_num)

theorem image_chart {w : ℝ} :
    chart '' (Icc (-π) π ×ˢ Icc 0 w) = ribbon w := by
  ext z
  constructor
  · rintro ⟨⟨t,s⟩,⟨ht,hs⟩,rfl⟩
    have hp : 0 < 1 + π + t + s := by linarith [ht.1,hs.1]
    refine ⟨t,ht,root (1+π+t+s),Real.rpow_pos_of_pos hp _,?_,?_,rfl⟩ <;>
      rw [root_cube hp.le] <;> linarith [hs.1,hs.2]
  · rintro ⟨t,ht,r,hr,hl,hu,rfl⟩
    refine ⟨(t,r^3-(1+π+t)),⟨ht,⟨by dsimp;linarith,by dsimp;linarith⟩⟩,?_⟩
    dsimp [chart,root]
    rw [show 1+π+t+(r^3-(1+π+t)) = r^3 by ring]
    congr 1
    simpa using Real.pow_rpow_inv_natCast (n:=3) hr.le (by decide)

theorem compact_ribbon (w : ℝ) : IsCompact (ribbon w) := by
  rw [← image_chart]
  exact (isCompact_Icc.prod isCompact_Icc).image continuous_chart

theorem chart_inj {w : ℝ} (hw : w < 2*π) :
    InjOn chart (Icc (-π) π ×ˢ Icc 0 w) := by
  rintro ⟨t,s⟩ ⟨ht,hs⟩ ⟨u,v⟩ ⟨hu,hv⟩ he
  have hp : 0 < 1+π+t+s := by linarith [ht.1,hs.1]
  have hq : 0 < 1+π+u+v := by linarith [hu.1,hv.1]
  obtain ⟨e,k,hk⟩ := polar_eq (Real.rpow_pos_of_pos hp (3:ℝ)⁻¹)
    (Real.rpow_pos_of_pos hq (3:ℝ)⁻¹) he
  change root _ = root _ at e
  have ev := congrArg (fun a : ℝ => a^3) e
  rw [root_cube hp.le,root_cube hq.le] at ev
  have hk0 : k=0 := by
    by_contra h
    rcases lt_or_gt_of_ne h with h|h
    · have kk : (k:ℝ) ≤ -1 := by exact_mod_cast (show k ≤ -1 by omega)
      nlinarith [mul_nonpos_of_nonpos_of_nonneg (show (k:ℝ)+1 ≤ 0 by linarith) Real.pi_pos.le,
        hs.2,hv.1]
    · have kk : 1 ≤ (k:ℝ) := by exact_mod_cast (show 1 ≤ k by omega)
      nlinarith [mul_nonneg (show 0 ≤ (k:ℝ)-1 by linarith) Real.pi_pos.le,hs.1,hv.2]
  subst k
  simp at hk
  exact Prod.ext hk (by dsimp;linarith)

theorem radius_mem {w r t : ℝ} (hw : 0 ≤ w) (hr : 0 < r) (ht : t ∈ Ioo (-π) π) :
    polar r t ∈ ribbon w ↔ r ∈ Icc (root (1+π+t)) (root (1+π+t+w)) := by
  have hp : 0 < 1+π+t := by linarith [ht.1]
  constructor
  · rintro ⟨u,hu,s,hs,hl,hh,h⟩
    obtain ⟨rfl,k,hk⟩ := polar_eq hr hs h
    have hk0 : k=0 := by
      by_contra h
      rcases lt_or_gt_of_ne h with h|h
      · have kk : (k:ℝ) ≤ -1 := by exact_mod_cast (show k ≤ -1 by omega)
        nlinarith [mul_nonpos_of_nonpos_of_nonneg (show (k:ℝ)+1 ≤ 0 by linarith) Real.pi_pos.le,
          ht.1,hu.2]
      · have kk : 1 ≤ (k:ℝ) := by exact_mod_cast (show 1 ≤ k by omega)
        nlinarith [mul_nonneg (show 0 ≤ (k:ℝ)-1 by linarith) Real.pi_pos.le,ht.2,hu.1]
    subst k
    simp at hk
    subst u
    have hq : 0 ≤ 1+π+t+w := le_trans (by positivity : 0 ≤ r^3) hh
    constructor
    · by_contra! hh'
      have := pow_lt_pow_left₀ hh' hr.le (by decide : 3 ≠ 0)
      rw [root_cube hp.le] at this
      linarith
    · by_contra! hh'
      have := pow_lt_pow_left₀ hh' (Real.rpow_nonneg hq _) (by decide : 3 ≠ 0)
      rw [root_cube hq] at this
      linarith
  · rintro ⟨hl,hh⟩
    have hwpos : 0 ≤ 1+π+t+w := by linarith
    refine ⟨t,⟨ht.1.le,ht.2.le⟩,r,hr,?_,?_,rfl⟩
    · have := pow_le_pow_left₀ (Real.rpow_nonneg hp.le _) hl 3
      change root (1+π+t)^3 ≤ r^3 at this
      rwa [root_cube hp.le] at this
    · have := pow_le_pow_left₀ hr.le hh 3
      rwa [root_cube hwpos] at this

theorem radial_moment {w t : ℝ} (hw : 0 ≤ w) (ht : t ∈ Icc (-π) π) :
    (∫ r in Icc (root (1+π+t)) (root (1+π+t+w)), r^2) = w/3 := by
  have hp : 0 < 1+π+t := by linarith [ht.1]
  have hq : 0 < 1+π+t+w := by linarith
  have hab : root (1+π+t) ≤ root (1+π+t+w) :=
    Real.rpow_le_rpow hp.le (by linarith) (by positivity)
  rw [← setIntegral_congr_set Ioc_ae_eq_Icc, ← intervalIntegral.integral_of_le hab, integral_pow]
  norm_num only
  rw [root_cube hp.le,root_cube hq.le]
  ring

def band (w : ℝ) := {p : ℝ × ℝ | p.2 ∈ Icc (root (1+π+p.1)) (root (1+π+p.1+w))}

def angularIntegrand (p : ℝ × ℝ) : ℂ := p.2^2 • (Circle.exp p.1 : ℂ)

theorem polar_symm_formula (r t : ℝ) : Complex.polarCoord.symm (r,t) = polar r t := by
  simp [Complex.polarCoord_symm_apply, polar, Circle.coe_exp, Complex.exp_mul_I]

theorem ribbon_moment {w : ℝ} (hw : 0 ≤ w) : (∫ z in ribbon w, z) = 0 := by
  classical
  have hm : MeasurableSet (ribbon w) := (compact_ribbon w).measurableSet
  let B := band w
  have hB : MeasurableSet B := by
    apply MeasurableSet.inter
    · exact measurableSet_le (f:=fun p : ℝ × ℝ => root (1+π+p.1)) (g:=Prod.snd) (by unfold root; fun_prop) measurable_snd
    · exact measurableSet_le (f:=Prod.snd) (g:=fun p : ℝ × ℝ => root (1+π+p.1+w)) measurable_snd (by unfold root; fun_prop)
  let D := Ioo (-π) π ×ˢ Ioi (0:ℝ)
  have hD : MeasurableSet D := measurableSet_Ioo.prod measurableSet_Ioi
  have hI : IntegrableOn (B.indicator angularIntegrand) D (volume.prod volume) := by
    rw [integrableOn_indicator_iff hB]
    have hf : Continuous angularIntegrand := by unfold angularIntegrand; fun_prop
    apply (hf.continuousOn.integrableOn_compact
      (isCompact_Icc.prod isCompact_Icc : IsCompact (Icc (-π) π ×ˢ Icc (0:ℝ) (root (1+2*π+w))))).mono_set
    rintro ⟨t,r⟩ hs
    obtain ⟨hB',hD'⟩ := hs
    change (t ∈ Ioo (-π) π ∧ 0 < r) at hD'
    change r ∈ Icc _ _ at hB'
    refine ⟨⟨hD'.1.1.le,hD'.1.2.le⟩,hD'.2.le, hB'.2.trans ?_⟩
    apply Real.rpow_le_rpow (by linarith [hD'.1.1]) (by linarith [hD'.1.2]) (by positivity)
  rw [← integral_indicator hm, ← Complex.integral_comp_polarCoord_symm, polarCoord_target,
      Measure.volume_eq_prod, ← setIntegral_prod_swap]
  calc
    _ = ∫ p in D, B.indicator angularIntegrand p ∂volume.prod volume := by
      apply setIntegral_congr_fun hD
      rintro ⟨t,r⟩ ⟨ht,hr⟩
      change t ∈ Ioo (-π) π at ht
      change 0 < r at hr
      dsimp only [Prod.swap,Prod.fst,Prod.snd]
      rw [polar_symm_formula]
      by_cases hb : (t,r) ∈ B
      · rw [Set.indicator_of_mem hb, Set.indicator_of_mem ((radius_mem hw hr ht).mpr hb)]
        simp [angularIntegrand,polar,Complex.real_smul]; ring
      · rw [Set.indicator_of_notMem hb, Set.indicator_of_notMem (fun h => hb ((radius_mem hw hr ht).mp h))]
        simp
    _ = ∫ t in Ioo (-π) π, (w/3) • (Circle.exp t : ℂ) := by
      rw [setIntegral_prod _ hI]
      apply setIntegral_congr_fun measurableSet_Ioo
      intro t ht
      let S := Icc (root (1+π+t)) (root (1+π+t+w))
      have hr : S ⊆ Ioi 0 := fun r h => lt_of_lt_of_le (Real.rpow_pos_of_pos (by linarith [ht.1]) _) h.1
      have eq : (fun r => B.indicator angularIntegrand (t,r)) =
          S.indicator (fun r : ℝ => r^2 • (Circle.exp t : ℂ)) := by
        funext r
        by_cases hx : r ∈ S
        · simp [Set.indicator_of_mem hx, Set.indicator_of_mem (show (t,r) ∈ B from hx),angularIntegrand]
        · simp [Set.indicator_of_notMem hx, Set.indicator_of_notMem (show (t,r) ∉ B from hx)]
      change (∫ r in Ioi (0:ℝ), B.indicator angularIntegrand (t,r)) = (w/3) • (Circle.exp t : ℂ)
      rw [eq, setIntegral_indicator measurableSet_Icc, inter_eq_right.mpr hr, integral_smul_const,
          radial_moment hw ⟨ht.1.le,ht.2.le⟩]
    _ = 0 := by
      rw [integral_smul, setIntegral_congr_set Ioo_ae_eq_Ioc,
          ← intervalIntegral.integral_of_le (show -π ≤ π by linarith [Real.pi_pos])]
      simp only [Circle.coe_exp, integral_exp_mul_I_eq_sin, Real.sin_pi, Complex.ofReal_zero,
        mul_zero, smul_zero]

theorem norm_turn (θ : ℝ) (z : ℂ) : ‖turn θ z‖ = ‖z‖ := by simp [turn]

theorem inverse_turn (θ : ℝ) (z : ℂ) : turn θ (turn (-θ) z) = z := by
  simp [turn]

theorem image_disk (r θ : ℝ) :
    turn θ '' Metric.closedBall (0:ℂ) r = Metric.closedBall 0 r := by
  ext z
  constructor
  · rintro ⟨y,hy,rfl⟩
    simpa [Metric.mem_closedBall,dist_zero_right,norm_turn] using hy
  · intro hz
    exact ⟨turn (-θ) z,by simpa [Metric.mem_closedBall,dist_zero_right,norm_turn] using hz,
      inverse_turn θ z⟩

theorem disk_centroid (r : ℝ) : centroid (Metric.closedBall (0:ℂ) r) = 0 := by
  let S := Metric.closedBall (0:ℂ) r
  have eq := integral_neg_eq_self (μ:=volume) (S.indicator (fun z : ℂ => z))
  have same : (fun z : ℂ => S.indicator (fun t => t) (-z)) =
      (fun z : ℂ => -S.indicator (fun t => t) z) := by
    funext z
    by_cases hz : z ∈ S
    · have hh : -z ∈ S := by simpa [S,Metric.mem_closedBall,dist_zero_right] using hz
      simp [Set.indicator_of_mem hz, Set.indicator_of_mem hh]
    · have hh : -z ∉ S := by simpa [S,Metric.mem_closedBall,dist_zero_right] using hz
      simp [Set.indicator_of_notMem hz,Set.indicator_of_notMem hh]
  change (∫ z : ℂ, S.indicator _ (-z)) = ∫ z, S.indicator _ z at eq
  rw [same, integral_neg, integral_indicator Metric.isClosed_closedBall.measurableSet] at eq
  have hzero : (∫ z in S, z) = 0 := by linear_combination -eq/2
  unfold centroid
  rw [show (∫ z in Metric.closedBall (0:ℂ) r, z) = 0 from hzero, smul_zero]

theorem ribbon_step_probability {w : ℝ} (hw : 0 ≤ w) (hπ : w ≤ π) :
    volume.real {θ ∈ Icc 0 (2*π) | nextRegion (ribbon w) θ = ∅} /
      volume.real (Icc 0 (2*π)) = 1-w/π := by
  have hc : centroid (ribbon w) = 0 := by simp [centroid, ribbon_moment hw]
  have he (θ : ℝ) : rotationAbout 0 θ = turn θ := by funext z; simp [rotationAbout]
  simpa only [nextRegion,hc,he,Set.disjoint_iff_inter_eq_empty] using exact_empty_angle_measure hw hπ

theorem stable_disk (r θ : ℝ) :
    nextRegion (Metric.closedBall (0:ℂ) r) θ = Metric.closedBall 0 r := by
  have he : rotationAbout 0 θ = turn θ := by funext z; simp [rotationAbout]
  rw [nextRegion,disk_centroid,he,image_disk,inter_self]

theorem angular_clearance {S : Set ℂ} {r θ : ℝ} (hc : centroid S = 0)
    (hcore : Metric.closedBall (0:ℂ) r ⊆ S)
    (h : Disjoint (S \ Metric.closedBall (0:ℂ) r)
      (turn θ '' (S \ Metric.closedBall (0:ℂ) r))) :
    nextRegion S θ = Metric.closedBall 0 r := by
  have he : rotationAbout (centroid S) θ = turn θ := by funext z; simp [hc,rotationAbout]
  rw [nextRegion,he]
  apply Set.Subset.antisymm
  · rintro z ⟨hz,⟨y,hy,rfl⟩⟩
    by_contra hn
    have hh : y ∉ Metric.closedBall (0:ℂ) r := by
      simpa [Metric.mem_closedBall,dist_zero_right,norm_turn] using hn
    exact Set.disjoint_left.mp h ⟨hz,hn⟩ ⟨y,⟨hy,hh⟩,rfl⟩
  · exact Set.subset_inter hcore (by
      calc Metric.closedBall (0:ℂ) r = turn θ '' Metric.closedBall (0:ℂ) r := (image_disk r θ).symm
           _ ⊆ _ := Set.image_mono hcore)

def clearAngles (δ : ℝ) := Ioo (2*δ) (π-2*δ) ∪ Ioo (π+2*δ) (2*π-2*δ)

theorem clear_sep {δ θ : ℝ} (h : θ ∈ clearAngles δ) {x : ℝ} (hx : x ∈ Icc (-(2*δ)) (2*δ))
    (k : ℤ) : θ ≠ x+k*π := by
  intro e
  have sep (a : ℤ) (ha : (a:ℝ)*π+2*δ < θ) (hb : θ < ((a:ℝ)+1)*π-2*δ) : False := by
    rcases le_or_gt k a with hk|hk
    · have le : (k:ℝ)*π ≤ (a:ℝ)*π := by gcongr
      linarith [hx.2]
    · have le : (a:ℝ)+1 ≤ k := by exact_mod_cast (show a+1 ≤ k by omega)
      linarith [mul_le_mul_of_nonneg_right le Real.pi_pos.le,hx.1]
  rcases h with h|h
  · exact sep 0 (by simpa using h.1) (by simpa using h.2)
  · exact sep 1 (by simpa using h.1) (by norm_num; linarith [h.2])

theorem sectors_disjoint {δ θ : ℝ} (hθ : θ ∈ clearAngles δ) :
    Disjoint (sectors δ) (turn θ '' sectors δ) := by
  rw [Set.disjoint_left]
  rintro z ⟨r,hr,t,ht,k,rfl⟩ ⟨_,⟨s,hs,u,hu,l,rfl⟩,h⟩
  rw [turn_polar] at h
  obtain ⟨_,m,hm⟩ := polar_eq hs hr h
  apply clear_sep hθ (x:=t-u) ⟨by linarith [ht.1,hu.2],by linarith [ht.2,hu.1]⟩ (k+2*m-l)
  push_cast
  linarith

theorem disk_after_good_angle {S : Set ℂ} {r δ θ : ℝ} (hc : centroid S = 0)
    (hcore : Metric.closedBall (0:ℂ) r ⊆ S)
    (hcap : S \ Metric.closedBall (0:ℂ) r ⊆ sectors δ)
    (hθ : θ ∈ clearAngles δ) :
    nextRegion S θ = Metric.closedBall 0 r :=
  angular_clearance hc hcore ((sectors_disjoint hθ).mono hcap (image_mono hcap))

theorem disk_afterwards {S : Set ℂ} {r δ : ℝ} (hc : centroid S = 0)
    (hcore : Metric.closedBall (0:ℂ) r ⊆ S)
    (hcap : S \ Metric.closedBall (0:ℂ) r ⊆ sectors δ) (θ : ℕ → ℝ)
    (hθ : θ 0 ∈ clearAngles δ) (n : ℕ) : process S θ (n+1) = Metric.closedBall 0 r := by
  induction n with
  | zero => exact disk_after_good_angle hc hcore hcap hθ
  | succ n ih => rw [process,ih,stable_disk]

theorem clearAngles_size {δ : ℝ} (hδ : 0 ≤ δ) (hw : 4*δ ≤ π) :
    volume.real (clearAngles δ) / volume.real (Icc (0:ℝ) (2*π)) = 1-4*δ/π := by
  have hd : Disjoint (Ioo (2*δ) (π-2*δ)) (Ioo (π+2*δ) (2*π-2*δ)) := by
    rw [Set.disjoint_left]
    intro x hx hy
    linarith [hx.2,hy.1]
  rw [clearAngles,measureReal_union hd measurableSet_Ioo (by simp [Real.volume_Ioo]) (by simp [Real.volume_Ioo]),Real.volume_real_Ioo_of_le (by linarith),
    Real.volume_real_Ioo_of_le (by linarith),Real.volume_real_Icc_of_le (by positivity)]
  field_simp [ne_of_gt Real.pi_pos]
  ring

theorem centroid_bound {S : Set ℂ} {R : ℝ} (hR : 0 ≤ R) (h : S ⊆ Metric.closedBall 0 R) :
    ‖centroid S‖ ≤ R := by
  have hf : volume S < ⊤ := lt_of_le_of_lt (measure_mono h) (isCompact_closedBall _ _).measure_lt_top
  have e := norm_setIntegral_le_of_norm_le_const (μ:=volume) (f:=fun z : ℂ => z) hf
    (fun z hz => (by simpa [Metric.mem_closedBall, dist_zero_right] using h hz : ‖z‖ ≤ R))
  unfold centroid
  rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg (inv_nonneg.mpr measureReal_nonneg)]
  rcases eq_or_lt_of_le (measureReal_nonneg (μ:=volume) (s:=S)) with hh|hh
  · simp [← hh,hR]
  · calc _ ≤ (volume.real S)⁻¹ * (R * volume.real S) := by gcongr
         _ = _ := by field_simp

theorem continuous_rotation (θ : ℝ) (c : ℂ) : Continuous (rotationAbout c θ) := by
  unfold rotationAbout turn
  fun_prop

theorem inverse_rotation (θ : ℝ) (c z : ℂ) :
    rotationAbout c (-θ) (rotationAbout c θ z) = z := by
  simp [rotationAbout,turn]

theorem compact_next {K : Set ℂ} (h : IsCompact K) (θ : ℝ) : IsCompact (nextRegion K θ) :=
  h.inter_right (h.image (continuous_rotation θ _)).isClosed

theorem compact_steps {K : Set ℂ} (h : IsCompact K) (angles : ℕ → ℝ) (n : ℕ) :
    IsCompact (process K angles n) := by
  induction n with
  | zero => exact h
  | succ n ih => exact compact_next ih _

theorem shrinking (K : Set ℂ) (angles : ℕ → ℝ) : Antitone (process K angles) :=
  antitone_nat_of_succ_le fun _ => inter_subset_left

theorem limiting_rotation {K : Set ℂ} (hK : IsCompact K) (angles : ℕ → ℝ)
    {φ : ℕ → ℕ} (hφ : StrictMono φ) {θ : ℝ} (hθ : Tendsto (angles ∘ φ) atTop (𝓝 θ)) :
    ∃ c : ℂ, MapsTo (rotationAbout c (-θ)) (limitSet K angles) (limitSet K angles) := by
  obtain ⟨R,hR⟩ := hK.isBounded.subset_closedBall (0:ℂ)
  let C (n : ℕ) := centroid (process K angles n)
  have hC (n) : C n ∈ Metric.closedBall 0 (max R 0) := by
    rw [Metric.mem_closedBall,dist_zero_right]
    apply centroid_bound (le_max_right _ _)
    exact (shrinking K angles (Nat.zero_le n)).trans (hR.trans (Metric.closedBall_subset_closedBall (le_max_left _ _)))
  obtain ⟨c,_,ψ,hψ,hc⟩ := (isCompact_closedBall (0:ℂ) (max R 0)).tendsto_subseq (fun n => hC (φ n))
  refine ⟨c,?_⟩
  intro z hz
  apply mem_iInter.mpr
  intro m
  have ht := hθ.comp hψ.tendsto_atTop
  have lim : Tendsto (fun n => rotationAbout (C (φ (ψ n))) (-(angles (φ (ψ n)))) z)
      atTop (𝓝 (rotationAbout c (-θ) z)) := by
    change Tendsto (fun n => C (φ (ψ n))) atTop (𝓝 c) at hc
    change Tendsto (fun n => angles (φ (ψ n))) atTop (𝓝 θ) at ht
    unfold rotationAbout turn
    exact hc.add ((((continuous_subtype_val : Continuous (fun q : Circle => (q:ℂ))).comp Circle.exp.continuous).continuousAt.tendsto.comp ht.neg).mul
      (tendsto_const_nhds.sub hc))
  apply (compact_steps hK angles m).isClosed.mem_of_tendsto lim
  filter_upwards [(hφ.comp hψ).tendsto_atTop.eventually_ge_atTop m] with n hn
  apply shrinking K angles hn
  obtain ⟨y,hy,he⟩ := (mem_iInter.mp hz (φ (ψ n)+1)).2
  rw [← he, inverse_rotation]
  exact hy

theorem dense_turn {θ : ℝ} (h : Irrational (θ / (2*π))) :
    DenseRange (fun n : ℕ => (Circle.exp θ)^n) := by
  apply denseRange_zpow_iff_pow.mp
  let e := AddCircle.homeomorphCircle (show 2*π ≠ 0 by positivity)
  have hz := (AddCircle.denseRange_zsmul_coe_iff).mpr h
  have hh := e.surjective.denseRange.comp hz e.continuous
  simpa only [e,Function.comp_def,AddCircle.homeomorphCircle_apply,AddCircle.toCircle_zsmul,
    AddCircle.toCircle_apply_mk,div_self (show 2*π ≠ 0 by positivity),one_mul] using hh

theorem full_orbit {L : Set ℂ} (hL : IsClosed L) {θ : ℝ} {c : ℂ}
    (h : MapsTo (rotationAbout c θ) L L) (hi : Irrational (θ/(2*π))) {z : ℂ} (hz : z ∈ L)
    (v : Circle) : c + (v:ℂ)*(z-c) ∈ L := by
  apply (dense_turn hi).induction_on (p:=fun v : Circle => c + (v:ℂ)*(z-c) ∈ L) v
  · exact hL.preimage (by fun_prop : Continuous (fun v : Circle => c + (v:ℂ)*(z-c)))
  · intro n
    induction n with
    | zero => simpa using hz
    | succ n ih =>
      have hh := h ih
      simpa [rotationAbout,turn,pow_succ',mul_assoc] using hh

theorem sphere_orbit {L : Set ℂ} (hL : IsClosed L) {θ : ℝ} {c : ℂ}
    (h : MapsTo (rotationAbout c θ) L L) (hi : Irrational (θ/(2*π))) {z : ℂ} (hz : z ∈ L) :
    Metric.sphere c (dist z c) ⊆ L := by
  intro y hy
  have eq : ‖y-c‖ = ‖z-c‖ := by simpa [Metric.mem_sphere,dist_eq_norm] using hy
  by_cases hzc : z-c=0
  · have yz : y=z := by
      have : y-c = 0 := norm_eq_zero.mp (by simpa [hzc] using eq)
      linear_combination this - hzc
    simpa [yz] using hz
  let v : Circle := ⟨(y-c)/(z-c), by
    apply mem_sphere_zero_iff_norm.mpr
    rw [norm_div,eq,div_self (norm_ne_zero_iff.mpr hzc)]⟩
  convert full_orbit hL h hi hz v using 1
  change y = c + ((y-c)/(z-c))*(z-c)
  field_simp
  ring

def FillsCircles (S : Set ℂ) : Prop :=
  ∀ (c : ℂ) (r : ℝ), Metric.sphere c r ⊆ S → Metric.closedBall c r ⊆ S

theorem filled_of_complement {S : Set ℂ} (hb : Bornology.IsBounded S) (hc : IsPreconnected Sᶜ) :
    FillsCircles S := by
  intro c r hs x hx
  by_contra h
  obtain ⟨R,hR⟩ := hb.subset_closedBall c
  let d := |R| + |r| + 1
  let y : ℂ := c + (d:ℝ)
  have hd : 0 < d := by dsimp [d]; positivity
  have hy : dist y c = d := by simp [y,dist_eq_norm, Complex.norm_real,abs_of_pos hd]
  have hy' : y ∈ Sᶜ := by
    intro h'
    have := Metric.mem_closedBall.mp (hR h')
    rw [hy] at this
    dsimp [d] at this
    linarith [le_abs_self R,abs_nonneg r]
  have hh := hc.intermediate_value (a:=x) (b:=y) (f:=fun p : ℂ => dist p c) h hy'
    (continuous_id.dist continuous_const).continuousOn
  have hr : r ≤ dist y c := by rw [hy]; dsimp [d];linarith [le_abs_self r,abs_nonneg R]
  obtain ⟨z,hz,e⟩ := hh ⟨Metric.mem_closedBall.mp hx,hr⟩
  exact hz (hs (Metric.mem_sphere.mpr e))

theorem rotation_dist (c : ℂ) (θ : ℝ) (a b : ℂ) :
    dist (rotationAbout c θ a) (rotationAbout c θ b) = dist a b := by
  simp only [rotationAbout,turn,dist_eq_norm]
  rw [show c+↑(Circle.exp θ)*(a-c)-(c+↑(Circle.exp θ)*(b-c)) = (Circle.exp θ:ℂ)*(a-b) by ring]
  simp

theorem filled_rot {S : Set ℂ} (hS : FillsCircles S) (c : ℂ) (θ : ℝ) :
    FillsCircles (rotationAbout c θ '' S) := by
  intro p r hh x hx
  let p' := rotationAbout c (-θ) p
  have inv (a : ℂ) : rotationAbout c θ (rotationAbout c (-θ) a) = a := by
    simpa only [neg_neg] using inverse_rotation (-θ) c a
  have hs : Metric.sphere p' r ⊆ S := by
    intro y hy
    have e : rotationAbout c θ y ∈ Metric.sphere p r := by
      change dist _ _ = r
      rw [← inv p,rotation_dist]
      exact hy
    obtain ⟨v,hv,eq⟩ := hh e
    have := congrArg (rotationAbout c (-θ)) eq
    simp only [inverse_rotation] at this
    exact this ▸ hv
  have hball : rotationAbout c (-θ) x ∈ Metric.closedBall p' r := by
    change dist _ (rotationAbout c (-θ) p) ≤ r
    rw [rotation_dist]; exact hx
  exact ⟨_,hS p' r hs hball,inv x⟩

theorem filled_process {K : Set ℂ} (h : FillsCircles K) (angles : ℕ → ℝ) (n : ℕ) :
    FillsCircles (process K angles n) := by
  induction n with
  | zero => exact h
  | succ n ih =>
    intro c r hs x hx
    exact ⟨ih c r (fun y hy => (hs hy).1) hx,
      filled_rot ih _ _ c r (fun y hy => (hs hy).2) hx⟩

theorem limit_empty_or_disk {K : Set ℂ} (hK : IsCompact K) (hF : FillsCircles K)
    (angles : ℕ → ℝ) {φ : ℕ → ℕ} (hφ : StrictMono φ) {θ : ℝ}
    (hθ : Tendsto (angles ∘ φ) atTop (𝓝 θ)) (hi : Irrational ((-θ)/(2*π))) :
    (∃ n, process K angles n = ∅) ∨
      ∃ (c : ℂ) (r : ℝ), 0 ≤ r ∧ limitSet K angles = Metric.closedBall c r := by
  classical
  by_cases he : ∃ n, process K angles n = ∅
  · exact Or.inl he
  right
  let L := limitSet K angles
  have hclosed : IsClosed L := isClosed_iInter fun n => (compact_steps hK angles n).isClosed
  have hsub : L ⊆ K := fun z hz => mem_iInter.mp hz 0
  have compact : IsCompact L := hK.of_isClosed_subset hclosed hsub
  have hne : L.Nonempty :=
    IsCompact.nonempty_iInter_of_sequence_nonempty_isCompact_isClosed _ (fun _ => inter_subset_left)
      (fun n => Set.nonempty_iff_ne_empty.mpr fun h => he ⟨n,h⟩) hK (fun n => (compact_steps hK angles n).isClosed)
  obtain ⟨c,hm⟩ := limiting_rotation hK angles hφ hθ
  obtain ⟨z,hz,hmax⟩ := compact.exists_isMaxOn (f:=fun p : ℂ => dist p c) hne (continuous_id.dist continuous_const).continuousOn
  refine ⟨c,dist z c,dist_nonneg,Set.Subset.antisymm (fun y hy => hmax hy) ?_⟩
  intro y hy
  apply mem_iInter.mpr
  intro n
  exact filled_process hF angles n c _ (fun v hv => mem_iInter.mp (sphere_orbit hclosed hm hi hz hv) n) hy

theorem angle_mass (r : ℝ) (hr : 0 < r) : angleLaw (Metric.ball 1 r) ≠ 0 := by
  rw [angleLaw,cond_apply measurableSet_Icc]
  apply mul_ne_zero
  · exact ENNReal.inv_ne_zero.mpr (isCompact_Icc.measure_lt_top.ne)
  · apply ne_of_gt
    let A := Ioo 0 (2*π) ∩ Metric.ball (1:ℝ) r
    have hp : 0 < volume A := (isOpen_Ioo.inter Metric.isOpen_ball).measure_pos volume
      ⟨1,⟨by norm_num,by linarith [Real.pi_gt_three]⟩,Metric.mem_ball_self hr⟩
    exact hp.trans_le (measure_mono (inter_subset_inter_left _ Ioo_subset_Icc_self))

theorem recurrent_angle {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω) [IsProbabilityMeasure μ]
    (A : ℕ → Ω → ℝ) (hA : ∀ n, Measurable (A n)) (hi : iIndepFun A μ)
    (hl : ∀ n, μ.map (A n) = angleLaw) :
    ∀ᵐ ω ∂μ, MapClusterPt 1 atTop (fun n => A n ω) := by
  have hit (k : ℕ) : ∀ᵐ ω ∂μ, ∃ᶠ n in atTop, A n ω ∈ Metric.ball (1:ℝ) (1/(k+1:ℝ)) := by
    let B := Metric.ball (1:ℝ) (1/(k+1:ℝ))
    have hB : MeasurableSet B := measurableSet_ball
    let S (n : ℕ) := A n ⁻¹' B
    have hm (n) : MeasurableSet (S n) := (hA n) hB
    have hs : iIndepSet S μ := (iIndepSet_iff_meas_biInter hm).mpr
      (fun f => hi.measure_inter_preimage_eq_mul (sets:=fun _ => B) f (fun _ _ => hB))
    have hlaw (n) : μ (S n) = angleLaw B := by rw [← hl n,Measure.map_apply (hA n) hB]
    have tsum : (∑' n, μ (S n)) = ⊤ := by
      simp_rw [hlaw]
      exact ENNReal.tsum_const_eq_top_of_ne_zero (angle_mass _ (by positivity))
    have ev := measure_limsup_eq_one hm hs tsum
    have good : ∀ᵐ ω ∂μ, ω ∈ limsup S atTop :=
      (mem_ae_iff_prob_eq_one (MeasurableSet.measurableSet_limsup hm)).mpr ev
    filter_upwards [good] with ω hω
    exact (mem_limsup_iff_frequently_mem (s:=S) (a:=ω)).mp hω
  filter_upwards [ae_all_iff.mpr hit] with ω hω
  exact Metric.nhds_basis_ball_inv_nat_succ.mapClusterPt_iff_frequently.mpr (fun n _ => hω n)

theorem random_disk_or_empty {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω) [IsProbabilityMeasure μ]
    (A : ℕ → Ω → ℝ) (hA : ∀ n, Measurable (A n)) (hi : iIndepFun A μ)
    (hl : ∀ n, μ.map (A n) = angleLaw) (K : Set ℂ) (hK : IsCompact K) (hF : FillsCircles K) :
    ∀ᵐ ω ∂μ, (∃ n, process K (fun n => A n ω) n = ∅) ∨
      ∃ (c : ℂ) (r : ℝ), 0 ≤ r ∧ limitSet K (fun n => A n ω) = Metric.closedBall c r := by
  filter_upwards [recurrent_angle μ A hA hi hl] with ω hω
  obtain ⟨φ,hφ,ht⟩ := hω.tendsto_subseq
  apply limit_empty_or_disk hK hF _ hφ ht
  have hp := irrational_pi.natCast_mul (m:=2) (by decide)
  simpa using (hp.intCast_div (m:=(-1:ℤ)) (by decide))

theorem ribbon_rectangle {w : ℝ} (hw : w < 2*π) :
    Nonempty (↥(Icc (-π) π ×ˢ Icc (0:ℝ) w) ≃ₜ ↥(ribbon w)) := by
  let B := Icc (-π) π ×ˢ Icc (0:ℝ) w
  let : CompactSpace B := isCompact_iff_compactSpace.mp (isCompact_Icc.prod isCompact_Icc)
  let f : B → ℂ := fun p => chart p.val
  have emb := (continuous_chart.comp continuous_subtype_val).isClosedEmbedding
    (f:=f) (fun p q h => Subtype.ext (chart_inj hw p.prop q.prop h))
  have he : range f = ribbon w := by
    rw [← image_chart]
    ext z
    constructor
    · rintro ⟨p,rfl⟩
      exact ⟨p.val,p.prop,rfl⟩
    · rintro ⟨p,hp,rfl⟩
      exact ⟨⟨p,hp⟩,rfl⟩
  exact ⟨emb.isEmbedding.toHomeomorph.trans (Homeomorph.setCongr he)⟩

theorem ribbon_nonempty_interior {w : ℝ} (hw : 0 < w) :
    (interior (ribbon w)).Nonempty := by
  let U := {p : ℝ × ℝ | p.1 > 0 ∧ -π < p.2 ∧ p.2 < π ∧
    1+π+p.2 < p.1^3 ∧ p.1^3 < 1+π+p.2+w}
  have ho : IsOpen U := by
    exact (isOpen_lt continuous_const continuous_fst).inter
      ((isOpen_lt continuous_const continuous_snd).inter
       ((isOpen_lt continuous_snd continuous_const).inter
        ((isOpen_lt (continuous_const.add continuous_snd) (continuous_fst.pow 3)).inter
         (isOpen_lt (continuous_fst.pow 3) ((continuous_const.add continuous_snd).add continuous_const)))))
  have hs : U ⊆ Complex.polarCoord.symm.source := by
    rintro ⟨r,t⟩ ⟨hr,ht,ht',_⟩
    exact ⟨hr,ht,ht'⟩
  have hn : U.Nonempty := by
    have h : 0 < 1+π+0+w/2 := by linarith [Real.pi_pos]
    refine ⟨⟨root (1+π+0+w/2),0⟩,Real.rpow_pos_of_pos h _,by linarith [Real.pi_pos],Real.pi_pos,?_,?_⟩
    all_goals dsimp only [Prod.fst,Prod.snd]; rw [root_cube h.le]; linarith
  have hi : Complex.polarCoord.symm '' U ⊆ ribbon w := by
    rintro _ ⟨⟨r,t⟩,⟨hr,ht,ht',h₁,h₂⟩,rfl⟩
    exact ⟨t,⟨ht.le,ht'.le⟩,r,hr,h₁.le,h₂.le,polar_symm_formula r t⟩
  have hopen := Complex.polarCoord.symm.isOpen_image_of_subset_source ho hs
  exact (hn.image _).mono (hopen.subset_interior_iff.mpr hi)

theorem angleLaw_real (T : Set ℝ) :
    angleLaw.real T = volume.real (Icc 0 (2*π) ∩ T) / volume.real (Icc 0 (2*π)) := by
  simp only [measureReal_def, angleLaw, cond_apply measurableSet_Icc, ENNReal.toReal_mul,
    ENNReal.toReal_inv, div_eq_inv_mul]

theorem ribbon_probability {w : ℝ} (hw : 0 ≤ w) (hπ : w ≤ π) :
    angleLaw.real {θ | nextRegion (ribbon w) θ = ∅} = 1-w/π := by
  rw [angleLaw_real]
  exact ribbon_step_probability hw hπ

theorem disk_event {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω)
    (A : ℕ → Ω → ℝ) (hA : Measurable (A 0)) (hl : μ.map (A 0) = angleLaw)
    (S : Set ℂ) {r δ : ℝ} (hδ : 0 ≤ δ) (hw : 4*δ ≤ π)
    (hc : centroid S = 0) (hcore : Metric.closedBall (0:ℂ) r ⊆ S)
    (hcap : S \ Metric.closedBall (0:ℂ) r ⊆ sectors δ) :
    ∃ E : Set Ω, MeasurableSet E ∧ μ.real E = 1-4*δ/π ∧
      ∀ ω ∈ E, ∀ n, process S (fun k => A k ω) (n+1) = Metric.closedBall 0 r := by
  have hm : MeasurableSet (clearAngles δ) := measurableSet_Ioo.union measurableSet_Ioo
  have hs : clearAngles δ ⊆ Icc 0 (2*π) := by
    intro x hx
    rcases hx with h|h <;> exact ⟨by linarith [h.1,Real.pi_pos],by linarith [h.2,Real.pi_pos]⟩
  refine ⟨A 0 ⁻¹' clearAngles δ,hA hm,?_,fun ω hω => disk_afterwards hc hcore hcap _ hω⟩
  rw [measureReal_def,← Measure.map_apply hA hm,hl,← measureReal_def,angleLaw_real,
    inter_eq_right.mpr hs]
  exact clearAngles_size hδ hw

theorem centroid_interior {K : Set ℂ} (hK : IsCompact K) (hcv : Convex ℝ K)
    (hi : (interior K).Nonempty) : centroid K ∈ interior K := by
  obtain ⟨p,hp⟩ := hi
  obtain ⟨r,hr,hB⟩ := Metric.nhds_basis_closedBall.mem_iff.mp (isOpen_interior.mem_nhds hp)
  let B := Metric.closedBall p r
  have hsub : B ⊆ K := hB.trans interior_subset
  let : IsFiniteMeasure (volume.restrict K) := ⟨by simpa using hK.measure_lt_top⟩
  have hb : volume.restrict K B ≠ 0 := by
    rw [Measure.restrict_apply Metric.isClosed_closedBall.measurableSet,inter_eq_left.mpr hsub]
    exact (lt_of_lt_of_le (Metric.isOpen_ball.measure_pos volume ⟨p,Metric.mem_ball_self hr⟩)
      (measure_mono Metric.ball_subset_closedBall)).ne'
  have hf : IntegrableOn id K volume := (continuous_id : Continuous (id : ℂ → ℂ)).continuousOn.integrableOn_compact hK
  have ha := hcv.average_mem_interior_of_set (μ:=volume.restrict K) (f:=id) hb
    (ae_restrict_mem hK.measurableSet) hf (hB ((convex_closedBall p r).set_average_mem
      Metric.isClosed_closedBall hb (measure_ne_top _ _)
      (ae_restrict_mem Metric.isClosed_closedBall.measurableSet) hf.integrableOn))
  simpa only [centroid,setAverage_eq,id_eq] using ha

theorem convex_rot {K : Set ℂ} (hcv : Convex ℝ K) (c : ℂ) (θ : ℝ) :
    Convex ℝ (rotationAbout c θ '' K) := by
  rintro _ ⟨x,hx,rfl⟩ _ ⟨y,hy,rfl⟩ a b ha hb hab
  refine ⟨_,hcv hx hy ha hb hab,?_⟩
  simp only [rotationAbout,turn,Complex.real_smul]
  have h : (a:ℂ)+(b:ℂ)=1 := by exact_mod_cast hab
  linear_combination (c-(Circle.exp θ:ℂ)*c)*(-h)

theorem convex_steps {K : Set ℂ} (hK : IsCompact K) (hcv : Convex ℝ K)
    (hi : (interior K).Nonempty) (A : ℕ → ℝ) (n : ℕ) :
    Convex ℝ (process K A n) ∧ (interior (process K A n)).Nonempty := by
  induction n with
  | zero => exact ⟨hcv,hi⟩
  | succ n ih =>
    let S := process K A n
    let c := centroid S
    have hc : c ∈ interior S := centroid_interior (compact_steps hK A n) ih.1 ih.2
    obtain ⟨r,hr,hs⟩ := Metric.mem_nhds_iff.mp (mem_interior_iff_mem_nhds.mp hc)
    refine ⟨ih.1.inter (convex_rot ih.1 _ _),c,mem_interior_iff_mem_nhds.mpr
      (Metric.mem_nhds_iff.mpr ⟨r,hr,?_⟩)⟩
    intro z hz
    have fixc : rotationAbout c (-(A n)) c = c := by simp [rotationAbout,turn]
    have hdist : dist (rotationAbout c (-(A n)) z) c = dist z c := by
      nth_rw 2 [← fixc]
      exact rotation_dist _ _ _ _
    exact ⟨hs hz,_,hs (hdist.trans_lt hz),by simpa using inverse_rotation (-(A n)) c z⟩

theorem filled_convex {K : Set ℂ} (hcv : Convex ℝ K) : FillsCircles K := by
  intro c r hs
  by_cases hr : 0 ≤ r
  · rw [← convexHull_sphere_eq_closedBall c hr]
    exact convexHull_min hs hcv
  · simp [Metric.closedBall_eq_empty.mpr (lt_of_not_ge hr)]

end
end OMA.S_mo_265431

open Set Real MeasureTheory ProbabilityTheory OMA.S_mo_265431 in
theorem OMA.solution : type_of% @OMA.S_mo_265431.main := by
  refine ⟨?_,?_,?_⟩
  · intro w hw hp
    exact ⟨compact_ribbon w,ribbon_nonempty_interior hw,ribbon_rectangle (by linarith [Real.pi_pos]),
      ribbon_probability hw.le hp.le⟩
  · intro Ω _ μ _ A S r δ hm hl _ hd hw hc hcore hcap
    exact disk_event μ A hm hl S hd hw hc hcore hcap
  · intro Ω _ μ _ A hm hi hl K hK
    constructor
    · exact fun h => random_disk_or_empty μ A hm hi hl K hK (filled_of_complement hK.isBounded h)
    · intro hcv hne
      refine ⟨fun a n => (convex_steps hK hcv hne a n).2,?_⟩
      filter_upwards [random_disk_or_empty μ A hm hi hl K hK (filled_convex hcv)] with ω hx
      exact hx.resolve_left fun ⟨n,hn⟩ =>
        (convex_steps hK hcv hne (fun k => A k ω) n).2.ne_empty (by rw [hn,interior_empty])
