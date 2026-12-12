import OMAStatements.S_mo_294342
import Mathlib

/-!
# A homogeneous Gömböc of constant width

Source: https://mathoverflow.net/questions/294342
Credit: @brownjasonlee

For a unit vector u with last coordinate z, prescribe the support value
  1 + δ ⟪A(z²), u⟫.
Here A = (P,Q,0) is polynomial, with zero mean under horizontal slicing
of the unit ball. We prove exact width two, and compare the resulting
intersection of halfspaces with the ball sheared by δ A(z²). These
sets differ by at most a homothetic shell of relative thickness O(δ²).
In particular the displacement of the volume centroid is O(δ²).

Write this centroid as δ d. Reflection makes d horizontal. Equilibrium
away from the equator would force the derivative of
  (1-t) ‖A(t)-d‖²
to vanish at t = z². It is strictly negative on the closed unit interval
for d = 0 by a rational polynomial certificate, hence also for all small d.
On the equator only two opposite normals remain.

Related ideas: @KHudali17's proposed support-function reduction in PR
#210729, the latitude rotation idea of @AgenticEdge-CA (desk note 1753454),
and M. L. Sloan, Analytical Gömböc, arXiv:2306.14914, on twisting radial
profiles. The argument below uses a polynomial support perturbation and
direct volume comparisons, with no unmerged dependencies.
-/

/-! ## Support functions and latitude profiles -/

section
namespace Twist
open OMA.S_mo_294342 MeasureTheory Set Topology Filter
open scoped ContDiff RealInnerProductSpace
noncomputable section

def e : Space := EuclideanSpace.single 2 (1:ℝ)
@[simp] lemma ez : e 2 = 1 := by simp [e]
@[simp] lemma en : ‖e‖ = 1 := by simp [e]
@[simp] lemma ein (x : Space) : ⟪e,x⟫ = x 2 := by simp [e, EuclideanSpace.inner_single_left]
@[simp] lemma ine (x : Space) : ⟪x,e⟫ = x 2 := by rw [real_inner_comm,ein]

structure Profile (a b : ℝ → Space) (L : ℝ) : Prop where
  large : 1 ≤ L
  flat : ∀ z, a z 2 = 0
  ac : Continuous a
  even : ∀ z, a (-z) = a z
  odd : ∀ z, b (-z) = -b z
  bounded : ∀ z ∈ Icc (-1:ℝ) 1, ‖a z‖ ≤ L
  bd : ∀ z ∈ Icc (-1:ℝ) 1, ‖b z‖ ≤ L
  lip : ∀ z ∈ Icc (-1:ℝ) 1, ∀ w ∈ Icc (-1:ℝ) 1, ‖a w - a z‖ ≤ L * |w - z|
  quad : ∀ z ∈ Icc (-1:ℝ) 1, ∀ w ∈ Icc (-1:ℝ) 1,
    ‖a w - a z - (w-z) • b z‖ ≤ L * (w-z)^2

def hs (a : ℝ → Space) (δ : ℝ) (u : Space) := 1 + δ * ⟪a (u 2), u⟫
def K (a : ℝ → Space) (δ : ℝ) := {x : Space | ∀ u : Space, ‖u‖ = 1 → ⟪x,u⟫ ≤ hs a δ u}
def push (a b : ℝ → Space) (u : Space) : Space :=
  a (u 2) + ⟪b (u 2),u⟫ • (e - (u 2) • u)
def pt (a b : ℝ → Space) (δ : ℝ) (u : Space) : Space := u + δ • push a b u
def sh (a : ℝ → Space) (δ : ℝ) (x : Space) := x + δ • a (x 2)

lemma coord {x : Space} (hx : ‖x‖ ≤ 1) : x 2 ∈ Icc (-1:ℝ) 1 :=
  abs_le.mp ((PiLp.norm_apply_le x 2).trans hx)
lemma gap (x y : Space) : |x 2 - y 2| ≤ ‖x-y‖ := PiLp.norm_apply_le (x-y) 2

lemma near {u v : Space} (hu : ‖u‖ ≤ 1) (hv : ‖v‖ = 1) :
    ‖u-v‖^2 ≤ 2 * (1-⟪u,v⟫) := by
  rw [norm_sub_sq_real,hv]
  nlinarith [norm_nonneg u]

lemma norm_of_dir {x : Space} {r : ℝ} (hr : 0 ≤ r)
    (h : ∀ u : Space, ‖u‖ = 1 → ⟪x,u⟫ ≤ r) : ‖x‖ ≤ r := by
  by_cases hx : x = 0
  · simpa [hx] using hr
  have hp := norm_pos_iff.mpr hx
  have hh := h (‖x‖⁻¹ • x) (norm_smul_inv_norm hx)
  rwa [real_inner_smul_right, real_inner_self_eq_norm_sq, sq, inv_mul_cancel_left₀ hp.ne'] at hh

lemma top (x u : Space) (hu : ‖u‖ = 1) : |⟪x,u⟫| ≤ ‖x‖ := by
  simpa [hu] using abs_real_inner_le_norm x u

end
end Twist
end

/-! ## Attainment and uniqueness of the supporting points -/

section
namespace Twist
open OMA.S_mo_294342 MeasureTheory Set Topology Filter
open scoped ContDiff RealInnerProductSpace
noncomputable section
variable {a b : ℝ → Space} {δ L : ℝ}

lemma belongs (p : Profile a b L) (hd : 0 < δ) (hsml : δ * L < 1/8) {u : Space} (hu : ‖u‖ = 1) :
    pt a b δ u ∈ K a δ := by
  intro v hv
  have hL : 0 < L := lt_of_lt_of_le zero_lt_one p.large
  have huz := coord hu.le
  have hvz := coord hv.le
  have d := gap v u
  rw [norm_sub_rev] at d
  have h0 := near hu.le hv
  have h1 : 0 ≤ 1-⟪u,v⟫ := by nlinarith [sq_nonneg ‖u-v‖]
  have h2 : ⟪a (u 2) - a (v 2) + (v 2-u 2) • b (u 2),v⟫ ≤ L * ‖u-v‖^2 := by
    have h := (top (a (v 2)-a (u 2)-(v 2-u 2) • b (u 2)) v hv).trans (p.quad _ huz _ hvz)
    rw [show a (u 2) - a (v 2) + (v 2-u 2) • b (u 2) =
      -(a (v 2)-a (u 2)-(v 2-u 2) • b (u 2)) by abel,inner_neg_left]
    apply le_trans (neg_le_abs _)
    refine h.trans (mul_le_mul_of_nonneg_left ?_ hL.le)
    nlinarith [abs_nonneg (v 2-u 2), sq_abs (v 2-u 2)]
  have h3 : (v 2-u 2)*⟪b (u 2),u-v⟫ ≤ ‖u-v‖ * (L*‖u-v‖) := by
    refine (le_abs_self _).trans ?_
    rw [abs_mul]
    exact mul_le_mul d ((abs_real_inner_le_norm ..).trans
      (mul_le_mul_of_nonneg_right (p.bd _ huz) (norm_nonneg _))) (abs_nonneg _) (norm_nonneg _)
  have h4 : u 2 * ⟪b (u 2),u⟫ ≤ L := by
    refine (le_abs_self _).trans ?_
    rw [abs_mul]
    exact (mul_le_mul (show |u 2| ≤ 1 from abs_le.mpr huz)
      ((top _ _ hu).trans (p.bd _ huz)) (abs_nonneg _) zero_le_one).trans_eq (one_mul L)
  have hc : ⟪push a b u,v⟫ - ⟪a (v 2),v⟫ ≤ 5 * L * (1 - ⟪u,v⟫) := by
    unfold push
    simp only [inner_add_left, inner_sub_left, real_inner_smul_left, inner_sub_right, ein] at h2 h3 ⊢
    linarith only [h2,h3,mul_le_mul_of_nonneg_right h4 h1,mul_le_mul_of_nonneg_left h0 hL.le]
  unfold pt hs
  rw [inner_add_left,real_inner_smul_left]
  linarith only [mul_le_mul_of_nonneg_left hc hd.le,mul_le_mul_of_nonneg_right hsml.le h1,h1]

lemma hit (a b : ℝ → Space) (δ : ℝ) {u : Space} (hu : ‖u‖ = 1) :
    ⟪pt a b δ u,u⟫ = hs a δ u := by
  simp [pt,push,hs,inner_add_left,inner_sub_left,real_inner_smul_left,
    hu]

lemma opp (p : Profile a b L) (δ : ℝ) (u : Space) :
    pt a b δ (-u) = pt a b δ u - (2:ℝ) • u := by
  simp [pt,push,p.even,p.odd,inner_neg_left,inner_neg_right,two_smul]
  abel

lemma diam (p : Profile a b L) {x y : Space} (hx : x ∈ K a δ) (hy : y ∈ K a δ) :
    ‖x-y‖ ≤ 2 := by
  refine norm_of_dir (by norm_num) fun u hu => ?_
  have h := hy (-u) (by simpa)
  simp only [hs,PiLp.neg_apply,p.even,inner_neg_right] at h
  rw [inner_sub_left]
  have h' := hx u hu
  unfold hs at h'
  linarith

lemma uniquePt (p : Profile a b L) (hd : 0 < δ) (hsml : δ * L < 1/8) {u x : Space}
    (hu : ‖u‖ = 1) (hx : x ∈ K a δ) (hx' : hs a δ u ≤ ⟪x,u⟫) : x = pt a b δ u := by
  have d := diam p hx (belongs p hd hsml (show ‖-u‖ = 1 by simpa))
  rw [opp p,← sub_add] at d
  have h := pow_le_pow_left₀ (norm_nonneg _) d 2
  rw [norm_add_sq_real,inner_sub_left,real_inner_smul_right,real_inner_smul_right,
    hit _ _ _ hu,norm_smul,hu,Real.norm_of_nonneg (by norm_num)] at h
  exact sub_eq_zero.mp (norm_eq_zero.mp (by nlinarith [norm_nonneg (x-pt a b δ u)]))

end
end Twist
end

/-! ## Constant width and comparison with a sheared ball -/

section
namespace Twist
open OMA.S_mo_294342 MeasureTheory Set Topology Filter
open scoped ContDiff RealInnerProductSpace
noncomputable section
variable {a b : ℝ → Space} {δ L : ℝ}

lemma support_est (p : Profile a b L) (hd : 0 < δ) (hsml : δ * L < 1/8) (u : Space) (hu : ‖u‖ = 1) :
    1/2 < hs a δ u ∧ hs a δ u ≤ 2 := by
  have hh := abs_le.mp ((top _ u hu).trans (p.bounded _ (coord hu.le)))
  unfold hs
  constructor <;> nlinarith

lemma inside (p : Profile a b L) (hd : 0 < δ) (hsml : δ * L < 1/8) (x : Space) (hx : ‖x‖ < 1/2) :
    x ∈ interior (K a δ) := by
  have hh : Metric.ball (0:Space) (1/2) ⊆ K a δ := by
    intro y hy u hu
    rw [Metric.mem_ball,dist_zero_right] at hy
    exact ((le_abs_self _).trans (top y u hu)).trans (hy.trans (support_est p hd hsml u hu).1).le
  exact interior_maximal hh Metric.isOpen_ball (by rwa [Metric.mem_ball,dist_zero_right])

lemma boundK (p : Profile a b L) (hd : 0 < δ) (hsml : δ * L < 1/8) (x : Space) (hx : x ∈ K a δ) : ‖x‖ ≤ 2 :=
  norm_of_dir (by norm_num) fun u hu => (hx u hu).trans (support_est p hd hsml u hu).2

lemma compK (p : Profile a b L) (hd : 0 < δ) (hsml : δ * L < 1/8) : IsCompact (K a δ) := by
  apply (isCompact_closedBall (0:Space) 2).of_isClosed_subset
  · simp only [K,Set.ofPred_forall]
    exact isClosed_iInter fun u => isClosed_iInter fun _ =>
      isClosed_le (continuous_id.inner continuous_const) continuous_const
  intro x hx
  rw [Metric.mem_closedBall,dist_zero_right]
  exact boundK p hd hsml x hx

lemma convK (a : ℝ → Space) (δ : ℝ) : Convex ℝ (K a δ) := by
  intro x hx y hy s t hs' ht h u hu
  rw [inner_add_left,real_inner_smul_left,real_inner_smul_left]
  linarith only [mul_le_mul_of_nonneg_left (hx u hu) hs',
    mul_le_mul_of_nonneg_left (hy u hu) ht,congrArg (fun r => r * hs a δ u) h]

lemma wide (p : Profile a b L) (hd : 0 < δ) (hsml : δ * L < 1/8) (u : Space) (hu : ‖u‖ = 1) :
    width (K a δ) u = 2 := by
  have hn : ‖-u‖ = 1 := by simpa
  have mx : IsGreatest ((fun x => ⟪x,u⟫) '' K a δ) (hs a δ u) := by
    refine ⟨⟨_,belongs p hd hsml hu,hit _ _ _ hu⟩,?_⟩
    rintro _ ⟨x,hx,rfl⟩
    exact hx u hu
  have mn : IsLeast ((fun x => ⟪x,u⟫) '' K a δ) (-hs a δ (-u)) := by
    refine ⟨⟨_,belongs p hd hsml hn,?_⟩,?_⟩
    · rw [← hit a b _ hn, inner_neg_right,neg_neg]
    rintro _ ⟨x,hx,rfl⟩
    have h := hx (-u) hn
    rw [inner_neg_right] at h
    exact neg_le.mp h
  rw [width,mx.csSup_eq,mn.csInf_eq]
  simp only [hs,PiLp.neg_apply,p.even,inner_neg_right]
  ring

lemma outer (p : Profile a b L) (hd : 0 < δ) (hsml : δ * L < 1/8) :
    K a δ ⊆ sh a δ '' Metric.closedBall (0:Space) 1 := by
  intro x hx
  have hz : x 2 ∈ Icc (-1:ℝ) 1 := by
    have h1 := hx e en
    have h2 := hx (-e) (by simp)
    simp [hs,p.flat,inner_neg_right] at h1 h2
    exact ⟨by linarith,h1⟩
  let y := x - δ • a (x 2)
  have ey : y 2 = x 2 := by simp [y,p.flat]
  refine ⟨y,?_,by simp [sh,ey,y]⟩
  rw [Metric.mem_closedBall,dist_zero_right]
  by_contra! h
  let u := ‖y‖⁻¹ • y
  have hp : 0 < ‖y‖ := by linarith
  have hu : ‖u‖ = 1 := norm_smul_inv_norm (norm_pos_iff.mp hp)
  have xy : x = ‖y‖ • u + δ • a (x 2) := by
    rw [show ‖y‖ • u = y by unfold u; rw [smul_smul,mul_inv_cancel₀ hp.ne',one_smul]]
    exact (sub_add_cancel x _).symm
  have dz : |u 2 - x 2| ≤ ‖y‖ - 1 := by
    have eh : x 2 = ‖y‖ * u 2 := by simpa [p.flat] using congrArg (fun v : Space => v 2) xy
    rw [eh,← one_sub_mul,abs_mul,abs_of_neg (by linarith : (1:ℝ)-‖y‖ < 0)]
    nlinarith [show |u 2| ≤ 1 from abs_le.mpr (coord hu.le)]
  have H := (le_abs_self _).trans ((top _ u hu).trans (p.lip _ hz _ (coord hu.le)))
  rw [inner_sub_left] at H
  have ht := hx u hu
  rw [xy,inner_add_left,real_inner_smul_left,real_inner_smul_left (a (x 2)) u δ,
    real_inner_self_eq_norm_sq,hu,hs] at ht
  have hL := p.large
  nlinarith only [ht, mul_le_mul_of_nonneg_left (H.trans
    (mul_le_mul_of_nonneg_left dz (by linarith))) hd.le,
    mul_lt_mul_of_pos_right hsml (sub_pos.mpr h),h]

lemma innerK (p : Profile a b L) (hd : 0 < δ) (hsml : δ * L < 1/8) (x : Space) (hx : ‖x‖ ≤ 1) :
    (1 - (δ*L)^2) • sh a δ x ∈ K a δ := by
  have hL := p.large
  have hq : (δ*L)^2 < 1 := by nlinarith [mul_pos hd (by linarith : 0 < L)]
  intro u hu
  have h := (le_abs_self _).trans ((top _ u hu).trans (p.lip _ (coord hu.le) _ (coord hx)))
  rw [inner_sub_left] at h
  have B := h.trans (mul_le_mul_of_nonneg_left (gap x u) (by linarith))
  have h' : ⟪sh a δ x,u⟫ ≤ hs a δ u + (δ*L)^2 / 2 := by
    rw [sh,hs,inner_add_left,real_inner_smul_left]
    linarith only [near hx hu,mul_le_mul_of_nonneg_left B hd.le,sq_nonneg (‖x-u‖-δ*L)]
  rw [real_inner_smul_left]
  nlinarith only [mul_le_mul_of_nonneg_left h' (sub_nonneg.mpr hq.le),
    mul_le_mul_of_nonneg_left (support_est p hd hsml u hu).1.le (sq_nonneg (δ*L)),sq_nonneg ((δ*L)^2)]

end
end Twist
end

/-! ## Quadratic error in the volume centroid -/

section
namespace Twist
open OMA.S_mo_294342 MeasureTheory Set Topology Filter
open scoped ContDiff RealInnerProductSpace
noncomputable section
variable {a b : ℝ → Space} {δ L : ℝ}

open scoped ENNReal Pointwise

lemma shiftsmall (p : Profile a b L) (hd : 0 < δ) (hsml : δ * L < 1/8)
    (hz : (∫ x in sh a δ '' Metric.closedBall (0:Space) 1, x) = (0:Space)) :
    ‖centroid (K a δ)‖ ≤ 12 * (δ * L)^2 := by
  let W := sh a δ '' Metric.closedBall (0:Space) 1
  let J := K a δ
  let q := (δ*L)^2
  have hL := p.large
  have hq : q < 1/8 := by
    unfold q
    nlinarith [mul_pos hd (by linarith : 0 < L)]
  have hq0 : 0 ≤ q := sq_nonneg _
  have hc : Continuous (sh a δ) := by
    have ha := p.ac
    unfold sh
    fun_prop
  have hW : IsCompact W := (isCompact_closedBall _ _).image hc
  have hJ : IsCompact J := compK p hd hsml
  have hsmall : J ⊆ W := outer p hd hsml
  have hbig : (1-q) • W ⊆ J := by
    apply smul_set_subset_iff.mpr
    rintro _ ⟨x,hx,rfl⟩
    rw [Metric.mem_closedBall, dist_zero_right] at hx
    exact innerK p hd hsml _ hx
  have hrad : ∀ x ∈ W, ‖x‖ ≤ 2 := by
    rintro _ ⟨x,hx,rfl⟩
    rw [Metric.mem_closedBall, dist_zero_right] at hx
    unfold sh
    refine (norm_add_le _ _).trans ?_
    rw [norm_smul, Real.norm_of_nonneg hd.le]
    linarith only [hx,hsml,mul_le_mul_of_nonneg_left (p.bounded _ (coord hx)) hd.le]
  have hpos : 0 < volume.real J := by
    apply ENNReal.toReal_pos _ hJ.measure_lt_top.ne
    exact ((isOpen_interior.measure_pos volume
      (show (interior J).Nonempty from ⟨0,inside p hd hsml 0 (by simp)⟩)).trans_le
        (measure_mono interior_subset)).ne'
  have hb : (1-3*q) * volume.real W ≤ volume.real J := by
    refine le_trans ?_ (measureReal_mono hbig hJ.measure_lt_top.ne)
    have ht : 0 ≤ 1-q := by linarith
    have hdim : Module.finrank ℝ Space = 3 := by simp [Space]
    rw [Measure.real_def, Measure.real_def, Measure.addHaar_smul_of_nonneg _ ht,
      hdim, ENNReal.toReal_mul, ENNReal.toReal_ofReal (pow_nonneg ht _)]
    exact mul_le_mul_of_nonneg_right (by
      nlinarith only [mul_nonneg (sq_nonneg q) (show 0 ≤ 3-q by linarith)]) ENNReal.toReal_nonneg
  have hb' : volume.real W ≤ 2 * volume.real J := by
    nlinarith [measureReal_nonneg (μ := volume) (s := W)]
  have hi : IntegrableOn (fun x : Space => x) W :=
    continuous_id.continuousOn.integrableOn_compact hW
  have hh : ‖∫ x in J, x‖ ≤ 2 * (volume.real W - volume.real J) := by
    have he : volume (W \ J) < ⊤ := (measure_mono sdiff_subset).trans_lt hW.measure_lt_top
    have hu := norm_setIntegral_le_of_norm_le_const (f := fun x : Space => x)
      he (fun x hx => hrad x hx.1)
    rw [setIntegral_sdiff hJ.measurableSet hi hsmall, hz, zero_sub, norm_neg,
      measureReal_sdiff hsmall hJ.measurableSet hW.measure_lt_top.ne] at hu
    exact hu
  change ‖(volume.real J)⁻¹ • ∫ x in J, x‖ ≤ 12 * q
  rw [norm_smul,Real.norm_eq_abs,abs_of_pos (inv_pos.mpr hpos),inv_mul_le_iff₀ hpos]
  linarith only [hh,hb,mul_le_mul_of_nonneg_left hb' hq0]

end
end Twist
end

/-! ## Horizontal slicing of Lebesgue measure -/

section
open OMA.S_mo_294342 MeasureTheory
namespace Twist
noncomputable section
namespace Slices

abbrev Plane := EuclideanSpace ℝ (Fin 2)

def flatten (n : ℕ) : (EuclideanSpace ℝ (Fin n)) ≃ᵐ (Fin n → ℝ) where
  toFun := WithLp.ofLp
  invFun := WithLp.toLp 2
  left_inv _ := rfl
  right_inv _ := rfl
  measurable_toFun := (PiLp.volume_preserving_ofLp (Fin n)).measurable
  measurable_invFun := (PiLp.volume_preserving_toLp (Fin n)).measurable

def split3 : Space ≃ᵐ ℝ × Plane :=
  ((flatten 3).trans (MeasurableEquiv.piFinSuccAbove (fun _ : Fin 3 => ℝ) 2)).trans
    ((MeasurableEquiv.refl ℝ).prodCongr (flatten 2).symm)

theorem splitPres : MeasurePreserving split3 volume volume := by
  exact ((MeasurePreserving.id (volume : Measure ℝ)).prod
    (PiLp.volume_preserving_toLp (Fin 2))).comp
    ((volume_preserving_piFinSuccAbove (fun _ : Fin 3 => ℝ) 2).comp
      (PiLp.volume_preserving_ofLp (Fin 3)))

theorem splitN (x : Space) : ‖x‖ ^ 2 = (split3 x).1 ^ 2 + ‖(split3 x).2‖ ^ 2 := by
  rw [EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq]
  simp only [Fin.sum_univ_succ, Fin.sum_univ_zero, Real.norm_eq_abs, sq_abs, add_zero]
  change (x 0)^2 + ((x 1)^2 + (x 2)^2) = (x 2)^2 + ((x 0)^2 + (x 1)^2)
  ring

theorem splitAdd (x y : Space) : split3 (x+y) = split3 x + split3 y := rfl
theorem splitZ (x : Space) : (split3 x).1 = x 2 := rfl

theorem memBall (z : ℝ) (w : Plane) :
    split3.symm (z, w) ∈ Metric.closedBall (0 : Space) 1 ↔ z^2 + ‖w‖^2 ≤ 1 := by
  rw [Metric.mem_closedBall, dist_zero_right, ← sq_le_sq₀ (norm_nonneg _) zero_le_one,
    splitN, split3.apply_symm_apply, one_pow]

theorem slice (A : ℝ → Space) (z : ℝ) :
    (∫ w : Plane, (Metric.closedBall (0 : Space) 1).indicator
      (fun x : Space => A (x 2)) (split3.symm (z,w))) =
    (Set.Icc (-1:ℝ) 1).indicator
      (fun t => volume.real (Metric.ball (0:Plane) 1) • ((1-t^2) • A t)) z := by
  by_cases hz : z ∈ Set.Icc (-1:ℝ) 1
  · rw [Set.indicator_of_mem hz]
    have hs : 0 ≤ 1-z^2 := sub_nonneg.mpr ((sq_le_one_iff_abs_le_one z).mpr (abs_le.mpr hz))
    have he : (fun w : Plane => (Metric.closedBall (0 : Space) 1).indicator
        (fun x : Space => A (x 2)) (split3.symm (z,w))) =
        (Metric.closedBall (0:Plane) (Real.sqrt (1-z^2))).indicator (fun _ => A z) := by
      funext w
      have hiff : split3.symm (z,w) ∈ Metric.closedBall (0:Space) 1 ↔
          w ∈ Metric.closedBall (0:Plane) (Real.sqrt (1-z^2)) := by
        rw [memBall, Metric.mem_closedBall, dist_zero_right, Real.le_sqrt (norm_nonneg _) hs]
        constructor <;> intro h <;> linarith
      by_cases hw : w ∈ Metric.closedBall (0:Plane) (Real.sqrt (1-z^2))
      · rw [Set.indicator_of_mem (hiff.mpr hw), Set.indicator_of_mem hw, ← splitZ,
          split3.apply_symm_apply]
      · rw [Set.indicator_of_notMem (mt hiff.mp hw), Set.indicator_of_notMem hw]
    have hr : Module.finrank ℝ Plane = 2 := by simp [Plane]
    rw [he, integral_indicator measurableSet_closedBall, setIntegral_const, Measure.real_def,
      Measure.addHaar_closedBall volume _ (Real.sqrt_nonneg _), hr, Real.sq_sqrt hs,
      ENNReal.toReal_mul, ENNReal.toReal_ofReal hs, Measure.real_def, smul_smul, mul_comm]
  · rw [Set.indicator_of_notMem hz]
    have hs : 1 < z^2 := lt_of_not_ge fun h => hz (abs_le.mp ((sq_le_one_iff_abs_le_one z).mp h))
    have he : ∀ w : Plane, split3.symm (z,w) ∉ Metric.closedBall (0:Space) 1 := by
      intro w
      rw [memBall]
      linarith [sq_nonneg ‖w‖]
    simp only [Set.indicator_of_notMem (he _), integral_zero]

theorem translate (B : ℝ → Plane) (hb : Measurable B) :
    MeasurePreserving (fun p : ℝ × Plane => (p.1, p.2 + B p.1)) volume volume := by
  have ht : Measurable (fun p : ℝ × Plane => (p.1, p.2 + B p.1)) :=
    measurable_fst.prodMk (measurable_snd.add (hb.comp measurable_fst))
  refine ⟨ht, ?_⟩
  ext1 s hs
  rw [Measure.map_apply ht hs]
  change ((volume : Measure ℝ).prod (volume : Measure Plane)) _ =
    ((volume : Measure ℝ).prod (volume : Measure Plane)) s
  rw [Measure.prod_apply (ht hs), Measure.prod_apply hs]
  refine lintegral_congr fun z => ?_
  exact (measurePreserving_add_right (volume : Measure Plane) (B z)).measure_preimage
    (hs.preimage (measurable_prodMk_left (x := z))).nullMeasurableSet

end Slices

open Slices

theorem shear_pres (A : ℝ → Space) (ha : Continuous A) (h : ∀ z, A z 2 = 0) :
    MeasurePreserving (fun x : Space => x + A (x 2)) volume volume := by
  let B := fun z => (split3 (A z)).2
  have hb : Measurable B := (split3.measurable.comp ha.measurable).snd
  have he : (fun x : Space => x + A (x 2)) =
      split3.symm ∘ (fun p : ℝ × Plane => (p.1, p.2 + B p.1)) ∘ split3 := by
    funext x
    apply split3.injective
    rw [splitAdd, Function.comp_apply, split3.apply_symm_apply, Function.comp_apply]
    apply Prod.ext
    · change x 2 + A (x 2) 2 = x 2
      rw [h, add_zero]
    · rfl
  rw [he]
  exact (splitPres.symm split3).comp ((translate B hb).comp splitPres)

theorem ball_mean (A : ℝ → Space) (ha : Continuous A)
    (hz : (∫ z in (-1:ℝ)..1, (1-z^2) • A z) = 0) :
    (∫ x in Metric.closedBall (0:Space) 1, A (x 2)) = (0:Space) := by
  let f := (Metric.closedBall (0:Space) 1).indicator (fun x : Space => A (x 2))
  have hf : Integrable f volume := by
    apply (integrable_indicator_iff measurableSet_closedBall).mpr
    apply ContinuousOn.integrableOn_compact (isCompact_closedBall _ _)
    exact (ha.comp (EuclideanSpace.proj (𝕜 := ℝ) (ι := Fin 3) 2).continuous).continuousOn
  have hp : MeasurePreserving split3.symm volume volume := splitPres.symm split3
  have hfp : Integrable (f ∘ split3.symm) ((volume : Measure ℝ).prod (volume : Measure Plane)) :=
    (hp.integrable_comp hf.aestronglyMeasurable).mpr hf
  rw [← integral_indicator measurableSet_closedBall, ← hp.integral_comp' f]
  change (∫ p : ℝ × Plane, (f ∘ split3.symm) p ∂(volume.prod volume)) = 0
  rw [integral_prod _ hfp]
  simp only [Function.comp_apply, f, slice]
  rw [integral_indicator measurableSet_Icc, integral_Icc_eq_integral_Ioc, integral_smul,
    ← intervalIntegral.integral_of_le (show (-1:ℝ) ≤ 1 by norm_num), hz, smul_zero]

end
end Twist
end

/-! ## Exact moment of the shear and reflection symmetry -/

section
namespace Twist
open OMA.S_mo_294342 MeasureTheory Set Topology Filter
open scoped ContDiff RealInnerProductSpace
noncomputable section
namespace Slices

theorem invariantIntegral (R : Space ≃ₗᵢ[ℝ] Space) (S : Set Space) (h : R ⁻¹' S = S) :
    R (∫ x in S, x) = ∫ x in S, x := by
  have ht := R.measurePreserving.setIntegral_preimage_emb R.toMeasurableEquiv.measurableEmbedding
    (fun x : Space => x) S
  rw [h] at ht
  exact (R.toContinuousLinearEquiv.integral_comp_comm (fun x : Space => x)).symm.trans ht

theorem zeroBall : (∫ x in Metric.closedBall (0 : Space) 1, x) = (0 : Space) := by
  let R : Space ≃ₗᵢ[ℝ] Space := LinearIsometryEquiv.neg ℝ
  have h : R ⁻¹' Metric.closedBall (0 : Space) 1 = Metric.closedBall (0 : Space) 1 := by
    ext x
    change -x ∈ Metric.closedBall (0 : Space) 1 ↔ _
    simp [Metric.mem_closedBall]
  have hI := invariantIntegral R _ h
  change -(∫ x in Metric.closedBall (0 : Space) 1, x) = (∫ x in Metric.closedBall (0 : Space) 1, x) at hI
  ext i
  have hi := congrArg (fun x : Space => x i) hI
  simp only [PiLp.neg_apply, PiLp.zero_apply] at hi ⊢
  linarith

def shearE (a : ℝ → Space) (δ : ℝ) (ha : Continuous a) (hf : ∀ z, a z 2 = 0) :
    Space ≃ᵐ Space where
  toFun := sh a δ
  invFun := fun y => y - δ • a (y 2)
  left_inv x := by simp [sh, hf]
  right_inv x := by simp [sh, hf]
  measurable_toFun := by
    change Measurable (fun x : Space => x + δ • a (x 2))
    exact (continuous_id.add ((show Continuous (fun _ : Space => δ) from continuous_const).smul
      (ha.comp (EuclideanSpace.proj (𝕜 := ℝ) (ι := Fin 3) 2).continuous))).measurable
  measurable_invFun := by
    change Measurable (fun x : Space => x - δ • a (x 2))
    exact (continuous_id.sub ((show Continuous (fun _ : Space => δ) from continuous_const).smul
      (ha.comp (EuclideanSpace.proj (𝕜 := ℝ) (ι := Fin 3) 2).continuous))).measurable

def mirror : Space ≃ₗᵢ[ℝ] Space := (Submodule.span ℝ {e})ᗮ.reflection

theorem mirrorZ (x : Space) : mirror x 2 = -x 2 := by
  have h : mirror e = -e := Submodule.reflection_orthogonalComplement_singleton_eq_neg e
  have h' := mirror.inner_map_map x e
  rw [h, inner_neg_right, ine, ine] at h'
  linarith

theorem mirrorFlat (x : Space) (hx : x 2 = 0) : mirror x = x := by
  unfold mirror
  rw [Submodule.reflection_orthogonal_apply, Submodule.reflection_singleton_apply]
  simp [hx]

theorem mirrorK (a : ℝ → Space) (δ : ℝ) (hf : ∀ z, a z 2 = 0) (he : ∀ z, a (-z) = a z)
    (x : Space) (hx : x ∈ K a δ) : mirror x ∈ K a δ := by
  intro u hu
  obtain ⟨v, rfl⟩ := mirror.surjective u
  rw [mirror.norm_map] at hu
  rw [mirror.inner_map_map, hs, mirrorZ, he]
  have hh := mirror.inner_map_map (a (v 2)) v
  rw [mirrorFlat _ (hf _)] at hh
  rw [hh]
  exact hx v hu

end Slices

open Slices

theorem shift_zero (a : ℝ → Space) (δ : ℝ) (ha : Continuous a) (hf : ∀ z, a z 2 = 0)
    (hz : (∫ z in (-1:ℝ)..1, (1-z^2) • a z) = 0) :
    (∫ x in sh a δ '' Metric.closedBall (0:Space) 1, x) = (0:Space) := by
  have hp : MeasurePreserving (sh a δ) volume volume :=
    shear_pres (fun z => δ • a z) ((show Continuous (fun _ : ℝ => δ) from continuous_const).smul ha) (by intro z; simp [hf])
  have hm : MeasurableEmbedding (sh a δ) := (shearE a δ ha hf).measurableEmbedding
  have hi : IntegrableOn (fun x : Space => x) (Metric.closedBall (0 : Space) 1) :=
    ContinuousOn.integrableOn_compact (isCompact_closedBall _ _) continuous_id.continuousOn
  have hi' : IntegrableOn (fun x : Space => δ • a (x 2)) (Metric.closedBall (0 : Space) 1) :=
    ContinuousOn.integrableOn_compact (isCompact_closedBall _ _) ((show Continuous (fun _ : Space => δ) from continuous_const).smul
      (ha.comp (EuclideanSpace.proj (𝕜 := ℝ) (ι := Fin 3) 2).continuous)).continuousOn
  rw [hp.setIntegral_image_emb hm (fun x => x)]
  unfold sh
  rw [integral_add hi hi', zeroBall, integral_smul, ball_mean a ha hz, smul_zero, zero_add]

theorem centeredZ (a : ℝ → Space) (δ : ℝ) (hf : ∀ z, a z 2 = 0)
    (he : ∀ z, a (-z) = a z) : centroid (K a δ) 2 = 0 := by
  have h : mirror ⁻¹' K a δ = K a δ := by
    ext x
    change mirror x ∈ K a δ ↔ x ∈ K a δ
    refine ⟨fun h => ?_, mirrorK a δ hf he x⟩
    have hh := mirrorK a δ hf he _ h
    unfold mirror at hh
    rwa [Submodule.reflection_reflection] at hh
  have hh : mirror (centroid (K a δ)) = centroid (K a δ) := by
    rw [centroid, map_smul, invariantIntegral _ _ h]
  have hZ := mirrorZ (centroid (K a δ))
  rw [hh] at hZ
  linarith

end
end Twist
end

/-! ## The rational profile and its positivity certificate -/

section
namespace Twist
open OMA.S_mo_294342
open scoped RealInnerProductSpace
noncomputable section

def P (t : ℝ) : ℝ :=
    (-84872/3003) + (-81) * t^1 + (5292) * t^2 + (-28029) * t^3 + (60137) * t^4 + (-57954) * t^5 + (20739) * t^6

def Q (t : ℝ) : ℝ :=
    (-100171/5005) + (937) * t^1 + (-6099) * t^2 + (14267) * t^3 + (-14260) * t^4 + (5154) * t^5

def dP (t : ℝ) : ℝ :=
    (-81) + (10584) * t^1 + (-84087) * t^2 + (240548) * t^3 + (-289770) * t^4 + (124434) * t^5

def dQ (t : ℝ) : ℝ :=
    (937) + (-12198) * t^1 + (42801) * t^2 + (-57040) * t^3 + (25770) * t^4

def testPoly (t : ℝ) : ℝ :=
    (591848563723) + (-29914186593060) * t^1 + (629688444448140) * t^2 + (-7278592815865140) * t^3 + (51830607562959225) * t^4 + (-241567924925347020) * t^5 + (761779668267283050) * t^6 + (-1649993980031397000) * t^7 + (2452826696887742175) * t^8 + (-2455591824838152000) * t^9 + (1580189153032239750) * t^10 + (-589761583862150700) * t^11 + (96967521753327225) * t^12

def A (t : ℝ) : Space := !₂[P t, Q t, (0:ℝ)]
def D (t : ℝ) : Space := !₂[dP t, dQ t, (0:ℝ)]

theorem Aflat (t : ℝ) : A t 2 = 0 := rfl
theorem Dflat (t : ℝ) : D t 2 = 0 := rfl

theorem Pd (t : ℝ) : HasDerivAt P (dP t) t := by
  convert (((((((hasDerivAt_const (x := t) (-84872/3003:ℝ)).add ((hasDerivAt_pow 1 t).const_mul (-81:ℝ))).add ((hasDerivAt_pow 2 t).const_mul (5292:ℝ))).add ((hasDerivAt_pow 3 t).const_mul (-28029:ℝ))).add ((hasDerivAt_pow 4 t).const_mul (60137:ℝ))).add ((hasDerivAt_pow 5 t).const_mul (-57954:ℝ))).add ((hasDerivAt_pow 6 t).const_mul (20739:ℝ))) using 1 <;> try rfl
  unfold dP
  norm_num
  ring

theorem Qd (t : ℝ) : HasDerivAt Q (dQ t) t := by
  convert ((((((hasDerivAt_const (x := t) (-100171/5005:ℝ)).add ((hasDerivAt_pow 1 t).const_mul (937:ℝ))).add ((hasDerivAt_pow 2 t).const_mul (-6099:ℝ))).add ((hasDerivAt_pow 3 t).const_mul (14267:ℝ))).add ((hasDerivAt_pow 4 t).const_mul (-14260:ℝ))).add ((hasDerivAt_pow 5 t).const_mul (5154:ℝ))) using 1 <;> try rfl
  unfold dQ
  norm_num
  ring

theorem Ad (t : ℝ) : HasDerivAt A (D t) t := by
  apply (PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin 3 => ℝ)).symm.hasFDerivAt.comp_hasDerivAt t
      (show HasDerivAt (fun v => ![P v, Q v, (0:ℝ)]) ![dP t, dQ t, (0:ℝ)] t from ?_)
  rw [hasDerivAt_pi]
  intro i
  fin_cases i
  · exact Pd t
  · exact Qd t
  · exact hasDerivAt_const t 0

theorem Dsmooth : ContDiff ℝ 1 D := by
  apply (contDiff_piLp 2).mpr
  intro i
  fin_cases i <;> simp [D, dP, dQ] <;> fun_prop

set_option maxHeartbeats 3000000 in
theorem testPos0 (t : ℝ) (hx : 0 ≤ (16*t-0)) (hy : 0 ≤ (1-16*t)) :
    0 < testPoly t := by
  have he : 281474976710656 * testPoly t =
      281474976710656 +
        166590560689885153572421632 * (16*t-0)^0 * (1-16*t)^12 +
        1472830792366135501991706624 * (16*t-0)^1 * (1-16*t)^11 +
        5898511477041982147544481792 * (16*t-0)^2 * (1-16*t)^10 +
        14129163452376441431890329600 * (16*t-0)^3 * (1-16*t)^9 +
        22506818567832703190150676480 * (16*t-0)^4 * (1-16*t)^8 +
        25066758691629608357314166784 * (16*t-0)^5 * (1-16*t)^7 +
        19969639300636047044140597248 * (16*t-0)^6 * (1-16*t)^6 +
        11438208142520600479760646144 * (16*t-0)^7 * (1-16*t)^5 +
        4664885170206707239968768000 * (16*t-0)^8 * (1-16*t)^4 +
        1320010658611890034303303680 * (16*t-0)^9 * (1-16*t)^3 +
        246810292962962536540964352 * (16*t-0)^10 * (1-16*t)^2 +
        27753785231525383691413824 * (16*t-0)^11 * (1-16*t)^1 +
        1470153462881398786984377 * (16*t-0)^12 * (1-16*t)^0 := by
    unfold testPoly
    ring
  apply pos_of_mul_pos_right (a := (281474976710656:ℝ)) _ (by norm_num)
  rw [he]
  positivity

set_option maxHeartbeats 3000000 in
theorem testPos1 (t : ℝ) (hx : 0 ≤ (16*t-1)) (hy : 0 ≤ (2-16*t)) :
    0 < testPoly t := by
  have he : 281474976710656 * testPoly t =
      281474976710656 +
        1470153462881398786984377 * (16*t-1)^0 * (2-16*t)^12 +
        7529897877628187196211224 * (16*t-1)^1 * (2-16*t)^11 +
        24347532070093375093735752 * (16*t-1)^2 * (2-16*t)^10 +
        97832544383038149497445600 * (16*t-1)^3 * (2-16*t)^9 +
        339164968933115120132903280 * (16*t-1)^4 * (2-16*t)^8 +
        775884325930730466056749824 * (16*t-1)^5 * (2-16*t)^7 +
        1164320454945997103059861248 * (16*t-1)^6 * (2-16*t)^6 +
        1179055615959083330967358464 * (16*t-1)^7 * (2-16*t)^5 +
        816020951217936658464864000 * (16*t-1)^8 * (2-16*t)^4 +
        381987818663771312566548480 * (16*t-1)^9 * (2-16*t)^3 +
        115986014987477504931612672 * (16*t-1)^10 * (2-16*t)^2 +
        20661876567443419202740224 * (16*t-1)^11 * (2-16*t)^1 +
        1642003861161226770419712 * (16*t-1)^12 * (2-16*t)^0 := by
    unfold testPoly
    ring
  apply pos_of_mul_pos_right (a := (281474976710656:ℝ)) _ (by norm_num)
  rw [he]
  positivity

set_option maxHeartbeats 3000000 in
theorem testPos2 (t : ℝ) (hx : 0 ≤ (8*t-1)) (hy : 0 ≤ (2-8*t)) :
    0 < testPoly t := by
  have he : 68719476736 * testPoly t =
      68719476736 +
        400879848916315129497 * (8*t-1)^0 * (2-8*t)^12 +
        4342867643290362629304 * (8*t-1)^1 * (2-8*t)^11 +
        18459594733499280755592 * (8*t-1)^2 * (2-8*t)^10 +
        39224702811482445517920 * (8*t-1)^3 * (2-8*t)^9 +
        44710758096792791464560 * (8*t-1)^4 * (2-8*t)^8 +
        28849518146997253457664 * (8*t-1)^5 * (2-8*t)^7 +
        20471639847429363656448 * (8*t-1)^6 * (2-8*t)^6 +
        33091153496286903942144 * (8*t-1)^7 * (2-8*t)^5 +
        41421564838486084581120 * (8*t-1)^8 * (2-8*t)^4 +
        29689472890732670146560 * (8*t-1)^9 * (2-8*t)^3 +
        12177442770697713518592 * (8*t-1)^10 * (2-8*t)^2 +
        2695317231687707910144 * (8*t-1)^11 * (2-8*t)^1 +
        251249052177547825152 * (8*t-1)^12 * (2-8*t)^0 := by
    unfold testPoly
    ring
  apply pos_of_mul_pos_right (a := (68719476736:ℝ)) _ (by norm_num)
  rw [he]
  positivity

set_option maxHeartbeats 3000000 in
theorem testPos3 (t : ℝ) (hx : 0 ≤ (8*t-2)) (hy : 0 ≤ (3-8*t)) :
    0 < testPoly t := by
  have he : 68719476736 * testPoly t =
      68719476736 +
        251249052177547825152 * (8*t-2)^0 * (3-8*t)^12 +
        3334660020573439893504 * (8*t-2)^1 * (3-8*t)^11 +
        19210213448440765335552 * (8*t-2)^2 * (3-8*t)^10 +
        63087923384410032261120 * (8*t-2)^3 * (3-8*t)^9 +
        131024498949290789103360 * (8*t-2)^4 * (3-8*t)^8 +
        181095842600465241191424 * (8*t-2)^5 * (3-8*t)^7 +
        171586676082211710152448 * (8*t-2)^6 * (3-8*t)^6 +
        114419476174060705553664 * (8*t-2)^7 * (3-8*t)^5 +
        56099775809885641054320 * (8*t-2)^8 * (3-8*t)^4 +
        21749312446315132995360 * (8*t-2)^9 * (3-8*t)^3 +
        6923060856215888227272 * (8*t-2)^10 * (3-8*t)^2 +
        1587218179456580045544 * (8*t-2)^11 * (3-8*t)^1 +
        179055574580543569737 * (8*t-2)^12 * (3-8*t)^0 := by
    unfold testPoly
    ring
  apply pos_of_mul_pos_right (a := (68719476736:ℝ)) _ (by norm_num)
  rw [he]
  positivity

set_option maxHeartbeats 3000000 in
theorem testPos4 (t : ℝ) (hx : 0 ≤ (8*t-3)) (hy : 0 ≤ (4-8*t)) :
    0 < testPoly t := by
  have he : 68719476736 * testPoly t =
      68719476736 +
        179055574580543569737 * (8*t-3)^0 * (4-8*t)^12 +
        2710115610476465628144 * (8*t-3)^1 * (4-8*t)^11 +
        19274932597434629635872 * (8*t-3)^2 * (4-8*t)^10 +
        82661716459311704267520 * (8*t-3)^3 * (4-8*t)^9 +
        233755259690292540245760 * (8*t-3)^4 * (4-8*t)^8 +
        454886861120536689106944 * (8*t-3)^5 * (4-8*t)^7 +
        622032306623113847881728 * (8*t-3)^6 * (4-8*t)^6 +
        601427485852383891554304 * (8*t-3)^7 * (4-8*t)^5 +
        408098850811722982686720 * (8*t-3)^8 * (4-8*t)^4 +
        189669191778628675829760 * (8*t-3)^9 * (4-8*t)^3 +
        57373091905887358943232 * (8*t-3)^10 * (4-8*t)^2 +
        10154517636506330333184 * (8*t-3)^11 * (4-8*t)^1 +
        796488222333607084032 * (8*t-3)^12 * (4-8*t)^0 := by
    unfold testPoly
    ring
  apply pos_of_mul_pos_right (a := (68719476736:ℝ)) _ (by norm_num)
  rw [he]
  positivity

set_option maxHeartbeats 3000000 in
theorem testPos5 (t : ℝ) (hx : 0 ≤ (8*t-4)) (hy : 0 ≤ (5-8*t)) :
    0 < testPoly t := by
  have he : 68719476736 * testPoly t =
      68719476736 +
        796488222333607084032 * (8*t-4)^0 * (5-8*t)^12 +
        8961199699500239683584 * (8*t-4)^1 * (5-8*t)^11 +
        44246594598820361797632 * (8*t-4)^2 * (5-8*t)^10 +
        125618037614874297630720 * (8*t-4)^3 * (5-8*t)^9 +
        225433382549943493263360 * (8*t-4)^4 * (5-8*t)^8 +
        264303126734032875945984 * (8*t-4)^5 * (5-8*t)^7 +
        201749501956370194219008 * (8*t-4)^6 * (5-8*t)^6 +
        97412224841307343233024 * (8*t-4)^7 * (5-8*t)^5 +
        30178448116587162289920 * (8*t-4)^8 * (5-8*t)^4 +
        9548623364563197615360 * (8*t-4)^9 * (5-8*t)^3 +
        5132142196259370353952 * (8*t-4)^10 * (5-8*t)^2 +
        2001473334388910945424 * (8*t-4)^11 * (5-8*t)^1 +
        308224915874429373417 * (8*t-4)^12 * (5-8*t)^0 := by
    unfold testPoly
    ring
  apply pos_of_mul_pos_right (a := (68719476736:ℝ)) _ (by norm_num)
  rw [he]
  positivity

set_option maxHeartbeats 3000000 in
theorem testPos6 (t : ℝ) (hx : 0 ≤ (8*t-5)) (hy : 0 ≤ (6-8*t)) :
    0 < testPoly t := by
  have he : 68719476736 * testPoly t =
      68719476736 +
        308224915874429373417 * (8*t-5)^0 * (6-8*t)^12 +
        5395924646597394016584 * (8*t-5)^1 * (6-8*t)^11 +
        42471106630552684136712 * (8*t-5)^2 * (6-8*t)^10 +
        195245938934059498684320 * (8*t-5)^3 * (6-8*t)^9 +
        581285355213254458427760 * (8*t-5)^4 * (6-8*t)^8 +
        1181170751284070584629504 * (8*t-5)^5 * (6-8*t)^7 +
        1682694271225441166423808 * (8*t-5)^6 * (6-8*t)^6 +
        1696624254454630795920384 * (8*t-5)^7 * (6-8*t)^5 +
        1203780574430608683083520 * (8*t-5)^8 * (6-8*t)^4 +
        587103186394976842229760 * (8*t-5)^9 * (6-8*t)^3 +
        187139067546529537984512 * (8*t-5)^10 * (6-8*t)^2 +
        35065055163145349505024 * (8*t-5)^11 * (6-8*t)^1 +
        2926607882741258883072 * (8*t-5)^12 * (6-8*t)^0 := by
    unfold testPoly
    ring
  apply pos_of_mul_pos_right (a := (68719476736:ℝ)) _ (by norm_num)
  rw [he]
  positivity

set_option maxHeartbeats 3000000 in
theorem testPos7 (t : ℝ) (hx : 0 ≤ (8*t-6)) (hy : 0 ≤ (7-8*t)) :
    0 < testPoly t := by
  have he : 68719476736 * testPoly t =
      68719476736 +
        2926607882741258883072 * (8*t-6)^0 * (7-8*t)^12 +
        35173534022644863688704 * (8*t-6)^1 * (7-8*t)^11 +
        188332335001024194004992 * (8*t-6)^2 * (7-8*t)^10 +
        592195902268252660561920 * (8*t-6)^3 * (7-8*t)^9 +
        1213816993655251367458560 * (8*t-6)^4 * (7-8*t)^8 +
        1702969859013819063512064 * (8*t-6)^5 * (7-8*t)^7 +
        1673412965849830405525248 * (8*t-6)^6 * (7-8*t)^6 +
        1162087053981973314226944 * (8*t-6)^7 * (7-8*t)^5 +
        571527321407246005515120 * (8*t-6)^8 * (7-8*t)^4 +
        199026408551290893550560 * (8*t-6)^9 * (7-8*t)^3 +
        48588356642587971726792 * (8*t-6)^10 * (7-8*t)^2 +
        7769148103345585331544 * (8*t-6)^11 * (7-8*t)^1 +
        617422470166931085177 * (8*t-6)^12 * (7-8*t)^0 := by
    unfold testPoly
    ring
  apply pos_of_mul_pos_right (a := (68719476736:ℝ)) _ (by norm_num)
  rw [he]
  positivity

set_option maxHeartbeats 3000000 in
theorem testPos8 (t : ℝ) (hx : 0 ≤ (16*t-14)) (hy : 0 ≤ (15-16*t)) :
    0 < testPoly t := by
  have he : 281474976710656 * testPoly t =
      281474976710656 +
        2528962437803749724884992 * (16*t-14)^0 * (15-16*t)^12 +
        29610108564815736288927744 * (16*t-14)^1 * (15-16*t)^11 +
        162770346507612897670121472 * (16*t-14)^2 * (15-16*t)^10 +
        553157351609269332526233600 * (16*t-14)^3 * (15-16*t)^9 +
        1285145055157514147108878080 * (16*t-14)^4 * (15-16*t)^8 +
        2131663094678797148059413504 * (16*t-14)^5 * (15-16*t)^7 +
        2564649405908266567449554688 * (16*t-14)^6 * (15-16*t)^6 +
        2234649258813563556377512704 * (16*t-14)^7 * (15-16*t)^5 +
        1387145581406592215292678000 * (16*t-14)^8 * (15-16*t)^4 +
        592923890726786585645453280 * (16*t-14)^9 * (15-16*t)^3 +
        164156848085463038203789512 * (16*t-14)^10 * (15-16*t)^2 +
        26216931994985138156915544 * (16*t-14)^11 * (15-16*t)^1 +
        1824436981932403357876857 * (16*t-14)^12 * (15-16*t)^0 := by
    unfold testPoly
    ring
  apply pos_of_mul_pos_right (a := (281474976710656:ℝ)) _ (by norm_num)
  rw [he]
  positivity

set_option maxHeartbeats 3000000 in
theorem testPos9 (t : ℝ) (hx : 0 ≤ (32*t-30)) (hy : 0 ≤ (31-32*t)) :
    0 < testPoly t := by
  have he : 1152921504606846976 * testPoly t =
      1152921504606846976 +
        7472893877995124153863606272 * (32*t-30)^0 * (31-32*t)^12 +
        80819813078182671824181878784 * (32*t-30)^1 * (31-32*t)^11 +
        391898787347252299370935928832 * (32*t-30)^2 * (31-32*t)^10 +
        1122076614142943804714787010560 * (32*t-30)^3 * (31-32*t)^9 +
        2103319746385102597225990321920 * (32*t-30)^4 * (31-32*t)^8 +
        2708856763545077420927208336384 * (32*t-30)^5 * (31-32*t)^7 +
        2458730827737384042751174979328 * (32*t-30)^6 * (31-32*t)^6 +
        1608937218961397043266058111744 * (32*t-30)^7 * (31-32*t)^5 +
        795693223938709550762432200560 * (32*t-30)^8 * (31-32*t)^4 +
        326122770072372401270493642720 * (32*t-30)^9 * (31-32*t)^3 +
        116849278823917221257050381512 * (32*t-30)^10 * (31-32*t)^2 +
        31317769946150101450819955544 * (32*t-30)^11 * (31-32*t)^1 +
        4166191635859575453854844537 * (32*t-30)^12 * (31-32*t)^0 := by
    unfold testPoly
    ring
  apply pos_of_mul_pos_right (a := (1152921504606846976:ℝ)) _ (by norm_num)
  rw [he]
  positivity

set_option maxHeartbeats 3000000 in
theorem testPos10 (t : ℝ) (hx : 0 ≤ (32*t-31)) (hy : 0 ≤ (32-32*t)) :
    0 < testPoly t := by
  have he : 1152921504606846976 * testPoly t =
      1152921504606846976 +
        4166191635859575453854844537 * (32*t-31)^0 * (32-32*t)^12 +
        68670829314479709441696313344 * (32*t-31)^1 * (32-32*t)^11 +
        527732931875542909156690317312 * (32*t-31)^2 * (32-32*t)^10 +
        2453450697365802503474650152960 * (32*t-31)^3 * (32-32*t)^9 +
        7615134978030809833610642718720 * (32*t-31)^4 * (32-32*t)^8 +
        16565918648149407034917953470464 * (32*t-31)^5 * (32-32*t)^7 +
        25880323897449659082574185627648 * (32*t-31)^6 * (32-32*t)^6 +
        29272852580387890966991002927104 * (32*t-31)^7 * (32-32*t)^5 +
        23817091309727943694429936680960 * (32*t-31)^8 * (32-32*t)^4 +
        13610692097038180831173562859520 * (32*t-31)^9 * (32-32*t)^3 +
        5191878137587784727120316465152 * (32*t-31)^10 * (32-32*t)^2 +
        1188263212583375032680557051904 * (32*t-31)^11 * (32-32*t)^1 +
        123520618531633223855549448192 * (32*t-31)^12 * (32-32*t)^0 := by
    unfold testPoly
    ring
  apply pos_of_mul_pos_right (a := (1152921504606846976:ℝ)) _ (by norm_num)
  rw [he]
  positivity

theorem testPos (t : ℝ) (h₀ : 0 ≤ t) (h₁ : t ≤ 1) :
    0 < testPoly t := by
  by_cases h0 : t ≤ 1/16
  · exact testPos0 t (by linarith) (by linarith)
  by_cases h1 : t ≤ 1/8
  · exact testPos1 t (by linarith) (by linarith)
  by_cases h2 : t ≤ 1/4
  · exact testPos2 t (by linarith) (by linarith)
  by_cases h3 : t ≤ 3/8
  · exact testPos3 t (by linarith) (by linarith)
  by_cases h4 : t ≤ 1/2
  · exact testPos4 t (by linarith) (by linarith)
  by_cases h5 : t ≤ 5/8
  · exact testPos5 t (by linarith) (by linarith)
  by_cases h6 : t ≤ 3/4
  · exact testPos6 t (by linarith) (by linarith)
  by_cases h7 : t ≤ 7/8
  · exact testPos7 t (by linarith) (by linarith)
  by_cases h8 : t ≤ 15/16
  · exact testPos8 t (by linarith) (by linarith)
  by_cases h9 : t ≤ 31/32
  · exact testPos9 t (by linarith) (by linarith)
  exact testPos10 t (by linarith) (by linarith)

set_option maxHeartbeats 1000000 in
theorem positive (t : ℝ) (h₀ : 0 ≤ t) (h₁ : t ≤ 1) :
    0 < (P t ^ 2 + Q t ^ 2) - 2 * (1 - t) * (P t * dP t + Q t * dQ t) := by
  apply pos_of_mul_pos_right (a := (17342325:ℝ)) _ (by norm_num)
  convert testPos t h₀ h₁ using 1 <;> try rfl
  unfold P Q dP dQ testPoly
  ring

theorem Apos (t : ℝ) (h₀ : 0 ≤ t) (h₁ : t ≤ 1) :
    0 < ‖A t‖^2 - 2 * (1-t) * ⟪D t, A t⟫ := by
  rw [← real_inner_self_eq_norm_sq, PiLp.inner_apply]
  simpa [A, D, PiLp.inner_apply, Fin.sum_univ_succ, pow_two] using positive t h₀ h₁

def primP (t : ℝ) : ℝ :=
    (-84872/3003) * t^1 + (-158371/9009) * t^3 + (5373/5) * t^5 + (-33321/7) * t^7 + (88166/9) * t^9 + (-118091/11) * t^11 + (78693/13) * t^13 + (-6913/5) * t^15

theorem primPd (t : ℝ) :
    HasDerivAt primP ((1-t^2)*P (t^2)) t := by
  convert (((((((((hasDerivAt_pow 1 t).const_mul (-84872/3003:ℝ)).add ((hasDerivAt_pow 3 t).const_mul (-158371/9009:ℝ))).add ((hasDerivAt_pow 5 t).const_mul (5373/5:ℝ))).add ((hasDerivAt_pow 7 t).const_mul (-33321/7:ℝ))).add ((hasDerivAt_pow 9 t).const_mul (88166/9:ℝ))).add ((hasDerivAt_pow 11 t).const_mul (-118091/11:ℝ))).add ((hasDerivAt_pow 13 t).const_mul (78693/13:ℝ))).add ((hasDerivAt_pow 15 t).const_mul (-6913/5:ℝ))) using 1 <;> try rfl
  unfold P
  norm_num
  ring

def primQ (t : ℝ) : ℝ :=
    (-100171/5005) * t^1 + (4789856/15015) * t^3 + (-7036/5) * t^5 + (20366/7) * t^7 + (-9509/3) * t^9 + (19414/11) * t^11 + (-5154/13) * t^13

theorem primQd (t : ℝ) :
    HasDerivAt primQ ((1-t^2)*Q (t^2)) t := by
  convert ((((((((hasDerivAt_pow 1 t).const_mul (-100171/5005:ℝ)).add ((hasDerivAt_pow 3 t).const_mul (4789856/15015:ℝ))).add ((hasDerivAt_pow 5 t).const_mul (-7036/5:ℝ))).add ((hasDerivAt_pow 7 t).const_mul (20366/7:ℝ))).add ((hasDerivAt_pow 9 t).const_mul (-9509/3:ℝ))).add ((hasDerivAt_pow 11 t).const_mul (19414/11:ℝ))).add ((hasDerivAt_pow 13 t).const_mul (-5154/13:ℝ))) using 1 <;> try rfl
  unfold Q
  norm_num
  ring

def weightedPrim (z : ℝ) : Space := !₂[primP z, primQ z, (0:ℝ)]

theorem weightedPrimD (t : ℝ) :
    HasDerivAt weightedPrim (((1-t^2):ℝ) • A (t^2)) t := by
  apply (PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin 3 => ℝ)).symm.hasFDerivAt.comp_hasDerivAt t
      (show HasDerivAt (fun v => ![primP v, primQ v, (0:ℝ)])
        ((1-t^2) • ![P (t^2), Q (t^2), (0:ℝ)]) t from ?_)
  rw [hasDerivAt_pi]
  intro i
  fin_cases i
  · exact primPd t
  · exact primQd t
  · change HasDerivAt (fun _ : ℝ => (0:ℝ)) ((1-t^2) * 0) t
    rw [mul_zero]
    exact hasDerivAt_const t 0

theorem Aint : (∫ z in (-1:ℝ)..1, ((1-z^2) : ℝ) • A (z^2)) = 0 := by
  have hc : Continuous A := continuous_iff_continuousAt.mpr fun t => (Ad t).continuousAt
  have h : Continuous (fun z : ℝ => ((1-z^2) : ℝ) • A (z^2)) := by fun_prop
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt
    (fun t _ => weightedPrimD t) (h.intervalIntegrable _ _)]
  apply sub_eq_zero.mpr
  ext i
  fin_cases i <;> norm_num [weightedPrim, primP, primQ]

end
end Twist
end

/-! ## Uniform estimates for this profile -/

section
namespace Twist
open OMA.S_mo_294342 Set

theorem prof : ∃ L : ℝ, Profile (fun z => A (z^2)) (fun z => (2*z) • D (z^2)) L := by
  let a : ℝ → Space := fun z => A (z^2)
  let b : ℝ → Space := fun z => (2*z) • D (z^2)
  have hd (z : ℝ) : HasDerivAt a (b z) z := by
    have hsq : HasDerivAt (fun u : ℝ => u^2) (2*z) z := by
      simpa using hasDerivAt_pow 2 z
    exact (Ad (z^2)).scomp z hsq
  have hc : Continuous a := continuous_iff_continuousAt.mpr fun z => (hd z).continuousAt
  have hb : ContDiff ℝ 1 b := by
    have hs : ContDiff ℝ 1 (fun z : ℝ => 2*z) := by fun_prop
    have ht : ContDiff ℝ 1 (fun z : ℝ => z^2) := by fun_prop
    exact hs.smul (Dsmooth.comp ht)
  have hi : IsCompact (Icc (-1:ℝ) 1) := isCompact_Icc
  obtain ⟨U,hU⟩ := hi.exists_bound_of_continuousOn hc.continuousOn
  obtain ⟨V,hV⟩ := hi.exists_bound_of_continuousOn hb.continuous.continuousOn
  obtain ⟨B,hB⟩ := hb.contDiffOn.exists_lipschitzOnWith one_ne_zero (convex_Icc _ _) hi
  let L := max (max (1:ℝ) ↑B) (max U V)
  have h1 : 1 ≤ L := (le_max_left _ _).trans (le_max_left _ _)
  have h2 : (B:ℝ) ≤ L := (le_max_right _ _).trans (le_max_left _ _)
  have h3 : U ≤ L := (le_max_left _ _).trans (le_max_right _ _)
  have h4 : V ≤ L := (le_max_right _ _).trans (le_max_right _ _)
  change ∃ M : ℝ, Profile a b M
  refine ⟨L, h1, fun z => Aflat _, hc, ?_, ?_, fun z hz => (hU z hz).trans h3,
    fun z hz => (hV z hz).trans h4, ?_, ?_⟩
  · intro z
    simp [a]
  · intro z
    simp [b]
  · intro z hz w hw
    rw [← Real.norm_eq_abs]
    exact Convex.norm_image_sub_le_of_norm_hasDerivWithin_le
      (fun v _ => (hd v).hasDerivWithinAt) (fun v hv => (hV v hv).trans h4)
      (convex_Icc _ _) hz hw
  · intro z hz w hw
    let r : ℝ → Space := fun v => a v - (v-z) • b z
    have hrd (v : ℝ) : HasDerivAt r (b v - b z) v := by
      have hv := ((hasDerivAt_id' v).sub_const z).smul_const (b z)
      rw [one_smul] at hv
      exact (hd v).sub hv
    have bound (v : ℝ) (hv : v ∈ uIcc z w) : ‖b v - b z‖ ≤ L * |w-z| := by
      rw [← dist_eq_norm]
      refine (hB.dist_le_mul v (uIcc_subset_Icc hz hw hv) z hz).trans ?_
      rw [Real.dist_eq]
      exact mul_le_mul h2 (abs_sub_left_of_mem_uIcc hv) (abs_nonneg _) (zero_le_one.trans h1)
    have hh := Convex.norm_image_sub_le_of_norm_hasDerivWithin_le
      (fun v _ => (hrd v).hasDerivWithinAt) bound
      (convex_uIcc z w) left_mem_uIcc right_mem_uIcc
    rw [Real.norm_eq_abs, mul_assoc, ← sq, sq_abs] at hh
    simpa only [r, sub_self, zero_smul, sub_zero, sub_right_comm] using hh

end Twist
end

/-! ## Exclusion of every normal outside an antipodal pair -/

section
namespace Twist
open OMA.S_mo_294342 MeasureTheory Set Topology Filter
open scoped ContDiff RealInnerProductSpace
noncomputable section
variable {a b : ℝ → Space} {δ L : ℝ}

def fieldA (z : ℝ) := A (z^2)
def fieldB (z : ℝ) := (2*z) • D (z^2)
def margin (d : Space) (t : ℝ) :=
  ‖A t - d‖^2 - 2 * (1-t) * ⟪D t, A t - d⟫

lemma pos_tube (F : Space → ℝ → ℝ)
    (cf : Continuous (fun p : ℝ × Space => F p.2 p.1))
    (hf : ∀ t ∈ Icc (0:ℝ) 1, 0 < F 0 t) :
    ∃ η : ℝ, 0 < η ∧ ∀ d : Space, ‖d‖ < η →
    ∀ t ∈ Icc (0:ℝ) 1, 0 < F d t := by
  let V := {p : ℝ × Space | 0 < F p.2 p.1}
  have ho : IsOpen V := isOpen_lt continuous_const cf
  have hs : Icc (0:ℝ) 1 ×ˢ ({0} : Set Space) ⊆ V := by
    rintro ⟨t,d⟩ ⟨ht,hd⟩
    change d = 0 at hd
    subst d
    exact hf t ht
  obtain ⟨U,W,_,hw,hU,hW,h⟩ := generalized_tube_lemma isCompact_Icc isCompact_singleton ho hs
  obtain ⟨η,he,hη⟩ := Metric.isOpen_iff.mp hw 0 (hW (mem_singleton 0))
  refine ⟨η,he,?_⟩
  intro d hd t ht
  exact h (show (t,d) ∈ U ×ˢ W from ⟨hU ht,hη (by simpa [Metric.mem_ball] using hd)⟩)

lemma robust : ∃ η : ℝ, 0 < η ∧ ∀ d : Space, ‖d‖ < η →
    ∀ t ∈ Icc (0:ℝ) 1, 0 < margin d t := by
  apply pos_tube margin
  · have ca : Continuous A := continuous_iff_continuousAt.mpr fun t => (Ad t).continuousAt
    have cd : Continuous D := Dsmooth.continuous
    unfold margin
    exact Continuous.sub (Continuous.pow (Continuous.norm
      (Continuous.sub (ca.comp continuous_fst) continuous_snd)) 2)
        ((continuous_const.mul (continuous_const.sub continuous_fst)).mul
          ((cd.comp continuous_fst).inner ((ca.comp continuous_fst).sub continuous_snd)))
  intro t ht
  rw [margin,sub_zero]
  exact Apos t ht.1 ht.2

lemma axis_only {d u : Space} {r : ℝ} (hu : ‖u‖ = 1) (hd : d 2 = 0)
    (hpos : ∀ t ∈ Icc (0:ℝ) 1, 0 < margin d t)
    (h : A ((u 2)^2) - d = r • u - (2 * u 2 * ⟪D ((u 2)^2),u⟫) • e) :
    u 2 = 0 := by
  by_contra hn
  have hr : r = 2 * ⟪D ((u 2)^2),u⟫ := by
    have h' := congrArg (fun v : Space => v 2) h
    simp only [PiLp.sub_apply,Aflat,hd,PiLp.smul_apply,smul_eq_mul,ez] at h'
    exact mul_right_cancel₀ hn (by linarith only [h'])
  have hq : 2 * u 2 * ⟪D ((u 2)^2),u⟫ = r * u 2 := by rw [hr]; ring
  rw [hq] at h
  have hh := coord hu.le
  have hz : (u 2)^2 ∈ Icc (0:ℝ) 1 := ⟨sq_nonneg _,by nlinarith [hh.1, hh.2]⟩
  have h0 : margin d ((u 2)^2) = 0 := by
    rw [margin,h,norm_sub_sq_real,real_inner_smul_left,real_inner_smul_right,
      ine,inner_sub_right,real_inner_smul_right,real_inner_smul_right,
      ine,Dflat,norm_smul,norm_smul,hu,en,mul_one,mul_one,Real.norm_eq_abs,
      Real.norm_eq_abs,sq_abs,sq_abs,hr]
    ring
  exact (hpos _ hz).ne' h0

lemma poles {u v : Space} (hu : ‖u‖ = 1) (hv : v ≠ 0) {r : ℝ}
    (h : v = r • u) : u = ‖v‖⁻¹ • v ∨ u = -(‖v‖⁻¹ • v) := by
  have hn : r ≠ 0 := by intro he; simp [he] at h; exact hv h
  rw [h,norm_smul,hu,mul_one,Real.norm_eq_abs,smul_smul]
  rcases lt_or_gt_of_ne hn with h'|h'
  · right
    rw [abs_of_neg h',inv_neg,neg_mul,inv_mul_cancel₀ hn,neg_smul,one_smul,neg_neg]
  · left
    rw [abs_of_pos h',inv_mul_cancel₀ hn,one_smul]

lemma direction {d u : Space} (hu : ‖u‖ = 1) (hz : d 2 = 0)
    (hpos : ∀ t ∈ Icc (0:ℝ) 1, 0 < margin d t) (hd : 0 < δ) (r : ℝ)
    (h : pt fieldA fieldB δ u - δ • d = r • u) :
    u = ‖A 0 - d‖⁻¹ • (A 0 - d) ∨ u = -(‖A 0 - d‖⁻¹ • (A 0 - d)) := by
  let q := 2 * u 2 * ⟪D ((u 2)^2),u⟫
  let v := δ⁻¹ * (r-1) + q * u 2
  have eq : A ((u 2)^2) - d = v • u - q • e := by
    apply (smul_right_injective Space hd.ne')
    have hx : δ * v = (r - 1) + δ * q * u 2 := by
      rw [show v = δ⁻¹ * (r-1) + q * u 2 from rfl,
        mul_add,mul_inv_cancel_left₀ hd.ne',mul_assoc δ q]
    change δ • (A ((u 2)^2) - d) = δ • (v • u - q • e)
    rw [smul_sub,smul_sub,smul_smul,hx]
    unfold pt push fieldA fieldB at h
    rw [real_inner_smul_left] at h
    change u + δ • (A ((u 2)^2) + q • (e - u 2 • u)) - δ • d = r • u at h
    linear_combination (norm := module) h
  have he := axis_only hu hz hpos eq
  have ha : A 0 - d ≠ 0 := by
    intro he'
    have ht := hpos 0 ⟨le_rfl,zero_le_one⟩
    simp [margin,he'] at ht
  exact poles hu ha (r := v) (by simpa [q,he] using eq)
end
end Twist
end

/-! ## From at most two equilibria to one minimum and one maximum -/

section
namespace Twist
open OMA.S_mo_294342 MeasureTheory Set
open scoped RealInnerProductSpace

theorem nearBall {K : Set Space} (hK : IsClosed K) {x c : Space}
    (hc : c ∈ interior K) (hx : x ∈ frontier K)
    (hm : IsMinOn (fun z => dist z c) (frontier K) x) :
    Metric.ball c (dist x c) ⊆ interior K := by
  have hr : 0 < dist x c := dist_pos.mpr (by rintro rfl; exact hx.2 hc)
  let B := Metric.ball c (dist x c)
  have hu : B ⊆ interior K ∪ Kᶜ := by
    intro z hz
    by_cases h : z ∈ K
    · left
      by_contra hn
      have hf : z ∈ frontier K := ⟨subset_closure h, hn⟩
      exact (not_le_of_gt (Metric.mem_ball.mp hz)) (hm hf)
    · exact Or.inr h
  intro z hz
  rcases hu hz with hi | ho
  · exact hi
  obtain ⟨w, _, hw, hw'⟩ := (convex_ball c (dist x c)).isPreconnected
    (interior K) Kᶜ isOpen_interior hK.isOpen_compl hu
    ⟨c, Metric.mem_ball_self hr, hc⟩ ⟨z, hz, ho⟩
  exact (hw' (interior_subset hw)).elim

theorem nearEq {K : Set Space} (hK : IsClosed K) (hconv : Convex ℝ K)
    {x c : Space} (hc : c ∈ interior K) (hx : x ∈ frontier K)
    (hm : IsMinOn (fun z => dist z c) (frontier K) x) :
    x ∈ equilibria K c := by
  refine ⟨hx, ?_⟩
  intro y hy
  by_contra! h
  let t := min 1 (⟪y-x,x-c⟫ / (1+‖y-x‖^2))
  have ht : 0 < t := by unfold t; positivity
  have ht1 : t ≤ 1 := min_le_left _ _
  have htu : t * (1+‖y-x‖^2) ≤ ⟪y-x,x-c⟫ :=
    (le_div_iff₀ (by positivity : 0 < 1+‖y-x‖^2)).mp (min_le_right _ _)
  have htn : t * ‖y-x‖^2 < 2 * ⟪y-x,x-c⟫ := by linarith
  have hz : x - t • (y-x) ∈ interior K := by
    apply nearBall hK hc hx hm
    rw [Metric.mem_ball, dist_eq_norm, dist_eq_norm,
      show x - t • (y-x) - c = x - c - t • (y-x) by abel]
    have hsq : ‖x-c-t • (y-x)‖^2 < ‖x-c‖^2 := by
      rw [norm_sub_sq_real, real_inner_smul_right, real_inner_comm (y-x),
        norm_smul, Real.norm_eq_abs, abs_of_pos ht]
      nlinarith only [mul_lt_mul_of_pos_left htn ht]
    nlinarith only [hsq, norm_nonneg (x-c)]
  have hw : x + t • (y-x) ∈ K := by
    rw [show x + t • (y-x) = (1-t) • x + t • y by module]
    exact hconv (hK.frontier_subset hx) hy (sub_nonneg.mpr ht1) ht.le (by ring)
  have hx' := hconv.combo_interior_self_mem_interior hz hw
    (show (0:ℝ) < 1/2 by norm_num) (show (0:ℝ) ≤ 1/2 by norm_num) (by norm_num)
  rw [show (1/2:ℝ) • (x - t • (y-x)) + (1/2:ℝ) • (x + t • (y-x)) = x by module] at hx'
  exact hx.2 hx'

theorem farEq {K : Set Space} {x c : Space} (hx : x ∈ frontier K)
    (hm : IsMaxOn (fun z => dist z c) K x) : x ∈ equilibria K c := by
  refine ⟨hx, ?_⟩
  intro y hy
  have he : dist y c ≤ dist x c := hm hy
  rw [dist_eq_norm, dist_eq_norm] at he
  have he' := pow_le_pow_left₀ (norm_nonneg _) he 2
  rw [show y-c = y-x+(x-c) by abel, norm_add_sq_real] at he'
  nlinarith only [he', sq_nonneg ‖y-x‖]

theorem frontGeometry {K : Set Space} (hK : IsCompact K) (hconv : Convex ℝ K)
    (h0 : (interior K).Nonempty) :
    IsPreconnected (frontier K) ∧ (frontier K).Nontrivial := by
  obtain ⟨f, _, _, hf⟩ := exists_homeomorph_image_interior_closure_frontier_eq_unitBall
    hconv h0 hK.isBounded
  have hrank : 1 < Module.rank ℝ Space := by
    apply Module.one_lt_rank_of_one_lt_finrank
    simp [Space]
  have hne : (Metric.sphere (0 : Space) 1).Nontrivial := by
    obtain ⟨x,hx⟩ := (NormedSpace.sphere_nonempty (x := (0:Space))).mpr
      (show (0:ℝ) ≤ 1 by norm_num)
    have hn : ‖x‖ = 1 := by simpa [Metric.mem_sphere] using hx
    refine ⟨x,hx,-x,by simp [hn], ?_⟩
    intro h
    have hz : x = 0 := by
      have ht : (2:ℝ) • x = 0 := by rw [two_smul, ← sub_neg_eq_add, ← h, sub_self]
      exact (smul_eq_zero.mp ht).resolve_left (by norm_num)
    simp [hz] at hn
  have him : f.symm '' Metric.sphere (0:Space) 1 = frontier K := by
    rw [← hf, image_image]
    simp
  rw [← him]
  exact ⟨(isPreconnected_sphere hrank 0 1).image _ f.symm.continuous.continuousOn,
    hne.image f.symm.injective⟩

theorem nonPatch {A B : Set Space} (hA : IsPreconnected A) (hnt : A.Nontrivial)
    (hB : B.Finite) {x : Space} (hx : x ∈ A) (hxb : x ∈ B)
    (h : ∀ᶠ z in nhdsWithin x A, z ∈ B) : False := by
  obtain ⟨U,hU,hxu,hUA⟩ := mem_nhdsWithin.mp (Filter.eventually_mem_set.mp h)
  obtain ⟨V,hV,hVB⟩ := isDiscrete_iff_forall_mem_exists_isOpen.mp hB.isDiscrete x hxb
  have hxv : x ∈ V := (show x ∈ V ∩ B by rw [hVB]; simp).1
  have hc : A ⊆ (U ∩ V) ∪ ({x} : Set Space)ᶜ := by
    intro y _
    by_cases he : y = x
    · exact Or.inl (he.symm ▸ (show x ∈ U ∩ V from ⟨hxu,hxv⟩))
    · exact Or.inr he
  obtain ⟨y,hy,hne⟩ := hnt.exists_ne x
  obtain ⟨z,hz,⟨hu,hv⟩,hn⟩ := hA _ _ (hU.inter hV) isClosed_singleton.isOpen_compl hc
    ⟨x,hx,hxu,hxv⟩ ⟨y,hy,hne⟩
  apply hn
  rw [← hVB]
  exact ⟨hv,hUA ⟨hu,hz⟩⟩

theorem fromTwo (K : Set Space) (hK : IsCompact K) (hconv : Convex ℝ K)
    (h0 : (interior K).Nonempty) (hw : ∀ u : Space, ‖u‖ = 1 → width K u = 2)
    (hc : centroid K ∈ interior K) (he : ∃ p q : Space, equilibria K (centroid K) ⊆ {p,q}) :
    type_of% @OMA.S_mo_294342.main := by
  let c := centroid K
  let r : Space → ℝ := fun z => dist z c
  have hr : Continuous r := continuous_id.dist continuous_const
  obtain ⟨hconn,hnt⟩ := frontGeometry hK hconv h0
  have hfr := hK.isClosed.frontier_subset
  have hcomp := hK.of_isClosed_subset isClosed_frontier hfr
  obtain ⟨x,hx,hmin⟩ := hcomp.exists_isMinOn hnt.nonempty hr.continuousOn
  obtain ⟨y,hy,hmax⟩ := hK.exists_isMaxOn ⟨c,interior_subset hc⟩ hr.continuousOn
  have hye : y ∈ frontier K := by
    refine ⟨subset_closure hy, ?_⟩
    intro hi
    have hx0 : 0 < dist x c := dist_pos.mpr (by
      intro heq
      exact hx.2 (heq.symm ▸ (show c ∈ interior K from hc)))
    have hpos : 0 < dist y c := hx0.trans_le (hmax (hfr hx))
    have hb : K ⊆ Metric.closedBall c (dist y c) := fun z hz => hmax hz
    have hie := interior_mono hb hi
    rw [interior_closedBall c hpos.ne', Metric.mem_ball] at hie
    exact (lt_irrefl _ hie)
  have hxeq := nearEq hK.isClosed hconv hc hx hmin
  have hyeq := farEq hye hmax
  have hmax' : IsMaxOn r (frontier K) y := by
    intro z hz
    exact hmax (hfr hz)
  obtain ⟨p,q,hpq⟩ := he
  have hfin : (equilibria K c).Finite := ((finite_singleton q).insert p).subset hpq
  have hny : ¬ IsLocalMinOn r (frontier K) y := by
    intro h
    refine nonPatch hconn hnt hfin hye hyeq ?_
    have hm : ∀ᶠ z in nhdsWithin y (frontier K), r y ≤ r z := h
    filter_upwards [hm, self_mem_nhdsWithin] with z hz hzf
    apply farEq hzf
    intro w hw'
    exact (hmax hw').trans hz
  have hnx : ¬ IsLocalMaxOn r (frontier K) x := by
    intro h
    refine nonPatch hconn hnt hfin hx hxeq ?_
    have hm : ∀ᶠ z in nhdsWithin x (frontier K), r z ≤ r x := h
    filter_upwards [hm, self_mem_nhdsWithin] with z hz hzf
    apply nearEq hK.isClosed hconv hc hzf
    intro w hw'
    exact hz.trans (hmin hw')
  have hne : x ≠ y := by
    intro e
    exact hny (e ▸ hmin.localize)
  have htwo : ∀ z ∈ equilibria K c, z = x ∨ z = y := by
    intro z hz
    have a := hpq hxeq
    have b := hpq hyeq
    have d := hpq hz
    simp only [mem_insert_iff, mem_singleton_iff] at a b d
    grind
  refine ⟨K,2,hK,hconv,h0,by norm_num,hw,hfin,⟨x,⟨hxeq,hmin.localize⟩,?_⟩,
    ⟨y,⟨hyeq,hmax'.localize⟩,?_⟩⟩
  · rintro z ⟨hz,hl⟩
    exact (htwo z hz).resolve_right fun e => hny (e ▸ hl)
  · rintro z ⟨hz,hl⟩
    exact (htwo z hz).resolve_left fun e => hnx (e ▸ hl)


end Twist
end

/-! ## The homogeneous constant-width construction -/

section
namespace Twist
open OMA.S_mo_294342 MeasureTheory Set Topology Filter
open scoped ContDiff RealInnerProductSpace
noncomputable section

lemma eq_point {L δ : ℝ} (p : Profile fieldA fieldB L)
    (hd : 0 < δ) (hsml : δ * L < 1/8)
    {c x : Space} (hc : c ∈ interior (K fieldA δ))
    (hx : x ∈ equilibria (K fieldA δ) c) :
    ∃ u : Space, ‖u‖ = 1 ∧ x = pt fieldA fieldB δ u ∧
      ∃ r : ℝ, pt fieldA fieldB δ u - c = r • u := by
  have hx' : x ∈ K fieldA δ := (compK p hd hsml).isClosed.frontier_subset hx.1
  have hne : x-c ≠ 0 := sub_ne_zero.mpr (by rintro rfl; exact hx.1.2 hc)
  let u := ‖x-c‖⁻¹ • (x-c)
  have hu : ‖u‖ = 1 := norm_smul_inv_norm hne
  have h : x = pt fieldA fieldB δ u := by
    apply uniquePt p hd hsml hu hx'
    rw [← hit fieldA fieldB _ hu,← sub_nonpos,← inner_sub_left]
    unfold u
    rw [real_inner_smul_right]
    exact mul_nonpos_of_nonneg_of_nonpos (by positivity) (hx.2 _ (belongs p hd hsml hu))
  refine ⟨u,hu,h,‖x-c‖,?_⟩
  rw [← h]
  unfold u
  rw [smul_smul, mul_inv_cancel₀ (norm_ne_zero_iff.mpr hne), one_smul]

lemma cover {L δ : ℝ} (p : Profile fieldA fieldB L)
    (hd : 0 < δ) (hsml : δ * L < 1/8) {c : Space}
    (hc : c ∈ interior (K fieldA δ)) (hz : c 2 = 0)
    (hp : ∀ t ∈ Icc (0:ℝ) 1, 0 < margin (δ⁻¹ • c) t) :
    ∃ v w : Space, equilibria (K fieldA δ) c ⊆ {v,w} := by
  let d := δ⁻¹ • c
  let v := ‖A 0 - d‖⁻¹ • (A 0 - d)
  refine ⟨pt fieldA fieldB δ v,pt fieldA fieldB δ (-v),?_⟩
  intro x hx
  obtain ⟨u,hu,hx',r,hr⟩ := eq_point p hd hsml hc hx
  have hh : δ • d = c := by unfold d; rw [smul_smul,mul_inv_cancel₀ hd.ne',one_smul]
  have hz' : d 2 = 0 := by simp [d,hz]
  rcases direction hu hz' hp hd r (by rw [hh,hr]) with h|h
  · exact Or.inl (hx'.trans (congrArg (pt fieldA fieldB δ) h))
  · exact Or.inr (hx'.trans (congrArg (pt fieldA fieldB δ) h))

lemma choose_size (L η : ℝ) (hl : 1 ≤ L) (he : 0 < η) :
    ∃ δ : ℝ, 0 < δ ∧ δ * L < 1/8 ∧ 12 * (δ*L)^2 < δ * η := by
  have hp : 0 < L := by linarith
  obtain ⟨δ,hd,h⟩ := exists_between (show (0:ℝ) < min (1/8/L) (η/(12*L^2)) by positivity)
  rw [lt_min_iff, lt_div_iff₀ hp, lt_div_iff₀ (by positivity : 0 < 12*L^2)] at h
  exact ⟨δ,hd,h.1,by linarith only [mul_lt_mul_of_pos_left h.2 hd]⟩

theorem construct : type_of% @OMA.S_mo_294342.main := by
  obtain ⟨L,h⟩ := prof
  have p : Profile fieldA fieldB L := h
  obtain ⟨η,he,hpos⟩ := robust
  obtain ⟨δ,hd,hsml,hsmall⟩ := choose_size L η p.large he
  have pin := inside p hd hsml
  have bound := shiftsmall p hd hsml (shift_zero fieldA δ p.ac p.flat Aint)
  let c := centroid (K fieldA δ)
  have hc : c ∈ interior (K fieldA δ) := by
    apply pin
    refine bound.trans_lt ?_
    have hL : 0 < L := lt_of_lt_of_le zero_lt_one p.large
    nlinarith [mul_pos hd hL]
  have hδ : ‖δ⁻¹ • c‖ < η := by
    rw [norm_smul,Real.norm_of_nonneg (by positivity),inv_mul_lt_iff₀ hd]
    exact bound.trans_lt hsmall
  exact fromTwo _ (compK p hd hsml) (convK fieldA δ) ⟨c,hc⟩ (wide p hd hsml)
    hc (cover p hd hsml hc (centeredZ fieldA δ p.flat p.even) (hpos _ hδ))

end
end Twist

theorem OMA.solution : type_of% @OMA.S_mo_294342.main := Twist.construct
end
