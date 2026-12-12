import OMAStatements.S_mo_32068
import Mathlib

/-! ## Regularity and the actual frontier -/

section
namespace Cap
open OMA.S_mo_32068 MeasureTheory Set Topology Filter
open scoped ContDiff RealInnerProductSpace
noncomputable section


/-- The defining-function convention gives a genuine regular boundary
and the boundary has zero volume, so it does not contribute to the mass. -/
theorem geometry {F : E → ℝ} (hf : Solid F) :
    Convex ℝ (body F) ∧ 0 ∈ interior (body F) ∧ volume (skin F) = 0 ∧
    skin F = frontier (body F) ∧ ∀ p ∈ skin F, 1 ≤ fderiv ℝ F p p := by
  have hcv : Convex ℝ (body F) := by
    simpa only [body,mem_univ,true_and] using hf.cvx.convex_le 1
  have hin (x : E) (h : F x < 1) : x ∈ interior (body F) := by
    rw [mem_interior_iff_mem_nhds]
    exact Filter.mem_of_superset (hf.cont.continuousAt.preimage_mem_nhds (gt_mem_nhds h))
      (fun y h' => (show F y < 1 from h').le)
  have hd (p : E) (hp : p ∈ skin F) :
      HasDerivAt (fun t : ℝ => F (t • p)) (fderiv ℝ F p p) 1 ∧ 1 ≤ fderiv ℝ F p p := by
    change F p = 1 at hp
    have hn : p ≠ 0 := by intro e; rw [e,hf.zero] at hp; exact zero_ne_one hp
    have hh : HasFDerivAt F (fderiv ℝ F p) ((1:ℝ) • p) := by
      rw [one_smul]
      exact ((hf.smooth p hn).differentiableAt (by simp)).hasFDerivAt
    have hd : HasDerivAt (fun t : ℝ => F (t • p)) (fderiv ℝ F p p) 1 :=
      hh.comp_hasDerivAt 1 (show HasDerivAt (fun t : ℝ => t • p) p 1 by
        simpa using (hasDerivAt_id' (1:ℝ)).smul_const p)
    have hcc : ConvexOn ℝ univ (fun t : ℝ => F (t • p)) := by
      refine ⟨convex_univ,?_⟩
      intro a _ b _ u v hu hv h
      simp only [add_smul, smul_assoc]
      exact hf.cvx.2 (mem_univ _) (mem_univ _) hu hv h
    refine ⟨hd,?_⟩
    simpa [slope_def_field,hf.zero,hp] using
      hcc.slope_le_of_hasDerivAt (mem_univ 0) (mem_univ 1) zero_lt_one hd
  have he : skin F = frontier (body F) := by
    rw [hf.compact.isClosed.frontier_eq]
    ext p
    constructor
    · intro h
      have hp : F p = 1 := h
      refine ⟨hp.le, fun hi => ?_⟩
      have hc : Continuous (fun t : ℝ => t • p) := continuous_id.smul continuous_const
      have hm : IsLocalMax (fun t : ℝ => F (t • p)) 1 := by
        change ∀ᶠ t : ℝ in 𝓝 1, F (t • p) ≤ F ((1:ℝ) • p)
        rw [one_smul,hp]
        exact hc.continuousAt.preimage_mem_nhds
          (show body F ∈ 𝓝 ((1:ℝ) • p) by simpa using mem_interior_iff_mem_nhds.mp hi)
      linarith [(hd p h).2, hm.hasDerivAt_eq_zero (hd p h).1]
    rintro ⟨h,h'⟩
    exact (show F p ≤ 1 from h).antisymm (le_of_not_gt fun a => h' (hin p a))
  exact ⟨hcv,hin 0 (by rw [hf.zero]; exact zero_lt_one),by rw [he,hcv.addHaar_frontier volume],
    he, fun p h => (hd p h).2⟩
end
end Cap
end

/-! ## Radial comparison and unequal boundary radii -/

section
namespace Cap
open OMA.S_mo_32068 MeasureTheory Set Topology Filter
open scoped ContDiff RealInnerProductSpace
noncomputable section


theorem sub {F : E → ℝ} : skin F ⊆ body F := fun _ h => le_of_eq h

theorem skin_compact {F : E → ℝ} (hf : Solid F) : IsCompact (skin F) :=
  hf.compact.of_isClosed_subset (isClosed_eq hf.cont continuous_const) sub

theorem of_min {F : E → ℝ} {p : E} (hp : p ∈ skin F)
    (h : ∀ x ∈ skin F, dist p (center F) ≤ dist x (center F)) : stable F p := by
  refine ⟨hp, ?_⟩
  change ∀ᶠ x in 𝓝[skin F] p, dist p (center F) ≤ dist x (center F)
  filter_upwards [self_mem_nhdsWithin] with x hx using h x hx

theorem extremes {F : E → ℝ} (hf : Solid F) (hc : center F = 0)
    (hu : ∃! x, stable F x) :
    ∃ p ∈ skin F, 0 < ‖p‖ ∧ (∀ x ∈ body F, ‖x‖ ≤ ‖p‖) ∧
      ∃ q ∈ skin F, ‖q‖ < ‖p‖ := by
  obtain ⟨u,hs,hu⟩ := hu
  have hu0 : u ≠ 0 := by
    intro h
    have he : F u = 1 := hs.1
    simp [h,hf.zero] at he
  obtain ⟨p,hp,hm⟩ := hf.compact.exists_isMaxOn ⟨u,sub hs.1⟩ continuous_norm.continuousOn
  have hb : ∀ x ∈ body F, ‖x‖ ≤ ‖p‖ := fun x hx => hm hx
  have hr := (norm_pos_iff.mpr hu0).trans_le (hb _ (sub hs.1))
  have hpf : F p = 1 := by
    apply (show F p ≤ 1 from hp).antisymm
    by_contra! h
    have ht : Continuous (fun t : ℝ => F (t • p)) :=
      hf.cont.comp (continuous_id.smul continuous_const)
    have hc' : ∀ᶠ t : ℝ in 𝓝 1, F (t • p) < 1 :=
      ht.continuousAt.eventually (gt_mem_nhds (by simpa using h : F ((1:ℝ) • p) < 1))
    have he : ∀ᶠ t : ℝ in 𝓝[>] 1, 1 < t := self_mem_nhdsWithin
    obtain ⟨t,ht',htt⟩ := (he.and (hc'.filter_mono nhdsWithin_le_nhds)).exists
    have ht0 : 0 < t := by linarith
    have hh := hb (t • p) htt.le
    rw [norm_smul,Real.norm_eq_abs,abs_of_pos ht0] at hh
    exact (lt_mul_of_one_lt_left hr ht').not_ge hh
  refine ⟨p,hpf,hr,hb,?_⟩
  by_contra! hn
  have all : ∀ x ∈ skin F, x = u := by
    intro x hx
    apply hu
    apply of_min hx
    intro y hy
    rw [hc,dist_zero_right,dist_zero_right]
    exact (hb x (sub hx)).trans (hn y hy)
  have eq := all p hpf
  let f := fun t : ℝ => F (t • p)
  have hf' : Continuous f := hf.cont.comp (continuous_id.smul continuous_const)
  have hlow : 1 ≤ f (-2) := by
    by_contra! hh
    have ht := hb ((-2:ℝ) • p) hh.le
    rw [norm_smul,Real.norm_eq_abs] at ht
    norm_num at ht
    linarith
  obtain ⟨t,ht,hft⟩ := intermediate_value_Icc' (by norm_num : (-2:ℝ) ≤ 0)
    hf'.continuousOn (show 1 ∈ Icc (f 0) (f (-2)) from ⟨by simp [f,hf.zero], hlow⟩)
  have e : t • p = p := (all _ hft).trans eq.symm
  have h := congrArg (fun x => ⟪p,x⟫) e
  simp only [real_inner_smul_right,real_inner_self_eq_norm_sq] at h
  nlinarith [ht.2, mul_nonpos_of_nonpos_of_nonneg ht.2 (sq_nonneg ‖p‖)]

theorem radial {F G : E → ℝ} (hf : Solid F) (hg : Solid G) {d : ℝ} (hd : 0 < d) (hs : d < 1/12)
    (hsub : body G ⊆ body F) (hinc : ∀ x ∈ body F, (1-2*d) • x ∈ body G)
    (x : E) (hx : x ∈ skin F) :
    ∃ y ∈ skin G, dist x y ≤ 2*d*‖x‖ ∧ ‖y‖ ≤ ‖x‖ := by
  have h1 : 1 ≤ G x := by
    by_contra! ht
    have he : ∀ᶠ t : ℝ in 𝓝[>] 1, 1 < t := self_mem_nhdsWithin
    have hc : Continuous (fun t : ℝ => G (t • x)) :=
      hg.cont.comp (continuous_id.smul continuous_const)
    have hp : ∀ᶠ t : ℝ in 𝓝 1, G (t • x) < 1 :=
      hc.continuousAt.eventually (gt_mem_nhds (by simpa using ht : G ((1:ℝ) • x) < 1))
    obtain ⟨t,ht',htg⟩ := (he.and (hp.filter_mono nhdsWithin_le_nhds)).exists
    have hb : F (t • x) ≤ 1 := hsub htg.le
    have ht0 : 0 < t := by linarith
    have hi : t⁻¹ < 1 := inv_lt_one_of_one_lt₀ ht'
    have hl := hf.cvx.2 (mem_univ (t • x)) (mem_univ (0:E)) (inv_pos.mpr ht0).le
      (sub_nonneg.mpr hi.le) (by ring)
    rw [inv_smul_smul₀ ht0.ne',smul_zero,add_zero,hf.zero,smul_zero,add_zero,smul_eq_mul,
      show F x = 1 from hx] at hl
    exact hi.not_ge (hl.trans (mul_le_of_le_one_right (inv_pos.mpr ht0).le hb))
  let f := fun t : ℝ => G (t • x)
  have hc : Continuous f := hg.cont.comp (continuous_id.smul continuous_const)
  obtain ⟨t,ht,hft⟩ := intermediate_value_Icc (by linarith : 1-2*d ≤ 1)
    hc.continuousOn (show 1 ∈ Icc (f (1-2*d)) (f 1) from ⟨hinc x (sub hx),by simpa [f] using h1⟩)
  have ht0 : 0 < t := by linarith [ht.1]
  refine ⟨t • x,hft,?_,?_⟩
  · rw [dist_eq_norm,show x - t • x = (1-t) • x by module,norm_smul,Real.norm_eq_abs,
        abs_of_nonneg (sub_nonneg.mpr ht.2)]
    exact mul_le_mul_of_nonneg_right (by linarith [ht.1]) (norm_nonneg x)
  rw [norm_smul,Real.norm_eq_abs,abs_of_pos ht0]
  exact mul_le_of_le_one_left (norm_nonneg _) ht.2

end
end Cap
end

/-! ## A smooth convex transition with a flat side -/

section
namespace Cap
open Set
open scoped ContDiff

theorem ramp : ∃ φ : ℝ → ℝ, ContDiff ℝ ∞ φ ∧ ConvexOn ℝ univ φ ∧ Monotone φ ∧
    (∀ t, 0 ≤ φ t) ∧ (∀ t, t ≤ 0 → φ t = 0) ∧ (∀ t, φ t ≤ 1 ↔ t ≤ 1) ∧
    (∀ t, φ t = 1 ↔ t = 1) := by
  let F : ℝ → ℝ := fun t => ∫ u in (0:ℝ)..t, expNegInvGlue u
  have hG : ContDiff ℝ ∞ expNegInvGlue := expNegInvGlue.contDiff
  have hd (t : ℝ) : HasDerivAt F (expNegInvGlue t) t :=
    intervalIntegral.integral_hasDerivAt_right (hG.continuous.intervalIntegrable 0 t)
      (hG.continuous.stronglyMeasurableAtFilter _ _) hG.continuous.continuousAt
  have hdF : Differentiable ℝ F := fun t => (hd t).differentiableAt
  have hder : deriv F = expNegInvGlue := funext fun t => (hd t).deriv
  have hs : ContDiff ℝ ∞ F :=
    contDiff_infty_iff_deriv.mpr ⟨hdF, by rw [hder]; exact hG⟩
  have hc : ConvexOn ℝ univ F := by
    refine MonotoneOn.convexOn_of_deriv (convex_univ) hs.continuous.continuousOn
      hdF.differentiableOn ?_
    rw [hder]
    exact expNegInvGlue.monotone.monotoneOn _
  have hm : Monotone F :=
    monotone_of_deriv_nonneg hdF (by rw [hder]; exact expNegInvGlue.nonneg)
  have hi : StrictMonoOn F (Ici 0) := by
    refine strictMonoOn_of_deriv_pos (convex_Ici _) hs.continuous.continuousOn ?_
    rw [hder, interior_Ici]
    exact fun _ ht => expNegInvGlue.pos_of_pos ht
  have hz (t : ℝ) (ht : t ≤ 0) : F t = 0 := by
    have he : EqOn expNegInvGlue (fun _ => (0:ℝ)) (uIcc 0 t) := by
      rw [uIcc_of_ge ht]
      exact fun _ hu => expNegInvGlue.zero_of_nonpos hu.2
    exact (intervalIntegral.integral_congr he).trans intervalIntegral.integral_zero
  have ho : (1:ℝ) ∈ Ici (0:ℝ) := mem_Ici.mpr zero_le_one
  have hp : 0 < F 1 := by
    simpa only [hz 0 le_rfl] using hi (mem_Ici.mpr le_rfl) ho zero_lt_one
  refine ⟨fun t => F t / F 1, hs.div_const _, ?_, hm.div_const hp.le, ?_, ?_, ?_, ?_⟩
  · simpa only [smul_eq_mul, div_eq_mul_inv, mul_comm] using hc.smul (inv_nonneg.mpr hp.le)
  · intro t
    refine div_nonneg ?_ hp.le
    rcases le_total t 0 with ht | ht
    · exact (hz _ ht).ge
    · exact (hz _ le_rfl).ge.trans (hm ht)
  · intro t ht
    simp only [hz t ht, zero_div]
  · intro t
    rw [div_le_one hp]
    exact ⟨fun h => le_of_not_gt fun ht =>
      (hi ho (show t ∈ Ici 0 from zero_le_one.trans ht.le) ht).not_ge h, fun h => hm h⟩
  · intro t
    rw [div_eq_one_iff_eq hp.ne']
    rcases le_total t 0 with ht | ht
    · rw [hz _ ht]
      exact iff_of_false hp.ne (ne_of_lt (ht.trans_lt zero_lt_one))
    · exact hi.eq_iff_eq ht ho

end Cap
end

/-! ## Creating an exactly planar patch -/

section
namespace Cap
open OMA.S_mo_32068 MeasureTheory Set Topology Filter
open scoped ContDiff RealInnerProductSpace
noncomputable section


theorem compose {φ : ℝ → ℝ} (hc : ConvexOn ℝ univ φ) (hm : Monotone φ)
    {F : E → ℝ} (hF : ConvexOn ℝ univ F) (a b : ℝ) (hb : 0 < b) :
    ConvexOn ℝ univ (fun x => φ ((F x-a)/b)) := by
  refine ⟨convex_univ,?_⟩
  intro x hx y hy u v hu hv he
  refine le_trans (hm ?_) (hc.2 (mem_univ ((F x-a)/b)) (mem_univ ((F y-a)/b)) hu hv he)
  have h := hF.2 hx hy hu hv he
  simp only [smul_eq_mul] at h ⊢
  calc
    _ ≤ (u * F x + v * F y - a)/b := div_le_div_of_nonneg_right (sub_le_sub_right h a) hb.le
    _ = _ := by rw [show v = 1-u by linarith]; ring

/-- Cut by two smooth convex ramps. The old solid is recovered on one
side of the transition and the cap is exactly planar on the other. -/
theorem trim {F : E → ℝ} (hf : Solid F) (p : E) (hr : 0 < ‖p‖)
    (hb : ∀ x ∈ body F, ‖x‖ ≤ ‖p‖) {d : ℝ} (hd : 0 < d) (hs : d < 1/12) :
    ∃ G : E → ℝ, Solid G ∧ body G ⊆ body F ∧
      (∀ x ∈ body F, (1-2*d) • x ∈ body G) ∧
      ∀ y : E, F y < 1-d/2 → (y ∈ skin G ↔ ⟪p,y⟫ = (1-d)*‖p‖^2) := by
  obtain ⟨φ, hφ, hc, hm, h0, hz, hl, he⟩ := ramp
  let A := fun x => (F x - (1-d/2))/(d/2)
  let B := fun x => (⟪p,x⟫ - (1-2*d)*‖p‖^2)/(d*‖p‖^2)
  let G := fun x => φ (A x) + φ (B x)
  have ht : 0 < (1-2*d) := by linarith
  have ha : 0 < d/2 := by positivity
  have hb' : 0 < d*‖p‖^2 := by positivity
  have hg : Continuous G := by
    have hfc := hf.cont
    have hpc := hφ.continuous
    unfold G A B
    fun_prop
  have hsub : body G ⊆ body F := by
    intro x hx
    have hu := (hl (A x)).mp ((le_add_of_nonneg_right (h0 (B x))).trans hx)
    unfold A at hu
    rw [div_le_one ha] at hu
    show F x ≤ 1
    linarith
  refine ⟨G, ⟨?_,hg,?_,?_,?_⟩,hsub,?_,?_⟩
  · have hA : A 0 ≤ 0 := div_nonpos_of_nonpos_of_nonneg (by rw [hf.zero]; linarith) ha.le
    have hB : B 0 ≤ 0 := by
      apply div_nonpos_of_nonpos_of_nonneg _ hb'.le
      rw [inner_zero_right]
      exact sub_nonpos.mpr (by positivity)
    exact (congrArg₂ (· + ·) (hz _ hA) (hz _ hB)).trans (zero_add _)
  · intro x hx
    have hf' := hf.smooth x hx
    have hi : ContDiffAt ℝ ∞ (fun w => ⟪p,w⟫) x := (innerSL ℝ p).contDiff.contDiffAt
    unfold G A B
    fun_prop
  · have hv : ConvexOn ℝ univ (fun x => ⟪p,x⟫) := by
      refine ⟨convex_univ, fun x _ y _ u v _ _ _ => ?_⟩
      simp only [inner_add_right,real_inner_smul_right,smul_eq_mul,le_refl]
    exact (compose hc hm hf.cvx (1-d/2) _ ha).add
      (compose hc hm hv ((1-2*d)*‖p‖^2) _ hb')
  · exact hf.compact.of_isClosed_subset (isClosed_le hg continuous_const) hsub
  · intro x hx
    have hc' := hf.cvx.2 (mem_univ x) (mem_univ (0:E)) ht.le
      (show 0 ≤ 2*d by positivity) (by ring)
    rw [smul_zero,add_zero,hf.zero,smul_zero,add_zero,smul_eq_mul] at hc'
    have hA : A ((1-2*d) • x) ≤ 0 := by
      apply div_nonpos_of_nonpos_of_nonneg _ ha.le
      have hu := hc'.trans (mul_le_of_le_one_right ht.le (show F x ≤ 1 from hx))
      linarith
    have hB : B ((1-2*d) • x) ≤ 0 := by
      apply div_nonpos_of_nonpos_of_nonneg _ hb'.le
      rw [real_inner_smul_right,sub_nonpos,sq]
      exact mul_le_mul_of_nonneg_left
        ((real_inner_le_norm p x).trans (mul_le_mul_of_nonneg_left (hb x hx) hr.le)) ht.le
    show G _ ≤ 1
    unfold G
    rw [hz _ hA,hz _ hB,add_zero]
    exact zero_le_one
  intro y hy
  have hA : A y ≤ 0 := div_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr hy.le) ha.le
  change φ (A y) + φ (B y) = 1 ↔ _
  rw [hz _ hA,zero_add,he]
  unfold B
  rw [div_eq_one_iff_eq hb'.ne']
  constructor <;> intro h <;> linarith

end
end Cap
end

/-! ## Controlling the displacement of the actual centroid -/

section
namespace Cap
open OMA.S_mo_32068 MeasureTheory Set
open scoped ENNReal Pointwise

/-- Losing at most a thin homothetic shell bounds the change of centroid. -/
theorem mass {F G : E → ℝ} (hf : Solid F) (hg : Solid G)
    (hv : volume.real (body F) = 1) (hc : center F = 0) {R d : ℝ} (hr : 0 < R)
    (hb : ∀ x ∈ body F, ‖x‖ ≤ R) (hd : 0 < d) (hs : d < 1/12)
    (hsub : body G ⊆ body F)
    (hinc : ∀ x ∈ body F, (1 - 2*d) • x ∈ body G) : ‖center G‖ ≤ 12*d*R := by
  have hF : volume (body F) < ∞ := hf.compact.measure_lt_top
  have hG : volume (body G) < ∞ := hg.compact.measure_lt_top
  have hsh : (1 - 2*d) • body F ⊆ body G :=
    smul_set_subset_iff.mpr fun x hx => hinc x hx
  have hvol : 1 - 6*d ≤ volume.real (body G) := by
    refine le_trans ?_ (measureReal_mono hsh hG.ne)
    have ht : 0 ≤ 1 - 2*d := by linarith
    have hdim : Module.finrank ℝ E = 3 := by simp [E]
    rw [Measure.real_def, Measure.addHaar_smul_of_nonneg _ ht, hdim, ENNReal.toReal_mul,
      ENNReal.toReal_ofReal (pow_nonneg ht _), ← Measure.real_def, hv, mul_one]
    nlinarith only [mul_nonneg (sq_nonneg d) (show 0 ≤ 3 - 2*d by linarith)]
  have hhalf : 1/2 ≤ volume.real (body G) := by linarith
  have hpos : 0 < volume.real (body G) := by linarith
  have hi : IntegrableOn (fun x : E => x) (body F) :=
    continuous_id.continuousOn.integrableOn_compact hf.compact
  have hi0 : (∫ x in body F, x) = 0 := by simpa [OMA.S_mo_32068.center, hv] using hc
  have hm : ‖∫ x in body G, x‖ ≤ R * (1 - volume.real (body G)) := by
    have hdiff : volume (body F \ body G) < ∞ :=
      (measure_mono sdiff_subset).trans_lt hF
    have hh := norm_setIntegral_le_of_norm_le_const (f := fun x : E => x)
      hdiff (fun x hx => hb x hx.1)
    rw [setIntegral_sdiff hg.compact.measurableSet hi hsub, hi0, zero_sub, norm_neg,
      measureReal_sdiff hsub hg.compact.measurableSet hF.ne, hv] at hh
    exact hh
  rw [OMA.S_mo_32068.center, norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hpos), inv_mul_le_iff₀ hpos]
  calc
    _ ≤ R * (1 - volume.real (body G)) := hm
    _ ≤ R * (6*d) := mul_le_mul_of_nonneg_left (by linarith) hr.le
    _ = 1/2 * (12*d*R) := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_right hhalf (by positivity)

end Cap
end

/-! ## The farthest point gives room for the flat patch -/

section
namespace Cap
open OMA.S_mo_32068 MeasureTheory Set
open scoped RealInnerProductSpace

/-- At a point of maximum radius the tangential differential vanishes. -/
theorem flat_tangent {F : E → ℝ} (p : E) (hp : p ∈ skin F)
    (hb : ∀ x ∈ body F, ‖x‖ ≤ ‖p‖) {L : E →L[ℝ] ℝ}
    (hL : HasFDerivAt F L p) (w : E) (hw : ⟪p,w⟫ = 0) : L w = 0 := by
  let f : ℝ → E := fun t => p + t • w
  have hf0 : f 0 = p := by simp [f]
  have hd : HasDerivAt f w 0 := by
    simpa [f] using (((hasDerivAt_id' (0:ℝ)).smul_const w).const_add p)
  have hmin : IsLocalMin (F ∘ f) 0 := by
    refine Filter.Eventually.of_forall fun t => ?_
    change F (f 0) ≤ F (f t)
    rw [hf0, show F p = 1 from hp]
    by_contra! ht
    have hle := hb (f t) (show F (f t) ≤ 1 from ht.le)
    have hnorm : ‖f t‖^2 = ‖p‖^2 + ‖t • w‖^2 := by
      simp [f, norm_add_sq_real, real_inner_smul_right, hw]
    have he : t • w = 0 := by
      apply norm_eq_zero.mp
      nlinarith [sq_nonneg ‖t • w‖, pow_le_pow_left₀ (norm_nonneg _) hle 2]
    apply ht.ne
    simpa [f, he] using (show F p = 1 from hp)
  have hl' : HasFDerivAt F L (f 0) := hf0.symm ▸ hL
  exact hmin.hasDerivAt_eq_zero (hl'.comp_hasDerivAt 0 hd)

/-- Compare the two first-order errors on the cap and its central radius. -/
theorem flat {F : E → ℝ} (hf : Solid F) (p : E) (hp : p ∈ skin F)
    (hp0 : 0 < ‖p‖) (hb : ∀ x ∈ body F, ‖x‖ ≤ ‖p‖) :
    ∃ η : ℝ, 0 < η ∧ ∀ d : ℝ, 0 < d → d < η → ∀ y : E,
      ⟪p,y⟫ = (1-d)*‖p‖^2 → ‖y-p‖ ≤ 40*d*‖p‖ → F y < 1-d/2 := by
  let L := fderiv ℝ F p
  have hL : HasFDerivAt F L p :=
    ((hf.smooth p (norm_pos_iff.mp hp0)).differentiableAt (by simp)).hasFDerivAt
  let c : ℝ := 1 / (100 * ‖p‖)
  have hc : 0 < c := by unfold c; positivity
  obtain ⟨r, hr, hdiff⟩ := Metric.eventually_nhds_iff.mp (hL.isLittleO.bound hc)
  refine ⟨min 1 (r / (40 * ‖p‖)), by positivity, ?_⟩
  intro d hd hd' y hy hy'
  obtain ⟨hd1, hd2⟩ := lt_min_iff.mp hd'
  have hr' : 40*d*‖p‖ < r := by
    nlinarith [(lt_div_iff₀ (by positivity : 0 < 40 * ‖p‖)).mp hd2]
  let u := (1-d) • p
  have hu : F u ≤ 1-d := by
    have hcv := hf.cvx.2 (mem_univ p) (mem_univ 0)
      (show 0 ≤ 1-d by linarith) hd.le (by ring)
    simpa [u, hf.zero, show F p = 1 from hp] using hcv
  have hu' : ‖u-p‖ = d*‖p‖ := by
    rw [show u - p = (-d) • p by unfold u; module, norm_smul, Real.norm_eq_abs,
      abs_neg, abs_of_pos hd]
  have he : L (y-p) = L (u-p) := by
    rw [← sub_eq_zero, ← map_sub]
    apply flat_tangent p hp hb hL
    simp only [inner_sub_right, u, real_inner_smul_right, real_inner_self_eq_norm_sq, hy]
    ring
  have hyb := hdiff (y := y) (by rw [dist_eq_norm]; exact lt_of_le_of_lt hy' hr')
  have hub := hdiff (y := u) (by
    rw [dist_eq_norm, hu']; nlinarith [mul_pos hd hp0])
  change ‖F y - F p - L (y-p)‖ ≤ c * ‖y-p‖ at hyb
  change ‖F u - F p - L (u-p)‖ ≤ c * ‖u-p‖ at hub
  rw [Real.norm_eq_abs, he] at hyb
  rw [Real.norm_eq_abs, hu'] at hub
  have hscale : c * (d * ‖p‖) = d / 100 := by
    unfold c
    field_simp
  have hscale' : c * (40 * d * ‖p‖) = 40 * (d / 100) := by
    rw [← hscale]; ring
  linarith only [hu, hd, (abs_le.mp hyb).2, (abs_le.mp hub).1,
    mul_le_mul_of_nonneg_left hy' hc.le, hscale, hscale']


end Cap
end

/-! ## Projection of the new center of mass -/

section
namespace Cap
open OMA.S_mo_32068
open scoped RealInnerProductSpace

/-- The perpendicular projection of the new centroid onto the cutting plane
lies within the retained flat disk and stays far from the centroid. -/
theorem foot (p z : E) (hp : 0 < ‖p‖) (d : ℝ) (hd : 0 < d)
    (hz : ‖z‖ ≤ 12*d*‖p‖) :
    ∃ y : E, ⟪p,y⟫ = (1-d)*‖p‖^2 ∧ ‖y-p‖ ≤ 40*d*‖p‖ ∧
      (1-13*d)*‖p‖ ≤ dist y z ∧
      ∀ w : E, ⟪p,w⟫ = (1-d)*‖p‖^2 → dist y z ≤ dist w z := by
  let t := ⟪p,z⟫ / ‖p‖^2
  have ht : t * ‖p‖^2 = ⟪p,z⟫ := div_mul_cancel₀ _ (by positivity)
  have htn : |t| * ‖p‖ ≤ ‖z‖ := by
    apply (mul_le_mul_iff_right₀ hp).mp
    have h := abs_real_inner_le_norm p z
    rw [← ht, abs_mul, abs_of_nonneg (sq_nonneg ‖p‖)] at h
    exact le_trans (le_of_eq (by ring)) h
  let y := z + (1-d-t) • p
  have hy : ⟪p,y⟫ = (1-d)*‖p‖^2 := by
    unfold y
    rw [inner_add_right, real_inner_smul_right, real_inner_self_eq_norm_sq]
    linarith only [ht]
  have hdist : dist y z = |1-d-t| * ‖p‖ := by
    rw [dist_eq_norm, show y - z = (1-d-t) • p by unfold y; abel, norm_smul, Real.norm_eq_abs]
  refine ⟨y, hy, ?_, ?_, ?_⟩
  · have he : y - p = z - t • p - d • p := by unfold y; module
    rw [he]
    refine (norm_sub_le _ _).trans ((add_le_add_left (norm_sub_le z (t • p)) _).trans ?_)
    rw [norm_smul, norm_smul, Real.norm_eq_abs, Real.norm_eq_abs, abs_of_pos hd]
    linarith only [htn, hz, mul_pos hd hp]
  · rw [hdist]
    have h₁ := mul_le_mul_of_nonneg_right (le_abs_self t) hp.le
    have h₂ := mul_le_mul_of_nonneg_right (le_abs_self (1-d-t)) hp.le
    linarith only [h₁, h₂, htn, hz]
  · intro w hw
    apply (mul_le_mul_iff_right₀ hp).mp
    rw [hdist, dist_eq_norm]
    have h := abs_real_inner_le_norm p (w-z)
    have he : ⟪p,w-z⟫ = (1-d-t) * ‖p‖^2 := by
      rw [inner_sub_right, hw, ← ht]
      ring
    rw [he, abs_mul, abs_of_nonneg (sq_nonneg ‖p‖)] at h
    exact le_trans (le_of_eq (by ring)) h

end Cap
end

/-! ## Every candidate has zero safety margin -/

section
open Cap OMA.S_mo_32068 MeasureTheory Set Filter Topology
open scoped RealInnerProductSpace

theorem OMA.solution : type_of% @OMA.S_mo_32068.main := by
  intro F hf hv hc hu ε hε
  obtain ⟨p,hp,hr,hb,q,hq,hgap⟩ := extremes hf hc hu
  obtain ⟨η,hη,hdisk⟩ := flat hf p hp hr hb
  have hgap' : 0 < ‖p‖ - ‖q‖ := sub_pos.mpr hgap
  obtain ⟨d,hd,hsmall⟩ := exists_between
    (show 0 < min (1/12:ℝ) (min η (min (ε/(2*‖p‖)) ((‖p‖-‖q‖)/(25*‖p‖)))) by positivity)
  simp only [lt_min_iff] at hsmall
  obtain ⟨hs,hη',he,hg⟩ := hsmall
  rw [lt_div_iff₀ (by positivity)] at he hg
  obtain ⟨G,hG,hsub,hinc,hface⟩ := trim hf p hr hb hd hs
  have hm := mass hf hG hv hc hr hb hd hs hsub hinc
  obtain ⟨y,hy,hy',hyfar,hnear⟩ := foot p (center G) hr d hd hm
  have hyin := hdisk d hd hη' y hy hy'
  have hys : stable G y := by
    refine ⟨(hface y hyin).mpr hy,?_⟩
    have ho : ∀ᶠ w in 𝓝 y, F w < 1-d/2 := hf.cont.continuousAt.eventually (gt_mem_nhds hyin)
    change ∀ᶠ w in 𝓝[skin G] y, dist y (center G) ≤ dist w (center G)
    filter_upwards [self_mem_nhdsWithin, ho.filter_mono nhdsWithin_le_nhds] with w hw hw'
    exact hnear w ((hface w hw').mp hw)
  obtain ⟨a,ha,hmin⟩ := (skin_compact hG).exists_isMinOn ⟨y,hys.1⟩
    (continuous_id.dist (continuous_const (y := center G))).continuousOn
  obtain ⟨v,hv',_,hshort⟩ := radial hf hG hd hs hsub hinc q hq
  have hlt : dist a (center G) < dist y (center G) := by
    calc
      _ ≤ dist v (center G) := hmin hv'
      _ ≤ ‖v‖ + ‖center G‖ := dist_le_norm_add_norm _ _
      _ ≤ ‖q‖ + 12*d*‖p‖ := add_le_add hshort hm
      _ < (1-13*d)*‖p‖ := by linarith
      _ ≤ _ := hyfar
  refine ⟨G,hG,⟨a,y,of_min ha (fun _ hx => hmin hx),hys,fun h => hlt.ne (by rw [h])⟩,
    2*d*‖p‖,by linarith,?_⟩
  intro x hx
  obtain ⟨w,hw,hw',_⟩ := radial hf hG hd hs hsub hinc x hx
  exact ⟨w,hw,hw'.trans (mul_le_mul_of_nonneg_left (hb x (Cap.sub hx)) (by positivity))⟩
end
