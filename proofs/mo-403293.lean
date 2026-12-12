import OMAStatements.S_mo_403293
/- The two one-dimensional minimum arguments and the rectangular barrier
   are adapted from our proof for MO-401641, PR #264294. Here the sign of
   the angular drift gives a bound independent of γ. We include an error
   tolerance in the operator, the function and the trace simultaneously. -/
open Filter Topology Set
namespace OMA.Dirichlet403293

/-- A negative derivative of the first derivative contradicts a local minimum. -/
theorem secondAtMin {f g : ℝ → ℝ} {x b : ℝ} (hm : IsLocalMin f x)
    (hf : ∀ᶠ t in 𝓝 x, HasDerivAt f (g t) t) (hg : HasDerivAt g b x) : 0 ≤ b := by
  by_contra! hb
  have hx : HasDerivAt f (g x) x := hf.self_of_nhds
  have hz : g x = 0 := hm.hasDerivAt_eq_zero hx
  have ht : Tendsto (slope g x) (𝓝[>] x) (𝓝 b) := by
    apply hg.tendsto_slope.mono_left
    exact nhdsWithin_mono _ (fun _ hy => ne_of_gt hy)
  have hnear : ∀ᶠ t in 𝓝[>] x, slope g x t < 0 ∧ HasDerivAt f (g t) t ∧ f x ≤ f t :=
    (ht.eventually (gt_mem_nhds hb)).and ((hf.and hm).filter_mono nhdsWithin_le_nhds)
  obtain ⟨y, hxy, hsub⟩ := mem_nhdsGT_iff_exists_Ioc_subset.mp hnear
  change x < y at hxy
  have hder (t : ℝ) (h : t ∈ Icc x y) : HasDerivAt f (g t) t := by
    rcases h.1.eq_or_lt with he|hl
    · subst t; exact hx
    · exact (hsub ⟨hl, h.2⟩).2.1
  obtain ⟨c,hc,he⟩ := exists_hasDerivAt_eq_slope f g hxy
    (fun t h => (hder t h).continuousAt.continuousWithinAt)
    (fun t h => hder t ⟨h.1.le,h.2.le⟩)
  have hs := (hsub (show c ∈ Ioc x y from ⟨hc.1,hc.2.le⟩)).1
  rw [slope_def_field, hz, sub_zero] at hs
  have hneg := neg_of_div_neg_left hs (sub_nonneg.mpr hc.1.le)
  have hy := (hsub (show y ∈ Ioc x y from ⟨hxy,le_rfl⟩)).2.2
  rw [he] at hneg
  exact (not_lt_of_ge (div_nonneg (sub_nonneg.mpr hy) (sub_nonneg.mpr hxy.le))) hneg

/-- At a minimum at the right endpoint, the slope from the left is nonpositive. -/
theorem firstLeft {f : ℝ → ℝ} {a x b : ℝ} (ha : a < x)
    (hm : ∀ t ∈ Set.Icc a x, f x ≤ f t) (hf : HasDerivAt f b x) : b ≤ 0 := by
  have ht : Tendsto (slope f x) (𝓝[<] x) (𝓝 b) := by
    apply hf.tendsto_slope.mono_left
    exact nhdsWithin_mono _ (fun _ hy => ne_of_lt hy)
  apply le_of_tendsto ht
  filter_upwards [Ico_mem_nhdsLT ha] with t ht'
  rw [slope_def_field]
  exact div_nonpos_of_nonneg_of_nonpos (sub_nonneg.mpr (hm t ⟨ht'.1,ht'.2.le⟩))
    (sub_nonpos.mpr ht'.2.le)

end OMA.Dirichlet403293
open Real Filter Topology Set
open OMA.S_mo_403293

namespace OMA.Dirichlet403293

private theorem driftSign (γ r ψ δ q : ℝ) (hg : 0 < γ) (hr : 1/2 < r) (hd : 0 < δ)
    (ha : π-1 < ψ) (hb : ψ < π+1) (hq : q + 2*δ*(ψ-π) = 0) :
    0 ≤ γ/r * sin ψ * q := by
  have hr0 : 0 < r := by linarith
  rw [mul_assoc]
  apply mul_nonneg (div_nonneg hg.le hr0.le)
  rcases le_total ψ π with hl|hl
  · exact mul_nonneg (sin_nonneg_of_nonneg_of_le_pi (by linarith [pi_gt_three]) hl)
      (by nlinarith)
  · have hs : sin ψ ≤ 0 := by
      rw [show ψ = ψ - π + π by ring, sin_add_pi]
      exact neg_nonpos.mpr (sin_nonneg_of_nonneg_of_le_pi (by linarith) (by linarith [pi_gt_three]))
    exact mul_nonneg_of_nonpos_of_nonpos hs (by nlinarith)

theorem barrier {ε γ η δ : ℝ} {T : ℝ → ℝ → ℝ} (hb : 0 < ε) (hg : 0 < γ)
    (he : approximates ε γ η T) (hd : 0 < δ) (hd' : δ*(1+2*ε) + η < 1)
    (b : ℝ) (h₁ : 1/2 < b) (h₂ : b < 1) :
    δ*(b-1/2) - η ≤ T b π := by
  by_contra! h
  let F (p : ℝ × ℝ) := T p.1 p.2 + δ*(p.2-π)^2 - δ*p.1
  let K := Icc (1/2:ℝ) b ×ˢ Icc (π-1) (π+1)
  have hk : IsCompact K := isCompact_Icc.prod isCompact_Icc
  have hf : ContinuousOn F K := by
    have hc : ContinuousOn (Function.uncurry T) K := by
      apply he.1.mono
      intro p hp
      exact ⟨⟨lt_of_lt_of_le (by norm_num : (0:ℝ)<1/2) hp.1.1,
        lt_of_le_of_lt hp.1.2 h₂⟩,mem_univ _⟩
    exact (hc.add (by fun_prop : ContinuousOn (fun p : ℝ × ℝ => δ*(p.2-π)^2) K)).sub
      (by fun_prop : ContinuousOn (fun p : ℝ × ℝ => δ*p.1) K)
  have hw : (b,π) ∈ K := ⟨⟨h₁.le,le_rfl⟩,by constructor <;> linarith⟩
  obtain ⟨⟨r,ψ⟩,⟨⟨hr,hrb⟩,⟨hψ,hψ'⟩⟩,hm⟩ := hk.exists_isMinOn ⟨_,hw⟩ hf
  change 1/2 ≤ r at hr
  change r ≤ b at hrb
  change π-1 ≤ ψ at hψ
  change ψ ≤ π+1 at hψ'
  have hri : r ∈ Ioo (0:ℝ) 1 := ⟨by linarith,by linarith⟩
  have ht := he.2.2.1 r ⟨hri.1.le,hri.2.le⟩ ψ
  have hl : T r ψ + δ*(ψ-π)^2 - δ*r < -(δ/2) - η := by
    have hv : F (r,ψ) ≤ F (b,π) := hm hw
    simp [F] at hv
    linarith
  have hr' : 1/2 < r := by
    by_contra! hn'
    nlinarith [mul_nonneg hd.le (sq_nonneg (ψ-π))]
  have ha : π-1 < ψ := by
    apply lt_of_le_of_ne hψ
    intro e
    rw [←e] at hl ht
    nlinarith [mul_pos hd (sub_pos.mpr hri.2)]
  have hz : ψ < π+1 := by
    apply lt_of_le_of_ne hψ'
    intro e
    rw [e] at hl ht
    nlinarith [mul_pos hd (sub_pos.mpr hri.2)]
  obtain ⟨htr,htψ,htψψ,eq⟩ := he.2.1 r hri ψ
  have hrad : deriv (fun t => T t ψ) r - δ ≤ 0 := by
    apply firstLeft (f:=fun t => F (t,ψ)) hr'
    · intro t hmem
      exact hm ⟨⟨hmem.1,hmem.2.trans hrb⟩,hψ,hψ'⟩
    · simpa using! (htr.hasDerivAt.add_const (δ*(ψ-π)^2)).sub ((hasDerivAt_id' r).const_mul δ)
  have hmin : IsLocalMin (fun t => F (r,t)) ψ := by
    have hmi : IsMinOn (fun t => F (r,t)) (Icc (π-1) (π+1)) ψ :=
      fun _ hmem => hm ⟨⟨hr,hrb⟩,hmem⟩
    exact hmi.isLocalMin (Icc_mem_nhds ha hz)
  have hdψ (t : ℝ) : HasDerivAt (fun y => F (r,y)) (deriv (T r) t + 2*δ*(t-π)) t := by
    apply ((((he.2.1 r hri t).2.1.hasDerivAt).add
      ((((hasDerivAt_id' t).sub_const π).pow 2).const_mul δ)).sub_const (δ*r)).congr_deriv
    ring
  have hq := hmin.hasDerivAt_eq_zero (hdψ ψ)
  have hq' : 0 ≤ deriv (deriv (T r)) ψ + 2*δ := by
    apply secondAtMin (g:=fun y => deriv (T r) y + 2*δ*(y-π)) hmin
      (Eventually.of_forall hdψ)
    simpa using! htψψ.hasDerivAt.add (((hasDerivAt_id' ψ).sub_const π).const_mul (2*δ))
  have hc : cos ψ ≤ 0 := cos_nonpos_of_pi_div_two_le_of_le (by linarith [pi_gt_three])
    (by linarith [pi_gt_three])
  have ha' : -δ ≤ cos ψ * deriv (fun t => T t ψ) r := by
    nlinarith [neg_one_le_cos ψ, mul_nonneg_of_nonpos_of_nonpos hc hrad]
  have hb' : -2*ε*δ ≤ ε * deriv (deriv (T r)) ψ := by nlinarith
  linarith [driftSign γ r ψ δ _ hg hr' hd ha hz hq,(abs_le.mp eq).2]

theorem gap {ε γ η : ℝ} (hε : 0 < ε) (hg : 0 < γ) (hη : η < 1/2)
    (h : ∃ u, approximates ε γ η u) : 1 / (2 * (1+2*ε)) ≤ 4*η := by
  obtain ⟨u,hu⟩ := h
  let δ := 1 / (2 * (1+2*ε))
  have hd : 0 < δ := by unfold δ; positivity
  have he : δ * (1+2*ε) = 1/2 := by unfold δ; field_simp
  have ht : Tendsto (fun b : ℝ => δ*(b-1/2) - η) (𝓝[<] (1:ℝ)) (𝓝 (δ*(1-1/2) - η)) :=
    ((continuous_const.mul (continuous_id.sub continuous_const)).sub continuous_const).continuousWithinAt
  obtain ⟨hu1,hu2⟩ := hu.2.2.2.2 π
  have hlow := le_of_tendsto_of_tendsto ht hu2 (by
    filter_upwards [Ioo_mem_nhdsLT (show (1/2:ℝ) < 1 by norm_num)] with b hb
    exact barrier hε hg hu hd (by linarith) b hb.1 hb.2)
  change δ ≤ 4*η
  linarith [(abs_le.mp hu1).2]

end OMA.Dirichlet403293

open OMA.Dirichlet403293
/-- The extra estimate quantifies why a uniform perturbation with small
    residual and small errors in both inequalities cannot work. -/
theorem OMA.Dirichlet403293.bound :
    (∀ ε γ : ℝ, 0 < ε → 0 < γ → ¬ ∃ u, approximates ε γ 0 u) ∧
    (∀ ε γ η : ℝ, 0 < ε → ε ≤ 1 → 0 < γ → 0 ≤ η →
      (∃ u, approximates ε γ η u) → 1/24 ≤ η) := by
  constructor
  · intro ε γ he hg hu
    have hh := gap he hg (by norm_num : (0:ℝ) < 1/2) hu
    have hp : 0 < 1 / (2 * (1+2*ε)) := by positivity
    linarith
  · intro ε γ η he he1 hg _ hu
    by_contra! hn
    have hh := gap he hg (by linarith : η < 1/2) hu
    have hl : 1/6 ≤ 1 / (2 * (1+2*ε)) := by
      rw [le_div_iff₀ (by positivity)]
      linarith
    linarith

theorem OMA.solution : type_of% @OMA.S_mo_403293.main := by
  exact OMA.Dirichlet403293.bound.1
