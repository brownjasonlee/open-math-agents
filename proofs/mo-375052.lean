import OMAStatements.S_mo_375052
import Mathlib

open OMA.S_mo_375052 Set
namespace DeepProof

variable {E : Type} [NormedAddCommGroup E]
    {m : ℕ} {L : AddSubgroup E} {r : ℝ}

theorem scissors {x v : E} (h : ‖x-v‖ ≤ ‖x‖) (hr : ‖x‖ ≤ r) : ‖v‖ ≤ 2*r := by
  have hv := norm_sub_le x (x-v)
  rw [sub_sub_cancel] at hv
  linarith

theorem isCell {x : E} (h : valid L r x) : cell L x := by
  intro v hv
  by_contra! hl
  exact hl.not_ge (h.2 v ⟨hv, scissors hl.le h.1⟩)

theorem nearest (hf : ∀ b, (nearby L b).Finite) (x : E) :
    ∃ v ∈ L, cell L (x-v) := by
  have hz : (0:E) ∈ nearby L ‖x‖ :=
    ⟨L.zero_mem, by rw [norm_zero]; positivity⟩
  obtain ⟨v,hv,h⟩ := (hf ‖x‖).isCompact.exists_isMinOn ⟨_,hz⟩
    (f := fun w => ‖x-w‖) (by fun_prop)
  have hx : ‖x-v‖ ≤ ‖x‖ := by simpa using h hz
  refine ⟨v,hv.1,fun l hl => ?_⟩
  rw [sub_sub]
  by_contra! ht
  exact ht.not_ge (h (show v+l ∈ nearby L ‖x‖ from
    ⟨L.add_mem hv.1 hl, scissors (ht.le.trans hx) le_rfl⟩))

theorem cellBound (hc : covers L r) {x : E} (hx : cell L x) : ‖x‖ ≤ r := by
  obtain ⟨l,hl,hu⟩ := hc x
  exact (hx l hl).trans hu

theorem topByShift (hf : ∀ b, (nearby L b).Finite) (x : E) :
    deepest L x ↔ ∃ v ∈ L, peak L (x-v) := by
  constructor
  · intro h
    obtain ⟨v,hv,hc⟩ := nearest hf x
    refine ⟨v,hv,hc,fun y hy => ?_⟩
    obtain ⟨u,hu,hh⟩ := h y
    exact (hy u hu).trans (hh v hv)
  · rintro ⟨v,hv,hc,hp⟩ y
    obtain ⟨u,hu,hh⟩ := nearest hf y
    refine ⟨u,hu,fun w hw => (hp _ hh).trans ?_⟩
    simpa only [sub_sub_sub_cancel_right] using hc (w-v) (L.sub_mem hw hv)

theorem finiteVertices (hf : ∀ b, (nearby L b).Finite) (r : ℝ) :
    (vertices L r).Finite := by
  let f : E → Set E := fun x => {x}
  apply Set.Finite.of_injOn (f := f) (t := cuts '' 𝒫 (nearby L r)) _ _ ((hf r).powerset.image cuts)
  · rintro x ⟨_,S,hS,hx⟩
    exact ⟨S,hS,hx⟩
  · intro x _ y _ h
    exact Set.singleton_injective h

variable [InnerProductSpace ℝ E]

theorem someTop [FiniteDimensional ℝ E] (hc : covers L r) :
    ∃ x, peak L x := by
  have hu : IsClosed {x | cell L x} := by
    simp only [cell, ofPred_forall]
    exact isClosed_iInter fun v => isClosed_iInter fun _ =>
      isClosed_le continuous_norm ((continuous_id.sub continuous_const).norm)
  have hs : {x | cell L x} ⊆ Metric.closedBall 0 r := by
    intro x hx
    simpa only [Metric.mem_closedBall, dist_zero_right] using cellBound hc (x:=x) hx
  have hn : (0:E) ∈ {x | cell L x} := fun v _ => by rw [norm_zero]; exact norm_nonneg _
  obtain ⟨x,hx,h⟩ := ((isCompact_closedBall 0 r).of_isClosed_subset hu hs).exists_isMaxOn
    ⟨0,hn⟩ continuous_norm.continuousOn
  exact ⟨x,hx,fun _ hy => h hy⟩

variable {T : Fin m → Fin m → ℝ} {D : AddSubgroup (Layers m E)}

theorem normRadius (T : Fin m → Fin m → ℝ) (r : ℝ) :
    (radius T r)^2 = ∑ i, (T i i * r)^2 := by
  exact Real.sq_sqrt (Finset.sum_nonneg fun _ _ => sq_nonneg _)

theorem normAssembly (T : Fin m → Fin m → ℝ) (h : Fin m → E) :
    ‖assemble T h‖^2 = ∑ i, (T i i * ‖h i‖)^2 := by
  rw [PiLp.norm_sq_eq_of_L2]
  apply Finset.sum_congr rfl
  intro i _
  simp only [assemble, WithLp.ofLp_toLp, norm_smul, Real.norm_eq_abs, mul_pow, sq_abs]

theorem tupleNorm {x : Layers m E} (hx : x ∈ tuples L T r) : ‖x‖ = radius T r := by
  obtain ⟨h,hh,rfl⟩ := hx
  have he : ‖assemble T h‖^2 = (radius T r)^2 := by
    rw [normAssembly, normRadius]
    exact Finset.sum_congr rfl fun i _ => by rw [(hh i).2]
  exact (sq_eq_sq₀ (norm_nonneg _) (Real.sqrt_nonneg _)).mp he

theorem decompose (hf : ∀ b, (nearby L b).Finite) (hd : ∀ i, 0 < T i i)
    (ht : ∀ i j, i < j → T i j = 0)
    (hm : ∀ j, ∀ l ∈ L, column T j l ∈ D) (x : Layers m E) :
    ∃ v ∈ D, ∃ h : Fin m → E, (∀ i, cell L (h i)) ∧ x-v = assemble T h := by
  have aux (n : ℕ) (hn : n ≤ m) :
      ∃ v ∈ D, ∀ i : Fin m, i.val < n →
        cell L ((T i i)⁻¹ • (x-v).ofLp i) := by
    induction n with
    | zero => exact ⟨0,D.zero_mem,fun i hi => by omega⟩
    | succ n ih =>
      obtain ⟨v,hv,h⟩ := ih (by omega)
      let j : Fin m := ⟨n,hn⟩
      obtain ⟨l,hl,hc⟩ := nearest hf ((T j j)⁻¹ • (x-v).ofLp j)
      refine ⟨v+column T j l, D.add_mem hv (hm _ _ hl), fun i hi => ?_⟩
      rw [← sub_sub, PiLp.sub_apply]
      by_cases hlt : i.val < n
      · have h0 : (column T j l).ofLp i = 0 := by
          simp only [column, WithLp.ofLp_toLp, ht i j hlt, zero_smul]
        rw [h0, sub_zero]
        exact h i hlt
      · have hji : i = j := Fin.ext (by dsimp [j]; omega)
        subst i
        rw [smul_sub]
        change cell L ((T j j)⁻¹ • (x-v).ofLp j - (T j j)⁻¹ • T j j • l)
        rwa [inv_smul_smul₀ (hd j).ne']
  obtain ⟨v,hv,h⟩ := aux m le_rfl
  refine ⟨v,hv,fun i => (T i i)⁻¹ • (x-v).ofLp i,fun i => h i i.isLt,?_⟩
  ext i
  exact (smul_inv_smul₀ (hd i).ne' ((x-v).ofLp i)).symm

theorem assembleBound (hc : covers L r) (hd : ∀ i, 0 < T i i)
    (h : Fin m → E) (hh : ∀ i, cell L (h i)) :
    ‖assemble T h‖ ≤ radius T r ∧
      (radius T r ≤ ‖assemble T h‖ → assemble T h ∈ tuples L T r) := by
  have hb (i) := cellBound hc (hh i)
  have he : ∀ i ∈ Finset.univ, (T i i * ‖h i‖)^2 ≤ (T i i * r)^2 := by
    intro i _
    have := hd i
    gcongr
    exact hb i
  have hq : ‖assemble T h‖^2 ≤ (radius T r)^2 := by
    rw [normAssembly, normRadius]
    exact Finset.sum_le_sum he
  have hle := (sq_le_sq₀ (norm_nonneg _) (Real.sqrt_nonneg _)).mp hq
  refine ⟨hle,fun hg => ⟨h, ?_, rfl⟩⟩
  intro i
  refine ⟨hh i, ?_⟩
  have hq' := congrArg (fun b : ℝ => b^2) (le_antisymm hle hg)
  change ‖assemble T h‖^2 = (radius T r)^2 at hq'
  rw [normAssembly, normRadius] at hq'
  have h0 : 0 ≤ r := (norm_nonneg _).trans (hb i)
  have h1 := hd i
  exact mul_left_cancel₀ h1.ne' ((sq_eq_sq₀ (by positivity) (by positivity)).mp
    ((Finset.sum_eq_sum_iff_of_le he).mp hq' i (Finset.mem_univ i)))

theorem shiftBound (hf : ∀ b, (nearby L b).Finite) (hc : covers L r)
    (hd : ∀ i, 0 < T i i) (ht : ∀ i j, i < j → T i j = 0)
    (hm : ∀ j, ∀ l ∈ L, column T j l ∈ D) (x : Layers m E) :
    ∃ v ∈ D, ‖x-v‖ ≤ radius T r ∧ (radius T r ≤ ‖x-v‖ → x-v ∈ tuples L T r) := by
  obtain ⟨v,hv,h,hh,hx⟩ := decompose hf hd ht hm x
  refine ⟨v,hv,?_⟩
  rw [hx]
  exact assembleBound hc hd h hh

theorem sharpIff (hf : ∀ b, (nearby L b).Finite) (hc : covers L r)
    (hd : ∀ i, 0 < T i i) (ht : ∀ i j, i < j → T i j = 0)
    (hm : ∀ j, ∀ l ∈ L, column T j l ∈ D) :
    (∃ x, cell D x ∧ ‖x‖ = radius T r) ↔
      ∃ y ∈ tuples L T r, valid D (radius T r) y := by
  constructor
  · rintro ⟨x,hx,he⟩
    obtain ⟨v,hv,hb,htup⟩ := shiftBound hf hc hd ht hm x
    refine ⟨x-v,htup (he.ge.trans (hx v hv)),hb,fun w hw => ?_⟩
    rw [sub_sub]
    exact hb.trans (he.ge.trans (hx _ (D.add_mem hv hw.1)))
  · rintro ⟨y,hy,hv⟩
    exact ⟨y,isCell hv,tupleNorm hy⟩

theorem sharpShift (hf : ∀ b, (nearby L b).Finite) (hc : covers L r)
    (hd : ∀ i, 0 < T i i) (ht : ∀ i j, i < j → T i j = 0)
    (hm : ∀ j, ∀ l ∈ L, column T j l ∈ D)
    (hs : ∃ x, cell D x ∧ ‖x‖ = radius T r) (x : Layers m E) :
    deepest D x ↔ ∃ v ∈ D, x-v ∈ tuples L T r ∧ valid D (radius T r) (x-v) := by
  constructor
  · intro hx
    obtain ⟨y,hy,he⟩ := hs
    obtain ⟨u,hu,hdp⟩ := hx y
    have hmin (v) (hv : v ∈ D) : radius T r ≤ ‖x-v‖ :=
      he.ge.trans ((hy _ hu).trans (hdp v hv))
    obtain ⟨v,hv,hb,htup⟩ := shiftBound hf hc hd ht hm x
    refine ⟨v,hv,htup (hmin v hv),hb,fun w hw => ?_⟩
    rw [sub_sub]
    exact hb.trans (hmin _ (D.add_mem hv hw.1))
  · rintro ⟨v,hv,htup,hvld⟩ y
    obtain ⟨u,hu,hb,_⟩ := shiftBound hf hc hd ht hm y
    refine ⟨u,hu,fun w hw => hb.trans ((tupleNorm htup).ge.trans ?_)⟩
    simpa only [sub_sub_sub_cancel_right] using isCell hvld (w-v) (D.sub_mem hw hv)

end DeepProof


open OMA.S_mo_375052
open Filter Topology
namespace DeepProof
variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- A farthest point of the cell is determined by its tight nearby bisectors. -/
theorem peak_vertex (L : AddSubgroup E) (hf : ∀ r, (nearby L r).Finite)
    (r : ℝ) (hc : covers L r) (x : E) (hx : peak L x) : x ∈ vertices L r := by
  obtain ⟨l,hl,hlr⟩ := hc x
  have hxr : ‖x‖ ≤ r := (hx.1 l hl).trans hlr
  let S : Set E := {v | v ∈ L ∧ ‖x‖ = ‖x - v‖}
  have hS : S ⊆ nearby L r := by
    rintro v ⟨hv,he⟩
    refine ⟨hv, ?_⟩
    have h := norm_le_norm_sub_add v x
    rw [norm_sub_rev] at h
    linarith
  refine ⟨⟨hxr, fun v hv => hx.1 v hv.1⟩, S, hS, Set.eq_singleton_iff_unique_mem.mpr
    ⟨fun v hv => hv.2, ?_⟩⟩
  intro z hz
  by_contra hzx
  let d := z - x
  let p : ℝ → E := fun t => x + t • d
  have hp : Continuous p := by unfold p; fun_prop
  have hp0 : p 0 = x := by simp [p]
  have hnear : ∀ᶠ t in 𝓝 (0:ℝ), ∀ v ∈ nearby L (r+1), ‖p t‖ ≤ ‖p t - v‖ := by
    rw [(hf (r+1)).eventually_all]
    intro v hv
    rcases (hx.1 v hv.1).eq_or_lt with he|hlt
    · have hez : ‖z‖ = ‖z - v‖ := hz v ⟨hv.1,he⟩
      have h₁ : 2 * inner ℝ x v = ‖v‖ ^ 2 := by
        linarith [norm_sub_sq_real x v, congrArg (fun s : ℝ => s^2) he]
      have h₂ : 2 * inner ℝ z v = ‖v‖ ^ 2 := by
        linarith [norm_sub_sq_real z v, congrArg (fun s : ℝ => s^2) hez]
      have hd : inner ℝ d v = 0 := by rw [show d=z-x from rfl, inner_sub_left]; linarith
      refine Eventually.of_forall fun t => le_of_sq_le_sq ?_ (norm_nonneg _)
      rw [norm_sub_sq_real, show p t = x + t • d from rfl, inner_add_left, real_inner_smul_left, hd]
      linarith
    · have h := hp.norm.continuousAt.eventually_lt
        (hp.sub continuous_const).norm.continuousAt (show ‖p 0‖ < ‖p 0-v‖ by simpa [hp0] using hlt)
      exact h.mono fun _ ht => ht.le
  have hsmall : ∀ᶠ t in 𝓝 (0:ℝ), ‖p t‖ < r+1 :=
    hp.norm.continuousAt.eventually_lt continuousAt_const (by rw [hp0]; linarith)
  have hcell : ∀ᶠ t in 𝓝 (0:ℝ), cell L (p t) := by
    filter_upwards [hnear,hsmall] with t ht hr
    intro v hv
    by_cases hs : ‖v‖ ≤ 2*(r+1)
    · exact ht v ⟨hv,hs⟩
    · have hb := norm_le_norm_sub_add v (p t)
      rw [norm_sub_rev] at hb
      linarith
  have hm : Tendsto (fun t : ℝ => -t) (𝓝 0) (𝓝 0) := by
    simpa using (continuous_neg.continuousAt (x := (0:ℝ))).tendsto
  have hboth : ∀ᶠ t in 𝓝[≠] (0:ℝ), t ≠ 0 ∧ cell L (p t) ∧ cell L (p (-t)) :=
    (show ∀ᶠ t in 𝓝[≠] (0:ℝ), t ≠ 0 from self_mem_nhdsWithin).and
      ((hcell.and (hm.eventually hcell)).filter_mono nhdsWithin_le_nhds)
  obtain ⟨t,ht,ha,hb⟩ := hboth.exists
  have hplus := pow_le_pow_left₀ (norm_nonneg _) (hx.2 _ ha) 2
  have hminus := pow_le_pow_left₀ (norm_nonneg _) (hx.2 _ hb) 2
  change ‖x + t • d‖ ^ 2 ≤ _ at hplus
  change ‖x + (-t) • d‖ ^ 2 ≤ _ at hminus
  rw [neg_smul, ←sub_eq_add_neg] at hminus
  have hn : 0 < ‖t • d‖ ^ 2 := by
    exact sq_pos_of_pos (norm_pos_iff.mpr (smul_ne_zero ht (sub_ne_zero.mpr hzx)))
  linarith [parallelogram_law_with_norm ℝ x (t • d)]

end DeepProof

namespace DeepProof
variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {m : ℕ} {L : AddSubgroup E} {T : Fin m → Fin m → ℝ}
    {D : AddSubgroup (Layers m E)} {r : ℝ}

theorem finiteTuples (hf : ∀ b, (nearby L b).Finite) (hc : covers L r)
    (T : Fin m → Fin m → ℝ) : (tuples L T r).Finite := by
  have hh : {h | cell L h ∧ ‖h‖ = r}.Finite := by
    apply (finiteVertices hf r).subset
    rintro h ⟨hh,he⟩
    exact peak_vertex L hf r hc h ⟨hh,fun y hy => (cellBound hc hy).trans he.ge⟩
  exact (Set.Finite.pi' (t := fun _ : Fin m => {h | cell L h ∧ ‖h‖ = r})
    (fun _ => hh)).image (assemble T)

theorem inPool (hf : ∀ b, (nearby D b).Finite) (hc : covers D (radius T r))
    (x : Layers m E) (hx : peak D x) : x ∈ pool L T r D := by
  refine ⟨peak_vertex D hf _ hc x hx,fun y hy => ?_⟩
  obtain ⟨v,hv,hk⟩ := nearest hf y
  have hn : ‖y-v‖ ≤ ‖x‖ := hx.2 _ hk
  have he := tupleNorm hy
  exact ⟨v, ⟨hv, scissors (hn.trans ((cellBound hc hx.1).trans he.ge)) he.le⟩, hn⟩

theorem highest [FiniteDimensional ℝ E] (hf : ∀ b, (nearby D b).Finite) (hc : covers D (radius T r))
    (x : Layers m E) :
    peak D x ↔ x ∈ pool L T r D ∧ ∀ y ∈ pool L T r D, ‖y‖ ≤ ‖x‖ := by
  constructor
  · intro h
    exact ⟨inPool hf hc x h,fun y hy => h.2 y (isCell hy.1.1)⟩
  · rintro ⟨hx,h⟩
    obtain ⟨z,hz⟩ := someTop hc
    exact ⟨isCell hx.1.1,fun y hy => (hz.2 _ hy).trans (h _ (inPool hf hc _ hz))⟩

end DeepProof

open DeepProof
theorem OMA.solution : type_of% @OMA.S_mo_375052.main := by
  intro E _ _ _ m L T r D hf hg hc h0 hd ht hm
  have hb : covers D (radius T r) := by
    intro x
    obtain ⟨v,hv,h,_⟩ := shiftBound hf hc hd ht hm x
    exact ⟨v,hv,h⟩
  obtain ⟨h,hh⟩ := h0
  have htup : (tuples L T r).Nonempty :=
    ⟨_,fun _ => h,fun _ => hh,rfl⟩
  refine ⟨hb,htup,finiteTuples hf hc T,finiteVertices hg _,?_,?_,
    sharpIff hf hc hd ht hm,sharpShift hf hc hd ht hm⟩
  · obtain ⟨x,hx⟩ := someTop hb
    exact ⟨x,inPool hg hb _ hx⟩
  · intro x
    rw [topByShift hg x]
    simp_rw [highest (L := L) hg hb]

