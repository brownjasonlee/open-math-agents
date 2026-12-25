import OMAStatements.S_perfect_partition_derangements_reduced_latin_squares_every_n
open OMA.S_perfect_partition_derangements_reduced_latin_squares_every_n
open Finset Equiv
namespace DerangementPartition

variable {n : ℕ}

private theorem cf_derange {σ : Perm (Fin n)} :
    σ ∈ D n ↔ ∀ i, σ i ≠ i := by
  unfold D
  rw [Set.mem_toFinset]
  rfl

private theorem cf_eval (g σ : Perm (Fin n)) (i : Fin n) :
    g.permCongr σ (g i) = g (σ i) := by
  simp only [permCongr_apply, Equiv.symm_apply_apply]

private theorem cf_rotation {m : ℕ} (hm : 2 ≤ m) (i : Fin m) :
    finRotate m i ≠ i := by
  cases m with
  | zero => omega
  | succ m =>
    intro h
    have ht := congrArg Fin.val h
    rw [finRotate_apply, Fin.val_add_one] at ht
    split at ht
    · rename_i hi
      subst i
      rw [Fin.val_last] at ht
      omega
    · omega

/-- Fill the fixed points with one cycle, leaving the action on the support unchanged. -/
private theorem commuting_row (g : Perm (Fin n)) (h : 2 ≤ g.supportᶜ.card) :
    ∃ σ ∈ D n, g.permCongr σ = σ := by
  let F := g.supportᶜ
  let f : Fin F.card ≃ ↥F := (Fintype.equivFinOfCardEq (Fintype.card_coe F)).symm
  let t := (finRotate F.card).extendDomain f
  have hf : ∀ i, i ∈ F ↔ g i = i := fun i =>
    mem_compl.trans Equiv.Perm.notMem_support
  have hin : ∀ i ∈ F, t i ∈ F := by
    intro i hi
    unfold t
    rw [Perm.extendDomain_apply_subtype _ _ hi]
    exact (f _).property
  have hout : ∀ i ∉ F, t i = i := by
    intro i hi
    exact Perm.extendDomain_apply_not_subtype _ f hi
  have hgi (i : Fin n) (hi : i ∉ F) : g i ∉ F :=
    fun hh => hi ((hf i).mpr (g.injective ((hf _).mp hh)))
  refine ⟨t * g, cf_derange.mpr ?_, ?_⟩
  · intro i
    rw [Perm.mul_apply]
    by_cases hi : i ∈ F
    · rw [(hf i).mp hi]
      unfold t
      rw [Perm.extendDomain_apply_subtype _ _ hi]
      intro he
      have he' : f (finRotate F.card (f.symm ⟨i,hi⟩)) = (⟨i,hi⟩ : ↥F) :=
        Subtype.ext he
      apply cf_rotation h (f.symm ⟨i,hi⟩)
      apply f.injective
      exact he'.trans (f.apply_symm_apply _).symm
    · rw [hout _ (hgi i hi)]
      exact fun he => hi ((hf i).mpr he)
  · apply Perm.ext
    intro j
    obtain ⟨i, rfl⟩ := g.surjective j
    rw [cf_eval, Perm.mul_apply, Perm.mul_apply]
    by_cases hi : i ∈ F
    · rw [(hf i).mp hi, (hf i).mp hi]
      exact (hf _).mp (hin _ hi)
    · rw [hout _ (hgi _ hi), hout _ (hgi _ (hgi _ hi))]

/-- A stable perfect set identifies at most as many other fixed vertices as
other moved vertices, by following their unique rows at one moved vertex. -/
private theorem support_of_stable_set (g : Perm (Fin n)) (a : Fin n) (ha : a ∈ g.support)
    (i : Fin n) (hi : i ∈ g.supportᶜ) (P : Finset (Perm (Fin n))) (hp : IsPerfectSet n P)
    (hs : P.map g.permCongr.toEmbedding = P) :
    g.supportᶜ.card ≤ g.support.card := by
  let F := g.supportᶜ.erase i
  have hfix : g i = i := Perm.notMem_support.mp (mem_compl.mp hi)
  have unique (j : ↥F) : ∃! σ, σ ∈ P ∧ σ i = j.val :=
    hp.2.2 i j.val (mem_erase.mp j.property).1.symm
  let σ (j : ↥F) := (unique j).choose
  have hj (j : ↥F) : σ j ∈ P ∧ σ j i = j.val := (unique j).choose_spec.1
  have stable (j : ↥F) : g.permCongr (σ j) = σ j := by
    refine (unique j).unique ⟨?_,?_⟩ (hj j)
    · have hm := mem_map_of_mem g.permCongr.toEmbedding (hj j).1
      rw [hs] at hm
      exact hm
    · have he := cf_eval g (σ j) i
      rw [hfix, (hj j).2] at he
      exact he.trans (Perm.notMem_support.mp (mem_compl.mp (mem_erase.mp j.property).2))
  have image (j : ↥F) : σ j a ∈ g.support.erase a := by
    refine mem_erase.mpr ⟨cf_derange.mp (hp.1 (hj j).1) a, Perm.mem_support.mpr ?_⟩
    intro he
    have he' := cf_eval g (σ j) a
    rw [stable j, he] at he'
    exact Perm.mem_support.mp ha ((σ j).injective he')
  let f : ↥F → ↥(g.support.erase a) := fun j => ⟨σ j a, image j⟩
  have hf : Function.Injective f := by
    intro j k h
    have he : σ j a = σ k a := congrArg Subtype.val h
    have hrow := (hp.2.2 a (σ j a) (mem_erase.mp (image j)).1.symm).unique
      ⟨(hj j).1, rfl⟩ ⟨(hj k).1, he.symm⟩
    exact Subtype.ext ((hj j).2.symm.trans ((congrArg (fun v : Perm (Fin n) => v i) hrow).trans
      (hj k).2))
  have h := Fintype.card_le_of_injective f hf
  unfold F at h
  rw [Fintype.card_coe, Fintype.card_coe, card_erase_of_mem hi,
    card_erase_of_mem ha] at h
  have hh := card_pos.mpr ⟨a, ha⟩
  omega

/-- A nonidentity symmetry of a perfect partition must move at least half the vertices. -/
theorem support_bound (Q : Finpartition (D n)) (hQ : ∀ P ∈ Q.parts, IsPerfectSet n P)
    (g : Perm (Fin n)) (hne : g ≠ 1)
    (hinv : ∀ P ∈ Q.parts, P.map g.permCongr.toEmbedding ∈ Q.parts) :
    n ≤ 2 * g.support.card := by
  by_contra hn
  have hne' : g.support ≠ ∅ := mt Perm.support_eq_empty_iff.mp hne
  obtain ⟨a, ha⟩ := nonempty_iff_ne_empty.mpr hne'
  have hpos := card_pos.mpr ⟨a, ha⟩
  have hcard : g.supportᶜ.card = n - g.support.card := by
    rw [card_compl, Fintype.card_fin]
  obtain ⟨i,hi⟩ := card_pos.mp (show 0 < g.supportᶜ.card by omega)
  obtain ⟨σ,hσ,hg⟩ := commuting_row g (by omega)
  obtain ⟨P,⟨hp,hr⟩,_⟩ := Q.existsUnique_mem hσ
  have hm : σ ∈ P.map g.permCongr.toEmbedding :=
    mem_map.mpr ⟨σ,hr,hg⟩
  have hs := Q.eq_of_mem_parts (hinv P hp) hp hm hr
  have := support_of_stable_set g a ha i hi P (hQ P hp) hs
  omega

private theorem valid_conjugate (g σ : Perm (Fin n)) :
    g.permCongr σ ∈ D n ↔ σ ∈ D n := by
  rw [cf_derange, cf_derange]
  constructor
  · intro hs i he
    apply hs (g i)
    rw [cf_eval, he]
  · intro hs j
    obtain ⟨i, rfl⟩ := g.surjective j
    rw [cf_eval]
    exact fun h => hs i (g.injective h)

private theorem mapped_mem (g σ : Perm (Fin n)) (P : Finset (Perm (Fin n))) :
    g.permCongr σ ∈ P.map g.permCongr.toEmbedding ↔ σ ∈ P := by
  refine ⟨?_, mem_map_of_mem g.permCongr.toEmbedding⟩
  intro h
  obtain ⟨τ,hτ,he⟩ := mem_map.mp h
  exact g.permCongr.injective he ▸ hτ

private theorem valid_maps (g : Perm (Fin n)) (P : Finset (Perm (Fin n)))
    (hp : IsPerfectSet n P) : IsPerfectSet n (P.map g.permCongr.toEmbedding) := by
  refine ⟨?_,by rw [card_map, hp.2.1],?_⟩
  · intro σ hσ
    obtain ⟨τ,hτ,rfl⟩ := mem_map.mp hσ
    exact (valid_conjugate g τ).mpr (hp.1 hτ)
  · intro i j hij
    obtain ⟨u, rfl⟩ := g.surjective i
    obtain ⟨v, rfl⟩ := g.surjective j
    obtain ⟨σ,⟨hσ,hs⟩,hun⟩ := hp.2.2 u v (fun h => hij (congrArg g h))
    refine ⟨g.permCongr σ,⟨(mapped_mem g σ P).mpr hσ, by rw [cf_eval, hs]⟩,?_⟩
    rintro τ ⟨hτ,ht⟩
    obtain ⟨w, rfl⟩ := g.permCongr.surjective τ
    rw [cf_eval] at ht
    exact congrArg g.permCongr (hun w ⟨(mapped_mem g w P).mp hτ, g.injective ht⟩)

/-- Transport all blocks along the same relabeling. -/
theorem transport (Q : Finpartition (D n)) (hQ : ∀ P ∈ Q.parts, IsPerfectSet n P)
    (g : Perm (Fin n)) :
    ∃ R : Finpartition (D n), (∀ P ∈ R.parts, IsPerfectSet n P) ∧
        ∀ P ∈ Q.parts, P.map g.permCongr.toEmbedding ∈ R.parts := by
  let T := Q.parts.image (fun P => P.map g.permCongr.toEmbedding)
  have hv (A) (ha : A ∈ T) : IsPerfectSet n A := by
    obtain ⟨P,hp,rfl⟩ := mem_image.mp ha
    exact valid_maps g P (hQ P hp)
  have hu (τ) (ht : τ ∈ D n) : ∃! A, A ∈ T ∧ τ ∈ A := by
    obtain ⟨σ, rfl⟩ := g.permCongr.surjective τ
    obtain ⟨P,⟨hp,hs⟩,hun⟩ := Q.existsUnique_mem ((valid_conjugate g σ).mp ht)
    refine ⟨P.map g.permCongr.toEmbedding,⟨mem_image_of_mem _ hp,
      (mapped_mem g σ P).mpr hs⟩,?_⟩
    rintro A ⟨ha,h⟩
    obtain ⟨B,hb,rfl⟩ := mem_image.mp ha
    exact congrArg (fun E : Finset (Perm (Fin n)) => E.map g.permCongr.toEmbedding)
      (hun B ⟨hb,(mapped_mem g σ B).mp h⟩)
  have hn : ∅ ∉ T := by
    intro h
    obtain ⟨P,hp,he⟩ := mem_image.mp h
    obtain ⟨σ,hσ⟩ := Q.nonempty_of_mem_parts hp
    have hm := (mapped_mem g σ P).mpr hσ
    rw [he] at hm
    exact notMem_empty _ hm
  exact ⟨Finpartition.ofExistsUnique T (fun P h => (hv P h).1) hu hn, hv,
    fun P h => mem_image_of_mem _ h⟩

/-- In orders at least five every perfect partition has a distinct relabeling.
Together with existence this implies the second clause of Conjecture 5.1. -/
theorem multiplicity (hn : 5 ≤ n) (Q : Finpartition (D n))
    (hQ : ∀ P ∈ Q.parts, IsPerfectSet n P) :
    ∃ R : Finpartition (D n), (∀ P ∈ R.parts, IsPerfectSet n P) ∧ R ≠ Q := by
  let x : Fin n := ⟨0,by omega⟩
  let y : Fin n := ⟨1,by omega⟩
  have hxy : x ≠ y := by
    intro h
    exact Nat.zero_ne_one (congrArg Fin.val h)
  let g := Equiv.swap x y
  obtain ⟨R,hR,ht⟩ := transport Q hQ g
  refine ⟨R,hR,?_⟩
  rintro rfl
  have hg : g ≠ 1 := by
    intro h
    have he : g x = x := by rw [h]; rfl
    exact hxy (he.symm.trans (Equiv.swap_apply_left x y))
  have hsize : g.support.card = 2 := by rw [Perm.support_swap hxy, card_pair hxy]
  have := support_bound _ hQ g hg ht
  omega
end DerangementPartition
