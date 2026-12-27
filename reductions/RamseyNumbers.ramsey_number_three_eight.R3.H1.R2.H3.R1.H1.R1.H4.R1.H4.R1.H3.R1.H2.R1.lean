import OMAReductions.R_RamseyNumbers_ramsey_number_three_eight_R3_H1_R2_H3_R1_H1_R1_H4_R1_H4_R1_H3_R1
import Mathlib.Combinatorics.SimpleGraph.Clique

/-
The universal label supplies one additional independent vertex for every
independent subfamily of proper labels. Project to the proper labels only,
giving a six-element cap alongside Hall's bound. Test first for either triple
036 or 126, then for 023 or 123 if both were absent, or for 245 or 345
otherwise. These sets are invariant under reflection of the 3-path
2,0,1,3 and interchange of 4 and 5. Each alternative admits a separate
resolution certificate with this fixed symmetry group.
The independent-set projection adapts @Tina-Sprant's proof in #385671.
-/

open Finset SimpleGraph
namespace OMA.R_RamseyNumbers_ramsey_number_three_eight_R3_H1_R2_H3_R1_H1_R1_H4_R1_H4_R1_H3_R1_H2_R1

def H1 : Prop :=
  ∀ (F : Finset (Finset (Fin 7))) (E : Finset (Fin 7) → Finset (Fin 7) → Prop),
    let P : Finset (Finset (Fin 7)) := {{0,1},{0,2},{1,3},{4,5}}
    let B := (univ.image (fun a : Fin 7 => ({a} : Finset (Fin 7)))) ∪ P
    B ⊆ F →
    (∀ t ∈ F, t ∈ B ∨ t.card = 3 ∧ (P.filter (fun p => p ⊆ t)).card ≤ 1) →
    (∀ a : Fin 7, (F.filter (fun t => a ∈ t)).card = 6) →
    (∀ x y, E x y → E y x) →
    (∀ x y z, E x y → E x z → E y z → False) →
    (∀ x y, E x y → Disjoint x y) →
    (∀ I ⊆ F, (∀ x ∈ I, ∀ y ∈ I, x ≠ y → ¬ E x y) →
      I.card ≤ (I.biUnion id).card ∧ I.card ≤ 6) →
    Disjoint F {{0,3,6},{1,2,6}} →
    Disjoint F {{0,2,3},{1,2,3}} → False

def H2 : Prop :=
  ∀ (F : Finset (Finset (Fin 7))) (E : Finset (Fin 7) → Finset (Fin 7) → Prop),
    let P : Finset (Finset (Fin 7)) := {{0,1},{0,2},{1,3},{4,5}}
    let B := (univ.image (fun a : Fin 7 => ({a} : Finset (Fin 7)))) ∪ P
    B ⊆ F →
    (∀ t ∈ F, t ∈ B ∨ t.card = 3 ∧ (P.filter (fun p => p ⊆ t)).card ≤ 1) →
    (∀ a : Fin 7, (F.filter (fun t => a ∈ t)).card = 6) →
    (∀ x y, E x y → E y x) →
    (∀ x y z, E x y → E x z → E y z → False) →
    (∀ x y, E x y → Disjoint x y) →
    (∀ I ⊆ F, (∀ x ∈ I, ∀ y ∈ I, x ≠ y → ¬ E x y) →
      I.card ≤ (I.biUnion id).card ∧ I.card ≤ 6) →
    Disjoint F {{0,3,6},{1,2,6}} →
    ¬ Disjoint F {{0,2,3},{1,2,3}} → False

def H3 : Prop :=
  ∀ (F : Finset (Finset (Fin 7))) (E : Finset (Fin 7) → Finset (Fin 7) → Prop),
    let P : Finset (Finset (Fin 7)) := {{0,1},{0,2},{1,3},{4,5}}
    let B := (univ.image (fun a : Fin 7 => ({a} : Finset (Fin 7)))) ∪ P
    B ⊆ F →
    (∀ t ∈ F, t ∈ B ∨ t.card = 3 ∧ (P.filter (fun p => p ⊆ t)).card ≤ 1) →
    (∀ a : Fin 7, (F.filter (fun t => a ∈ t)).card = 6) →
    (∀ x y, E x y → E y x) →
    (∀ x y z, E x y → E x z → E y z → False) →
    (∀ x y, E x y → Disjoint x y) →
    (∀ I ⊆ F, (∀ x ∈ I, ∀ y ∈ I, x ≠ y → ¬ E x y) →
      I.card ≤ (I.biUnion id).card ∧ I.card ≤ 6) →
    ¬ Disjoint F {{0,3,6},{1,2,6}} →
    Disjoint F {{2,4,5},{3,4,5}} → False

def H4 : Prop :=
  ∀ (F : Finset (Finset (Fin 7))) (E : Finset (Fin 7) → Finset (Fin 7) → Prop),
    let P : Finset (Finset (Fin 7)) := {{0,1},{0,2},{1,3},{4,5}}
    let B := (univ.image (fun a : Fin 7 => ({a} : Finset (Fin 7)))) ∪ P
    B ⊆ F →
    (∀ t ∈ F, t ∈ B ∨ t.card = 3 ∧ (P.filter (fun p => p ⊆ t)).card ≤ 1) →
    (∀ a : Fin 7, (F.filter (fun t => a ∈ t)).card = 6) →
    (∀ x y, E x y → E y x) →
    (∀ x y z, E x y → E x z → E y z → False) →
    (∀ x y, E x y → Disjoint x y) →
    (∀ I ⊆ F, (∀ x ∈ I, ∀ y ∈ I, x ≠ y → ¬ E x y) →
      I.card ≤ (I.biUnion id).card ∧ I.card ≤ 6) →
    ¬ Disjoint F {{0,3,6},{1,2,6}} →
    ¬ Disjoint F {{2,4,5},{3,4,5}} → False

theorem main : H1 → H2 → H3 → H4 → OMA.R_RamseyNumbers_ramsey_number_three_eight_R3_H1_R2_H3_R1_H1_R1_H4_R1_H4_R1_H3_R1.H2 := by
  classical
  intro h1 h2 h3 h4 T
  dsimp only
  intro _card hsize hpoint hpair hw
  obtain ⟨G,L,tri,disj,hall,hits⟩ := hw
  let P : Finset (Finset (Fin 7)) := {{0,1},{0,2},{1,3},{4,5}}
  let B := (univ.image (fun a : Fin 7 => ({a} : Finset (Fin 7)))) ∪ P
  let F := B ∪ T
  have hb : B ⊆ F := subset_union_left
  have bm : ∀ u ∈ B, u.card < 3 := by decide +kernel
  have valid : ∀ t ∈ F, t ∈ B ∨ t.card = 3 ∧ (P.filter (fun p => p ⊆ t)).card ≤ 1 := by
    intro t ht
    rcases mem_union.mp ht with h | h
    · exact Or.inl h
    · exact Or.inr ⟨hsize t h, hpair t h⟩
  have bc : ∀ a : Fin 7, (B.filter (fun t => a ∈ t)).card =
      1 + (P.filter (fun p => a ∈ p)).card := by decide +kernel
  have hc : ∀ a : Fin 7, (F.filter (fun t => a ∈ t)).card = 6 := by
    intro a
    have hd : Disjoint (B.filter (fun t => a ∈ t)) (T.filter (fun t => a ∈ t)) := by
      refine disjoint_left.mpr ?_
      intro t h h'
      exact (ne_of_lt (bm _ (mem_filter.mp h).1)) (hsize _ (mem_filter.mp h').1)
    change ((B ∪ T).filter (fun t => a ∈ t)).card = 6
    rw [filter_union,card_union_of_disjoint hd,bc,add_assoc]
    exact congrArg (1 + ·) (hpoint a)
  obtain ⟨z,hz⟩ := hits _ (mem_insert_self _ _)
  have rep : ∀ i : Finset (Fin 7), ∃ v, i ∈ F → L v = i := by
    intro i
    by_cases hi : i ∈ F
    · obtain ⟨v,hv⟩ := hits _ (mem_insert_of_mem hi)
      exact ⟨v,fun _ => hv⟩
    · exact ⟨z,fun h => (hi h).elim⟩
  let f := fun i => Classical.choose (rep i)
  have hf : ∀ i ∈ F, L (f i) = i := fun i => Classical.choose_spec (rep i)
  let E := fun i j => i ∈ F ∧ j ∈ F ∧ G.Adj (f i) (f j)
  have hs : ∀ i j, E i j → E j i := fun _ _ h => ⟨h.2.1,h.1,h.2.2.symm⟩
  have htri : ∀ i j k, E i j → E i k → E j k → False := by
    intro i j k hij hik hjk
    exact tri _ (is3Clique_iff.mpr ⟨_,_,_,hij.2.2,hik.2.2,hjk.2.2,rfl⟩)
  have hdis : ∀ i j, E i j → Disjoint i j := by
    intro i j hij
    have hd := disj _ _ hij.2.2
    rwa [hf i hij.1,hf j hij.2.1] at hd

  have hc' : ∀ I ⊆ F, (∀ i ∈ I, ∀ j ∈ I, i ≠ j → ¬ E i j) →
      I.card ≤ (I.biUnion id).card ∧ I.card ≤ 6 := by
    intro I hI hind
    let J := I.image f
    have jeq : J.card = I.card := by
      refine card_image_of_injOn ?_
      intro i hi j hj h
      have eq : L (f i) = L (f j) := congrArg L h
      rwa [hf i (hI hi),hf j (hI hj)] at eq
    have jc : Gᶜ.IsClique J := by
      intro a ha b hb' hab
      obtain ⟨i,hi,rfl⟩ := mem_image.mp ha
      obtain ⟨j,hj,rfl⟩ := mem_image.mp hb'
      exact ⟨hab,fun h => hind i hi j hj (fun e => hab (congrArg f e)) ⟨hI hi,hI hj,h⟩⟩
    have javoid : ∀ y ∈ J, y ≠ z ∧ ¬ G.Adj z y := by
      intro y hy
      obtain ⟨i,hi,rfl⟩ := mem_image.mp hy
      have hv : i.card < 7 := by
        rcases valid _ (hI hi) with h | h
        · exact (bm i h).trans (by decide)
        · rw [h.1]; decide
      constructor
      · intro eq
        have he := hf i (hI hi)
        rw [eq,hz] at he
        rw [← he,card_univ,Fintype.card_fin] at hv
        omega
      · intro h
        have hd := disj _ _ h
        rw [hz,hf i (hI hi)] at hd
        have hn : i.Nonempty := by
          rcases valid _ (hI hi) with h | h
          · exact (show ∀ x ∈ B, x.Nonempty by decide +kernel) _ h
          · exact card_pos.mp (by rw [h.1];decide)
        obtain ⟨a,ha⟩ := hn
        exact disjoint_left.mp hd (mem_univ _) ha
    have jc' : Gᶜ.IsClique (↑(insert z J) : Set (Fin 21)) := by
      intro a ha b hb' hab
      rcases mem_insert.mp ha with rfl | h1' <;> rcases mem_insert.mp hb' with rfl | h2'
      · exact (hab rfl).elim
      · exact ⟨hab,(javoid b h2').2⟩
      · exact ⟨hab,fun h => (javoid a h1').2 h.symm⟩
      · exact jc h1' h2' hab
    have h7 := hall (insert z J) jc'
    rw [card_insert_of_notMem (fun h => (javoid z h).1 rfl),jeq] at h7
    have hmax : ((insert z J).biUnion L).card ≤ 7 :=
      (card_le_univ _).trans_eq (Fintype.card_fin 7)
    have hJ : J.biUnion L ⊆ I.biUnion id := by
      intro x hx
      obtain ⟨y,hy,hxy⟩ := mem_biUnion.mp hx
      obtain ⟨i,hi,rfl⟩ := mem_image.mp hy
      rw [hf i (hI hi)] at hxy
      exact mem_biUnion.mpr ⟨i,hi,hxy⟩
    have hle := (hall J jc).trans (card_le_card hJ)
    rw [jeq] at hle
    exact ⟨hle,by omega⟩
  by_cases h : Disjoint F {{0,3,6},{1,2,6}}
  · by_cases k : Disjoint F {{0,2,3},{1,2,3}}
    · exact h1 F E hb valid hc hs htri hdis hc' h k
    · exact h2 F E hb valid hc hs htri hdis hc' h k
  · by_cases k : Disjoint F {{2,4,5},{3,4,5}}
    · exact h3 F E hb valid hc hs htri hdis hc' h k
    · exact h4 F E hb valid hc hs htri hdis hc' h k

end OMA.R_RamseyNumbers_ramsey_number_three_eight_R3_H1_R2_H3_R1_H1_R1_H4_R1_H4_R1_H3_R1_H2_R1
