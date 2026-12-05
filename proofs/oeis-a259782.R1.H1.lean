import OMAReductions.R_oeis_a259782_R1
import Mathlib

-- General transfer by harryxo, open-math-agents PR #127108.
-- The transpose orbit count also appears in Theorem 5.2 of
-- https://arxiv.org/html/2609.23224v1.
noncomputable section

namespace OMA.P_oeis_a259776

open Finset
open Classical

-- Slot zero is the newest exposed vertex and slot k is the oldest.
-- The two sets have equal size because each edge matches one row and one column.
abbrev Slot (k : ℕ) := Fin (k + 1)

abbrev Frontier (k : ℕ) :=
  {s : Finset (Slot k) × Finset (Slot k) // s.1.card = s.2.card}

def transpose {k : ℕ} (s : Frontier k) : Frontier k :=
  ⟨s.val.swap, s.prop.symm⟩

theorem transpose_transpose {k : ℕ} (s : Frontier k) : transpose (transpose s) = s := by
  rfl

def empty (k : ℕ) : Frontier k := ⟨(∅, ∅), rfl⟩

def appendIf {α : Type*} [DecidableEq α] (s : Finset α) (x : α) (use : Bool) :
    Finset α :=
  if use then insert x s else s

theorem mem_appendIf {α : Type*} [DecidableEq α] {s : Finset α} {x y : α} {b : Bool} :
    x ∈ appendIf s y b ↔ x ∈ s ∨ (x = y ∧ b = true) := by
  cases b <;> simp [appendIf, or_comm]

-- The oldest exposed vertex must match the new vertex on the opposite side.
-- All surviving slots age by one. The new vertex is exposed when that match
-- was unnecessary.
def compulsoryPart {k : ℕ} (s t : Finset (Slot k)) : Finset (Slot k) :=
  appendIf ((s.erase (Fin.last k)).map (finRotate _).toEmbedding) 0
    (decide (Fin.last k ∉ t))

def undoPart {k : ℕ} (s t : Finset (Slot k)) : Finset (Slot k) :=
  appendIf ((s.erase 0).map (finRotate _).symm.toEmbedding) (Fin.last k)
    (decide ((0 : Slot k) ∉ t))

theorem mem_compulsoryPart {k : ℕ} (s t : Finset (Slot k)) (i : Slot k) :
    i ∈ compulsoryPart s t ↔
      (i ≠ 0 ∧ (finRotate _).symm i ∈ s) ∨ (i = 0 ∧ Fin.last k ∉ t) := by
  rw [compulsoryPart, mem_appendIf]
  have hlast : (finRotate (k+1)).symm (0 : Slot k) = Fin.last k :=
    (finRotate (k+1)).symm_apply_eq.mpr (finRotate_last).symm
  simp only [Finset.mem_map, Equiv.toEmbedding_apply, mem_erase, decide_eq_true_eq]
  have haux : (∃ a, (a ≠ Fin.last k ∧ a ∈ s) ∧ finRotate (k+1) a = i) ↔
      i ≠ 0 ∧ (finRotate (k+1)).symm i ∈ s := by
    constructor
    · rintro ⟨a, ⟨ha, hs⟩, rfl⟩
      refine ⟨?_, by simpa using hs⟩
      intro h
      apply ha
      exact (finRotate (k+1)).injective (h.trans finRotate_last.symm)
    · rintro ⟨hi, hs⟩
      refine ⟨_, ⟨?_, hs⟩, (finRotate (k+1)).apply_symm_apply i⟩
      intro h
      exact hi (by rw [← (finRotate (k+1)).apply_symm_apply i, h, finRotate_last])
  rw [haux]

theorem mem_undoPart {k : ℕ} (s t : Finset (Slot k)) (i : Slot k) :
    i ∈ undoPart s t ↔
      (i ≠ Fin.last k ∧ finRotate _ i ∈ s) ∨ (i = Fin.last k ∧ (0 : Slot k) ∉ t) := by
  rw [undoPart, mem_appendIf]
  simp only [Finset.mem_map, Equiv.toEmbedding_apply, mem_erase, decide_eq_true_eq]
  have haux : (∃ a, (a ≠ 0 ∧ a ∈ s) ∧ (finRotate (k+1)).symm a = i) ↔
      i ≠ Fin.last k ∧ finRotate (k+1) i ∈ s := by
    constructor
    · rintro ⟨a, ⟨ha, hs⟩, rfl⟩
      constructor
      · intro h
        apply ha
        rw [← (finRotate (k+1)).apply_symm_apply a, h, finRotate_last]
      · simpa using hs
    · rintro ⟨hi, hs⟩
      refine ⟨_, ⟨?_, hs⟩, (finRotate (k+1)).symm_apply_apply i⟩
      intro h
      exact hi ((finRotate (k+1)).injective (h.trans finRotate_last.symm))
  rw [haux]

theorem card_compulsoryPart {k : ℕ} (s t : Finset (Slot k)) :
    (compulsoryPart s t).card =
      s.card + (if Fin.last k ∈ t then 0 else 1) - (if Fin.last k ∈ s then 1 else 0) := by
  have hz : (0 : Slot k) ∉ (s.erase (Fin.last k)).map (finRotate _).toEmbedding := by
    simp only [mem_map, Equiv.toEmbedding_apply, mem_erase]
    rintro ⟨i, ⟨hi, _⟩, h⟩
    exact hi ((finRotate (k+1)).injective (h.trans finRotate_last.symm))
  rw [compulsoryPart]
  by_cases ht : Fin.last k ∈ t
  · simp only [ht, not_true_eq_false, decide_false, appendIf, Bool.false_eq_true, ↓reduceIte,
      if_true, add_zero, card_map]
    by_cases hs : Fin.last k ∈ s <;> simp [hs, card_erase_of_mem, erase_eq_of_notMem]
  · simp only [ht, not_false_eq_true, decide_true, appendIf, ↓reduceIte, if_false]
    rw [card_insert_of_notMem hz, card_map]
    by_cases hs : Fin.last k ∈ s
    · have hc := card_pos.mpr ⟨_, hs⟩
      rw [card_erase_of_mem hs, if_pos hs]
      omega
    · rw [erase_eq_of_notMem hs, if_neg hs, Nat.sub_zero]

theorem card_undoPart {k : ℕ} (s t : Finset (Slot k)) :
    (undoPart s t).card =
      s.card + (if (0 : Slot k) ∈ t then 0 else 1) - (if (0 : Slot k) ∈ s then 1 else 0) := by
  have hz : Fin.last k ∉ (s.erase 0).map (finRotate _).symm.toEmbedding := by
    simp only [mem_map, Equiv.toEmbedding_apply, mem_erase]
    rintro ⟨i, ⟨hi, _⟩, h⟩
    apply hi
    rw [← (finRotate (k+1)).apply_symm_apply i, h, finRotate_last]
  rw [undoPart]
  by_cases ht : (0 : Slot k) ∈ t
  · simp only [ht, not_true_eq_false, decide_false, appendIf, Bool.false_eq_true, ↓reduceIte,
      if_true, add_zero, card_map]
    by_cases hs : (0 : Slot k) ∈ s <;> simp [hs, card_erase_of_mem, erase_eq_of_notMem]
  · simp only [ht, not_false_eq_true, decide_true, appendIf, ↓reduceIte, if_false]
    rw [card_insert_of_notMem hz, card_map]
    by_cases hs : (0 : Slot k) ∈ s
    · have hc := card_pos.mpr ⟨_, hs⟩
      rw [card_erase_of_mem hs, if_pos hs]
      omega
    · rw [erase_eq_of_notMem hs, if_neg hs, Nat.sub_zero]

def compulsory {k : ℕ} (s : Frontier k) : Frontier k :=
  ⟨(compulsoryPart s.val.1 s.val.2, compulsoryPart s.val.2 s.val.1), by
    rw [card_compulsoryPart, card_compulsoryPart]
    have hs := s.prop
    split_ifs <;> omega⟩

def undo {k : ℕ} (s : Frontier k) : Frontier k :=
  ⟨(undoPart s.val.1 s.val.2, undoPart s.val.2 s.val.1), by
    rw [card_undoPart, card_undoPart]
    have hs := s.prop
    split_ifs <;> omega⟩

theorem undo_compulsoryPart {k : ℕ} (s t : Finset (Slot k)) :
    undoPart (compulsoryPart s t) (compulsoryPart t s) = s := by
  ext i
  rw [mem_undoPart, mem_compulsoryPart, mem_compulsoryPart]
  have hi : finRotate (k+1) i = 0 ↔ i = Fin.last k := by
    rw [← finRotate_last (n := k)]
    exact (finRotate (k+1)).injective.eq_iff
  by_cases hh : i = Fin.last k
  · subst i
    simp only [finRotate_last]
    tauto
  · have hzero : finRotate (k+1) i ≠ 0 := fun h => hh (hi.mp h)
    simp only [Equiv.symm_apply_apply]
    tauto

theorem compulsory_undoPart {k : ℕ} (s t : Finset (Slot k)) :
    compulsoryPart (undoPart s t) (undoPart t s) = s := by
  ext i
  rw [mem_compulsoryPart, mem_undoPart, mem_undoPart]
  have hi : (finRotate (k+1)).symm i = Fin.last k ↔ i = 0 := by
    rw [Equiv.symm_apply_eq, finRotate_last]
  by_cases hh : i = 0
  · have he := hi.mpr hh
    subst i
    simp only [he, finRotate_last]
    tauto
  · have hlast : (finRotate (k+1)).symm i ≠ Fin.last k := fun h => hh (hi.mp h)
    simp only [Equiv.apply_symm_apply]
    tauto

def compulsoryEquiv (k : ℕ) : Equiv.Perm (Frontier k) where
  toFun := compulsory
  invFun := undo
  left_inv s := Subtype.ext (Prod.ext (undo_compulsoryPart _ _) (undo_compulsoryPart _ _))
  right_inv s := Subtype.ext (Prod.ext (compulsory_undoPart _ _) (compulsory_undoPart _ _))

theorem transpose_compulsory {k : ℕ} (s : Frontier k) :
    transpose (compulsory s) = compulsory (transpose s) := by
  rfl

def validPart {k : ℕ} (s t : Finset (Slot k)) : Option (Slot k) → Prop
  | none => True
  | some i => i ≠ 0 ∧ i ∈ s ∧ (0 : Slot k) ∈ t

def eraseChosen {k : ℕ} (s : Finset (Slot k)) : Option (Slot k) → Finset (Slot k)
  | none => s
  | some i => s.erase i

def consume {k : ℕ} (s : Finset (Slot k)) (r c : Option (Slot k)) : Finset (Slot k) :=
  eraseChosen (eraseChosen s r) (c.map fun _ => 0)

theorem card_consume {k : ℕ} {s t : Finset (Slot k)} {r c : Option (Slot k)}
    (hr : validPart s t r) (hc : validPart t s c) :
    (consume s r c).card =
      s.card - ((if r.isSome then 1 else 0) + (if c.isSome then 1 else 0)) := by
  cases r <;> cases c <;> simp [consume, eraseChosen, validPart] at *
  · rw [card_erase_of_mem hc.2.2]
  · rw [card_erase_of_mem hr.2.1]
  · rename_i i j
    rw [card_erase_of_mem (mem_erase.mpr ⟨Ne.symm hr.1, hc.2.2⟩),
      card_erase_of_mem hr.2.1]
    omega

abbrev Moves {k : ℕ} (s : Frontier k) :=
  {rc : Option (Slot k) × Option (Slot k) //
    validPart s.val.1 s.val.2 rc.1 ∧ validPart s.val.2 s.val.1 rc.2}

def applyMove {k : ℕ} (s : Frontier k) (m : Moves s) : Frontier k :=
  ⟨(consume s.val.1 m.val.1 m.val.2, consume s.val.2 m.val.2 m.val.1), by
    rw [card_consume m.prop.1 m.prop.2, card_consume m.prop.2 m.prop.1, s.prop, add_comm]⟩

def noMove {k : ℕ} (s : Frontier k) : Moves s := ⟨(none, none), trivial, trivial⟩

theorem apply_noMove {k : ℕ} (s : Frontier k) : applyMove s (noMove s) = s := rfl

theorem move_decreases {k : ℕ} {s : Frontier k} {m : Moves s} (hm : m ≠ noMove s) :
    (applyMove s m).val.1.card < s.val.1.card := by
  change (consume s.val.1 m.val.1 m.val.2).card < s.val.1.card
  rw [card_consume m.prop.1 m.prop.2]
  obtain ⟨⟨r, c⟩, hr, hc⟩ := m
  cases r with
  | none =>
    cases c with
    | none => exact (hm rfl).elim
    | some j =>
      have hp : 0 < s.val.1.card := card_pos.mpr ⟨0, hc.2.2⟩
      change s.val.1.card - 1 < s.val.1.card
      omega
  | some i =>
    have hp : 0 < s.val.1.card := card_pos.mpr ⟨i, hr.2.1⟩
    cases c
    · change s.val.1.card - 1 < s.val.1.card
      omega
    · change s.val.1.card - 2 < s.val.1.card
      omega

def transposeMove {k : ℕ} {s : Frontier k} (m : Moves s) : Moves (transpose s) :=
  ⟨m.val.swap, m.prop.2, m.prop.1⟩

theorem transpose_applyMove {k : ℕ} {s : Frontier k} (m : Moves s) :
    transpose (applyMove s m) = applyMove (transpose s) (transposeMove m) := rfl


noncomputable def code {k : ℕ} (s : Finset (Slot k)) : ℕ :=
  (Fintype.equivFin (Finset (Slot k)) s).val

theorem code_injective (k : ℕ) : Function.Injective (code (k := k)) := by
  intro s t h
  apply (Fintype.equivFin (Finset (Slot k))).injective
  exact Fin.ext h

abbrev Symmetric (k : ℕ) :=
  {s : Frontier k // code s.val.1 ≤ code s.val.2}

noncomputable def canonical {k : ℕ} (s : Frontier k) : Symmetric k :=
  if h : code s.val.1 ≤ code s.val.2 then ⟨s, h⟩
  else ⟨transpose s, Nat.le_of_lt (Nat.lt_of_not_ge h)⟩

theorem canonical_val {k : ℕ} (s : Frontier k) :
    (canonical s).val = s ∨ (canonical s).val = transpose s := by
  unfold canonical
  split <;> simp

theorem canonical_self {k : ℕ} (s : Symmetric k) : canonical s.val = s := by
  simp [canonical, s.prop]

theorem canonical_transpose {k : ℕ} (s : Frontier k) :
    canonical (transpose s) = canonical s := by
  by_cases h₁ : code s.val.1 < code s.val.2
  · simp [canonical, transpose, h₁.le, not_le_of_gt h₁]
  · by_cases h₂ : code s.val.2 < code s.val.1
    · simp [canonical, transpose, h₂.le, not_le_of_gt h₂]
    · have he : s.val.1 = s.val.2 := code_injective k (by omega)
      congr 1
      apply Subtype.ext
      exact Prod.ext he.symm he

theorem canonical_compulsory {k : ℕ} (s : Frontier k) :
    canonical (compulsory (canonical s).val) = canonical (compulsory s) := by
  rcases canonical_val s with h | h
  · rw [h]
  · rw [h, ← transpose_compulsory, canonical_transpose]

theorem canonical_undo {k : ℕ} (s : Frontier k) :
    canonical (undo (canonical s).val) = canonical (undo s) := by
  rcases canonical_val s with h | h
  · rw [h]
  · rw [h]
    have he : undo (transpose s) = transpose (undo s) := rfl
    rw [he, canonical_transpose]

noncomputable def compulsorySym (k : ℕ) : Equiv.Perm (Symmetric k) where
  toFun s := canonical (compulsory s.val)
  invFun s := canonical (undo s.val)
  left_inv s := by
    change canonical (undo (canonical (compulsory s.val)).val) = s
    rw [canonical_undo]
    change canonical ((compulsoryEquiv k).symm ((compulsoryEquiv k) s.val)) = s
    rw [Equiv.symm_apply_apply, canonical_self]
  right_inv s := by
    change canonical (compulsory (canonical (undo s.val)).val) = s
    rw [canonical_compulsory]
    change canonical ((compulsoryEquiv k) ((compulsoryEquiv k).symm s.val)) = s
    rw [Equiv.apply_symm_apply, canonical_self]

noncomputable def moveMatrix (k : ℕ) : Matrix (Symmetric k) (Symmetric k) ℤ :=
  fun s t => ((univ.filter fun m : Moves s.val => canonical (applyMove s.val m) = t).card : ℤ)

theorem moveMatrix_diag (k : ℕ) (s : Symmetric k) : moveMatrix k s s = 1 := by
  have he : (univ.filter fun m : Moves s.val => canonical (applyMove s.val m) = s) =
      {noMove s.val} := by
    ext m
    simp only [mem_filter, mem_univ, true_and, mem_singleton]
    constructor
    · intro h
      by_contra hne
      have hlt := move_decreases hne
      rcases canonical_val (applyMove s.val m) with hv | hv
      · rw [h] at hv
        rw [← hv] at hlt
        exact Nat.lt_irrefl _ hlt
      · rw [h] at hv
        have hc : s.val.val.1.card = (applyMove s.val m).val.2.card :=
          congrArg (fun x : Frontier k => x.val.1.card) hv
        rw [(applyMove s.val m).prop, ← hc] at hlt
        exact Nat.lt_irrefl _ hlt
    · rintro rfl
      rw [apply_noMove, canonical_self]
  simp [moveMatrix, he]

theorem moveMatrix_zero_of_not_lt (k : ℕ) (s t : Symmetric k) (hne : s ≠ t)
    (hsize : ¬ t.val.val.1.card < s.val.val.1.card) : moveMatrix k s t = 0 := by
  unfold moveMatrix
  have he : (univ.filter fun m : Moves s.val => canonical (applyMove s.val m) = t) = ∅ := by
    apply eq_empty_iff_forall_notMem.mpr
    intro m hm
    have heq := (mem_filter.mp hm).2
    have hnm : m ≠ noMove s.val := by
      rintro rfl
      simp [apply_noMove, canonical_self] at heq
      exact hne heq
    have hlt := move_decreases hnm
    rcases canonical_val (applyMove s.val m) with hv | hv
    · rw [heq] at hv
      rw [← hv] at hlt
      exact hsize hlt
    · rw [heq] at hv
      have hc : t.val.val.1.card = (applyMove s.val m).val.2.card :=
        congrArg (fun x : Frontier k => x.val.1.card) hv
      rw [(applyMove s.val m).prop, ← hc] at hlt
      exact hsize hlt
  rw [he]
  simp

-- Compulsory matches permute the states. Every extra match removes a vertex
-- from each exposed set, so the matrix for the remaining choices has determinant one.
noncomputable def transition (k : ℕ) : Matrix (Symmetric k) (Symmetric k) ℤ :=
  (moveMatrix k).submatrix (compulsorySym k) id

theorem det_of_decreasing {ι : Type*} [Fintype ι] [DecidableEq ι]
    (M : Matrix ι ι ℤ) (size : ι → ℕ) (hd : ∀ i, M i i = 1)
    (hz : ∀ i j, i ≠ j → ¬ size j < size i → M i j = 0) : M.det = 1 := by
  rw [Matrix.det_apply']
  rw [Finset.sum_eq_single (1 : Equiv.Perm ι)]
  · simp [hd]
  · intro p _ hp
    suffices hprod : (∏ i, M (p i) i) = 0 by rw [hprod, mul_zero]
    by_contra hprod
    have hstep (i : ι) : size i ≤ size (p i) := by
      by_cases h : p i = i
      · simp [h]
      · by_contra hn
        exact hprod (Finset.prod_eq_zero (mem_univ i) (hz _ _ h (by omega)))
    have heq : (∑ i, size (p i)) = ∑ i, size i := by
      exact Fintype.sum_equiv p _ _ (fun _ => rfl)
    have hfix (i : ι) : p i = i := by
      by_contra h
      have hlt : size i < size (p i) := by
        by_contra hn
        exact hprod (Finset.prod_eq_zero (mem_univ i) (hz _ _ h hn))
      have hs := Finset.sum_lt_sum (fun j (_ : j ∈ (univ : Finset ι)) => hstep j)
        ⟨i, mem_univ _, hlt⟩
      omega
    exact hp (Equiv.ext hfix)
  · simp

theorem transition_det_ne_zero (k : ℕ) : (transition k).det ≠ 0 := by
  have h := det_of_decreasing (moveMatrix k) (fun s => s.val.val.1.card)
    (moveMatrix_diag k) (moveMatrix_zero_of_not_lt k)
  rw [transition, Matrix.det_permute, h, mul_one]
  exact Units.ne_zero _

theorem matrix_sequence_recurrence {ι : Type*} [Fintype ι] [DecidableEq ι]
    (M : Matrix ι ι ℤ) (hM : M.det ≠ 0) (u v : ι) :
    ∃ c : Fin (Fintype.card ι) → ℤ,
      (∃ hd : 0 < Fintype.card ι, c ⟨0, hd⟩ ≠ 0) ∧
      ∀ n : ℕ, (M ^ (n + Fintype.card ι)) u v =
        ∑ j : Fin (Fintype.card ι), c j * (M ^ (n + j.1)) u v := by
  classical
  let d := Fintype.card ι
  let P := M.charpoly
  have hp : P.natDegree = d := Matrix.charpoly_natDegree_eq_dim M
  have hl : P.coeff d = 1 := by rw [← hp, M.charpoly_monic.coeff_natDegree]
  have hc₀ : P.coeff 0 ≠ 0 := by
    intro h
    apply hM
    rw [Matrix.det_eq_sign_charpoly_coeff, show M.charpoly.coeff 0 = 0 from h, mul_zero]
  refine ⟨fun j => -P.coeff j.val, ⟨Fintype.card_pos_iff.mpr ⟨u⟩, neg_ne_zero.mpr hc₀⟩, ?_⟩
  intro n
  have h := Matrix.aeval_self_charpoly M
  change Polynomial.aeval M P = 0 at h
  rw [Polynomial.aeval_eq_sum_range, hp, Finset.sum_range_succ, hl, one_smul] at h
  have hm := congrArg (fun A : Matrix ι ι ℤ => (M ^ n * A) u v) h
  simp only [Matrix.mul_add, Matrix.mul_sum, Matrix.mul_smul, ← pow_add, Matrix.add_apply,
    Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul, mul_zero, Matrix.zero_apply] at hm
  change (M ^ (n+d)) u v = ∑ j : Fin d, -P.coeff j.val * (M ^ (n+j.val)) u v
  rw [Fin.sum_univ_eq_sum_range (fun j : ℕ => -P.coeff j * (M ^ (n+j)) u v)]
  simp only [neg_mul, Finset.sum_neg_distrib]
  omega


def frontierEquiv (k : ℕ) :
    Frontier k ≃ {s : Finset (Slot k ⊕ Slot k) // s.card = k+1} where
  toFun s := ⟨s.val.1.disjSum s.val.2ᶜ, by
    rw [card_disjSum, card_compl, Fintype.card_fin, s.prop]
    have h := card_le_univ (s := s.val.2)
    simp only [Fintype.card_fin] at h
    omega⟩
  invFun s := ⟨(s.val.toLeft, s.val.toRightᶜ), by
    have h : s.val.toLeft.card + s.val.toRight.card = k+1 := s.val.card_toLeft_add_card_toRight.trans s.prop
    simp only [card_compl, Fintype.card_fin]
    omega⟩
  left_inv s := by
    apply Subtype.ext
    exact Prod.ext (by simp) (by simp)
  right_inv s := by
    apply Subtype.ext
    simp [toLeft_disjSum_toRight]

theorem card_frontier (k : ℕ) : Fintype.card (Frontier k) = (2*(k+1)).choose (k+1) := by
  rw [Fintype.card_congr (frontierEquiv k)]
  let SS := (univ : Finset (Slot k ⊕ Slot k)).powersetCard (k+1)
  have he : ∀ s : Finset (Slot k ⊕ Slot k), s ∈ SS ↔ s.card = k+1 := by simp [SS]
  rw [Fintype.card_of_subtype SS he]
  simp [SS, card_powersetCard, Fintype.card_sum, two_mul]

abbrev StrictFrontier (k : ℕ) := {s : Frontier k // code s.val.1 < code s.val.2}
abbrev EqualFrontier (k : ℕ) := {s : Frontier k // code s.val.1 = code s.val.2}
abbrev ReverseFrontier (k : ℕ) := {s : Frontier k // ¬ code s.val.1 ≤ code s.val.2}

def reverseEquiv (k : ℕ) : ReverseFrontier k ≃ StrictFrontier k where
  toFun s := ⟨transpose s.val, Nat.lt_of_not_ge s.prop⟩
  invFun s := ⟨transpose s.val, not_le_of_gt s.prop⟩
  left_inv s := Subtype.ext (transpose_transpose s.val)
  right_inv s := Subtype.ext (transpose_transpose s.val)

def equalEquiv (k : ℕ) : EqualFrontier k ≃ Finset (Slot k) where
  toFun s := s.val.val.1
  invFun s := ⟨⟨(s,s),rfl⟩,rfl⟩
  left_inv s := by
    apply Subtype.ext
    apply Subtype.ext
    exact Prod.ext rfl (code_injective k s.prop)
  right_inv _ := rfl

noncomputable def splitSymmetric (k : ℕ) : Symmetric k ≃ StrictFrontier k ⊕ EqualFrontier k where
  toFun s := if h : code s.val.val.1 < code s.val.val.2 then .inl ⟨s.val, h⟩
    else .inr ⟨s.val, Nat.le_antisymm s.prop (Nat.le_of_not_gt h)⟩
  invFun s := s.elim (fun t => ⟨t.val, t.prop.le⟩) (fun t => ⟨t.val, t.prop.le⟩)
  left_inv s := by
    dsimp only
    split <;> rfl
  right_inv s := by
    cases s with
    | inl s => simp [s.prop]
    | inr s => simp [s.prop]

-- Transposition fixes the states with equal row and column subsets.
theorem card_symmetric (k : ℕ) :
    Fintype.card (Symmetric k) = ((2*(k+1)).choose (k+1) + 2^(k+1))/2 := by
  have htotal : Fintype.card (StrictFrontier k) + Fintype.card (Symmetric k) =
      (2*(k+1)).choose (k+1) := by
    rw [← Fintype.card_congr (reverseEquiv k), add_comm,
      ← Fintype.card_sum]
    rw [Fintype.card_congr (Equiv.sumCompl (fun s : Frontier k => code s.val.1 ≤ code s.val.2))]
    exact card_frontier k
  have hparts : Fintype.card (Symmetric k) = Fintype.card (StrictFrontier k) + 2^(k+1) := by
    rw [Fintype.card_congr (splitSymmetric k), Fintype.card_sum, Fintype.card_congr (equalEquiv k)]
    simp [Fintype.card_finset]
  omega


def selectedOK {k : ℕ} (s : Finset (Slot k)) (m : Option (Slot k)) : Prop :=
  (∀ i, m = some i → i ∈ s) ∧ (Fin.last k ∈ s → m = some (Fin.last k))

def dropMandatory {k : ℕ} : Option (Slot k) → Option (Slot k)
  | none => none
  | some i => if i = Fin.last k then none else some (finRotate (k+1) i)

def restoreMandatory {k : ℕ} (s : Finset (Slot k)) (m : Option (Slot k)) : Option (Slot k) :=
  if Fin.last k ∈ s then some (Fin.last k) else m.map (finRotate (k+1)).symm

theorem zero_mem_compulsory {k : ℕ} (s t : Finset (Slot k)) :
    0 ∈ compulsoryPart s t ↔ Fin.last k ∉ t := by
  rw [mem_compulsoryPart]
  tauto

theorem last_of_rot_zero {k : ℕ} (i : Slot k) :
    finRotate (k+1) i = 0 ↔ i = Fin.last k := by
  rw [← finRotate_last (n := k)]
  exact (finRotate (k+1)).injective.eq_iff

def selectedEquiv {k : ℕ} (s t : Finset (Slot k)) :
    {m // selectedOK s m} ≃ {m // validPart (compulsoryPart s t) (compulsoryPart t s) m} where
  toFun m := ⟨dropMandatory m.val, by
    by_cases h : Fin.last k ∈ s
    · rw [m.prop.2 h]
      simp [dropMandatory, validPart]
    · obtain ⟨m, hm⟩ := m
      cases m with
      | none => trivial
      | some i =>
        have hi := hm.1 i rfl
        have hne : i ≠ Fin.last k := by rintro rfl; contradiction
        have hx : finRotate (k+1) i ≠ 0 := (last_of_rot_zero i).not.mpr hne
        have he : dropMandatory (some i) = some (finRotate (k+1) i) := by
          simp [dropMandatory, hne]
        rw [he, validPart]
        exact ⟨hx, (mem_compulsoryPart _ _ _).mpr
          (Or.inl ⟨hx, by simpa only [Equiv.symm_apply_apply] using hi⟩),
          (zero_mem_compulsory _ _).mpr h⟩⟩
  invFun m := ⟨restoreMandatory s m.val, by
    by_cases h : Fin.last k ∈ s
    · simp [restoreMandatory, selectedOK, h]
    · obtain ⟨m, hm⟩ := m
      cases m with
      | none => simp [restoreMandatory, selectedOK, h]
      | some i =>
        have hi := (mem_compulsoryPart _ _ _).mp hm.2.1
        have hzero : i ≠ 0 := hm.1
        have hs : (finRotate (k+1)).symm i ∈ s := by tauto
        simpa [restoreMandatory, selectedOK, h] using hs⟩
  left_inv m := by
    apply Subtype.ext
    change restoreMandatory s (dropMandatory m.val) = m.val
    by_cases h : Fin.last k ∈ s
    · simp [restoreMandatory, h, m.prop.2 h]
    · obtain ⟨m, hm⟩ := m
      cases m with
      | none => simp [restoreMandatory, dropMandatory, h]
      | some i =>
        have hi := hm.1 i rfl
        have hne : i ≠ Fin.last k := by rintro rfl; contradiction
        simp [restoreMandatory, dropMandatory, h, hne, Equiv.symm_apply_apply]
  right_inv m := by
    apply Subtype.ext
    change dropMandatory (restoreMandatory s m.val) = m.val
    obtain ⟨m, hm⟩ := m
    cases m with
    | none =>
      by_cases h : Fin.last k ∈ s <;> simp [restoreMandatory, dropMandatory, h]
    | some i =>
      have hn : Fin.last k ∉ s := (zero_mem_compulsory _ _).mp hm.2.2
      have hne : (finRotate (k+1)).symm i ≠ Fin.last k := by
        intro he
        have hi : i = 0 := by rw [← (finRotate (k+1)).apply_symm_apply i, he, finRotate_last]
        exact hm.1 hi
      rw [restoreMandatory, if_neg hn]
      change (if (finRotate (k+1)).symm i = Fin.last k then none
        else some (finRotate (k+1) ((finRotate (k+1)).symm i))) = some i
      rw [if_neg hne, Equiv.apply_symm_apply]

abbrev Picks {k : ℕ} (s : Frontier k) :=
  {m : Option (Slot k) // selectedOK s.val.1 m} ×
  {m : Option (Slot k) // selectedOK s.val.2 m}

def picksEquiv {k : ℕ} (s : Frontier k) : Picks s ≃ Moves (compulsory s) :=
  ((selectedEquiv s.val.1 s.val.2).prodCongr (selectedEquiv s.val.2 s.val.1)).trans
    { toFun := fun m => ⟨(m.1.val,m.2.val),m.1.prop,m.2.prop⟩
      invFun := fun m => (⟨m.val.1,m.prop.1⟩,⟨m.val.2,m.prop.2⟩)
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl }

abbrev SquareEdge := ℤ × ℤ

def oldCoordinate {k : ℕ} (i : Slot k) : ℤ := -(i.val : ℤ) - 1

def oldEmbedding (k : ℕ) : Slot k ↪ ℤ :=
  ⟨oldCoordinate, fun i j h => Fin.ext (by unfold oldCoordinate at h; omega)⟩

-- Negative coordinates label the exposed vertices already passed by the cut.
-- Nonnegative coordinates label the vertices still to be processed.
def vertices {k : ℕ} (s : Finset (Slot k)) (n : ℕ) : Finset ℤ :=
  s.map (oldEmbedding k) ∪ Ico 0 (n : ℤ)

theorem mem_vertices {k : ℕ} (s : Finset (Slot k)) (n : ℕ) (i : ℤ) :
    i ∈ vertices s n ↔ (∃ j ∈ s, oldCoordinate j = i) ∨ 0 ≤ i ∧ i < n := by
  simp [vertices, oldEmbedding]
  rfl

def edgeAllowed (k : ℕ) (e : SquareEdge) : Prop :=
  e.1 ≠ e.2 ∧ e.1 ≤ e.2 + k + 1 ∧ e.2 ≤ e.1 + k + 1 ∧ (0 ≤ e.1 ∨ 0 ≤ e.2)

def Matching (L R : Finset ℤ) (ok : SquareEdge → Prop) (E : Finset SquareEdge) : Prop :=
  E.image Prod.fst = L ∧ E.image Prod.snd = R ∧
    (E : Set SquareEdge).InjOn Prod.fst ∧ (E : Set SquareEdge).InjOn Prod.snd ∧
    ∀ e ∈ E, ok e

abbrev Completion {k : ℕ} (s : Frontier k) (n : ℕ) :=
  {E : Finset SquareEdge // Matching (vertices s.val.1 n) (vertices s.val.2 n) (edgeAllowed k) E}

noncomputable instance {k : ℕ} (s : Frontier k) (n : ℕ) : Fintype (Completion s n) :=
  Fintype.ofInjective
    (fun (E : Completion s n) =>
      (⟨E.val, mem_powerset.mpr (by
        intro e he
        have hL := mem_image_of_mem Prod.fst he
        have hR := mem_image_of_mem Prod.snd he
        rw [E.prop.1] at hL
        rw [E.prop.2.1] at hR
        exact mem_product.mpr ⟨hL,hR⟩)⟩ :
        ((vertices s.val.1 n ×ˢ vertices s.val.2 n).powerset : Finset (Finset SquareEdge))))
    (fun _ _ h => Subtype.ext (congrArg
      (fun T : ((vertices s.val.1 n ×ˢ vertices s.val.2 n).powerset : Finset (Finset SquareEdge)) =>
        T.val) h))

def leftEdge {k : ℕ} (i : Slot k) : SquareEdge := (oldCoordinate i, 0)

def rightEdge {k : ℕ} (i : Slot k) : SquareEdge := (0, oldCoordinate i)

def pickedEdges {k : ℕ} {s : Frontier k} (m : Picks s) : Finset SquareEdge :=
  ((m.1.val.map leftEdge).toFinset) ∪ ((m.2.val.map rightEdge).toFinset)

def recent (e : SquareEdge) : Prop := e.1 ≤ 0 ∧ e.2 ≤ 0

theorem mem_pickedEdges {k : ℕ} {s : Frontier k} (m : Picks s) (e : SquareEdge) :
    e ∈ pickedEdges m ↔
      (∃ i, m.1.val = some i ∧ e = leftEdge i) ∨
      (∃ j, m.2.val = some j ∧ e = rightEdge j) := by
  unfold pickedEdges
  cases hr : m.1.val <;> cases hc : m.2.val <;> simp [hr,hc]

theorem pickedEdges_good {k : ℕ} {s : Frontier k} (m : Picks s) (n : ℕ) :
    Matching ((pickedEdges m).image Prod.fst) ((pickedEdges m).image Prod.snd)
      (fun e => edgeAllowed k e ∧ recent e ∧
        e.1 ∈ vertices s.val.1 (n+1) ∧ e.2 ∈ vertices s.val.2 (n+1)) (pickedEdges m) := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · intro a ha b hb h
    obtain ⟨i,hi,rfl⟩|⟨i,hi,rfl⟩ := (mem_pickedEdges m a).mp ha <;>
      obtain ⟨j,hj,rfl⟩|⟨j,hj,rfl⟩ := (mem_pickedEdges m b).mp hb
    · exact Prod.ext h rfl
    · unfold leftEdge rightEdge oldCoordinate at h
      simp only [Prod.fst] at h
      omega
    · unfold leftEdge rightEdge oldCoordinate at h
      simp only [Prod.fst] at h
      omega
    · have : i = j := Option.some.inj (hi.symm.trans hj)
      subst j
      rfl
  · intro a ha b hb h
    obtain ⟨i,hi,rfl⟩|⟨i,hi,rfl⟩ := (mem_pickedEdges m a).mp ha <;>
      obtain ⟨j,hj,rfl⟩|⟨j,hj,rfl⟩ := (mem_pickedEdges m b).mp hb
    · have : i = j := Option.some.inj (hi.symm.trans hj)
      subst j
      rfl
    · unfold leftEdge rightEdge oldCoordinate at h
      simp only [Prod.snd] at h
      omega
    · unfold leftEdge rightEdge oldCoordinate at h
      simp only [Prod.snd] at h
      omega
    · exact Prod.ext rfl h
  · intro e he
    rw [mem_pickedEdges] at he
    obtain ⟨i, hi, rfl⟩ | ⟨i, hi, rfl⟩ := he
    · refine ⟨?_,?_, (mem_vertices _ _ _).mpr (Or.inl ⟨i,m.1.prop.1 i hi,rfl⟩),
        (mem_vertices _ _ (0 : ℤ)).mpr (Or.inr ⟨by omega, by omega⟩)⟩ <;>
        simp [edgeAllowed, recent, leftEdge, oldCoordinate] <;> omega
    · refine ⟨?_,?_, (mem_vertices _ _ (0 : ℤ)).mpr (Or.inr ⟨by omega, by omega⟩),
        (mem_vertices _ _ _).mpr (Or.inl ⟨i,m.2.prop.1 i hi,rfl⟩)⟩ <;>
        simp [edgeAllowed, recent, rightEdge, oldCoordinate] <;> omega


theorem recent_cases {k n : ℕ} {s : Frontier k} (E : Completion s (n+1))
    {e : SquareEdge} (he : e ∈ E.val) (hr : recent e) :
    (∃ i ∈ s.val.1, e = leftEdge i) ∨ (∃ i ∈ s.val.2, e = rightEdge i) := by
  have hL := mem_image_of_mem Prod.fst he
  have hR := mem_image_of_mem Prod.snd he
  rw [E.prop.1, mem_vertices] at hL
  rw [E.prop.2.1, mem_vertices] at hR
  rcases E.prop.2.2.2.2 e he with ⟨hne, _, _, hsgn⟩
  have hcoord : ∀ i : Slot k, oldCoordinate i < 0 := fun i => by unfold oldCoordinate; omega
  unfold recent at hr
  rcases hL with ⟨i,hi,hei⟩|⟨hi,_⟩ <;> rcases hR with ⟨j,hj,hej⟩|⟨hj,_⟩
  · have h1 := hcoord i
    have h2 := hcoord j
    omega
  · exact Or.inl ⟨i, hi, Prod.ext hei.symm (by omega : e.2 = 0)⟩
  · exact Or.inr ⟨j, hj, Prod.ext (by omega : e.1 = 0) hej.symm⟩
  · apply False.elim
    exact hne (by omega)

theorem last_left_picked {k n : ℕ} {s : Frontier k} (E : Completion s (n+1))
    (h : Fin.last k ∈ s.val.1) : leftEdge (Fin.last k) ∈ E.val := by
  have hmem : oldCoordinate (Fin.last k) ∈ vertices s.val.1 (n+1) :=
    (mem_vertices _ _ _).mpr (Or.inl ⟨_, h, rfl⟩)
  rw [← E.prop.1] at hmem
  obtain ⟨e, he, hcoord⟩ := mem_image.mp hmem
  obtain ⟨_, _, hdist, hsign⟩ := E.prop.2.2.2.2 e he
  have hr : e.2 = 0 := by
    unfold oldCoordinate at hcoord
    simp only [Fin.val_last] at hcoord
    omega
  have heq : e = leftEdge (Fin.last k) := Prod.ext hcoord hr
  exact heq ▸ he

theorem last_right_picked {k n : ℕ} {s : Frontier k} (E : Completion s (n+1))
    (h : Fin.last k ∈ s.val.2) : rightEdge (Fin.last k) ∈ E.val := by
  have hmem : oldCoordinate (Fin.last k) ∈ vertices s.val.2 (n+1) :=
    (mem_vertices _ _ _).mpr (Or.inl ⟨_, h, rfl⟩)
  rw [← E.prop.2.1] at hmem
  obtain ⟨e, he, hcoord⟩ := mem_image.mp hmem
  obtain ⟨_, hdist, _, hsign⟩ := E.prop.2.2.2.2 e he
  have hr : e.1 = 0 := by
    unfold oldCoordinate at hcoord
    simp only [Fin.val_last] at hcoord
    omega
  have heq : e = rightEdge (Fin.last k) := Prod.ext hr hcoord
  exact heq ▸ he

noncomputable def chooseOption {α : Type*} (P : α → Prop) : Option α :=
  if h : ∃ x, P x then some h.choose else none

theorem chooseOption_iff {α : Type*} (P : α → Prop) (huniq : ∀ x y, P x → P y → x = y)
    (x : α) : chooseOption P = some x ↔ P x := by
  unfold chooseOption
  split
  · rename_i h
    rw [Option.some.injEq]
    exact ⟨fun e => e ▸ h.choose_spec, fun hx => huniq _ _ h.choose_spec hx⟩
  · rename_i h
    exact ⟨by simp, fun hx => (h ⟨x,hx⟩).elim⟩

noncomputable def readPicks {k n : ℕ} {s : Frontier k} (E : Completion s (n+1)) : Picks s := by
  have hl (i j : Slot k) (hi : leftEdge i ∈ E.val) (hj : leftEdge j ∈ E.val) : i = j :=
    (oldEmbedding k).injective
      (congrArg Prod.fst (E.prop.2.2.2.1 hi hj rfl))
  have hr (i j : Slot k) (hi : rightEdge i ∈ E.val) (hj : rightEdge j ∈ E.val) : i = j :=
    (oldEmbedding k).injective
      (congrArg Prod.snd (E.prop.2.2.1 hi hj rfl))
  refine (⟨chooseOption (fun i => leftEdge i ∈ E.val),?_,?_⟩,
          ⟨chooseOption (fun i => rightEdge i ∈ E.val),?_,?_⟩)
  · intro i hi
    have he := (chooseOption_iff _ hl _).mp hi
    have hrow := mem_image_of_mem Prod.fst he
    rw [E.prop.1, mem_vertices] at hrow
    rcases hrow with ⟨j,hj,hji⟩|⟨h,_⟩
    · exact (show j = i from (oldEmbedding k).injective hji) ▸ hj
    · unfold leftEdge oldCoordinate at h
      simp only [Prod.fst] at h
      omega
  · intro h
    exact (chooseOption_iff _ hl _).mpr (last_left_picked E h)
  · intro i hi
    have he := (chooseOption_iff _ hr _).mp hi
    have hcol := mem_image_of_mem Prod.snd he
    rw [E.prop.2.1, mem_vertices] at hcol
    rcases hcol with ⟨j,hj,hji⟩|⟨h,_⟩
    · exact (show j = i from (oldEmbedding k).injective hji) ▸ hj
    · unfold rightEdge oldCoordinate at h
      simp only [Prod.snd] at h
      omega
  · intro h
    exact (chooseOption_iff _ hr _).mpr (last_right_picked E h)

theorem readPicks_edges {k n : ℕ} {s : Frontier k} (E : Completion s (n+1)) :
    pickedEdges (readPicks E) = E.val.filter recent := by
  have hl (i j : Slot k) (hi : leftEdge i ∈ E.val) (hj : leftEdge j ∈ E.val) : i = j :=
    (oldEmbedding k).injective
      (congrArg Prod.fst (E.prop.2.2.2.1 hi hj rfl))
  have hr (i j : Slot k) (hi : rightEdge i ∈ E.val) (hj : rightEdge j ∈ E.val) : i = j :=
    (oldEmbedding k).injective
      (congrArg Prod.snd (E.prop.2.2.1 hi hj rfl))
  ext e
  rw [mem_pickedEdges, mem_filter]
  change ((∃ i, chooseOption (fun j => leftEdge j ∈ E.val) = some i ∧ e = leftEdge i) ∨
    (∃ i, chooseOption (fun j => rightEdge j ∈ E.val) = some i ∧ e = rightEdge i)) ↔ _
  simp only [chooseOption_iff _ hl, chooseOption_iff _ hr]
  constructor
  · rintro (⟨i,hi,rfl⟩|⟨i,hi,rfl⟩) <;>
      exact ⟨hi, by simp [recent, leftEdge, rightEdge, oldCoordinate]⟩
  · rintro ⟨he,hrec⟩
    rcases recent_cases E he hrec with ⟨i,_,rfl⟩|⟨i,_,rfl⟩
    · exact Or.inl ⟨i,he,rfl⟩
    · exact Or.inr ⟨i,he,rfl⟩

theorem pickedEdges_inj {k : ℕ} {s : Frontier k} : Function.Injective (@pickedEdges k s) := by
  intro m m' h
  apply Prod.ext <;> apply Subtype.ext
  · cases hm : m.1.val <;> cases hn : m'.1.val
    · rfl
    · rename_i j
      have hj := (mem_pickedEdges m' (leftEdge j)).mpr (Or.inl ⟨j,hn,rfl⟩)
      rw [← h, mem_pickedEdges, hm] at hj
      rcases hj with ⟨i,hi,_⟩|⟨i,_,he⟩
      · cases hi
      · have hz := congrArg Prod.fst he
        unfold leftEdge rightEdge oldCoordinate at hz
        simp only [Prod.fst] at hz
        omega
    · rename_i j
      have hj := (mem_pickedEdges m (leftEdge j)).mpr (Or.inl ⟨j,hm,rfl⟩)
      rw [h, mem_pickedEdges, hn] at hj
      rcases hj with ⟨i,hi,_⟩|⟨i,_,he⟩
      · cases hi
      · have hz := congrArg Prod.fst he
        unfold leftEdge rightEdge oldCoordinate at hz
        simp only [Prod.fst] at hz
        omega
    · rename_i i j
      have hi := (mem_pickedEdges m (leftEdge i)).mpr (Or.inl ⟨i,hm,rfl⟩)
      rw [h, mem_pickedEdges, hn] at hi
      rcases hi with ⟨l,hl,he⟩|⟨l,_,he⟩
      · cases hl
        have hz := (oldEmbedding k).injective (congrArg Prod.fst he)
        simp [hz]
      · have hz := congrArg Prod.fst he
        unfold leftEdge rightEdge oldCoordinate at hz
        simp only [Prod.fst] at hz
        omega
  · cases hm : m.2.val <;> cases hn : m'.2.val
    · rfl
    · rename_i j
      have hj := (mem_pickedEdges m' (rightEdge j)).mpr (Or.inr ⟨j,hn,rfl⟩)
      rw [← h, mem_pickedEdges, hm] at hj
      rcases hj with ⟨i,_,he⟩|⟨i,hi,_⟩
      · have hz := congrArg Prod.snd he
        unfold leftEdge rightEdge oldCoordinate at hz
        simp only [Prod.snd] at hz
        omega
      · cases hi
    · rename_i j
      have hj := (mem_pickedEdges m (rightEdge j)).mpr (Or.inr ⟨j,hm,rfl⟩)
      rw [h, mem_pickedEdges, hn] at hj
      rcases hj with ⟨i,_,he⟩|⟨i,hi,_⟩
      · have hz := congrArg Prod.snd he
        unfold leftEdge rightEdge oldCoordinate at hz
        simp only [Prod.snd] at hz
        omega
      · cases hi
    · rename_i i j
      have hi := (mem_pickedEdges m (rightEdge i)).mpr (Or.inr ⟨i,hm,rfl⟩)
      rw [h, mem_pickedEdges, hn] at hi
      rcases hi with ⟨l,_,he⟩|⟨l,hl,he⟩
      · have hz := congrArg Prod.snd he
        unfold leftEdge rightEdge oldCoordinate at hz
        simp only [Prod.snd] at hz
        omega
      · cases hl
        have hz := (oldEmbedding k).injective (congrArg Prod.snd he)
        simp [hz]


def shiftCoordinate : ℤ ≃ ℤ where
  toFun x := x-1
  invFun x := x+1
  left_inv x := by dsimp; omega
  right_inv x := by dsimp; omega

def shiftEdge : SquareEdge ≃ SquareEdge := shiftCoordinate.prodCongr shiftCoordinate

theorem mem_consume {k : ℕ} (S : Finset (Slot k)) (r c : Option (Slot k)) (i : Slot k) :
    i ∈ consume S r c ↔ i ∈ S ∧ r ≠ some i ∧ (i ≠ 0 ∨ c = none) := by
  cases r <;> cases c <;> simp [consume, eraseChosen, and_left_comm, and_comm, and_assoc, ne_comm]

theorem drop_some_eq {k : ℕ} (r : Option (Slot k)) {i : Slot k} (hi : i ≠ Fin.last k) :
    dropMandatory r = some (finRotate (k+1) i) ↔ r = some i := by
  cases r with
  | none => simp [dropMandatory]
  | some j =>
    by_cases hj : j = Fin.last k
    · subst j
      simp [dropMandatory, hi.symm]
    · have hh : dropMandatory (some j) = some (finRotate (k+1) j) := by
        simp [dropMandatory,hj]
      rw [hh, Option.some.injEq, Option.some.injEq]
      exact (finRotate (k+1)).injective.eq_iff

theorem zero_kept {k : ℕ} (S T : Finset (Slot k)) (r c : Option (Slot k))
    (hc : selectedOK T c) :
    (0 : Slot k) ∈ consume (compulsoryPart S T) (dropMandatory r) (dropMandatory c) ↔
      c = none := by
  rw [mem_consume, zero_mem_compulsory]
  have hz : dropMandatory r ≠ some (0 : Slot k) := by
    cases r with
    | none => simp [dropMandatory]
    | some i =>
      by_cases hi : i = Fin.last k
      · simp [dropMandatory, hi]
      · rw [show dropMandatory (some i) = some (finRotate (k+1) i) by simp [dropMandatory,hi]]
        simpa only [ne_eq, Option.some.injEq, last_of_rot_zero] using hi
  cases c with
  | none =>
    have ht : Fin.last k ∉ T := fun h => by
      have he := hc.2 h
      cases he
    exact ⟨fun _ => rfl, fun _ => ⟨ht,hz,Or.inr rfl⟩⟩
  | some j =>
    by_cases hj : j = Fin.last k
    · subst j
      have ht := hc.1 _ rfl
      simp [ht]
    · have he : dropMandatory (some j) ≠ (none : Option (Slot k)) := by simp [dropMandatory,hj]
      simp only [hz, true_and, ne_eq, not_true_eq_false, false_or, he, and_false,
        reduceCtorEq]

theorem shifted_kept {k : ℕ} (S T : Finset (Slot k)) (r c : Option (Slot k))
    (i : Slot k) (hi : i ≠ Fin.last k) :
    finRotate (k+1) i ∈ consume (compulsoryPart S T) (dropMandatory r) (dropMandatory c) ↔
      i ∈ S ∧ r ≠ some i := by
  have hz : finRotate (k+1) i ≠ 0 := (last_of_rot_zero i).not.mpr hi
  rw [mem_consume, mem_compulsoryPart]
  simp only [ne_eq, hz, Equiv.symm_apply_apply, not_false_eq_true, not_true_eq_false, false_and, or_false, true_and, true_or, and_true]
  exact and_congr_right fun _ => (drop_some_eq r hi).not

theorem old_shift {k : ℕ} (i : Slot k) (hi : i ≠ Fin.last k) :
    oldCoordinate (finRotate (k+1) i) = shiftCoordinate (oldCoordinate i) := by
  have hh := coe_finRotate_of_ne_last hi
  change -((finRotate (k+1) i).val : ℤ)-1 = -(i.val : ℤ)-1-1
  omega

def cutVertices {k : ℕ} (S : Finset (Slot k)) (r c : Option (Slot k)) (n : ℕ) : Finset ℤ :=
  vertices S (n+1) \ ((r.map oldCoordinate).toFinset ∪ (c.map (fun _ => (0 : ℤ))).toFinset)

theorem mem_cutVertices {k : ℕ} (S : Finset (Slot k)) (r c : Option (Slot k))
    (n : ℕ) (x : ℤ) :
    x ∈ cutVertices S r c n ↔
      ((∃ i ∈ S, oldCoordinate i = x ∧ r ≠ some i) ∨
        (0 ≤ x ∧ x < n+1 ∧ (x ≠ 0 ∨ c = none))) := by
  have ho (i : Slot k) : oldCoordinate i < 0 := by unfold oldCoordinate; omega
  have hr : x ∈ (r.map oldCoordinate).toFinset ↔ ∃ i, r = some i ∧ oldCoordinate i = x := by
    cases r <;> simp [eq_comm]
  have hc : x ∈ (c.map (fun _ => (0 : ℤ))).toFinset ↔ x = 0 ∧ c ≠ none := by
    cases c <;> simp
  rw [cutVertices, mem_sdiff, mem_vertices, mem_union, hr, hc]
  push_cast
  constructor
  · rintro ⟨⟨i,hi,rfl⟩|⟨h₀,hn⟩, h⟩
    · exact Or.inl ⟨i,hi,rfl,fun he => h (Or.inl ⟨i,he,rfl⟩)⟩
    · exact Or.inr ⟨h₀,hn,by tauto⟩
  · rintro (⟨i,hi,rfl,hfree⟩|⟨h₀,hn,hfree⟩)
    · refine ⟨Or.inl ⟨i,hi,rfl⟩,?_⟩
      rintro (⟨j,hj,heq⟩|⟨heq,_⟩)
      · have hij := (oldEmbedding k).injective heq
        exact hfree (hij ▸ hj)
      · have hlt := ho i
        omega
    · refine ⟨Or.inr ⟨h₀,hn⟩,?_⟩
      rintro (⟨j,_,heq⟩|⟨heq,hne⟩)
      · have hlt := ho j
        omega
      · exact hne (hfree.resolve_left (fun h => h heq))

theorem cut_shift {k : ℕ} (S T : Finset (Slot k)) (r c : Option (Slot k))
    (hr : selectedOK S r) (hc : selectedOK T c) (n : ℕ) :
    (cutVertices S r c n).map shiftCoordinate.toEmbedding =
      vertices (consume (compulsoryPart S T) (dropMandatory r) (dropMandatory c)) n := by
  ext x
  simp only [mem_map, Equiv.toEmbedding_apply, mem_cutVertices, mem_vertices]
  constructor
  · rintro ⟨y, (⟨i,hi,rfl,hfree⟩|⟨h₀,hn,hy⟩), rfl⟩
    · have hne : i ≠ Fin.last k := by rintro rfl; exact hfree (hr.2 hi)
      exact Or.inl ⟨_,(shifted_kept S T r c i hne).mpr ⟨hi,hfree⟩,old_shift i hne⟩
    · by_cases h : y = 0
      · subst y
        exact Or.inl ⟨0,(zero_kept S T r c hc).mpr (hy.resolve_left (by simp)),rfl⟩
      · exact Or.inr ⟨by change 0 ≤ y-1; omega,by change y-1 < (n : ℤ); omega⟩
  · rintro (⟨i,hi,rfl⟩|⟨h₀,hn⟩)
    · by_cases hz : i = 0
      · subst i
        exact ⟨0,Or.inr ⟨by omega,by omega,Or.inr ((zero_kept S T r c hc).mp hi)⟩,rfl⟩
      · let j := (finRotate (k+1)).symm i
        have hj : finRotate (k+1) j = i := (finRotate (k+1)).apply_symm_apply i
        have hne : j ≠ Fin.last k := fun h => hz (hj.symm.trans ((last_of_rot_zero j).mpr h))
        rw [← hj] at hi ⊢
        have hh := (shifted_kept S T r c j hne).mp hi
        exact ⟨_,Or.inl ⟨j,hh.1,rfl,hh.2⟩,(old_shift j hne).symm⟩
    · exact ⟨x+1,Or.inr ⟨by omega,by omega,Or.inl (by omega)⟩,by change x+1-1=x; omega⟩

theorem left_cut {k n : ℕ} {s : Frontier k} (m : Picks s) :
    vertices s.val.1 (n+1) \ (pickedEdges m).image Prod.fst =
      cutVertices s.val.1 m.1.val m.2.val n := by
  unfold cutVertices pickedEdges
  cases hr : m.1.val <;> cases hc : m.2.val <;> simp [hr,hc,leftEdge,rightEdge,image_union]

theorem right_cut {k n : ℕ} {s : Frontier k} (m : Picks s) :
    vertices s.val.2 (n+1) \ (pickedEdges m).image Prod.snd =
      cutVertices s.val.2 m.2.val m.1.val n := by
  unfold cutVertices pickedEdges
  cases hr : m.1.val <;> cases hc : m.2.val <;>
    simp [hr,hc,leftEdge,rightEdge,image_union,union_comm]


theorem image_filter_not {α β : Type*} [DecidableEq β] (E : Finset α) (P : α → Prop)
    [DecidablePred P] (f : α → β) (h : (E : Set α).InjOn f) :
    (E.filter fun e => ¬P e).image f = E.image f \ (E.filter P).image f := by
  ext x
  simp only [mem_image, mem_filter, mem_sdiff]
  constructor
  · rintro ⟨e,⟨he,hn⟩,rfl⟩
    refine ⟨⟨e,he,rfl⟩,?_⟩
    rintro ⟨j,⟨hj,hP⟩,heq⟩
    exact hn ((h hj he heq) ▸ hP)
  · rintro ⟨⟨e,he,rfl⟩,hn⟩
    exact ⟨e,⟨he,fun hP => hn ⟨e,⟨he,hP⟩,rfl⟩⟩,rfl⟩

theorem matching_filter {L R : Finset ℤ} {P : SquareEdge → Prop} {E : Finset SquareEdge}
    (h : Matching L R P E) :
    Matching (L \ (E.filter recent).image Prod.fst) (R \ (E.filter recent).image Prod.snd)
      (fun e => P e ∧ ¬ recent e) (E.filter fun e => ¬recent e) := by
  refine ⟨?_,?_,?_,?_,?_⟩
  · rw [image_filter_not E recent Prod.fst h.2.2.1, h.1]
  · rw [image_filter_not E recent Prod.snd h.2.2.2.1, h.2.1]
  · intro a ha b hb hab
    exact h.2.2.1 (mem_filter.mp ha).1 (mem_filter.mp hb).1 hab
  · intro a ha b hb hab
    exact h.2.2.2.1 (mem_filter.mp ha).1 (mem_filter.mp hb).1 hab
  · intro e he
    obtain ⟨hm,hn⟩ := mem_filter.mp he
    exact ⟨h.2.2.2.2 e hm, hn⟩

theorem matching_join {L R : Finset ℤ} {P : SquareEdge → Prop} {S T : Finset SquareEdge}
    (hS : Matching (S.image Prod.fst) (S.image Prod.snd)
      (fun e => P e ∧ recent e ∧ e.1 ∈ L ∧ e.2 ∈ R) S)
    (hT : Matching (L \ S.image Prod.fst) (R \ S.image Prod.snd)
      (fun e => P e ∧ ¬recent e) T) :
    Matching L R P (S ∪ T) := by
  have hL : S.image Prod.fst ⊆ L := by
    intro x hx
    obtain ⟨e,he,rfl⟩ := mem_image.mp hx
    exact (hS.2.2.2.2 e he).2.2.1
  have hR : S.image Prod.snd ⊆ R := by
    intro x hx
    obtain ⟨e,he,rfl⟩ := mem_image.mp hx
    exact (hS.2.2.2.2 e he).2.2.2
  refine ⟨?_,?_,?_,?_,?_⟩
  · rw [image_union, hT.1, union_sdiff_of_subset hL]
  · rw [image_union, hT.2.1, union_sdiff_of_subset hR]
  · intro a ha b hb he
    rcases mem_union.mp ha with ha|ha <;> rcases mem_union.mp hb with hb|hb
    · exact hS.2.2.1 ha hb he
    · have h := mem_image_of_mem Prod.fst hb
      rw [hT.1] at h
      exact ((mem_sdiff.mp h).2 (he ▸ mem_image_of_mem _ ha)).elim
    · have h := mem_image_of_mem Prod.fst ha
      rw [hT.1] at h
      exact ((mem_sdiff.mp h).2 (he.symm ▸ mem_image_of_mem _ hb)).elim
    · exact hT.2.2.1 ha hb he
  · intro a ha b hb he
    rcases mem_union.mp ha with ha|ha <;> rcases mem_union.mp hb with hb|hb
    · exact hS.2.2.2.1 ha hb he
    · have h := mem_image_of_mem Prod.snd hb
      rw [hT.2.1] at h
      exact ((mem_sdiff.mp h).2 (he ▸ mem_image_of_mem _ ha)).elim
    · have h := mem_image_of_mem Prod.snd ha
      rw [hT.2.1] at h
      exact ((mem_sdiff.mp h).2 (he.symm ▸ mem_image_of_mem _ hb)).elim
    · exact hT.2.2.2.1 ha hb he
  · intro e he
    exact (mem_union.mp he).elim (fun h => (hS.2.2.2.2 e h).1)
      (fun h => (hT.2.2.2.2 e h).1)

def transferBoundary {k : ℕ} (s : Frontier k) (m : Picks s) : Frontier k :=
  applyMove (compulsory s) (picksEquiv s m)

theorem left_cut_shift {k n : ℕ} {s : Frontier k} (m : Picks s) :
    ((vertices s.val.1 (n+1) \ (pickedEdges m).image Prod.fst).map shiftCoordinate.toEmbedding) =
      vertices (transferBoundary s m).val.1 n := by
  rw [left_cut]
  exact cut_shift _ _ _ _ m.1.prop m.2.prop n

theorem right_cut_shift {k n : ℕ} {s : Frontier k} (m : Picks s) :
    ((vertices s.val.2 (n+1) \ (pickedEdges m).image Prod.snd).map shiftCoordinate.toEmbedding) =
      vertices (transferBoundary s m).val.2 n := by
  rw [right_cut]
  exact cut_shift _ _ _ _ m.2.prop m.1.prop n

theorem matching_map {L R : Finset ℤ} {P : SquareEdge → Prop} {E : Finset SquareEdge}
    (f : ℤ ≃ ℤ) (h : Matching L R P E) :
    Matching (L.map f.toEmbedding) (R.map f.toEmbedding)
      (fun e => P ((f.symm.prodCongr f.symm) e)) (E.map (f.prodCongr f).toEmbedding) := by
  have hL : (E.map (f.prodCongr f).toEmbedding).image Prod.fst =
      (E.image Prod.fst).map f.toEmbedding := by
    simp only [map_eq_image, image_image, Function.comp_def]
    rfl
  have hR : (E.map (f.prodCongr f).toEmbedding).image Prod.snd =
      (E.image Prod.snd).map f.toEmbedding := by
    simp only [map_eq_image, image_image, Function.comp_def]
    rfl
  refine ⟨hL.trans (congrArg _ h.1),hR.trans (congrArg _ h.2.1),?_,?_,?_⟩
  · intro a ha b hb he
    obtain ⟨i,hi,rfl⟩ := mem_map.mp ha
    obtain ⟨j,hj,rfl⟩ := mem_map.mp hb
    have heq : i = j := h.2.2.1 hi hj (f.injective he)
    rw [heq]
  · intro a ha b hb he
    obtain ⟨i,hi,rfl⟩ := mem_map.mp ha
    obtain ⟨j,hj,rfl⟩ := mem_map.mp hb
    have heq : i = j := h.2.2.2.1 hi hj (f.injective he)
    rw [heq]
  · intro e he
    obtain ⟨i,hi,rfl⟩ := mem_map.mp he
    rcases i with ⟨x,y⟩
    simpa [Equiv.prodCongr_apply] using h.2.2.2.2 (x,y) hi

theorem edge_shift_iff (k : ℕ) (e : SquareEdge) :
    edgeAllowed k (shiftEdge e) ↔ edgeAllowed k e ∧ ¬recent e := by
  change ((e.1-1 ≠ e.2-1) ∧ e.1-1 ≤ e.2-1+k+1 ∧ e.2-1 ≤ e.1-1+k+1 ∧
    (0 ≤ e.1-1 ∨ 0 ≤ e.2-1)) ↔ _
  unfold edgeAllowed recent
  omega

noncomputable def decompose {k n : ℕ} (s : Frontier k) (E : Completion s (n+1)) :
    Σ m : Picks s, Completion (transferBoundary s m) n := by
  let m := readPicks E
  refine ⟨m, ⟨(E.val.filter fun e => ¬recent e).map shiftEdge.toEmbedding,?_⟩⟩
  have h := matching_filter E.prop
  rw [← readPicks_edges E] at h
  have hh := matching_map shiftCoordinate h
  rw [left_cut_shift m, right_cut_shift m] at hh
  refine ⟨hh.1,hh.2.1,hh.2.2.1,hh.2.2.2.1,?_⟩
  intro e he
  have hgood := hh.2.2.2.2 e he
  apply (edge_shift_iff k (shiftEdge.symm e)).mpr at hgood
  rwa [Equiv.apply_symm_apply] at hgood

theorem map_shift_inv (s : Finset ℤ) :
    (s.map shiftCoordinate.toEmbedding).map shiftCoordinate.symm.toEmbedding = s := by
  ext x
  simp [mem_map, Equiv.symm_apply_eq]

theorem map_shiftEdge_inv (s : Finset SquareEdge) :
    (s.map shiftEdge.toEmbedding).map shiftEdge.symm.toEmbedding = s := by
  ext x
  simp [mem_map, Equiv.symm_apply_eq]

theorem map_shiftEdge_inv' (s : Finset SquareEdge) :
    (s.map shiftEdge.symm.toEmbedding).map shiftEdge.toEmbedding = s := by
  ext x
  simp [mem_map, Equiv.apply_eq_iff_eq_symm_apply]

noncomputable def assemble {k n : ℕ} (s : Frontier k)
    (z : Σ m : Picks s, Completion (transferBoundary s m) n) :
    Completion s (n+1) := by
  obtain ⟨m,F⟩ := z
  refine ⟨pickedEdges m ∪ F.val.map shiftEdge.symm.toEmbedding,?_⟩
  let E : Finset SquareEdge := F.val
  have hF : Matching (vertices (transferBoundary s m).val.1 n)
      (vertices (transferBoundary s m).val.2 n) (edgeAllowed k) E := F.prop
  have hh := matching_map shiftCoordinate.symm hF
  rw [← left_cut_shift (n := n) m, ← right_cut_shift (n := n) m, map_shift_inv, map_shift_inv] at hh
  have ht : Matching (vertices s.val.1 (n+1) \ (pickedEdges m).image Prod.fst)
      (vertices s.val.2 (n+1) \ (pickedEdges m).image Prod.snd)
      (fun e => edgeAllowed k e ∧ ¬recent e) (F.val.map shiftEdge.symm.toEmbedding) := by
    refine ⟨hh.1,hh.2.1,hh.2.2.1,hh.2.2.2.1,?_⟩
    intro e he
    exact (edge_shift_iff k e).mp (hh.2.2.2.2 e he)
  exact matching_join (pickedEdges_good m n) ht


theorem assemble_near {k n : ℕ} {s : Frontier k} (m : Picks s)
    (F : Completion (transferBoundary s m) n) :
    (assemble s ⟨m,F⟩).val.filter recent = pickedEdges m := by
  ext e
  change e ∈ (pickedEdges m ∪ F.val.map shiftEdge.symm.toEmbedding).filter recent ↔ _
  simp only [mem_filter, mem_union]
  constructor
  · rintro ⟨he,hr⟩
    rcases he with he|he
    · exact he
    · obtain ⟨j,hj,rfl⟩ := mem_map.mp he
      have h := (edge_shift_iff k (shiftEdge.symm j)).mp
        (by rw [Equiv.apply_symm_apply]; exact F.prop.2.2.2.2 j hj)
      exact (h.2 hr).elim
  · intro he
    exact ⟨Or.inl he,(pickedEdges_good m n).2.2.2.2 e he |>.2.1⟩

theorem assemble_far {k n : ℕ} {s : Frontier k} (m : Picks s)
    (F : Completion (transferBoundary s m) n) :
    ((assemble s ⟨m,F⟩).val.filter (fun e => ¬recent e)).map shiftEdge.toEmbedding = F.val := by
  have h : (assemble s ⟨m,F⟩).val.filter (fun e => ¬recent e) =
      F.val.map shiftEdge.symm.toEmbedding := by
    ext e
    change e ∈ (pickedEdges m ∪ F.val.map shiftEdge.symm.toEmbedding).filter (fun e => ¬recent e) ↔ _
    simp only [mem_filter, mem_union]
    constructor
    · rintro ⟨he, hr⟩
      exact he.resolve_left (fun h => hr ((pickedEdges_good m n).2.2.2.2 e h).2.1)
    · intro he
      refine ⟨Or.inr he,?_⟩
      obtain ⟨j,hj,rfl⟩ := mem_map.mp he
      exact ((edge_shift_iff k (shiftEdge.symm j)).mp
        (by rw [Equiv.apply_symm_apply]; exact F.prop.2.2.2.2 j hj)).2
  rw [h,map_shiftEdge_inv']

-- Splitting the matching at the next row and column records their matches to
-- exposed vertices. Translating the remaining coordinates gives a smaller completion.
noncomputable def completionEquiv {k n : ℕ} (s : Frontier k) :
    Completion s (n+1) ≃ Σ m : Picks s, Completion (transferBoundary s m) n where
  toFun := decompose s
  invFun := assemble s
  left_inv E := by
    apply Subtype.ext
    change pickedEdges (readPicks E) ∪
      (((E.val.filter fun e => ¬recent e).map shiftEdge.toEmbedding).map shiftEdge.symm.toEmbedding) = E.val
    rw [readPicks_edges, map_shiftEdge_inv]
    ext e
    simp only [mem_union, mem_filter]
    tauto
  right_inv z := by
    obtain ⟨m,F⟩ := z
    have h : readPicks (assemble s ⟨m,F⟩) = m :=
      pickedEdges_inj ((readPicks_edges _).trans (assemble_near m F))
    apply Sigma.ext h
    apply (Subtype.heq_iff_coe_eq (by
      intro x
      change Matching (vertices (transferBoundary s (readPicks (assemble s ⟨m,F⟩))).val.1 n)
          (vertices (transferBoundary s (readPicks (assemble s ⟨m,F⟩))).val.2 n) (edgeAllowed k) x ↔
        Matching (vertices (transferBoundary s m).val.1 n) (vertices (transferBoundary s m).val.2 n)
          (edgeAllowed k) x
      rw [h])).mpr
    exact assemble_far m F

theorem completion_zero_empty {k : ℕ} {s : Frontier k} (E : Completion s 0) :
    E.val = ∅ ∧ s = empty k := by
  have he : E.val = ∅ := by
    apply eq_empty_iff_forall_notMem.mpr
    intro e he
    have hL := mem_image_of_mem Prod.fst he
    have hR := mem_image_of_mem Prod.snd he
    rw [E.prop.1,mem_vertices] at hL
    rw [E.prop.2.1,mem_vertices] at hR
    have hsign := (E.prop.2.2.2.2 e he).2.2.2
    rcases hL with ⟨i,hi,hei⟩|⟨hx,hx'⟩
    · rcases hR with ⟨j,hj,hej⟩|⟨hy,hy'⟩
      · unfold oldCoordinate at hei hej
        omega
      · omega
    · omega
  have hrow : s.val.1 = ∅ := by
    apply eq_empty_iff_forall_notMem.mpr
    intro i hi
    have hm := (mem_vertices s.val.1 0 (oldCoordinate i)).mpr (Or.inl ⟨i,hi,rfl⟩)
    rw [← E.prop.1,he,image_empty] at hm
    exact notMem_empty _ hm
  have hcol : s.val.2 = ∅ := by
    apply eq_empty_iff_forall_notMem.mpr
    intro i hi
    have hm := (mem_vertices s.val.2 0 (oldCoordinate i)).mpr (Or.inl ⟨i,hi,rfl⟩)
    rw [← E.prop.2.1,he,image_empty] at hm
    exact notMem_empty _ hm
  exact ⟨he,Subtype.ext (Prod.ext hrow hcol)⟩

theorem completion_zero {k : ℕ} (s : Frontier k) :
    Fintype.card (Completion s 0) = if s = empty k then 1 else 0 := by
  by_cases h : s = empty k
  · subst s
    haveI : Unique (Completion (empty k) 0) := {
      default := ⟨∅, by simp [Matching,vertices,empty]⟩
      uniq := fun E => Subtype.ext (completion_zero_empty E).1 }
    simp
  · haveI : IsEmpty (Completion s 0) := ⟨fun E => h (completion_zero_empty E).2⟩
    simp [h]

theorem canonical_eq_empty {k : ℕ} (s : Frontier k) :
    canonical s = canonical (empty k) ↔ s = empty k := by
  have he : (canonical (empty k)).val = empty k := by
    rcases canonical_val (empty k) with h|h <;> exact h
  constructor
  · intro h
    have hval : (canonical s).val = empty k := (congrArg Subtype.val h).trans he
    rcases canonical_val s with h₁|h₂
    · exact h₁.symm.trans hval
    · have h3 := congrArg transpose (h₂.symm.trans hval)
      simpa only [transpose_transpose, show transpose (empty k) = empty k by rfl] using h3
  · rintro rfl
    rfl

def transposeMovesEquiv {k : ℕ} (s : Frontier k) :
    Moves s ≃ Moves (transpose s) where
  toFun := transposeMove
  invFun := transposeMove
  left_inv _ := rfl
  right_inv _ := rfl

theorem canon_move_sum {k : ℕ} (s : Frontier k) (f : Symmetric k → ℤ) :
    (∑ m : Moves s, f (canonical (applyMove s m))) =
      ∑ m : Moves (canonical s).val, f (canonical (applyMove (canonical s).val m)) := by
  let G := fun x : Frontier k => ∑ m : Moves x, f (canonical (applyMove x m))
  change G s = G (canonical s).val
  rcases canonical_val s with h|h
  · rw [h]
  · rw [h]
    unfold G
    apply Fintype.sum_equiv (transposeMovesEquiv s)
    intro m
    change f (canonical (applyMove s m)) = f (canonical (applyMove (transpose s) (transposeMove m)))
    rw [← transpose_applyMove,canonical_transpose]

theorem move_matrix_sum {k : ℕ} (s : Symmetric k) (f : Symmetric k → ℤ) :
    (∑ m : Moves s.val, f (canonical (applyMove s.val m))) =
      ∑ t : Symmetric k, moveMatrix k s t * f t := by
  let g (m : Moves s.val) := canonical (applyMove s.val m)
  change ∑ m : Moves s.val, f (g m) = _
  rw [← Finset.sum_fiberwise' (univ : Finset (Moves s.val)) g f]
  apply sum_congr rfl
  intro t _
  simp only [sum_const, nsmul_eq_mul]
  rfl

theorem count_completion {k : ℕ} (s : Frontier k) (n : ℕ) :
    (Fintype.card (Completion s n) : ℤ) =
      (transition k ^ n) (canonical s) (canonical (empty k)) := by
  induction n generalizing s with
  | zero =>
    rw [completion_zero, pow_zero, Matrix.one_apply]
    simp [canonical_eq_empty]
  | succ n ih =>
    rw [Fintype.card_congr (completionEquiv s),Fintype.card_sigma,Nat.cast_sum]
    simp_rw [ih]
    let f : Symmetric k → ℤ := fun t => (transition k ^ n) t (canonical (empty k))
    change ∑ m : Picks s, f (canonical (transferBoundary s m)) = _
    calc
      _ = ∑ m : Moves (compulsory s), f (canonical (applyMove (compulsory s) m)) :=
        Fintype.sum_equiv (picksEquiv s) _ _ (fun _ => rfl)
      _ = ∑ t : Symmetric k, moveMatrix k (canonical (compulsory s)) t * f t :=
        (canon_move_sum (compulsory s) f).trans (move_matrix_sum _ _)
      _ = (transition k ^ (n+1)) (canonical s) (canonical (empty k)) := by
        rw [pow_succ',Matrix.mul_apply]
        congr 2
        ext t
        change moveMatrix k (canonical (compulsory s)) t * f t =
          moveMatrix k (canonical (compulsory (canonical s).val)) t * f t
        rw [canonical_compulsory]


def BandOK (k n : ℕ) (p : Equiv.Perm (Fin n)) : Prop :=
  ∀ i : Fin n, 1 ≤ Int.natAbs ((p i : ℤ) - (i : ℤ)) ∧
    Int.natAbs ((p i : ℤ) - (i : ℤ)) ≤ k+1

theorem empty_vertices {k n : ℕ} (j : ℤ) :
    j ∈ vertices (empty k).val.1 n ↔ 0 ≤ j ∧ j < n := by
  rw [mem_vertices]
  simp [empty]

def permGraph {k n : ℕ} (p : {p // BandOK k n p}) : Completion (empty k) n := by
  let G := (univ : Finset (Fin n)).image fun i : Fin n => ((i : ℤ),(p.val i : ℤ))
  have hg (e : SquareEdge) : e ∈ G ↔ ∃ i : Fin n, e = ((i : ℤ),(p.val i : ℤ)) := by
    simp [G, eq_comm]
  refine ⟨G, ?_, ?_, ?_, ?_, ?_⟩
  · ext x
    rw [empty_vertices]
    constructor
    · rintro h
      obtain ⟨e,he,rfl⟩ := mem_image.mp h
      obtain ⟨i,rfl⟩ := (hg e).mp he
      have := i.isLt
      omega
    · rintro ⟨hx,hn⟩
      let i : Fin n := ⟨x.toNat,by omega⟩
      exact mem_image.mpr ⟨_,(hg _).mpr ⟨i,rfl⟩,by change (i.val : ℤ) = x; dsimp [i]; omega⟩
  · ext x
    change x ∈ G.image Prod.snd ↔ x ∈ vertices (empty k).val.1 n
    rw [empty_vertices]
    constructor
    · rintro h
      obtain ⟨e,he,rfl⟩ := mem_image.mp h
      obtain ⟨i,rfl⟩ := (hg e).mp he
      have := (p.val i).isLt
      omega
    · rintro ⟨hx,hn⟩
      let j : Fin n := ⟨x.toNat,by omega⟩
      let i := p.val.symm j
      refine mem_image.mpr ⟨_,(hg _).mpr ⟨i,rfl⟩,?_⟩
      change (p.val (p.val.symm j) : ℤ) = x
      rw [Equiv.apply_symm_apply]
      change (x.toNat : ℤ) = x
      omega
  · intro a ha b hb hab
    obtain ⟨i,rfl⟩ := (hg _).mp ha
    obtain ⟨j,rfl⟩ := (hg _).mp hb
    have h : i = j := Fin.ext (by change (i.val : ℤ) = j.val at hab; omega)
    rw [h]
  · intro a ha b hb hab
    obtain ⟨i,rfl⟩ := (hg _).mp ha
    obtain ⟨j,rfl⟩ := (hg _).mp hb
    have h : i = j := p.val.injective (Fin.ext (by
      change ((p.val i).val : ℤ) = (p.val j).val at hab
      omega))
    rw [h]
  · intro e he
    obtain ⟨i,rfl⟩ := (hg _).mp he
    have h := p.prop i
    unfold edgeAllowed
    simp only [Prod.fst, Prod.snd]
    omega

theorem permGraph_injective (k n : ℕ) : Function.Injective (@permGraph k n) := by
  intro p q h
  apply Subtype.ext
  apply Equiv.ext
  intro i
  have ep : ((i : ℤ),(p.val i : ℤ)) ∈ (permGraph p).val :=
    mem_image_of_mem (fun j : Fin n => ((j : ℤ),(p.val j : ℤ))) (mem_univ i)
  rw [h] at ep
  change ((i : ℤ),(p.val i : ℤ)) ∈
    (univ : Finset (Fin n)).image (fun j : Fin n => ((j : ℤ),(q.val j : ℤ))) at ep
  obtain ⟨j,_,he⟩ := mem_image.mp ep
  have he₁ := congrArg Prod.fst he
  have he₂ := congrArg Prod.snd he
  have heq : j = i := Fin.ext (by change (j.val : ℤ) = i.val at he₁; omega)
  subst j
  exact Fin.ext (by change ((q.val i).val : ℤ) = (p.val i).val at he₂; omega)

theorem permGraph_surjective (k n : ℕ) : Function.Surjective (@permGraph k n) := by
  classical
  intro E
  have row (i : Fin n) : ∃ y : ℤ, ((i : ℤ),y) ∈ E.val := by
    have h : (i : ℤ) ∈ vertices (empty k).val.1 n := (empty_vertices _).mpr
      ⟨by omega,by have := i.isLt; omega⟩
    rw [← E.prop.1] at h
    obtain ⟨⟨x,y⟩,he,hi⟩ := mem_image.mp h
    change x = (i : ℤ) at hi
    subst x
    exact ⟨y,he⟩
  have hc (i : Fin n) : 0 ≤ (row i).choose ∧ (row i).choose < n := by
    have h := mem_image_of_mem Prod.snd (row i).choose_spec
    rw [E.prop.2.1] at h
    exact (empty_vertices _).mp h
  let f (i : Fin n) : Fin n := ⟨(row i).choose.toNat,by have := hc i; omega⟩
  have hf (i : Fin n) : (f i : ℤ) = (row i).choose := by
    have := (hc i).1
    change ((row i).choose.toNat : ℤ) = (row i).choose
    omega
  have hfe (i : Fin n) : ((i : ℤ),(f i : ℤ)) ∈ E.val := by rw [hf]; exact (row i).choose_spec
  have hinj : Function.Injective f := by
    intro i j h
    have he : (f i : ℤ) = (f j : ℤ) := congrArg (fun x : Fin n => (x : ℤ)) h
    have hi := congrArg Prod.fst (E.prop.2.2.2.1 (hfe i) (hfe j) he)
    exact Fin.ext (by change (i.val : ℤ) = j.val at hi; omega)
  let p := Equiv.ofBijective f ⟨hinj, Finite.surjective_of_injective hinj⟩
  have hband : BandOK k n p := by
    intro i
    change 1 ≤ Int.natAbs ((f i : ℤ)-(i : ℤ)) ∧ Int.natAbs ((f i : ℤ)-(i : ℤ)) ≤ k+1
    have h := E.prop.2.2.2.2 _ (hfe i)
    unfold edgeAllowed at h
    simp only [Prod.fst, Prod.snd] at h
    omega
  refine ⟨⟨p,hband⟩, Subtype.ext ?_⟩
  ext e
  change e ∈ (univ : Finset (Fin n)).image (fun i : Fin n => ((i : ℤ),(f i : ℤ))) ↔ e ∈ E.val
  constructor
  · intro h
    obtain ⟨i,_,rfl⟩ := mem_image.mp h
    exact hfe i
  · intro h
    have hx := mem_image_of_mem Prod.fst h
    rw [E.prop.1,empty_vertices] at hx
    let i : Fin n := ⟨e.1.toNat,by omega⟩
    have hi : (i : ℤ) = e.1 := by change (e.1.toNat : ℤ) = e.1; omega
    exact mem_image.mpr ⟨i,mem_univ _,E.prop.2.2.1 (hfe i) h hi⟩

theorem completion_perm_card (k n : ℕ) :
    Fintype.card (Completion (empty k) n) = Fintype.card {p // BandOK k n p} :=
  (Fintype.card_congr (Equiv.ofBijective _ ⟨permGraph_injective k n, permGraph_surjective k n⟩)).symm

end OMA.P_oeis_a259776

namespace A259782Upper

open OMA.P_oeis_a259776

open OMA.S_oeis_a259782 (sequence)

theorem distance (a b : Nat) : Int.natAbs ((a : ℤ)-b) = Nat.dist a b := by
  rcases le_total a b with h | h
  · rw [Int.natAbs_natCast_sub_natCast_of_le h,Nat.dist_eq_sub_of_le h]
  · rw [Int.natAbs_natCast_sub_natCast_of_ge h,Nat.dist_eq_sub_of_le_right h]

theorem band_iff (n : Nat) (p : Equiv.Perm (Fin n)) :
    BandOK 8 n p ↔ ∀ i : Fin n, p i ≠ i ∧ Nat.dist (p i).val i.val ≤ 9 := by
  unfold BandOK
  simp only [distance]
  constructor
  · intro h i
    obtain ⟨h₀,h₁⟩ := h i
    refine ⟨?_, h₁⟩
    intro he
    rw [he, Nat.dist_eq_zero rfl] at h₀
    omega
  · intro h i
    obtain ⟨h₀,h₁⟩ := h i
    refine ⟨?_,h₁⟩
    by_contra hh
    apply h₀
    apply Fin.ext
    exact Nat.eq_of_dist_eq_zero (by omega)

noncomputable def start : Symmetric 8 := canonical (empty 8)

theorem count_transfer (n : Nat) :
    (sequence n : ℤ) = (transition 8 ^ n) start start := by
  classical
  rw [start,← count_completion,completion_perm_card]
  congr 1
  unfold OMA.S_oeis_a259782.sequence
  exact (Fintype.card_of_subtype _ (by intro p; simp [band_iff])).symm

theorem upper_integer : ∃ c : Fin 24566 → ℤ, c 0 ≠ 0 ∧
    ∀ n : Nat, (sequence (n+24566) : ℤ) =
      ∑ j : Fin 24566, c j * (sequence (n+j.val) : ℤ) := by
  have hd : Fintype.card (Symmetric 8) = 24566 := by rw [card_symmetric]; decide
  have h := matrix_sequence_recurrence (transition 8) (transition_det_ne_zero 8) start start
  rw [hd] at h
  obtain ⟨c,⟨_,hc⟩,hrec⟩ := h
  refine ⟨c,hc,?_⟩
  intro n
  simpa only [←count_transfer] using hrec n

end A259782Upper

namespace A259782Packed

-- Three bits per state coefficient. Valid coefficients are 0, 1 and 2.
def laneMask (count : Nat) : Nat := (1 <<< (3 * count)) - 1

/-- Repeat a word in adjacent blocks of a fixed length. -/
def repeatBlock (word period : Nat) : Nat → Nat
  | 0 => word
  | levels+1 =>
    let half := repeatBlock word period levels
    half ||| (half <<< (3 * (period <<< levels)))

def fullMask (width : Nat) : Nat := laneMask (1 <<< (2 * width))

def addressMask (width bit : Nat) : Nat :=
  let span := 1 <<< bit
  repeatBlock ((laneMask span) <<< (3 * span)) (2 * span) (2 * width - (bit+1))

abbrev SwapEntry := Nat × Nat × Nat × Nat
abbrev FlipEntry := Nat × Nat × Nat
abbrev MoveEntry := Nat × Nat

structure Layout where
  ones : Nat
  swaps : List SwapEntry
  flips : List FlipEntry
  moves : List MoveEntry

def layout (width : Nat) : Layout :=
  let full := fullMask width
  let address := addressMask width
  let swaps := ((List.range (2 * width - 1)).reverse).map fun i =>
    let low := address i
    let high := address (i+1)
    (full ^^^ (low ^^^ high), low &&& (full ^^^ high),
      high &&& (full ^^^ low), 1 <<< i)
  let flips := [0,width].map fun i => (full ^^^ address i, address i, 1 <<< i)
  let move := fun i j => (address i &&& address j, (1 <<< i) + (1 <<< j))
  let moves := (List.range (width-1)).map (fun i => move (i+1) width) ++
    (List.range (width-1)).map (fun i => move (width+i+1) 0)
  ⟨repeatBlock 1 1 (2*width), swaps, flips, moves⟩

def madd (ones a b : Nat) : Nat :=
  let summed := a + b
  let large := ((summed + ones) &&& (ones <<< 2)) >>> 2
  summed - 3 * large

def applySwap (ones word : Nat) (entry : SwapEntry) : Nat :=
  let (same, low, high, shift) := entry
  madd ones (word &&& same)
    (madd ones ((word &&& low) <<< (3*shift)) ((word &&& high) >>> (3*shift)))

def applyFlip (ones word : Nat) (entry : FlipEntry) : Nat :=
  let (low, high, shift) := entry
  madd ones ((word &&& low) <<< (3*shift)) ((word &&& high) >>> (3*shift))

def applyMove (ones word : Nat) (entry : MoveEntry) : Nat :=
  let (mask, shift) := entry
  madd ones word ((word &&& mask) >>> (3*shift))

def step (pre : Layout) (word : Nat) : Nat :=
  let rotated := pre.swaps.foldl (applySwap pre.ones) word
  let compelled := pre.flips.foldl (applyFlip pre.ones) rotated
  pre.moves.foldl (applyMove pre.ones) compelled

def lane (word state : Nat) : Nat := (word >>> (3 * state)) % 8

def loop (pre : Layout) : Nat → Nat → Nat → Nat → Nat
  | 0, _, packed, _ => packed
  | count+1, word, packed, place =>
    loop pre count (step pre word) (packed + (lane word 0) * place) (place <<< 2)

def moments (width count : Nat) : Nat := loop (layout width) count 1 0 1

end A259782Packed

namespace A259782Packed

theorem lane_digit (word i : Nat) : lane word i = (word / 8^i) % 8 := by
  simp only [lane,Nat.shiftRight_eq_div_pow,pow_mul]
  rfl

theorem lane_zero (word : Nat) : lane word 0 = word % 8 := by simp [lane_digit]

theorem lane_next (word i : Nat) : lane word (i+1) = lane (word/8) i := by
  rw [lane_digit,lane_digit,Nat.div_div_eq_div_mul,pow_succ,Nat.mul_comm (8^i) 8]

theorem lane_lt_eight (word i : Nat) : lane word i < 8 := Nat.mod_lt _ (by decide)

theorem lane_shr (word i j : Nat) : lane (word >>> (3*j)) i = lane word (i+j) := by
  simp only [lane,Nat.mul_add,Nat.shiftRight_add]
  rw [show (word >>> (3*j)) >>> (3*i) = (word >>> (3*i)) >>> (3*j) by
        rw [← Nat.shiftRight_add, ← Nat.shiftRight_add, Nat.add_comm (3*j)]]

theorem lane_shl (word i j : Nat) :
    lane (word <<< (3*j)) i = if j ≤ i then lane word (i-j) else 0 := by
  split
  · rename_i h
    have he := lane_shr (word <<< (3*j)) (i-j) j
    rw [Nat.shiftLeft_shiftRight, Nat.sub_add_cancel h] at he
    exact he.symm
  · rename_i h
    have hh : 3*j = 3*(i+1)+3*(j-(i+1)) := by omega
    have hw : word <<< (3*j) = (word <<< (3*(j-(i+1)))) <<< (3*(i+1)) := by
      rw [← Nat.shiftLeft_add]
      congr 1
      omega
    rw [hw, lane_digit, Nat.shiftLeft_eq, pow_mul]
    change ((word <<< (3*(j-(i+1)))) * 8^(i+1) / 8^i) % 8 = 0
    rw [pow_succ, ← Nat.mul_assoc, Nat.mul_right_comm,
      Nat.mul_div_cancel _ (Nat.pow_pos (by decide))]
    simp

theorem lane_and (a b i : Nat) : lane (a &&& b) i = lane a i &&& lane b i := by
  simp only [lane, Nat.shiftRight_and_distrib]
  exact Nat.and_mod_two_pow (n := 3)

theorem lane_or (a b i : Nat) : lane (a ||| b) i = lane a i ||| lane b i := by
  simp only [lane, Nat.shiftRight_or_distrib]
  exact Nat.bitwise_mod_two_pow (n := 3)

theorem lane_add (a b : Nat) (h : ∀ i, lane a i + lane b i < 8) (i : Nat) :
    lane (a+b) i = lane a i + lane b i := by
  induction i generalizing a b with
  | zero =>
      have h0 := h 0
      simp only [lane_zero] at *
      rw [Nat.add_mod, Nat.mod_eq_of_lt h0]
  | succ i ih =>
      have h0 : a%8+b%8 < 8 := by simpa only [lane_zero] using h 0
      rw [lane_next,lane_next,lane_next,Nat.add_div_eq_of_add_mod_lt h0]
      exact ih (a/8) (b/8) (fun j => by simpa only [← lane_next] using h (j+1))

theorem lane_dominance (bound a b : Nat) (hab : a+b=bound)
    (h : ∀ i, lane b i ≤ lane a i) : b ≤ a := by
  induction bound using Nat.strong_induction_on generalizing a b with
  | _ bound ih =>
    by_cases h0 : bound=0
    · omega
    have hq : a/8+b/8 < bound := by omega
    have hbq := ih (a/8+b/8) hq (a/8) (b/8) rfl (fun j => by
      simpa only [← lane_next] using h (j+1))
    have hr : b%8 ≤ a%8 := by simpa only [lane_zero] using h 0
    omega

theorem lane_sub (a b : Nat) (h : ∀ i, lane b i ≤ lane a i) (i : Nat) :
    lane (a-b) i = lane a i - lane b i := by
  have decomp (x y : Nat) (hh : ∀ j, lane y j ≤ lane x j) :
      x-y = (x%8-y%8) + 8*(x/8-y/8) := by
    have hxy := lane_dominance (x+y) x y rfl hh
    have hr : y%8 ≤ x%8 := by simpa only [lane_zero] using hh 0
    omega
  induction i generalizing a b with
  | zero =>
      simp only [lane_zero]
      rw [decomp a b h, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt (by omega)]
  | succ i ih =>
      rw [lane_next,lane_next,lane_next,decomp a b h,Nat.add_mul_div_left _ _ (by decide),
        Nat.div_eq_of_lt (by omega : a%8-b%8 < 8),zero_add]
      exact ih (a/8) (b/8) (fun j => by simpa only [← lane_next] using h (j+1))

theorem lane_three (a : Nat) (h : ∀ i, lane a i ≤ 1) (i : Nat) :
    lane (3*a) i = 3*lane a i := by
  have hpair (j : Nat) : lane a j + lane a j < 8 := by have := h j; omega
  have hlast (j : Nat) : lane (a+a) j + lane a j < 8 := by
    have hh := h j
    rw [lane_add a a hpair j]
    omega
  rw [show 3*a = (a+a)+a by omega,lane_add (a+a) a hlast,lane_add a a hpair]
  omega

theorem lane_four (a : Nat) (h : ∀ i, lane a i ≤ 1) (i : Nat) :
    lane (a <<< 2) i = 4*lane a i := by
  have hpair (j : Nat) : lane a j + lane a j < 8 := by have := h j; omega
  have hlast (j : Nat) : lane (a+a) j + lane (a+a) j < 8 := by
    have hh := h j
    rw [lane_add a a hpair j]
    omega
  rw [Nat.shiftLeft_eq,show a*2^2 = (a+a)+(a+a) by omega,
    lane_add (a+a) (a+a) hlast,lane_add a a hpair]
  omega

theorem lane_shr_two (a : Nat) (h : ∀ j, 4 ∣ lane a j) (i : Nat) :
    lane (a >>> 2) i = lane a i / 4 := by
  have hnext := h (i+1)
  rw [lane_digit,pow_succ,← Nat.div_div_eq_div_mul] at hnext
  have hrs : (a / 8^i / 8) % 4 = 0 := by
    have := Nat.dvd_iff_mod_eq_zero.mp hnext
    omega
  rw [lane_digit,lane_digit,Nat.shiftRight_eq_div_pow,Nat.div_div_eq_div_mul,
    Nat.mul_comm 4 (8^i),← Nat.div_div_eq_div_mul]
  generalize a / 8^i = z at *
  omega

private theorem thresholdFacts :
    ∀ x : Fin 5, ∀ one : Fin 2,
      let marked := (x.val+one.val) &&& (4*one.val)
      4 ∣ marked ∧ marked / 4 ≤ 1 ∧
        ((one.val=0 → x.val=0) →
          3*(marked / 4) ≤ x.val ∧ x.val-3*(marked / 4) = x.val%3) := by decide

theorem lane_mod_add (ones a b : Nat)
    (hon : ∀ j, lane ones j ≤ 1)
    (ha : ∀ j, lane a j < 3) (hb : ∀ j, lane b j < 3)
    (hc : ∀ j, lane ones j = 0 → lane a j + lane b j = 0) (i : Nat) :
    lane (let summed := a+b
          let large := ((summed+ones) &&& (ones <<< 2)) >>> 2
          summed-3*large) i = (lane a i + lane b i)%3 := by
  let summed := a+b
  let marked := (summed+ones) &&& (ones <<< 2)
  let large := marked >>> 2
  have hs (j : Nat) : lane summed j = lane a j+lane b j :=
    lane_add a b (fun k => by have := ha k; have := hb k; omega) j
  have hm (j : Nat) :
      lane marked j = (lane summed j+lane ones j) &&& (4*lane ones j) := by
    dsimp only [marked]
    rw [lane_and, lane_four ones hon]
    rw [lane_add]
    intro k
    have := ha k
    have := hb k
    have := hon k
    rw [hs]
    omega
  have hbound (j : Nat) : lane summed j < 5 := by
    rw [hs]
    have := ha j
    have := hb j
    omega
  have ht (j : Nat) :
      4 ∣ lane marked j ∧ lane marked j/4 ≤ 1 ∧
        (3*(lane marked j/4) ≤ lane summed j ∧
          lane summed j-3*(lane marked j/4) = lane summed j%3) := by
    rw [hm]
    obtain ⟨hd,hf,hp⟩ := thresholdFacts ⟨lane summed j,hbound j⟩
      ⟨lane ones j,by have := hon j; omega⟩
    exact ⟨hd,hf,hp (fun h => (hs j).trans (hc j h))⟩
  have hl (j : Nat) : lane large j = lane marked j/4 :=
    lane_shr_two marked (fun j => (ht j).1) j
  have hlarge (j : Nat) : lane large j ≤ 1 := by rw [hl]; exact (ht j).2.1
  change lane (summed-3*large) i = (lane a i+lane b i)%3
  rw [lane_sub, lane_three large hlarge, hl, ← hs]
  · exact (ht i).2.2.2
  · intro j
    rw [lane_three large hlarge, hl]
    exact (ht j).2.2.1

end A259782Packed

namespace A259782Packed

theorem lane_xor (a b i : Nat) : lane (a ^^^ b) i = lane a i ^^^ lane b i := by
  simp only [lane, Nat.shiftRight_xor_distrib]
  exact Nat.bitwise_mod_two_pow (n := 3)

theorem lane_mask (n i : Nat) : lane (laneMask n) i = if i < n then 7 else 0 := by
  unfold lane laneMask
  rw [Nat.one_shiftLeft, show 8 = 2^3 by decide]
  apply Nat.eq_of_testBit_eq
  intro j
  rw [Nat.testBit_mod_two_pow, Nat.testBit_shiftRight, Nat.testBit_two_pow_sub_one]
  by_cases hi : i < n
  · rw [if_pos hi, show (7 : Nat) = 2^3-1 by decide, Nat.testBit_two_pow_sub_one]
    by_cases hj : j < 3
    · simp [hj, show 3*i+j < 3*n by omega]
    · simp [hj]
  · rw [if_neg hi]
    simp [show ¬ 3*i+j < 3*n by omega]

def Sliced (x : Nat) : Prop := ∀ i, lane x i = 0 ∨ lane x i = 7

theorem Sliced.and {a b : Nat} (ha : Sliced a) (hb : Sliced b) : Sliced (a &&& b) := by
  intro i
  rw [lane_and]
  rcases ha i with h|h <;> rcases hb i with k|k <;> simp [h,k]

theorem Sliced.or {a b : Nat} (ha : Sliced a) (hb : Sliced b) : Sliced (a ||| b) := by
  intro i
  rw [lane_or]
  rcases ha i with h|h <;> rcases hb i with k|k <;> simp [h,k]

theorem Sliced.xor {a b : Nat} (ha : Sliced a) (hb : Sliced b) : Sliced (a ^^^ b) := by
  intro i
  rw [lane_xor]
  rcases ha i with h|h <;> rcases hb i with k|k <;> simp [h,k]

theorem Sliced.shl {a : Nat} (ha : Sliced a) (j : Nat) : Sliced (a <<< (3*j)) := by
  intro i
  rw [lane_shl]
  split
  · exact ha _
  · exact Or.inl rfl

theorem Sliced.repeat {a : Nat} (ha : Sliced a) (period levels : Nat) :
    Sliced (repeatBlock a period levels) := by
  induction levels with
  | zero => exact ha
  | succ n ih => exact ih.or (ih.shl _)

theorem sliced_laneMask (n : Nat) : Sliced (laneMask n) := by
  intro i
  rw [lane_mask]
  split
  · exact Or.inr rfl
  · exact Or.inl rfl

theorem sliced_addressMask (width bit : Nat) : Sliced (addressMask width bit) :=
  ((sliced_laneMask _).shl _).repeat _ _

theorem lane_repeat_one (levels i : Nat) :
    lane (repeatBlock 1 1 levels) i = if i < (1 <<< levels) then 1 else 0 := by
  induction levels generalizing i with
  | zero =>
      simp only [repeatBlock, Nat.shiftLeft_zero]
      by_cases h : i < 1
      · have hi : i=0 := by omega
        simp [hi,lane]
      · rw [if_neg h, lane_digit]
        have he : 1 < 8^i := by
          exact Nat.one_lt_pow (by omega) (by decide)
        simp [Nat.div_eq_of_lt he]
  | succ k ih =>
      let half := 1 <<< k
      have he : 1 <<< (k+1) = half+half := by
        rw [Nat.shiftLeft_add]
        simp [half,Nat.shiftLeft_eq,Nat.mul_two]
      rw [repeatBlock, he, lane_or, lane_shl]
      change (lane (repeatBlock 1 1 k) i |||
        (if half ≤ i then lane (repeatBlock 1 1 k) (i-half) else 0)) = _
      by_cases h : i < half
      · rw [if_neg (not_le.mpr h), ih, if_pos h, Nat.or_zero,
          if_pos (by omega : i < half+half)]
      · have hh : half ≤ i := by omega
        rw [if_pos hh, ih, if_neg h, Nat.zero_or, ih]
        by_cases h' : i < half+half
        · rw [if_pos h', if_pos (by omega : i-half < half)]
        · rw [if_neg h', if_neg (by omega : ¬ i-half < half)]

theorem lane_layout_ones (width i : Nat) :
    lane (layout width).ones i = if i < (1 <<< (2*width)) then 1 else 0 :=
  lane_repeat_one _ _

end A259782Packed

namespace A259782Packed

abbrev Field3 := ZMod 3
abbrev Vector := Nat → Field3
abbrev Operator := Vector →ₗ[Field3] Vector

def decodeWord (w : Nat) : Vector := fun i => (lane w i : Field3)

def Outside (n w : Nat) : Prop := ∀ i, n ≤ i → lane w i = 0

def Valid (n w : Nat) : Prop := Outside n w ∧ ∀ i, lane w i < 3

theorem outside_of_lt (n w : Nat) (h : w < 8^n) : Outside n w := by
  intro i hi
  rw [lane_digit, Nat.div_eq_of_lt (h.trans_le (Nat.pow_le_pow_right (by decide) hi))]

theorem Sliced.and_lane {mask : Nat} (hm : Sliced mask) (word j i : Nat) :
    (lane word j &&& lane mask i) = if lane mask i = 7 then lane word j else 0 := by
  rcases hm i with h|h
  · simp [h]
  · simp only [h, if_pos]
    exact Nat.and_two_pow_sub_one_of_lt_two_pow (n := 3) (lane_lt_eight word j)

def pick (mask : Nat) (source : Nat → Nat) : Operator where
  toFun f i := if lane mask i = 7 then f (source i) else 0
  map_add' f g := by funext i; simp; split <;> simp_all
  map_smul' c f := by funext i; simp

def Implements (n : Nat) (run : Nat → Nat) (T : Operator) : Prop :=
  ∀ w, Valid n w → Valid n (run w) ∧ decodeWord (run w) = T (decodeWord w)

theorem implements_masked {n mask : Nat} {run : Nat → Nat} {source : Nat → Nat}
    (hs : Sliced mask) (ho : Outside n mask)
    (hr : ∀ word i, lane (run word) i = (lane word (source i) &&& lane mask i)) :
    Implements n run (pick mask source) := by
  intro w hw
  have he (i : Nat) : lane (run w) i = if lane mask i = 7 then lane w (source i) else 0 :=
    (hr w i).trans (hs.and_lane w (source i) i)
  refine ⟨⟨?_,?_⟩,?_⟩
  · intro i hn
    simp [he,ho i hn]
  · intro i
    rw [he]
    split
    · exact hw.2 _
    · decide
  · funext i
    change (lane (run w) i : Field3) = if lane mask i = 7 then (lane w (source i) : Field3) else 0
    rw [he]
    split <;> simp

def cutWord (mask word : Nat) : Nat := word &&& mask
def leftWord (mask s word : Nat) : Nat := (word &&& mask) <<< (3*s)
def rightWord (mask s word : Nat) : Nat := (word &&& mask) >>> (3*s)

def cutLin (mask : Nat) : Operator := pick mask id
def leftLin (mask s : Nat) : Operator := pick (mask <<< (3*s)) (·-s)
def rightLin (mask s : Nat) : Operator := pick (mask >>> (3*s)) (·+s)

theorem Sliced.shr {mask : Nat} (hm : Sliced mask) (s : Nat) :
    Sliced (mask >>> (3*s)) := fun i => (lane_shr mask i s).symm ▸ hm (i+s)

theorem implements_cut {n mask : Nat} (hs : Sliced mask) (ho : Outside n mask) :
    Implements n (cutWord mask) (cutLin mask) :=
  implements_masked hs ho (fun w i => lane_and w mask i)

theorem implements_left {n mask s : Nat} (hs : Sliced mask)
    (ho : Outside n (mask <<< (3*s))) :
    Implements n (leftWord mask s) (leftLin mask s) := by
  apply implements_masked (hs.shl s) ho
  intro w i
  unfold leftWord
  rw [lane_shl, lane_shl]
  split <;> simp_all [lane_and]

theorem implements_right {n mask s : Nat} (hs : Sliced mask)
    (ho : Outside n (mask >>> (3*s))) :
    Implements n (rightWord mask s) (rightLin mask s) := by
  apply implements_masked (hs.shr s) ho
  intro w i
  simp only [rightWord, lane_shr, lane_and]

theorem madd_valid_decode {n ones a b : Nat}
    (hon : ∀ i, lane ones i = if i < n then 1 else 0)
    (ha : Valid n a) (hb : Valid n b) :
    Valid n (madd ones a b) ∧ decodeWord (madd ones a b) = decodeWord a + decodeWord b := by
  obtain ⟨hfo,hfv⟩ := ha
  obtain ⟨hgo,hgv⟩ := hb
  have hov (i : Nat) : lane ones i ≤ 1 := by rw [hon]; split <;> decide
  have hc (i : Nat) (hi : lane ones i = 0) : lane a i + lane b i = 0 := by
    have hi' : n ≤ i := by
      by_contra h
      rw [hon, if_pos (by omega : i < n)] at hi
      contradiction
    rw [hfo i hi',hgo i hi']
  have he (i : Nat) : lane (madd ones a b) i = (lane a i + lane b i)%3 :=
    lane_mod_add ones a b hov hfv hgv hc i
  refine ⟨⟨?_,?_⟩,?_⟩
  · intro i hi
    simp [he,hfo i hi,hgo i hi]
  · intro i
    rw [he]
    exact Nat.mod_lt _ (by decide)
  · funext i
    change (lane (madd ones a b) i : Field3) = (lane a i : Field3) + (lane b i : Field3)
    rw [he, ZMod.natCast_mod, Nat.cast_add]

theorem Implements.add {n ones : Nat} {f g : Nat → Nat} {F G : Operator}
    (hon : ∀ i, lane ones i = if i < n then 1 else 0)
    (hf : Implements n f F) (hg : Implements n g G) :
    Implements n (fun w => madd ones (f w) (g w)) (F + G) := by
  intro w hw
  obtain ⟨hfv,hfe⟩ := hf w hw
  obtain ⟨hgv,hge⟩ := hg w hw
  obtain ⟨hv,he⟩ := madd_valid_decode hon hfv hgv
  refine ⟨hv,?_⟩
  rw [he,hfe,hge]
  rfl

theorem Implements.comp {n : Nat} {f g : Nat → Nat} {F G : Operator}
    (hf : Implements n f F) (hg : Implements n g G) :
    Implements n (f ∘ g) (F.comp G) := by
  intro w hw
  obtain ⟨hv,he⟩ := hg w hw
  obtain ⟨hv',he'⟩ := hf (g w) hv
  exact ⟨hv',by simpa only [Function.comp_apply, LinearMap.comp_apply, he] using he'⟩

theorem implements_id (n : Nat) : Implements n id LinearMap.id := by
  intro w hw
  exact ⟨hw,rfl⟩

def foldLin {α : Type*} (map : α → Operator) (xs : List α) : Operator :=
  xs.foldl (fun T e => (map e).comp T) LinearMap.id

theorem implements_fold {α : Type*} {n : Nat} {run : Nat → α → Nat}
    {map : α → Operator} (xs : List α)
    (h : ∀ e ∈ xs, Implements n (run · e) (map e)) :
    Implements n (fun w => xs.foldl run w) (foldLin map xs) := by
  intro w hw
  unfold foldLin
  suffices aux : ∀ (ys : List α) (T : Operator) (u : Nat),
      (∀ e ∈ ys, Implements n (run · e) (map e)) →
      Valid n u → decodeWord u = T (decodeWord w) →
      Valid n (ys.foldl run u) ∧
        decodeWord (ys.foldl run u) = (ys.foldl (fun S e => (map e).comp S) T) (decodeWord w) by
    exact aux xs LinearMap.id w h hw rfl
  intro ys
  induction ys with
  | nil => intro T u _ hu he; exact ⟨hu,he⟩
  | cons a as ih =>
      intro T u h' hu he
      obtain ⟨hv',he'⟩ := h' a (by simp) u hu
      exact ih ((map a).comp T) (run u a) (fun e hm => h' e (by simp [hm])) hv'
        (by simpa only [he, LinearMap.comp_apply] using he')

end A259782Packed

namespace A259782Packed

def swapLin (e : SwapEntry) : Operator :=
  let (same, low, high, shift) := e
  cutLin same + (leftLin low shift + rightLin high shift)

def flipLin (e : FlipEntry) : Operator :=
  let (low, high, shift) := e
  leftLin low shift + rightLin high shift

def moveLin (e : MoveEntry) : Operator :=
  let (mask, shift) := e
  LinearMap.id + rightLin mask shift

def stepLin (pre : Layout) : Operator :=
  (foldLin moveLin pre.moves).comp
    ((foldLin flipLin pre.flips).comp (foldLin swapLin pre.swaps))

def swapMasksOK (n : Nat) : SwapEntry → Bool
  | (same, low, high, shift) =>
    decide (same < 8^n ∧ (low <<< (3*shift)) < 8^n ∧ (high >>> (3*shift)) < 8^n)

def flipMasksOK (n : Nat) : FlipEntry → Bool
  | (low, high, shift) => decide ((low <<< (3*shift)) < 8^n ∧ (high >>> (3*shift)) < 8^n)

def moveMasksOK (n : Nat) : MoveEntry → Bool
  | (mask, shift) => decide ((mask >>> (3*shift)) < 8^n)

theorem layout_slice_swap (width : Nat)
    {e : SwapEntry} (he : e ∈ (layout width).swaps) :
    Sliced e.1 ∧ Sliced e.2.1 ∧ Sliced e.2.2.1 := by
  have hs : Sliced (fullMask width) := sliced_laneMask _
  change e ∈ ((List.range (2*width-1)).reverse).map _ at he
  obtain ⟨j, _, rfl⟩ := List.mem_map.mp he
  exact ⟨hs.xor ((sliced_addressMask width j).xor (sliced_addressMask width (j+1))),
    (sliced_addressMask width j).and (hs.xor (sliced_addressMask width (j+1))),
    (sliced_addressMask width (j+1)).and (hs.xor (sliced_addressMask width j))⟩

theorem layout_slice_flip (width : Nat)
    {e : FlipEntry} (he : e ∈ (layout width).flips) :
    Sliced e.1 ∧ Sliced e.2.1 := by
  have hs : Sliced (fullMask width) := sliced_laneMask _
  simp only [layout] at he
  obtain ⟨j, _, rfl⟩ := List.mem_map.mp he
  exact ⟨hs.xor (sliced_addressMask width j), sliced_addressMask width j⟩

theorem layout_slice_move (width : Nat)
    {e : MoveEntry} (he : e ∈ (layout width).moves) : Sliced e.1 := by
  change e ∈ (List.range (width-1)).map _ ++ (List.range (width-1)).map _ at he
  rcases List.mem_append.mp he with h|h <;> obtain ⟨j, _, rfl⟩ := List.mem_map.mp h
  · exact (sliced_addressMask width (j+1)).and (sliced_addressMask width width)
  · exact (sliced_addressMask width (width+j+1)).and (sliced_addressMask width 0)

theorem implements_swap {n ones : Nat}
    (hon : ∀ i, lane ones i = if i < n then 1 else 0)
    (e : SwapEntry) (hs : Sliced e.1 ∧ Sliced e.2.1 ∧ Sliced e.2.2.1)
    (ho : swapMasksOK n e = true) :
    Implements n (applySwap ones · e) (swapLin e) := by
  rcases e with ⟨same,low,high,shift⟩
  have hlt : same < 8^n ∧ (low <<< (3*shift)) < 8^n ∧ (high >>> (3*shift)) < 8^n :=
    of_decide_eq_true ho
  have hcut := implements_cut hs.1 (outside_of_lt _ _ hlt.1)
  have hleft := implements_left hs.2.1 (outside_of_lt _ _ hlt.2.1)
  have hright := implements_right hs.2.2 (outside_of_lt _ _ hlt.2.2)
  exact Implements.add hon hcut (Implements.add hon hleft hright)

theorem implements_flip {n ones : Nat}
    (hon : ∀ i, lane ones i = if i < n then 1 else 0)
    (e : FlipEntry) (hs : Sliced e.1 ∧ Sliced e.2.1)
    (ho : flipMasksOK n e = true) :
    Implements n (applyFlip ones · e) (flipLin e) := by
  rcases e with ⟨low,high,shift⟩
  have hlt : (low <<< (3*shift)) < 8^n ∧ (high >>> (3*shift)) < 8^n := of_decide_eq_true ho
  exact Implements.add hon (implements_left hs.1 (outside_of_lt _ _ hlt.1))
    (implements_right hs.2 (outside_of_lt _ _ hlt.2))

theorem implements_move {n ones : Nat}
    (hon : ∀ i, lane ones i = if i < n then 1 else 0)
    (e : MoveEntry) (hs : Sliced e.1) (ho : moveMasksOK n e = true) :
    Implements n (applyMove ones · e) (moveLin e) := by
  rcases e with ⟨mask,shift⟩
  have hlt : (mask >>> (3*shift)) < 8^n := of_decide_eq_true ho
  exact Implements.add hon (implements_id n) (implements_right hs (outside_of_lt _ _ hlt))

def layoutOK (n : Nat) (pre : Layout) : Bool :=
  pre.swaps.all (swapMasksOK n) && pre.flips.all (flipMasksOK n) &&
    pre.moves.all (moveMasksOK n)

set_option maxHeartbeats 0 in
theorem layout9_ok : layoutOK 262144 (layout 9) = true := by decide +kernel

theorem implements_layout (width : Nat)
    (h : layoutOK (1 <<< (2*width)) (layout width) = true) :
    Implements (1 <<< (2*width)) (step (layout width)) (stepLin (layout width)) := by
  have hon := lane_layout_ones width
  simp only [layoutOK, Bool.and_eq_true, List.all_eq_true] at h
  have hsw := implements_fold (layout width).swaps (fun e he =>
    implements_swap hon e (layout_slice_swap width he) (h.1.1 e he))
  have hfl := implements_fold (layout width).flips (fun e he =>
    implements_flip hon e (layout_slice_flip width he) (h.1.2 e he))
  have hmv := implements_fold (layout width).moves (fun e he =>
    implements_move hon e (layout_slice_move width he) (h.2 e he))
  exact hmv.comp (hfl.comp hsw)

theorem implements_step9 : Implements 262144 (step (layout 9)) (stepLin (layout 9)) :=
  implements_layout 9 layout9_ok

end A259782Packed

namespace A259782Packed

open OMA.P_oeis_a259776

def slots (mask : Nat) : Finset (Slot 8) :=
  Finset.univ.filter (fun i => mask.testBit i.val)

def slotCode (s : Finset (Slot 8)) : Nat :=
  s.fold (· ||| ·) 0 (fun j => 1 <<< j.val)

theorem testBit_slotCode (s : Finset (Slot 8)) (i : Nat) :
    (slotCode s).testBit i = decide (∃ j ∈ s, j.val = i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [slotCode]
  | insert x s hx ih =>
      rw [slotCode,Finset.fold_insert hx,Nat.testBit_or,Nat.one_shiftLeft,Nat.testBit_two_pow]
      change (decide (x.val=i) || (slotCode s).testBit i) = _
      rw [ih]
      simp only [Finset.mem_insert]
      by_cases h : x.val=i
      · simp [h]
      · simp only [h,decide_false,Bool.false_or,decide_eq_decide,or_and_right,exists_or]
        simp [h]

theorem slotCode_lt (s : Finset (Slot 8)) : slotCode s < 512 := by
  apply Nat.lt_pow_two_of_testBit (n := 9)
  intro i hi
  rw [testBit_slotCode]
  apply decide_eq_false
  rintro ⟨j,_,rfl⟩
  exact Nat.not_le_of_gt j.isLt hi

theorem slots_slotCode (s : Finset (Slot 8)) : slots (slotCode s) = s := by
  ext i
  simp only [slots,Finset.mem_filter,Finset.mem_univ,true_and,testBit_slotCode,
    decide_eq_true_eq]
  constructor
  · rintro ⟨j,hj,hij⟩
    exact (Fin.ext (show j.val=i.val from hij) : j=i) ▸ hj
  · intro h
    exact ⟨i,h,rfl⟩

def frontierCode (s : Frontier 8) : Nat := slotCode s.val.1 + 512 * slotCode s.val.2

def frontierOfCode (i : Nat) : Option (Frontier 8) :=
  let a := slots (i%512)
  let b := slots (i/512)
  if h : a.card = b.card then some ⟨(a,b),h⟩ else none

theorem frontierCode_lt (s : Frontier 8) : frontierCode s < 262144 := by
  have ha := slotCode_lt s.val.1
  have hb := slotCode_lt s.val.2
  unfold frontierCode
  omega

theorem frontier_roundtrip (s : Frontier 8) : frontierOfCode (frontierCode s) = some s := by
  have ha := slotCode_lt s.val.1
  have hm : frontierCode s % 512 = slotCode s.val.1 := by
    rw [frontierCode,Nat.add_mul_mod_self_left,Nat.mod_eq_of_lt ha]
  have hd : frontierCode s / 512 = slotCode s.val.2 := by
    rw [frontierCode,Nat.add_mul_div_left _ _ (by decide),Nat.div_eq_of_lt ha,zero_add]
  simp [frontierOfCode,hm,hd,slots_slotCode,s.prop]

theorem frontierCode_inj : Function.Injective frontierCode := by
  intro s t h
  have he := congrArg frontierOfCode h
  simpa only [frontier_roundtrip, Option.some.injEq] using he

theorem frontierCode_empty : frontierCode (empty 8) = 0 := rfl

def checkPart (s t : Finset (Slot 8)) : Option (Slot 8) → Bool
  | none => true
  | some i => decide (i ≠ 0 ∧ i ∈ s ∧ (0 : Slot 8) ∈ t)

theorem checkPart_iff (s t : Finset (Slot 8)) (r : Option (Slot 8)) :
    checkPart s t r = true ↔ validPart s t r := by
  cases r <;> simp [checkPart,validPart]

def bothChoices (s : Frontier 8) (r : Option (Slot 8) × Option (Slot 8)) : Bool :=
  checkPart s.val.1 s.val.2 r.1 && checkPart s.val.2 s.val.1 r.2

theorem bothChoices_iff (s : Frontier 8) (r : Option (Slot 8) × Option (Slot 8)) :
    bothChoices s r = true ↔
      validPart s.val.1 s.val.2 r.1 ∧ validPart s.val.2 s.val.1 r.2 := by
  simp [bothChoices, checkPart_iff]

def allOptions : List (Option (Slot 8)) := none :: (List.finRange 9).map some

theorem allOptions_mem (x : Option (Slot 8)) : x ∈ allOptions := by
  cases x <;> simp [allOptions,List.mem_finRange]

theorem allOptions_nodup : allOptions.Nodup := by
  simp only [allOptions,List.nodup_cons]
  constructor
  · simp
  · exact (List.nodup_finRange _).map (fun _ _ h => Option.some.inj h)

def tryMove (s : Frontier 8) (q : Option (Slot 8) × Option (Slot 8)) : Option (Moves s) :=
  if h : bothChoices s q = true then some ⟨q,(bothChoices_iff s q).mp h⟩ else none

theorem tryMove_eq (s : Frontier 8) (q : Option (Slot 8) × Option (Slot 8)) (m : Moves s) :
    tryMove s q = some m ↔ q = m.val := by
  constructor
  · intro h
    unfold tryMove at h
    split at h
    · exact congrArg Subtype.val (Option.some.inj h)
    · cases h
  · intro h
    subst q
    simp [tryMove, (bothChoices_iff _ _).mpr m.prop]

def movesList (s : Frontier 8) : List (Moves s) :=
  (allOptions.product allOptions).filterMap (tryMove s)

theorem movesList_mem (s : Frontier 8) (m : Moves s) : m ∈ movesList s := by
  rw [movesList,List.mem_filterMap]
  exact ⟨m.val, List.mem_product.mpr ⟨allOptions_mem _,allOptions_mem _⟩,
    (tryMove_eq _ _ _).mpr rfl⟩

theorem movesList_nodup (s : Frontier 8) : (movesList s).Nodup := by
  unfold movesList
  apply List.Nodup.filterMap _ (allOptions_nodup.product allOptions_nodup)
  intro a b m ha hb
  have ha' := (tryMove_eq s a m).mp (Option.mem_def.mp ha)
  have hb' := (tryMove_eq s b m).mp (Option.mem_def.mp hb)
  exact ha'.trans hb'.symm

open Classical in
theorem movesList_sum {α : Type*} [AddCommMonoid α] (s : Frontier 8) (f : Moves s → α) :
    ((movesList s).map f).sum = ∑ m : Moves s, f m := by
  classical
  have he : (movesList s).toFinset = Finset.univ := by
    ext m
    simp [movesList_mem]
  rw [← he]
  exact (List.sum_toFinset f (movesList_nodup s)).symm

end A259782Packed

namespace A259782Packed

open OMA.P_oeis_a259776


def single (i : Nat) : Vector := fun j => if j=i then 1 else 0

def singleWord (i : Nat) : Nat := 1 <<< (3*i)

theorem lane_single (i j : Nat) : lane (singleWord i) j = if j=i then 1 else 0 := by
  rw [singleWord,lane_shl]
  have h (a : Nat) : lane 1 a = if a < 1 then 1 else 0 := lane_repeat_one 0 a
  rw [h]
  by_cases hij : j=i
  · subst j
    simp
  · rw [if_neg hij]
    split
    · rw [if_neg (by omega : ¬ j-i < 1)]
    · rfl

theorem valid_single (i : Nat) (hi : i < 262144) : Valid 262144 (singleWord i) := by
  refine ⟨?_,?_⟩
  · intro j hj
    rw [lane_single,if_neg (by omega : j≠i)]
  · intro j
    rw [lane_single]
    split <;> decide

theorem decode_single (i : Nat) : decodeWord (singleWord i) = single i := by
  funext j
  simp only [decodeWord,lane_single,single]
  split <;> simp

theorem valid_zero (limit : Nat) : Valid limit 0 := by
  constructor
  · intro i _
    simp [lane_digit]
  · intro i
    simp [lane_digit]

theorem decode_zero : decodeWord 0 = 0 := by
  funext i
  simp [decodeWord,lane_digit]

def rowWord (ones : Nat) (s : Frontier 8) : Nat :=
  let t := compulsory s
  (movesList t).foldl
    (fun acc m => madd ones acc (singleWord (frontierCode (OMA.P_oeis_a259776.applyMove t m)))) 0

open Classical in
theorem rowSum_decode (ones : Nat) (hon : ∀ i, lane ones i = if i < 262144 then 1 else 0)
    (s : Frontier 8) :
    decodeWord (rowWord ones s) =
      ∑ m : Moves (compulsory s), single (frontierCode (OMA.P_oeis_a259776.applyMove _ m)) := by
  let t := compulsory s
  let place : Moves t → Nat := fun m => frontierCode (OMA.P_oeis_a259776.applyMove t m)
  have aux (l : List (Moves t)) (seed : Nat) (hs : Valid 262144 seed) :
      Valid 262144 (l.foldl (fun w m => madd ones w (singleWord (place m))) seed) ∧
      decodeWord (l.foldl (fun w m => madd ones w (singleWord (place m))) seed) =
        decodeWord seed + (l.map (fun m => single (place m))).sum := by
    induction l generalizing seed with
    | nil => simpa using hs
    | cons m ms ih =>
        have hm := valid_single (place m) (frontierCode_lt _)
        obtain ⟨hv,hd⟩ := madd_valid_decode hon hs hm
        obtain ⟨hv',hd'⟩ := ih _ hv
        refine ⟨hv',?_⟩
        simp only [List.foldl_cons,List.map_cons,List.sum_cons] at ⊢
        rw [hd',hd,decode_single,add_assoc]
  have he := (aux (movesList t) 0 (valid_zero _)).2
  simpa only [rowWord,t,place,decode_zero,zero_add,movesList_sum] using he

def basisCheck (pre : Layout) (i : Nat) : Bool :=
  match frontierOfCode i with
  | none => true
  | some s => step pre (singleWord i) == rowWord pre.ones s

def basisRange (first count : Nat) : Bool :=
  let pre := layout 9
  (List.range count).all (fun k => basisCheck pre (first+k))

open Classical in
theorem stepLin_basis_of_checked (s : Frontier 8)
    (h : basisCheck (layout 9) (frontierCode s) = true) :
    stepLin (layout 9) (single (frontierCode s)) =
      ∑ m : Moves (compulsory s), single (frontierCode (OMA.P_oeis_a259776.applyMove _ m)) := by
  simp only [basisCheck,frontier_roundtrip,beq_iff_eq] at h
  have he := (implements_step9 _ (valid_single _ (frontierCode_lt s))).2
  rw [decode_single,h,rowSum_decode _ (lane_layout_ones 9)] at he
  exact he.symm

theorem basisCheck_of_basisRange {first count i : Nat} (h : basisRange first count = true)
    (hl : first ≤ i) (hr : i < first+count) :
    basisCheck (layout 9) i = true := by
  have hk : i-first ∈ List.range count := List.mem_range.mpr (by omega)
  have hi := List.all_eq_true.mp h (i-first) hk
  simpa only [Nat.add_sub_of_le hl] using hi

end A259782Packed

namespace A259782Packed

open OMA.P_oeis_a259776


def pointSum (xs : List Nat) : Vector := (xs.map single).sum

def cutPoints (mask i : Nat) : List Nat := if lane mask i = 7 then [i] else []

def leftPoints (mask s i : Nat) : List Nat := if lane mask i = 7 then [i+s] else []

def rightPoints (mask s i : Nat) : List Nat :=
  if s ≤ i ∧ lane mask i = 7 then [i-s] else []

theorem pointSum_append (xs ys : List Nat) :
    pointSum (xs++ys) = pointSum xs + pointSum ys := by
  simp [pointSum]

theorem cutLin_single (mask i : Nat) :
    cutLin mask (single i) = pointSum (cutPoints mask i) := by
  funext j
  by_cases h : j=i
  · subst j
    simp [cutLin,pick,single,pointSum,cutPoints] <;> split <;> simp [single]
  · simp [cutLin,pick,single,pointSum,cutPoints,h] <;> split <;> simp [single,h]

theorem leftLin_single (mask s i : Nat) :
    leftLin mask s (single i) = pointSum (leftPoints mask s i) := by
  funext j
  change (if lane (mask <<< (3*s)) j = 7 then single i (j-s) else 0) = _
  rw [lane_shl]
  by_cases h : j=i+s
  · subst j
    have hsi : s ≤ i+s := by omega
    rw [if_pos hsi]
    simp only [Nat.add_sub_cancel]
    simp [leftPoints,pointSum,single] <;> split <;> simp [single]
  · have he : s ≤ j → j-s≠i := by omega
    by_cases hj : s≤j
    · rw [if_pos hj]
      simp [he hj,leftPoints,pointSum,single,h] <;> split <;> simp [single,h]
    · rw [if_neg hj]
      simp [leftPoints,pointSum,single,h] <;> split <;> simp [single,h]

theorem rightLin_single (mask s i : Nat) :
    rightLin mask s (single i) = pointSum (rightPoints mask s i) := by
  funext j
  change (if lane (mask >>> (3*s)) j = 7 then single i (j+s) else 0) = _
  rw [lane_shr]
  by_cases h : s ≤ i
  · by_cases hj : j+s=i
    · have he : j=i-s := by omega
      simp [hj,h,rightPoints,pointSum,single,he] <;> split <;> simp [single]
    · have he : j≠i-s := by omega
      simp [hj,h,rightPoints,pointSum,single,he] <;> split <;> simp [single,he]
  · have hj : j+s≠i := by omega
    simp [hj,h,rightPoints,pointSum,single]

def swapPoints (e : SwapEntry) (i : Nat) : List Nat :=
  let (same,low,high,s) := e
  cutPoints same i ++ leftPoints low s i ++ rightPoints high s i

def flipPoints (e : FlipEntry) (i : Nat) : List Nat :=
  let (low,high,s) := e
  leftPoints low s i ++ rightPoints high s i

def movePoints (e : MoveEntry) (i : Nat) : List Nat :=
  i :: rightPoints e.1 e.2 i

theorem swapLin_points (e : SwapEntry) (i : Nat) :
    swapLin e (single i) = pointSum (swapPoints e i) := by
  rcases e with ⟨same,low,high,s⟩
  simp [swapLin,swapPoints,pointSum_append,cutLin_single,leftLin_single,rightLin_single,add_assoc]

theorem flipLin_points (e : FlipEntry) (i : Nat) :
    flipLin e (single i) = pointSum (flipPoints e i) := by
  rcases e with ⟨low,high,s⟩
  simp [flipLin,flipPoints,pointSum_append,leftLin_single,rightLin_single]

theorem moveLin_points (e : MoveEntry) (i : Nat) :
    moveLin e (single i) = pointSum (movePoints e i) := by
  rcases e with ⟨mask,s⟩
  simp [moveLin,movePoints,rightLin_single,pointSum]

theorem linear_pointSum (T : Operator) (f : Nat → List Nat)
    (h : ∀ i, T (single i) = pointSum (f i)) (l : List Nat) :
    T (pointSum l) = pointSum (l.flatMap f) := by
  induction l with
  | nil => simp [pointSum]
  | cons a as ih =>
    rw [List.flatMap_cons,pointSum_append,← ih,← h]
    simp [pointSum]

def gatherPoints {α : Type*} (p : α → Nat → List Nat) (xs : List α) (start : List Nat) : List Nat :=
  xs.foldl (fun inds entry => inds.flatMap (p entry)) start

theorem pointSum_fold {α : Type*} (op : α → Operator) (p : α → Nat → List Nat)
    (h : ∀ e i, op e (single i) = pointSum (p e i)) (xs : List α) (ls : List Nat) :
    (foldLin op xs) (pointSum ls) = pointSum (gatherPoints p xs ls) := by
  unfold foldLin gatherPoints
  suffices aux : ∀ (ys : List α) (T : Operator) (u : List Nat),
      T (pointSum ls) = pointSum u →
      (ys.foldl (fun S e => (op e).comp S) T) (pointSum ls) =
        pointSum (ys.foldl (fun inds e => inds.flatMap (p e)) u) by
    exact aux xs LinearMap.id ls rfl
  intro ys
  induction ys with
  | nil => intro T u he; exact he
  | cons a as ih =>
    intro T u he
    exact ih ((op a).comp T) (u.flatMap (p a))
      (by rw [LinearMap.comp_apply,he,linear_pointSum _ _ (h a)])

def stepPoints (pre : Layout) (i : Nat) : List Nat :=
  gatherPoints movePoints pre.moves
    (gatherPoints flipPoints pre.flips (gatherPoints swapPoints pre.swaps [i]))

theorem stepLin_points (pre : Layout) (i : Nat) :
    stepLin pre (single i) = pointSum (stepPoints pre i) := by
  have hs : pointSum [i] = single i := by simp [pointSum]
  rw [← hs]
  simp only [stepLin, LinearMap.comp_apply, stepPoints, pointSum_fold _ _ swapLin_points,
    pointSum_fold _ _ flipLin_points, pointSum_fold _ _ moveLin_points]

def actualPoints (s : Frontier 8) : List Nat :=
  let t := compulsory s
  (movesList t).map (fun m => frontierCode (OMA.P_oeis_a259776.applyMove t m))

def sparseBasisCheck (pre : Layout) (i : Nat) : Bool :=
  match frontierOfCode i with
  | none => true
  | some s => (stepPoints pre i).isPerm (actualPoints s)

def sparseBasisRange (first count : Nat) : Bool :=
  let pre := layout 9
  (List.range count).all (fun k => sparseBasisCheck pre (first+k))

open Classical in
theorem sparseBasis_sound (s : Frontier 8)
    (h : sparseBasisCheck (layout 9) (frontierCode s) = true) :
    stepLin (layout 9) (single (frontierCode s)) =
      ∑ m : Moves (compulsory s), single (frontierCode (OMA.P_oeis_a259776.applyMove _ m)) := by
  simp only [sparseBasisCheck, frontier_roundtrip] at h
  have perm :
      (stepPoints (layout 9) (frontierCode s)).Perm (actualPoints s) :=
    List.isPerm_iff.mp h
  rw [stepLin_points, show pointSum (stepPoints (layout 9) (frontierCode s)) =
      pointSum (actualPoints s) from (perm.map single).sum_eq]
  simp only [pointSum,actualPoints,List.map_map,Function.comp_def,movesList_sum]

theorem sparseBasis_from_range {first count i : Nat}
    (h : sparseBasisRange first count = true) (hl : first ≤ i) (hr : i < first + count) :
    sparseBasisCheck (layout 9) i = true := by
  have hk : i-first ∈ List.range count := List.mem_range.mpr (by omega)
  simpa only [Nat.add_sub_of_le hl] using List.all_eq_true.mp h (i-first) hk

end A259782Packed

namespace A259782Packed

theorem lane_repeatBlock (word period levels i : Nat) (hword : Outside period word) :
    lane (repeatBlock word period levels) i =
      if i < period <<< levels then lane word (i % period) else 0 := by
  induction levels generalizing i with
  | zero =>
      simp only [repeatBlock,Nat.shiftLeft_zero]
      by_cases h : i < period
      · rw [if_pos h,Nat.mod_eq_of_lt h]
      · rw [if_neg h,hword i (by omega)]
  | succ l ih =>
      let half := period <<< l
      have he : period <<< (l+1) = half+half := by
        rw [Nat.shiftLeft_add]
        simp [half,Nat.shiftLeft_eq,Nat.mul_two]
      rw [repeatBlock, he, lane_or, lane_shl]
      change (lane (repeatBlock word period l) i |||
        (if half ≤ i then lane (repeatBlock word period l) (i-half) else 0)) = _
      by_cases h : i < half
      · rw [if_neg (not_le.mpr h), ih, if_pos h, Nat.or_zero,
          if_pos (by omega : i < half+half)]
      · have hh : half ≤ i := by omega
        rw [if_pos hh, ih, if_neg h, Nat.zero_or, ih]
        by_cases h' : i < half+half
        · rw [if_pos h', if_pos (by omega : i-half < half)]
          have hmod : (i - half) % period = i%period := by
            have hhalf : half%period=0 := by simp [half,Nat.shiftLeft_eq]
            calc
              (i-half)%period = ((i-half)+half)%period := by
                rw [Nat.add_mod, hhalf, add_zero, Nat.mod_mod]
              _ = i%period := by rw [Nat.sub_add_cancel hh]
          rw [hmod]
        · rw [if_neg h', if_neg (by omega : ¬ i-half < half)]

private theorem half_period_test (i bit : Nat) :
    2^bit ≤ i%(2*(2^bit)) ↔ i.testBit bit = true := by
  let span := 2^bit
  have hs : 0 < span := Nat.two_pow_pos _
  have hrem : i % (2*span) < 2*span := Nat.mod_lt _ (by omega)
  have hq : i/span = i%(2*span)/span + 2*(i/(2*span)) := by
    have hcalc : i = i%(2*span) + span*(2*(i/(2*span))) := by
      rw [← Nat.mul_assoc,Nat.mul_comm span 2]
      exact (Nat.mod_add_div i (2*span)).symm
    conv_lhs => rw [hcalc]
    rw [Nat.add_mul_div_left _ _ hs]
  have hlt : (i%(2*span))/span < 2 := (Nat.div_lt_iff_lt_mul hs).mpr hrem
  rw [Nat.testBit_eq_decide_div_mod_eq,decide_eq_true_eq]
  change span ≤ i%(2*span) ↔ (i/span)%2 = 1
  rw [hq,Nat.add_mul_mod_self_left,Nat.mod_eq_of_lt hlt]
  have hdiv : 1 ≤ i%(2*span)/span ↔ span ≤ i%(2*span) := by
    rw [Nat.le_div_iff_mul_le hs,one_mul]
  omega

theorem lane_addressMask (width bit i : Nat) (hb : bit < 2*width) :
    lane (addressMask width bit) i =
      if i < 1 <<< (2*width) ∧ i.testBit bit = true then 7 else 0 := by
  let span := 1 <<< bit
  let reps := 2*width-(bit+1)
  let lower := laneMask span <<< (3*span)
  have hs : 0 < span := by simp [span,Nat.one_shiftLeft,Nat.two_pow_pos]
  have hsize : (2*span) <<< reps = 1 <<< (2*width) := by
    calc
      (2*span) <<< reps = (1 <<< (bit+1)) <<< reps := by
        unfold span
        rw [Nat.one_shiftLeft, Nat.one_shiftLeft, pow_succ']
      _ = 1 <<< (2*width) := by
        rw [← Nat.shiftLeft_add]
        congr 1
        dsimp only [reps]
        omega
  have hbound : Outside (2*span) lower := by
    intro t ht
    change lane (laneMask span <<< (3*span)) t = 0
    rw [lane_shl, if_pos (by omega : span ≤ t), lane_mask, if_neg (by omega : ¬ t-span < span)]
  change lane (repeatBlock lower (2*span) reps) i = _
  rw [lane_repeatBlock _ _ _ _ hbound,hsize]
  by_cases hi : i < 1 <<< (2*width)
  · rw [if_pos hi, show lower = laneMask span <<< (3*span) from rfl,lane_shl]
    have hm := Nat.mod_lt i (by omega : 0 < 2*span)
    have hz : span ≤ i%(2*span) ↔ i.testBit bit = true := by
      simpa only [span,Nat.one_shiftLeft] using half_period_test i bit
    by_cases h : span ≤ i%(2*span)
    · rw [if_pos h,lane_mask,if_pos (by omega : i%(2*span)-span < span),
        if_pos ⟨hi,hz.mp h⟩]
    · rw [if_neg h,if_neg (fun hh => h (hz.mpr hh.2))]
  · simp [hi]

end A259782Packed
namespace A259782Packed

def smallSwapPoints (bit label : Nat) : List Nat :=
  let ok := decide (label < 262144)
  let lo := label.testBit bit
  let hi := label.testBit (bit+1)
  let shift := 1 <<< bit
  (if ok && (lo == hi) then [label] else []) ++
  (if ok && lo && !hi then [label+shift] else []) ++
  (if ok && hi && !lo && decide (shift ≤ label) then [label-shift] else [])

def smallFlipPoints (bit label : Nat) : List Nat :=
  let ok := decide (label < 262144)
  let enabled := label.testBit bit
  let shift := 1 <<< bit
  (if ok && !enabled then [label+shift] else []) ++
  (if ok && enabled && decide (shift ≤ label) then [label-shift] else [])

def smallMovePoints (bits : Nat × Nat) (label : Nat) : List Nat :=
  let shift := (1 <<< bits.1)+(1 <<< bits.2)
  label :: (if decide (label < 262144) && label.testBit bits.1 && label.testBit bits.2 &&
      decide (shift ≤ label) then [label-shift] else [])

def width9MoveBits : List (Nat × Nat) :=
  (List.range 8).map (fun i => (i+1,9)) ++ (List.range 8).map (fun i => (10+i,0))

def smallStepPoints (label : Nat) : List Nat :=
  gatherPoints smallMovePoints width9MoveBits
    (gatherPoints smallFlipPoints [0,9]
      (gatherPoints smallSwapPoints (List.range 17).reverse [label]))

def smallBasisCheck (label : Nat) : Bool :=
  match frontierOfCode label with
  | none => true
  | some s => (smallStepPoints label).isPerm (actualPoints s)

def smallBasisRange (first count : Nat) : Bool :=
  (List.range count).all (fun k => smallBasisCheck (first+k))

end A259782Packed
namespace A259782Packed

private theorem lane_full9 (label : Nat) :
    lane (fullMask 9) label = if label < 262144 then 7 else 0 :=
  lane_mask _ _

private theorem lane_addr9 (bit label : Nat) (hb : bit < 18) :
    lane (addressMask 9 bit) label =
      if label < 262144 ∧ label.testBit bit = true then 7 else 0 :=
  lane_addressMask 9 bit label hb

def swapEntry9 (i : Nat) : SwapEntry :=
  let full := fullMask 9
  let low := addressMask 9 i
  let high := addressMask 9 (i+1)
  (full ^^^ (low ^^^ high), low &&& (full ^^^ high),
    high &&& (full ^^^ low), 1 <<< i)

def flipEntry9 (i : Nat) : FlipEntry :=
  (fullMask 9 ^^^ addressMask 9 i, addressMask 9 i, 1 <<< i)

def moveEntry9 (ij : Nat × Nat) : MoveEntry :=
  (addressMask 9 ij.1 &&& addressMask 9 ij.2, (1 <<< ij.1)+(1 <<< ij.2))

theorem swapPoints_small (bit label : Nat) (hb : bit < 17) :
    swapPoints (swapEntry9 bit) label = smallSwapPoints bit label := by
  have h₀ : bit < 18 := by omega
  have h₁ : bit+1 < 18 := by omega
  simp only [swapPoints,swapEntry9,cutPoints,leftPoints,rightPoints,smallSwapPoints,
    lane_and,lane_xor,lane_full9,lane_addr9 bit label h₀,lane_addr9 (bit+1) label h₁]
  by_cases h : label < 262144 <;> cases a : label.testBit bit <;>
    cases b : label.testBit (bit+1) <;> simp [h,a,b]

theorem flipPoints_small (bit label : Nat) (hb : bit < 18) :
    flipPoints (flipEntry9 bit) label = smallFlipPoints bit label := by
  simp only [flipPoints,flipEntry9,leftPoints,rightPoints,smallFlipPoints,
    lane_xor,lane_full9,lane_addr9 bit label hb]
  by_cases h : label < 262144 <;> cases a : label.testBit bit <;> simp [h,a]

theorem movePoints_small (bits : Nat × Nat) (label : Nat)
    (h₀ : bits.1 < 18) (h₁ : bits.2 < 18) :
    movePoints (moveEntry9 bits) label = smallMovePoints bits label := by
  simp only [movePoints,moveEntry9,rightPoints,smallMovePoints,lane_and,
    lane_addr9 bits.1 label h₀,lane_addr9 bits.2 label h₁]
  by_cases h : label < 262144 <;> cases a : label.testBit bits.1 <;>
    cases b : label.testBit bits.2 <;> simp [h,a,b]

theorem gatherPoints_map_eq {α β : Type*} (f : α → β) (p : β → Nat → List Nat)
    (q : α → Nat → List Nat) (xs : List α) (ys : List Nat)
    (h : ∀ e ∈ xs, ∀ i, p (f e) i = q e i) :
    gatherPoints p (xs.map f) ys = gatherPoints q xs ys := by
  induction xs generalizing ys with
  | nil => rfl
  | cons a as ih =>
    change gatherPoints p (as.map f) (ys.flatMap (p (f a))) =
      gatherPoints q as (ys.flatMap (q a))
    have ha : p (f a) = q a := funext (h a (by simp))
    rw [ha]
    exact ih _ (fun e he => h e (by simp [he]))

private theorem moveBits_bounded (p : Nat × Nat) (hp : p ∈ width9MoveBits) :
    p.1 < 18 ∧ p.2 < 18 := by
  rcases List.mem_append.mp hp with h|h <;>
    obtain ⟨i,hi,rfl⟩ := List.mem_map.mp h <;>
    have hh := List.mem_range.mp hi <;> simp <;> omega

private theorem moveEntries_layout : (layout 9).moves = width9MoveBits.map moveEntry9 := by
  simp only [layout,width9MoveBits,List.map_append,List.map_map,Function.comp_def,moveEntry9]
  congr 2
  funext i
  have he : 9+i+1 = 10+i := by omega
  simp only [he]

theorem stepPoints_small (label : Nat) : stepPoints (layout 9) label = smallStepPoints label := by
  have hs : (layout 9).swaps = ((List.range 17).reverse).map swapEntry9 := rfl
  have hf : (layout 9).flips = [0,9].map flipEntry9 := rfl
  rw [stepPoints,smallStepPoints,hs,hf,moveEntries_layout]
  rw [gatherPoints_map_eq swapEntry9 swapPoints smallSwapPoints _ _ (fun bit hb i =>
    swapPoints_small bit i (List.mem_range.mp (List.mem_reverse.mp hb)))]
  rw [gatherPoints_map_eq flipEntry9 flipPoints smallFlipPoints _ _ (fun bit hb i =>
    flipPoints_small bit i (by simp at hb; omega))]
  exact gatherPoints_map_eq moveEntry9 movePoints smallMovePoints _ _ (fun p hp i =>
    movePoints_small p i (moveBits_bounded p hp).1 (moveBits_bounded p hp).2)

end A259782Packed
namespace A259782Packed

def setLow (a b : Nat) := 2*(a/2) + b%2
def joinHalves (a b : Nat) := 512*setLow b a + setLow a b

theorem setLow_bit (a b j : Nat) : (setLow a b).testBit j =
    if j=0 then b.testBit 0 else a.testBit j := by
  unfold setLow
  rw [show 2 = 2^1 by decide, Nat.testBit_two_pow_mul_add _ (Nat.mod_lt _ (by decide))]
  cases j with
  | zero => simp [Nat.testBit_mod_two_pow]
  | succ j => simp [Nat.testBit_div_two]

theorem joinBit (a b j : Nat) (ha : a<512) :
    (joinHalves a b).testBit j = if j<9 then
      (if j=0 then b.testBit 0 else a.testBit j) else
      (if j-9=0 then a.testBit 0 else b.testBit (j-9)) := by
  have h : setLow a b < 2^9 := by unfold setLow; omega
  unfold joinHalves
  rw [show 512=2^9 by decide, Nat.testBit_two_pow_mul_add _ h, setLow_bit,setLow_bit]

def halfMove (j a : Nat) := a :: (if a.testBit j && a.testBit 0 then [a-(2^j+1)] else [])

theorem rowStep1 (a b : Nat) (ha : a < 512) (hb : b < 512) :
    smallMovePoints (1,9) (joinHalves a b) =
      (halfMove 1 a).map (fun z => joinHalves z b) := by
  have hsize : joinHalves a b < 262144 := by unfold joinHalves setLow; omega
  simp only [smallMovePoints,halfMove,joinBit a b _ ha, decide_eq_true hsize,
    Nat.reduceLT,Nat.reduceEqDiff,Nat.reduceSub, if_true,if_false,Bool.true_and,
    List.map_cons,Nat.one_shiftLeft,Nat.reducePow,Nat.reduceAdd]
  by_cases h : a.testBit 1 && a.testBit 0
  · simp only [Bool.and_eq_true] at h
    obtain ⟨hj,hz⟩ := h
    have hs := Nat.ge_two_pow_of_testBit hj
    have hz' : a%2=1 := Nat.mod_two_eq_one_iff_testBit_zero.mpr hz
    have hg : 514 ≤ joinHalves a b := by unfold joinHalves setLow; omega
    have he : joinHalves a b - 514 = joinHalves (a-3) b := by
      unfold joinHalves setLow; omega
    simp [hj,hz,hg,he]
  · simp only [Bool.eq_false_iff.mpr h, Bool.false_and, Bool.false_eq_true, if_false,List.map_nil]

theorem rowStep2 (a b : Nat) (ha : a < 512) (hb : b < 512) :
    smallMovePoints (2,9) (joinHalves a b) =
      (halfMove 2 a).map (fun z => joinHalves z b) := by
  have hsize : joinHalves a b < 262144 := by unfold joinHalves setLow; omega
  simp only [smallMovePoints,halfMove,joinBit a b _ ha, decide_eq_true hsize,
    Nat.reduceLT,Nat.reduceEqDiff,Nat.reduceSub, if_true,if_false,Bool.true_and,
    List.map_cons,Nat.one_shiftLeft,Nat.reducePow,Nat.reduceAdd]
  by_cases h : a.testBit 2 && a.testBit 0
  · simp only [Bool.and_eq_true] at h
    obtain ⟨hj,hz⟩ := h
    have hs := Nat.ge_two_pow_of_testBit hj
    have hz' : a%2=1 := Nat.mod_two_eq_one_iff_testBit_zero.mpr hz
    have hg : 516 ≤ joinHalves a b := by unfold joinHalves setLow; omega
    have he : joinHalves a b - 516 = joinHalves (a-5) b := by
      unfold joinHalves setLow; omega
    simp [hj,hz,hg,he]
  · simp only [Bool.eq_false_iff.mpr h, Bool.false_and, Bool.false_eq_true, if_false,List.map_nil]

theorem rowStep3 (a b : Nat) (ha : a < 512) (hb : b < 512) :
    smallMovePoints (3,9) (joinHalves a b) =
      (halfMove 3 a).map (fun z => joinHalves z b) := by
  have hsize : joinHalves a b < 262144 := by unfold joinHalves setLow; omega
  simp only [smallMovePoints,halfMove,joinBit a b _ ha, decide_eq_true hsize,
    Nat.reduceLT,Nat.reduceEqDiff,Nat.reduceSub, if_true,if_false,Bool.true_and,
    List.map_cons,Nat.one_shiftLeft,Nat.reducePow,Nat.reduceAdd]
  by_cases h : a.testBit 3 && a.testBit 0
  · simp only [Bool.and_eq_true] at h
    obtain ⟨hj,hz⟩ := h
    have hs := Nat.ge_two_pow_of_testBit hj
    have hz' : a%2=1 := Nat.mod_two_eq_one_iff_testBit_zero.mpr hz
    have hg : 520 ≤ joinHalves a b := by unfold joinHalves setLow; omega
    have he : joinHalves a b - 520 = joinHalves (a-9) b := by
      unfold joinHalves setLow; omega
    simp [hj,hz,hg,he]
  · simp only [Bool.eq_false_iff.mpr h, Bool.false_and, Bool.false_eq_true, if_false,List.map_nil]

theorem rowStep4 (a b : Nat) (ha : a < 512) (hb : b < 512) :
    smallMovePoints (4,9) (joinHalves a b) =
      (halfMove 4 a).map (fun z => joinHalves z b) := by
  have hsize : joinHalves a b < 262144 := by unfold joinHalves setLow; omega
  simp only [smallMovePoints,halfMove,joinBit a b _ ha, decide_eq_true hsize,
    Nat.reduceLT,Nat.reduceEqDiff,Nat.reduceSub, if_true,if_false,Bool.true_and,
    List.map_cons,Nat.one_shiftLeft,Nat.reducePow,Nat.reduceAdd]
  by_cases h : a.testBit 4 && a.testBit 0
  · simp only [Bool.and_eq_true] at h
    obtain ⟨hj,hz⟩ := h
    have hs := Nat.ge_two_pow_of_testBit hj
    have hz' : a%2=1 := Nat.mod_two_eq_one_iff_testBit_zero.mpr hz
    have hg : 528 ≤ joinHalves a b := by unfold joinHalves setLow; omega
    have he : joinHalves a b - 528 = joinHalves (a-17) b := by
      unfold joinHalves setLow; omega
    simp [hj,hz,hg,he]
  · simp only [Bool.eq_false_iff.mpr h, Bool.false_and, Bool.false_eq_true, if_false,List.map_nil]

theorem rowStep5 (a b : Nat) (ha : a < 512) (hb : b < 512) :
    smallMovePoints (5,9) (joinHalves a b) =
      (halfMove 5 a).map (fun z => joinHalves z b) := by
  have hsize : joinHalves a b < 262144 := by unfold joinHalves setLow; omega
  simp only [smallMovePoints,halfMove,joinBit a b _ ha, decide_eq_true hsize,
    Nat.reduceLT,Nat.reduceEqDiff,Nat.reduceSub, if_true,if_false,Bool.true_and,
    List.map_cons,Nat.one_shiftLeft,Nat.reducePow,Nat.reduceAdd]
  by_cases h : a.testBit 5 && a.testBit 0
  · simp only [Bool.and_eq_true] at h
    obtain ⟨hj,hz⟩ := h
    have hs := Nat.ge_two_pow_of_testBit hj
    have hz' : a%2=1 := Nat.mod_two_eq_one_iff_testBit_zero.mpr hz
    have hg : 544 ≤ joinHalves a b := by unfold joinHalves setLow; omega
    have he : joinHalves a b - 544 = joinHalves (a-33) b := by
      unfold joinHalves setLow; omega
    simp [hj,hz,hg,he]
  · simp only [Bool.eq_false_iff.mpr h, Bool.false_and, Bool.false_eq_true, if_false,List.map_nil]

theorem rowStep6 (a b : Nat) (ha : a < 512) (hb : b < 512) :
    smallMovePoints (6,9) (joinHalves a b) =
      (halfMove 6 a).map (fun z => joinHalves z b) := by
  have hsize : joinHalves a b < 262144 := by unfold joinHalves setLow; omega
  simp only [smallMovePoints,halfMove,joinBit a b _ ha, decide_eq_true hsize,
    Nat.reduceLT,Nat.reduceEqDiff,Nat.reduceSub, if_true,if_false,Bool.true_and,
    List.map_cons,Nat.one_shiftLeft,Nat.reducePow,Nat.reduceAdd]
  by_cases h : a.testBit 6 && a.testBit 0
  · simp only [Bool.and_eq_true] at h
    obtain ⟨hj,hz⟩ := h
    have hs := Nat.ge_two_pow_of_testBit hj
    have hz' : a%2=1 := Nat.mod_two_eq_one_iff_testBit_zero.mpr hz
    have hg : 576 ≤ joinHalves a b := by unfold joinHalves setLow; omega
    have he : joinHalves a b - 576 = joinHalves (a-65) b := by
      unfold joinHalves setLow; omega
    simp [hj,hz,hg,he]
  · simp only [Bool.eq_false_iff.mpr h, Bool.false_and, Bool.false_eq_true, if_false,List.map_nil]

theorem rowStep7 (a b : Nat) (ha : a < 512) (hb : b < 512) :
    smallMovePoints (7,9) (joinHalves a b) =
      (halfMove 7 a).map (fun z => joinHalves z b) := by
  have hsize : joinHalves a b < 262144 := by unfold joinHalves setLow; omega
  simp only [smallMovePoints,halfMove,joinBit a b _ ha, decide_eq_true hsize,
    Nat.reduceLT,Nat.reduceEqDiff,Nat.reduceSub, if_true,if_false,Bool.true_and,
    List.map_cons,Nat.one_shiftLeft,Nat.reducePow,Nat.reduceAdd]
  by_cases h : a.testBit 7 && a.testBit 0
  · simp only [Bool.and_eq_true] at h
    obtain ⟨hj,hz⟩ := h
    have hs := Nat.ge_two_pow_of_testBit hj
    have hz' : a%2=1 := Nat.mod_two_eq_one_iff_testBit_zero.mpr hz
    have hg : 640 ≤ joinHalves a b := by unfold joinHalves setLow; omega
    have he : joinHalves a b - 640 = joinHalves (a-129) b := by
      unfold joinHalves setLow; omega
    simp [hj,hz,hg,he]
  · simp only [Bool.eq_false_iff.mpr h, Bool.false_and, Bool.false_eq_true, if_false,List.map_nil]

theorem rowStep8 (a b : Nat) (ha : a < 512) (hb : b < 512) :
    smallMovePoints (8,9) (joinHalves a b) =
      (halfMove 8 a).map (fun z => joinHalves z b) := by
  have hsize : joinHalves a b < 262144 := by unfold joinHalves setLow; omega
  simp only [smallMovePoints,halfMove,joinBit a b _ ha, decide_eq_true hsize,
    Nat.reduceLT,Nat.reduceEqDiff,Nat.reduceSub, if_true,if_false,Bool.true_and,
    List.map_cons,Nat.one_shiftLeft,Nat.reducePow,Nat.reduceAdd]
  by_cases h : a.testBit 8 && a.testBit 0
  · simp only [Bool.and_eq_true] at h
    obtain ⟨hj,hz⟩ := h
    have hs := Nat.ge_two_pow_of_testBit hj
    have hz' : a%2=1 := Nat.mod_two_eq_one_iff_testBit_zero.mpr hz
    have hg : 768 ≤ joinHalves a b := by unfold joinHalves setLow; omega
    have he : joinHalves a b - 768 = joinHalves (a-257) b := by
      unfold joinHalves setLow; omega
    simp [hj,hz,hg,he]
  · simp only [Bool.eq_false_iff.mpr h, Bool.false_and, Bool.false_eq_true, if_false,List.map_nil]

theorem colStep1 (a b : Nat) (ha : a < 512) (hb : b < 512) :
    smallMovePoints (10,0) (joinHalves a b) =
      (halfMove 1 b).map (fun z => joinHalves a z) := by
  have hsize : joinHalves a b < 262144 := by unfold joinHalves setLow; omega
  simp only [smallMovePoints,halfMove,joinBit a b _ ha, decide_eq_true hsize,
    Nat.reduceLT,Nat.reduceEqDiff,Nat.reduceSub, if_true,if_false,Bool.true_and,
    List.map_cons,Nat.one_shiftLeft,Nat.reducePow,Nat.reduceAdd]
  by_cases h : b.testBit 1 && b.testBit 0
  · simp only [Bool.and_eq_true] at h
    obtain ⟨hj,hz⟩ := h
    have hs := Nat.ge_two_pow_of_testBit hj
    have hz' : b%2=1 := Nat.mod_two_eq_one_iff_testBit_zero.mpr hz
    have hg : 1025 ≤ joinHalves a b := by unfold joinHalves setLow; omega
    have he : joinHalves a b - 1025 = joinHalves a (b-3) := by
      unfold joinHalves setLow; omega
    simp [hj,hz,hg,he]
  · simp only [Bool.eq_false_iff.mpr h, Bool.false_and, Bool.false_eq_true, if_false,List.map_nil]

theorem colStep2 (a b : Nat) (ha : a < 512) (hb : b < 512) :
    smallMovePoints (11,0) (joinHalves a b) =
      (halfMove 2 b).map (fun z => joinHalves a z) := by
  have hsize : joinHalves a b < 262144 := by unfold joinHalves setLow; omega
  simp only [smallMovePoints,halfMove,joinBit a b _ ha, decide_eq_true hsize,
    Nat.reduceLT,Nat.reduceEqDiff,Nat.reduceSub, if_true,if_false,Bool.true_and,
    List.map_cons,Nat.one_shiftLeft,Nat.reducePow,Nat.reduceAdd]
  by_cases h : b.testBit 2 && b.testBit 0
  · simp only [Bool.and_eq_true] at h
    obtain ⟨hj,hz⟩ := h
    have hs := Nat.ge_two_pow_of_testBit hj
    have hz' : b%2=1 := Nat.mod_two_eq_one_iff_testBit_zero.mpr hz
    have hg : 2049 ≤ joinHalves a b := by unfold joinHalves setLow; omega
    have he : joinHalves a b - 2049 = joinHalves a (b-5) := by
      unfold joinHalves setLow; omega
    simp [hj,hz,hg,he]
  · simp only [Bool.eq_false_iff.mpr h, Bool.false_and, Bool.false_eq_true, if_false,List.map_nil]

theorem colStep3 (a b : Nat) (ha : a < 512) (hb : b < 512) :
    smallMovePoints (12,0) (joinHalves a b) =
      (halfMove 3 b).map (fun z => joinHalves a z) := by
  have hsize : joinHalves a b < 262144 := by unfold joinHalves setLow; omega
  simp only [smallMovePoints,halfMove,joinBit a b _ ha, decide_eq_true hsize,
    Nat.reduceLT,Nat.reduceEqDiff,Nat.reduceSub, if_true,if_false,Bool.true_and,
    List.map_cons,Nat.one_shiftLeft,Nat.reducePow,Nat.reduceAdd]
  by_cases h : b.testBit 3 && b.testBit 0
  · simp only [Bool.and_eq_true] at h
    obtain ⟨hj,hz⟩ := h
    have hs := Nat.ge_two_pow_of_testBit hj
    have hz' : b%2=1 := Nat.mod_two_eq_one_iff_testBit_zero.mpr hz
    have hg : 4097 ≤ joinHalves a b := by unfold joinHalves setLow; omega
    have he : joinHalves a b - 4097 = joinHalves a (b-9) := by
      unfold joinHalves setLow; omega
    simp [hj,hz,hg,he]
  · simp only [Bool.eq_false_iff.mpr h, Bool.false_and, Bool.false_eq_true, if_false,List.map_nil]

theorem colStep4 (a b : Nat) (ha : a < 512) (hb : b < 512) :
    smallMovePoints (13,0) (joinHalves a b) =
      (halfMove 4 b).map (fun z => joinHalves a z) := by
  have hsize : joinHalves a b < 262144 := by unfold joinHalves setLow; omega
  simp only [smallMovePoints,halfMove,joinBit a b _ ha, decide_eq_true hsize,
    Nat.reduceLT,Nat.reduceEqDiff,Nat.reduceSub, if_true,if_false,Bool.true_and,
    List.map_cons,Nat.one_shiftLeft,Nat.reducePow,Nat.reduceAdd]
  by_cases h : b.testBit 4 && b.testBit 0
  · simp only [Bool.and_eq_true] at h
    obtain ⟨hj,hz⟩ := h
    have hs := Nat.ge_two_pow_of_testBit hj
    have hz' : b%2=1 := Nat.mod_two_eq_one_iff_testBit_zero.mpr hz
    have hg : 8193 ≤ joinHalves a b := by unfold joinHalves setLow; omega
    have he : joinHalves a b - 8193 = joinHalves a (b-17) := by
      unfold joinHalves setLow; omega
    simp [hj,hz,hg,he]
  · simp only [Bool.eq_false_iff.mpr h, Bool.false_and, Bool.false_eq_true, if_false,List.map_nil]

theorem colStep5 (a b : Nat) (ha : a < 512) (hb : b < 512) :
    smallMovePoints (14,0) (joinHalves a b) =
      (halfMove 5 b).map (fun z => joinHalves a z) := by
  have hsize : joinHalves a b < 262144 := by unfold joinHalves setLow; omega
  simp only [smallMovePoints,halfMove,joinBit a b _ ha, decide_eq_true hsize,
    Nat.reduceLT,Nat.reduceEqDiff,Nat.reduceSub, if_true,if_false,Bool.true_and,
    List.map_cons,Nat.one_shiftLeft,Nat.reducePow,Nat.reduceAdd]
  by_cases h : b.testBit 5 && b.testBit 0
  · simp only [Bool.and_eq_true] at h
    obtain ⟨hj,hz⟩ := h
    have hs := Nat.ge_two_pow_of_testBit hj
    have hz' : b%2=1 := Nat.mod_two_eq_one_iff_testBit_zero.mpr hz
    have hg : 16385 ≤ joinHalves a b := by unfold joinHalves setLow; omega
    have he : joinHalves a b - 16385 = joinHalves a (b-33) := by
      unfold joinHalves setLow; omega
    simp [hj,hz,hg,he]
  · simp only [Bool.eq_false_iff.mpr h, Bool.false_and, Bool.false_eq_true, if_false,List.map_nil]

theorem colStep6 (a b : Nat) (ha : a < 512) (hb : b < 512) :
    smallMovePoints (15,0) (joinHalves a b) =
      (halfMove 6 b).map (fun z => joinHalves a z) := by
  have hsize : joinHalves a b < 262144 := by unfold joinHalves setLow; omega
  simp only [smallMovePoints,halfMove,joinBit a b _ ha, decide_eq_true hsize,
    Nat.reduceLT,Nat.reduceEqDiff,Nat.reduceSub, if_true,if_false,Bool.true_and,
    List.map_cons,Nat.one_shiftLeft,Nat.reducePow,Nat.reduceAdd]
  by_cases h : b.testBit 6 && b.testBit 0
  · simp only [Bool.and_eq_true] at h
    obtain ⟨hj,hz⟩ := h
    have hs := Nat.ge_two_pow_of_testBit hj
    have hz' : b%2=1 := Nat.mod_two_eq_one_iff_testBit_zero.mpr hz
    have hg : 32769 ≤ joinHalves a b := by unfold joinHalves setLow; omega
    have he : joinHalves a b - 32769 = joinHalves a (b-65) := by
      unfold joinHalves setLow; omega
    simp [hj,hz,hg,he]
  · simp only [Bool.eq_false_iff.mpr h, Bool.false_and, Bool.false_eq_true, if_false,List.map_nil]

theorem colStep7 (a b : Nat) (ha : a < 512) (hb : b < 512) :
    smallMovePoints (16,0) (joinHalves a b) =
      (halfMove 7 b).map (fun z => joinHalves a z) := by
  have hsize : joinHalves a b < 262144 := by unfold joinHalves setLow; omega
  simp only [smallMovePoints,halfMove,joinBit a b _ ha, decide_eq_true hsize,
    Nat.reduceLT,Nat.reduceEqDiff,Nat.reduceSub, if_true,if_false,Bool.true_and,
    List.map_cons,Nat.one_shiftLeft,Nat.reducePow,Nat.reduceAdd]
  by_cases h : b.testBit 7 && b.testBit 0
  · simp only [Bool.and_eq_true] at h
    obtain ⟨hj,hz⟩ := h
    have hs := Nat.ge_two_pow_of_testBit hj
    have hz' : b%2=1 := Nat.mod_two_eq_one_iff_testBit_zero.mpr hz
    have hg : 65537 ≤ joinHalves a b := by unfold joinHalves setLow; omega
    have he : joinHalves a b - 65537 = joinHalves a (b-129) := by
      unfold joinHalves setLow; omega
    simp [hj,hz,hg,he]
  · simp only [Bool.eq_false_iff.mpr h, Bool.false_and, Bool.false_eq_true, if_false,List.map_nil]

theorem colStep8 (a b : Nat) (ha : a < 512) (hb : b < 512) :
    smallMovePoints (17,0) (joinHalves a b) =
      (halfMove 8 b).map (fun z => joinHalves a z) := by
  have hsize : joinHalves a b < 262144 := by unfold joinHalves setLow; omega
  simp only [smallMovePoints,halfMove,joinBit a b _ ha, decide_eq_true hsize,
    Nat.reduceLT,Nat.reduceEqDiff,Nat.reduceSub, if_true,if_false,Bool.true_and,
    List.map_cons,Nat.one_shiftLeft,Nat.reducePow,Nat.reduceAdd]
  by_cases h : b.testBit 8 && b.testBit 0
  · simp only [Bool.and_eq_true] at h
    obtain ⟨hj,hz⟩ := h
    have hs := Nat.ge_two_pow_of_testBit hj
    have hz' : b%2=1 := Nat.mod_two_eq_one_iff_testBit_zero.mpr hz
    have hg : 131073 ≤ joinHalves a b := by unfold joinHalves setLow; omega
    have he : joinHalves a b - 131073 = joinHalves a (b-257) := by
      unfold joinHalves setLow; omega
    simp [hj,hz,hg,he]
  · simp only [Bool.eq_false_iff.mpr h, Bool.false_and, Bool.false_eq_true, if_false,List.map_nil]

end A259782Packed
namespace A259782Packed

/-- Lift transitions of one half through an encoding while preserving list multiplicities and order. -/
theorem gather_lift {α β : Type*} (key : α → β) (p : β → Nat → List Nat)
    (q : α → Nat → List Nat) (embed : Nat → Nat) (keys : List α) (xs : List Nat)
    (valid : Nat → Prop) (hx : ∀ x ∈ xs, valid x)
    (step : ∀ k ∈ keys, ∀ x, valid x → p (key k) (embed x) = (q k x).map embed)
    (keep : ∀ k ∈ keys, ∀ x, valid x → ∀ y ∈ q k x, valid y) :
    gatherPoints p (keys.map key) (xs.map embed) =
      (gatherPoints q keys xs).map embed := by
  induction keys generalizing xs with
  | nil => rfl
  | cons k ks ih =>
    have first : (xs.map embed).flatMap (p (key k)) = (xs.flatMap (q k)).map embed := by
      rw [List.flatMap_map, List.map_flatMap]
      apply List.flatMap_congr
      intro x h
      exact step k (by simp) x (hx _ h)
    change gatherPoints p (ks.map key) ((xs.map embed).flatMap (p (key k))) = _
    rw [first]
    apply ih
    · intro y hy
      obtain ⟨x,hx',hy'⟩ := List.mem_flatMap.mp hy
      exact keep k (by simp) x (hx _ hx') y hy'
    · intro i hi
      exact step _ (by simp [hi])
    · intro i hi
      exact keep _ (by simp [hi])

theorem gather_flat {α : Type*} (p : α → Nat → List Nat) (keys : List α) (xs : List Nat) :
    gatherPoints p keys xs = xs.flatMap (fun x => gatherPoints p keys [x]) := by
  have add (l r : List Nat) : gatherPoints p keys (l++r) = gatherPoints p keys l ++ gatherPoints p keys r := by
    induction keys generalizing l r with
    | nil => rfl
    | cons k ks ih => exact (congrArg (gatherPoints p ks) (List.flatMap_append ..)).trans (ih _ _)
  have nil : gatherPoints p keys [] = [] := by
    clear add
    induction keys with
    | nil => rfl
    | cons k ks ih => exact ih
  induction xs with
  | nil => exact nil
  | cons x xs ih => exact (add [x] xs).trans (congrArg (_ ++ ·) ih)
end A259782Packed
namespace A259782Packed

def axisKeys := (List.range 8).map (· + 1)
def axisOut (a : Nat) := gatherPoints halfMove axisKeys [a]

theorem half_keep (j a : Nat) (ha : a<512) : ∀ y ∈ halfMove j a, y<512 := by
  have hs : a-(2^j+1)<512 := (Nat.sub_le _ _).trans_lt ha
  unfold halfMove
  split <;> simp [ha,hs]

theorem gather_keeps {α : Type*} (p : α → Nat → List Nat) (xs : List Nat) (ks : List α)
    (hx : ∀ x ∈ xs, x<512) (hp : ∀ k x, x<512 → ∀ y ∈ p k x, y<512) :
    ∀ y ∈ gatherPoints p ks xs, y<512 := by
  induction ks generalizing xs with
  | nil => exact hx
  | cons k ks ih =>
    apply ih
    intro y hy
    obtain ⟨x,hx',hy'⟩ := List.mem_flatMap.mp hy
    exact hp k x (hx _ hx') _ hy'

theorem keys_bounds {j : Nat} (h : j ∈ axisKeys) : 1 ≤ j ∧ j ≤ 8 := by
  obtain ⟨x,hx,rfl⟩ := List.mem_map.mp h
  have := List.mem_range.mp hx
  omega

theorem row_gather (a b : Nat) (ha : a<512) (hb : b<512) :
    gatherPoints smallMovePoints (axisKeys.map (fun j => (j,9))) [joinHalves a b] =
      (axisOut a).map (fun z => joinHalves z b) := by
  apply gather_lift (fun j => (j,9)) smallMovePoints halfMove (fun z => joinHalves z b) axisKeys [a] (· < 512)
  · simpa using ha
  · intro k hk x hx
    obtain ⟨hl,hu⟩ := keys_bounds hk
    interval_cases k
    · exact rowStep1 x b hx hb
    · exact rowStep2 x b hx hb
    · exact rowStep3 x b hx hb
    · exact rowStep4 x b hx hb
    · exact rowStep5 x b hx hb
    · exact rowStep6 x b hx hb
    · exact rowStep7 x b hx hb
    · exact rowStep8 x b hx hb
  · intro k _ x hx
    exact half_keep k x hx

theorem col_gather (a b : Nat) (ha : a<512) (hb : b<512) :
    gatherPoints smallMovePoints (axisKeys.map (fun j => (9+j,0))) [joinHalves a b] =
      (axisOut b).map (fun z => joinHalves a z) := by
  apply gather_lift (fun j => (9+j,0)) smallMovePoints halfMove (fun z => joinHalves a z) axisKeys [b] (· < 512)
  · simpa using hb
  · intro k hk x hx
    obtain ⟨hl,hu⟩ := keys_bounds hk
    interval_cases k
    · exact colStep1 a x ha hx
    · exact colStep2 a x ha hx
    · exact colStep3 a x ha hx
    · exact colStep4 a x ha hx
    · exact colStep5 a x ha hx
    · exact colStep6 a x ha hx
    · exact colStep7 a x ha hx
    · exact colStep8 a x ha hx
  · intro k _ x hx
    exact half_keep k x hx

theorem optional_product (a b : Nat) (ha : a<512) (hb : b<512) :
    gatherPoints smallMovePoints width9MoveBits [joinHalves a b] =
      (axisOut a).flatMap (fun x => (axisOut b).map (joinHalves x)) := by
  have keys : width9MoveBits = axisKeys.map (fun j => (j,9)) ++ axisKeys.map (fun j => (9+j,0)) := by decide
  rw [keys]
  unfold gatherPoints
  rw [List.foldl_append]
  change gatherPoints _ _ (gatherPoints _ _ [joinHalves a b]) = _
  rw [row_gather a b ha hb, gather_flat, List.flatMap_map]
  apply List.flatMap_congr
  intro x hx
  have hx' : x<512 := gather_keeps halfMove [a] axisKeys (by simpa using ha) half_keep x hx
  exact col_gather x b hx' hb
end A259782Packed
namespace A259782Packed

def rotationStage (j z carry : Nat) := 2^j*(2*(z / 2^j)+carry) + z % 2^j

-- Swap the carry into position j, shifting the original bit at j up by one place.
theorem swap_wire (j lo a carry tail : Nat) (hlo : lo < 2^j) (ha : a<2) (hc : carry<2)
    (hsize : 2^j*(2*(2*tail+carry)+a)+lo < 262144) :
    smallSwapPoints j (2^j*(2*(2*tail+carry)+a)+lo) =
      [2^j*(2*(2*tail+a)+carry)+lo] := by
  have k0 : (2^j*(2*(2*tail+carry)+a)+lo).testBit j = a.testBit 0 := by
    rw [Nat.testBit_two_pow_mul_add _ hlo, if_neg (by omega),Nat.sub_self]
    rw [show 2*(2*tail+carry)+a = 2^1*(2*tail+carry)+a by rfl, Nat.testBit_two_pow_mul_add _ ha]
    rfl
  have k1 : (2^j*(2*(2*tail+carry)+a)+lo).testBit (j+1) = carry.testBit 0 := by
    rw [Nat.testBit_two_pow_mul_add _ hlo, if_neg (by omega),show j+1-j=1 by omega]
    rw [show 2*(2*tail+carry)+a = 2^1*(2*tail+carry)+a by rfl, Nat.testBit_two_pow_mul_add _ ha]
    change (2^1*tail+carry).testBit 0 = _
    rw [Nat.testBit_two_pow_mul_add _ hc]
    rfl
  simp only [smallSwapPoints, decide_eq_true hsize, k0, k1, Bool.true_and, Nat.one_shiftLeft]
  have hguard : 2^j ≤ 2^j*(2*(2*tail+1)+0)+lo :=
    Nat.le_trans (Nat.le_mul_of_pos_right _ (by omega)) (Nat.le_add_right _ _)
  interval_cases a <;> interval_cases carry <;>
    norm_num [Nat.mul_add] <;> (try split) <;> (try simp only [List.cons.injEq, and_true])
  all_goals omega

theorem rotateAt0 (z c : Nat) (hz : z<131072) (hc : c<2) :
    smallSwapPoints 0 (rotationStage 1 z c) = [rotationStage 0 z c] := by
  let a := z/1%2
  let tail := z/2
  let lo := z%1
  have decomp : z = 2*tail + 1*a + lo := by
    have h := Nat.mod_add_div z 1
    have h' := Nat.mod_add_div (z/1) 2
    dsimp only [a,tail,lo]; rw [Nat.div_div_eq_div_mul] at h'; omega
  have ha : a<2 := Nat.mod_lt _ (by decide)
  have hlo : lo<1 := Nat.mod_lt _ (by decide)
  have before : rotationStage 1 z c = 1*(2*(2*tail+c)+a)+lo := by
    unfold rotationStage; change 2*(2*(z/2)+c)+z%2 = _
    dsimp only [tail]; omega
  have after : rotationStage 0 z c = 1*(2*(2*tail+a)+c)+lo := by
    unfold rotationStage; change 1*(2*(z/1)+c)+z%1 = _
    dsimp only [lo]; omega
  rw [before,after]
  apply swap_wire _ _ _ _ _ hlo ha hc
  omega

theorem rotateAt1 (z c : Nat) (hz : z<131072) (hc : c<2) :
    smallSwapPoints 1 (rotationStage 2 z c) = [rotationStage 1 z c] := by
  let a := z/2%2
  let tail := z/4
  let lo := z%2
  have decomp : z = 4*tail + 2*a + lo := by
    have h := Nat.mod_add_div z 2
    have h' := Nat.mod_add_div (z/2) 2
    dsimp only [a,tail,lo]; rw [Nat.div_div_eq_div_mul] at h'; omega
  have ha : a<2 := Nat.mod_lt _ (by decide)
  have hlo : lo<2 := Nat.mod_lt _ (by decide)
  have before : rotationStage 2 z c = 2*(2*(2*tail+c)+a)+lo := by
    unfold rotationStage; change 4*(2*(z/4)+c)+z%4 = _
    dsimp only [tail]; omega
  have after : rotationStage 1 z c = 2*(2*(2*tail+a)+c)+lo := by
    unfold rotationStage; change 2*(2*(z/2)+c)+z%2 = _
    dsimp only [lo]; omega
  rw [before,after]
  apply swap_wire _ _ _ _ _ hlo ha hc
  omega

theorem rotateAt2 (z c : Nat) (hz : z<131072) (hc : c<2) :
    smallSwapPoints 2 (rotationStage 3 z c) = [rotationStage 2 z c] := by
  let a := z/4%2
  let tail := z/8
  let lo := z%4
  have decomp : z = 8*tail + 4*a + lo := by
    have h := Nat.mod_add_div z 4
    have h' := Nat.mod_add_div (z/4) 2
    dsimp only [a,tail,lo]; rw [Nat.div_div_eq_div_mul] at h'; omega
  have ha : a<2 := Nat.mod_lt _ (by decide)
  have hlo : lo<4 := Nat.mod_lt _ (by decide)
  have before : rotationStage 3 z c = 4*(2*(2*tail+c)+a)+lo := by
    unfold rotationStage; change 8*(2*(z/8)+c)+z%8 = _
    dsimp only [tail]; omega
  have after : rotationStage 2 z c = 4*(2*(2*tail+a)+c)+lo := by
    unfold rotationStage; change 4*(2*(z/4)+c)+z%4 = _
    dsimp only [lo]; omega
  rw [before,after]
  apply swap_wire _ _ _ _ _ hlo ha hc
  omega

theorem rotateAt3 (z c : Nat) (hz : z<131072) (hc : c<2) :
    smallSwapPoints 3 (rotationStage 4 z c) = [rotationStage 3 z c] := by
  let a := z/8%2
  let tail := z/16
  let lo := z%8
  have decomp : z = 16*tail + 8*a + lo := by
    have h := Nat.mod_add_div z 8
    have h' := Nat.mod_add_div (z/8) 2
    dsimp only [a,tail,lo]; rw [Nat.div_div_eq_div_mul] at h'; omega
  have ha : a<2 := Nat.mod_lt _ (by decide)
  have hlo : lo<8 := Nat.mod_lt _ (by decide)
  have before : rotationStage 4 z c = 8*(2*(2*tail+c)+a)+lo := by
    unfold rotationStage; change 16*(2*(z/16)+c)+z%16 = _
    dsimp only [tail]; omega
  have after : rotationStage 3 z c = 8*(2*(2*tail+a)+c)+lo := by
    unfold rotationStage; change 8*(2*(z/8)+c)+z%8 = _
    dsimp only [lo]; omega
  rw [before,after]
  apply swap_wire _ _ _ _ _ hlo ha hc
  omega

theorem rotateAt4 (z c : Nat) (hz : z<131072) (hc : c<2) :
    smallSwapPoints 4 (rotationStage 5 z c) = [rotationStage 4 z c] := by
  let a := z/16%2
  let tail := z/32
  let lo := z%16
  have decomp : z = 32*tail + 16*a + lo := by
    have h := Nat.mod_add_div z 16
    have h' := Nat.mod_add_div (z/16) 2
    dsimp only [a,tail,lo]; rw [Nat.div_div_eq_div_mul] at h'; omega
  have ha : a<2 := Nat.mod_lt _ (by decide)
  have hlo : lo<16 := Nat.mod_lt _ (by decide)
  have before : rotationStage 5 z c = 16*(2*(2*tail+c)+a)+lo := by
    unfold rotationStage; change 32*(2*(z/32)+c)+z%32 = _
    dsimp only [tail]; omega
  have after : rotationStage 4 z c = 16*(2*(2*tail+a)+c)+lo := by
    unfold rotationStage; change 16*(2*(z/16)+c)+z%16 = _
    dsimp only [lo]; omega
  rw [before,after]
  apply swap_wire _ _ _ _ _ hlo ha hc
  omega

theorem rotateAt5 (z c : Nat) (hz : z<131072) (hc : c<2) :
    smallSwapPoints 5 (rotationStage 6 z c) = [rotationStage 5 z c] := by
  let a := z/32%2
  let tail := z/64
  let lo := z%32
  have decomp : z = 64*tail + 32*a + lo := by
    have h := Nat.mod_add_div z 32
    have h' := Nat.mod_add_div (z/32) 2
    dsimp only [a,tail,lo]; rw [Nat.div_div_eq_div_mul] at h'; omega
  have ha : a<2 := Nat.mod_lt _ (by decide)
  have hlo : lo<32 := Nat.mod_lt _ (by decide)
  have before : rotationStage 6 z c = 32*(2*(2*tail+c)+a)+lo := by
    unfold rotationStage; change 64*(2*(z/64)+c)+z%64 = _
    dsimp only [tail]; omega
  have after : rotationStage 5 z c = 32*(2*(2*tail+a)+c)+lo := by
    unfold rotationStage; change 32*(2*(z/32)+c)+z%32 = _
    dsimp only [lo]; omega
  rw [before,after]
  apply swap_wire _ _ _ _ _ hlo ha hc
  omega

theorem rotateAt6 (z c : Nat) (hz : z<131072) (hc : c<2) :
    smallSwapPoints 6 (rotationStage 7 z c) = [rotationStage 6 z c] := by
  let a := z/64%2
  let tail := z/128
  let lo := z%64
  have decomp : z = 128*tail + 64*a + lo := by
    have h := Nat.mod_add_div z 64
    have h' := Nat.mod_add_div (z/64) 2
    dsimp only [a,tail,lo]; rw [Nat.div_div_eq_div_mul] at h'; omega
  have ha : a<2 := Nat.mod_lt _ (by decide)
  have hlo : lo<64 := Nat.mod_lt _ (by decide)
  have before : rotationStage 7 z c = 64*(2*(2*tail+c)+a)+lo := by
    unfold rotationStage; change 128*(2*(z/128)+c)+z%128 = _
    dsimp only [tail]; omega
  have after : rotationStage 6 z c = 64*(2*(2*tail+a)+c)+lo := by
    unfold rotationStage; change 64*(2*(z/64)+c)+z%64 = _
    dsimp only [lo]; omega
  rw [before,after]
  apply swap_wire _ _ _ _ _ hlo ha hc
  omega

theorem rotateAt7 (z c : Nat) (hz : z<131072) (hc : c<2) :
    smallSwapPoints 7 (rotationStage 8 z c) = [rotationStage 7 z c] := by
  let a := z/128%2
  let tail := z/256
  let lo := z%128
  have decomp : z = 256*tail + 128*a + lo := by
    have h := Nat.mod_add_div z 128
    have h' := Nat.mod_add_div (z/128) 2
    dsimp only [a,tail,lo]; rw [Nat.div_div_eq_div_mul] at h'; omega
  have ha : a<2 := Nat.mod_lt _ (by decide)
  have hlo : lo<128 := Nat.mod_lt _ (by decide)
  have before : rotationStage 8 z c = 128*(2*(2*tail+c)+a)+lo := by
    unfold rotationStage; change 256*(2*(z/256)+c)+z%256 = _
    dsimp only [tail]; omega
  have after : rotationStage 7 z c = 128*(2*(2*tail+a)+c)+lo := by
    unfold rotationStage; change 128*(2*(z/128)+c)+z%128 = _
    dsimp only [lo]; omega
  rw [before,after]
  apply swap_wire _ _ _ _ _ hlo ha hc
  omega

theorem rotateAt8 (z c : Nat) (hz : z<131072) (hc : c<2) :
    smallSwapPoints 8 (rotationStage 9 z c) = [rotationStage 8 z c] := by
  let a := z/256%2
  let tail := z/512
  let lo := z%256
  have decomp : z = 512*tail + 256*a + lo := by
    have h := Nat.mod_add_div z 256
    have h' := Nat.mod_add_div (z/256) 2
    dsimp only [a,tail,lo]; rw [Nat.div_div_eq_div_mul] at h'; omega
  have ha : a<2 := Nat.mod_lt _ (by decide)
  have hlo : lo<256 := Nat.mod_lt _ (by decide)
  have before : rotationStage 9 z c = 256*(2*(2*tail+c)+a)+lo := by
    unfold rotationStage; change 512*(2*(z/512)+c)+z%512 = _
    dsimp only [tail]; omega
  have after : rotationStage 8 z c = 256*(2*(2*tail+a)+c)+lo := by
    unfold rotationStage; change 256*(2*(z/256)+c)+z%256 = _
    dsimp only [lo]; omega
  rw [before,after]
  apply swap_wire _ _ _ _ _ hlo ha hc
  omega

theorem rotateAt9 (z c : Nat) (hz : z<131072) (hc : c<2) :
    smallSwapPoints 9 (rotationStage 10 z c) = [rotationStage 9 z c] := by
  let a := z/512%2
  let tail := z/1024
  let lo := z%512
  have decomp : z = 1024*tail + 512*a + lo := by
    have h := Nat.mod_add_div z 512
    have h' := Nat.mod_add_div (z/512) 2
    dsimp only [a,tail,lo]; rw [Nat.div_div_eq_div_mul] at h'; omega
  have ha : a<2 := Nat.mod_lt _ (by decide)
  have hlo : lo<512 := Nat.mod_lt _ (by decide)
  have before : rotationStage 10 z c = 512*(2*(2*tail+c)+a)+lo := by
    unfold rotationStage; change 1024*(2*(z/1024)+c)+z%1024 = _
    dsimp only [tail]; omega
  have after : rotationStage 9 z c = 512*(2*(2*tail+a)+c)+lo := by
    unfold rotationStage; change 512*(2*(z/512)+c)+z%512 = _
    dsimp only [lo]; omega
  rw [before,after]
  apply swap_wire _ _ _ _ _ hlo ha hc
  omega

theorem rotateAt10 (z c : Nat) (hz : z<131072) (hc : c<2) :
    smallSwapPoints 10 (rotationStage 11 z c) = [rotationStage 10 z c] := by
  let a := z/1024%2
  let tail := z/2048
  let lo := z%1024
  have decomp : z = 2048*tail + 1024*a + lo := by
    have h := Nat.mod_add_div z 1024
    have h' := Nat.mod_add_div (z/1024) 2
    dsimp only [a,tail,lo]; rw [Nat.div_div_eq_div_mul] at h'; omega
  have ha : a<2 := Nat.mod_lt _ (by decide)
  have hlo : lo<1024 := Nat.mod_lt _ (by decide)
  have before : rotationStage 11 z c = 1024*(2*(2*tail+c)+a)+lo := by
    unfold rotationStage; change 2048*(2*(z/2048)+c)+z%2048 = _
    dsimp only [tail]; omega
  have after : rotationStage 10 z c = 1024*(2*(2*tail+a)+c)+lo := by
    unfold rotationStage; change 1024*(2*(z/1024)+c)+z%1024 = _
    dsimp only [lo]; omega
  rw [before,after]
  apply swap_wire _ _ _ _ _ hlo ha hc
  omega

theorem rotateAt11 (z c : Nat) (hz : z<131072) (hc : c<2) :
    smallSwapPoints 11 (rotationStage 12 z c) = [rotationStage 11 z c] := by
  let a := z/2048%2
  let tail := z/4096
  let lo := z%2048
  have decomp : z = 4096*tail + 2048*a + lo := by
    have h := Nat.mod_add_div z 2048
    have h' := Nat.mod_add_div (z/2048) 2
    dsimp only [a,tail,lo]; rw [Nat.div_div_eq_div_mul] at h'; omega
  have ha : a<2 := Nat.mod_lt _ (by decide)
  have hlo : lo<2048 := Nat.mod_lt _ (by decide)
  have before : rotationStage 12 z c = 2048*(2*(2*tail+c)+a)+lo := by
    unfold rotationStage; change 4096*(2*(z/4096)+c)+z%4096 = _
    dsimp only [tail]; omega
  have after : rotationStage 11 z c = 2048*(2*(2*tail+a)+c)+lo := by
    unfold rotationStage; change 2048*(2*(z/2048)+c)+z%2048 = _
    dsimp only [lo]; omega
  rw [before,after]
  apply swap_wire _ _ _ _ _ hlo ha hc
  omega

theorem rotateAt12 (z c : Nat) (hz : z<131072) (hc : c<2) :
    smallSwapPoints 12 (rotationStage 13 z c) = [rotationStage 12 z c] := by
  let a := z/4096%2
  let tail := z/8192
  let lo := z%4096
  have decomp : z = 8192*tail + 4096*a + lo := by
    have h := Nat.mod_add_div z 4096
    have h' := Nat.mod_add_div (z/4096) 2
    dsimp only [a,tail,lo]; rw [Nat.div_div_eq_div_mul] at h'; omega
  have ha : a<2 := Nat.mod_lt _ (by decide)
  have hlo : lo<4096 := Nat.mod_lt _ (by decide)
  have before : rotationStage 13 z c = 4096*(2*(2*tail+c)+a)+lo := by
    unfold rotationStage; change 8192*(2*(z/8192)+c)+z%8192 = _
    dsimp only [tail]; omega
  have after : rotationStage 12 z c = 4096*(2*(2*tail+a)+c)+lo := by
    unfold rotationStage; change 4096*(2*(z/4096)+c)+z%4096 = _
    dsimp only [lo]; omega
  rw [before,after]
  apply swap_wire _ _ _ _ _ hlo ha hc
  omega

theorem rotateAt13 (z c : Nat) (hz : z<131072) (hc : c<2) :
    smallSwapPoints 13 (rotationStage 14 z c) = [rotationStage 13 z c] := by
  let a := z/8192%2
  let tail := z/16384
  let lo := z%8192
  have decomp : z = 16384*tail + 8192*a + lo := by
    have h := Nat.mod_add_div z 8192
    have h' := Nat.mod_add_div (z/8192) 2
    dsimp only [a,tail,lo]; rw [Nat.div_div_eq_div_mul] at h'; omega
  have ha : a<2 := Nat.mod_lt _ (by decide)
  have hlo : lo<8192 := Nat.mod_lt _ (by decide)
  have before : rotationStage 14 z c = 8192*(2*(2*tail+c)+a)+lo := by
    unfold rotationStage; change 16384*(2*(z/16384)+c)+z%16384 = _
    dsimp only [tail]; omega
  have after : rotationStage 13 z c = 8192*(2*(2*tail+a)+c)+lo := by
    unfold rotationStage; change 8192*(2*(z/8192)+c)+z%8192 = _
    dsimp only [lo]; omega
  rw [before,after]
  apply swap_wire _ _ _ _ _ hlo ha hc
  omega

theorem rotateAt14 (z c : Nat) (hz : z<131072) (hc : c<2) :
    smallSwapPoints 14 (rotationStage 15 z c) = [rotationStage 14 z c] := by
  let a := z/16384%2
  let tail := z/32768
  let lo := z%16384
  have decomp : z = 32768*tail + 16384*a + lo := by
    have h := Nat.mod_add_div z 16384
    have h' := Nat.mod_add_div (z/16384) 2
    dsimp only [a,tail,lo]; rw [Nat.div_div_eq_div_mul] at h'; omega
  have ha : a<2 := Nat.mod_lt _ (by decide)
  have hlo : lo<16384 := Nat.mod_lt _ (by decide)
  have before : rotationStage 15 z c = 16384*(2*(2*tail+c)+a)+lo := by
    unfold rotationStage; change 32768*(2*(z/32768)+c)+z%32768 = _
    dsimp only [tail]; omega
  have after : rotationStage 14 z c = 16384*(2*(2*tail+a)+c)+lo := by
    unfold rotationStage; change 16384*(2*(z/16384)+c)+z%16384 = _
    dsimp only [lo]; omega
  rw [before,after]
  apply swap_wire _ _ _ _ _ hlo ha hc
  omega

theorem rotateAt15 (z c : Nat) (hz : z<131072) (hc : c<2) :
    smallSwapPoints 15 (rotationStage 16 z c) = [rotationStage 15 z c] := by
  let a := z/32768%2
  let tail := z/65536
  let lo := z%32768
  have decomp : z = 65536*tail + 32768*a + lo := by
    have h := Nat.mod_add_div z 32768
    have h' := Nat.mod_add_div (z/32768) 2
    dsimp only [a,tail,lo]; rw [Nat.div_div_eq_div_mul] at h'; omega
  have ha : a<2 := Nat.mod_lt _ (by decide)
  have hlo : lo<32768 := Nat.mod_lt _ (by decide)
  have before : rotationStage 16 z c = 32768*(2*(2*tail+c)+a)+lo := by
    unfold rotationStage; change 65536*(2*(z/65536)+c)+z%65536 = _
    dsimp only [tail]; omega
  have after : rotationStage 15 z c = 32768*(2*(2*tail+a)+c)+lo := by
    unfold rotationStage; change 32768*(2*(z/32768)+c)+z%32768 = _
    dsimp only [lo]; omega
  rw [before,after]
  apply swap_wire _ _ _ _ _ hlo ha hc
  omega

theorem rotateAt16 (z c : Nat) (hz : z<131072) (hc : c<2) :
    smallSwapPoints 16 (rotationStage 17 z c) = [rotationStage 16 z c] := by
  let a := z/65536%2
  let tail := z/131072
  let lo := z%65536
  have decomp : z = 131072*tail + 65536*a + lo := by
    have h := Nat.mod_add_div z 65536
    have h' := Nat.mod_add_div (z/65536) 2
    dsimp only [a,tail,lo]; rw [Nat.div_div_eq_div_mul] at h'; omega
  have ha : a<2 := Nat.mod_lt _ (by decide)
  have hlo : lo<65536 := Nat.mod_lt _ (by decide)
  have before : rotationStage 17 z c = 65536*(2*(2*tail+c)+a)+lo := by
    unfold rotationStage; change 131072*(2*(z/131072)+c)+z%131072 = _
    dsimp only [tail]; omega
  have after : rotationStage 16 z c = 65536*(2*(2*tail+a)+c)+lo := by
    unfold rotationStage; change 65536*(2*(z/65536)+c)+z%65536 = _
    dsimp only [lo]; omega
  rw [before,after]
  apply swap_wire _ _ _ _ _ hlo ha hc
  omega

end A259782Packed
namespace A259782Packed

private theorem wire_step (j : Nat) (ks : List Nat) (x y : Nat)
    (h : smallSwapPoints j x = [y]) :
    gatherPoints smallSwapPoints (j::ks) [x] = gatherPoints smallSwapPoints ks [y] := by
  change gatherPoints _ _ ([x].flatMap (smallSwapPoints j)) = _
  simp only [List.flatMap_cons,List.flatMap_nil,List.append_nil,h]

theorem rotate_all (z c : Nat) (hz : z<131072) (hc : c<2) :
    gatherPoints smallSwapPoints (List.range 17).reverse [131072*c+z] = [2*z+c] := by
  have init : rotationStage 17 z c = 131072*c+z := by
    unfold rotationStage
    norm_num only [Nat.reducePow]
    rw [Nat.div_eq_of_lt hz, Nat.mod_eq_of_lt hz]
    simp
  rw [←init]
  change gatherPoints smallSwapPoints [16, 15, 14, 13, 12, 11, 10, 9, 8, 7, 6, 5, 4, 3, 2, 1, 0] [rotationStage 17 z c] = _
  calc
    _ = gatherPoints smallSwapPoints [15, 14, 13, 12, 11, 10, 9, 8, 7, 6, 5, 4, 3, 2, 1, 0] [rotationStage 16 z c] :=
      wire_step 16 [15, 14, 13, 12, 11, 10, 9, 8, 7, 6, 5, 4, 3, 2, 1, 0] _ _ (rotateAt16 z c hz hc)
    _ = gatherPoints smallSwapPoints [14, 13, 12, 11, 10, 9, 8, 7, 6, 5, 4, 3, 2, 1, 0] [rotationStage 15 z c] :=
      wire_step 15 [14, 13, 12, 11, 10, 9, 8, 7, 6, 5, 4, 3, 2, 1, 0] _ _ (rotateAt15 z c hz hc)
    _ = gatherPoints smallSwapPoints [13, 12, 11, 10, 9, 8, 7, 6, 5, 4, 3, 2, 1, 0] [rotationStage 14 z c] :=
      wire_step 14 [13, 12, 11, 10, 9, 8, 7, 6, 5, 4, 3, 2, 1, 0] _ _ (rotateAt14 z c hz hc)
    _ = gatherPoints smallSwapPoints [12, 11, 10, 9, 8, 7, 6, 5, 4, 3, 2, 1, 0] [rotationStage 13 z c] :=
      wire_step 13 [12, 11, 10, 9, 8, 7, 6, 5, 4, 3, 2, 1, 0] _ _ (rotateAt13 z c hz hc)
    _ = gatherPoints smallSwapPoints [11, 10, 9, 8, 7, 6, 5, 4, 3, 2, 1, 0] [rotationStage 12 z c] :=
      wire_step 12 [11, 10, 9, 8, 7, 6, 5, 4, 3, 2, 1, 0] _ _ (rotateAt12 z c hz hc)
    _ = gatherPoints smallSwapPoints [10, 9, 8, 7, 6, 5, 4, 3, 2, 1, 0] [rotationStage 11 z c] :=
      wire_step 11 [10, 9, 8, 7, 6, 5, 4, 3, 2, 1, 0] _ _ (rotateAt11 z c hz hc)
    _ = gatherPoints smallSwapPoints [9, 8, 7, 6, 5, 4, 3, 2, 1, 0] [rotationStage 10 z c] :=
      wire_step 10 [9, 8, 7, 6, 5, 4, 3, 2, 1, 0] _ _ (rotateAt10 z c hz hc)
    _ = gatherPoints smallSwapPoints [8, 7, 6, 5, 4, 3, 2, 1, 0] [rotationStage 9 z c] :=
      wire_step 9 [8, 7, 6, 5, 4, 3, 2, 1, 0] _ _ (rotateAt9 z c hz hc)
    _ = gatherPoints smallSwapPoints [7, 6, 5, 4, 3, 2, 1, 0] [rotationStage 8 z c] :=
      wire_step 8 [7, 6, 5, 4, 3, 2, 1, 0] _ _ (rotateAt8 z c hz hc)
    _ = gatherPoints smallSwapPoints [6, 5, 4, 3, 2, 1, 0] [rotationStage 7 z c] :=
      wire_step 7 [6, 5, 4, 3, 2, 1, 0] _ _ (rotateAt7 z c hz hc)
    _ = gatherPoints smallSwapPoints [5, 4, 3, 2, 1, 0] [rotationStage 6 z c] :=
      wire_step 6 [5, 4, 3, 2, 1, 0] _ _ (rotateAt6 z c hz hc)
    _ = gatherPoints smallSwapPoints [4, 3, 2, 1, 0] [rotationStage 5 z c] :=
      wire_step 5 [4, 3, 2, 1, 0] _ _ (rotateAt5 z c hz hc)
    _ = gatherPoints smallSwapPoints [3, 2, 1, 0] [rotationStage 4 z c] :=
      wire_step 4 [3, 2, 1, 0] _ _ (rotateAt4 z c hz hc)
    _ = gatherPoints smallSwapPoints [2, 1, 0] [rotationStage 3 z c] :=
      wire_step 3 [2, 1, 0] _ _ (rotateAt3 z c hz hc)
    _ = gatherPoints smallSwapPoints [1, 0] [rotationStage 2 z c] :=
      wire_step 2 [1, 0] _ _ (rotateAt2 z c hz hc)
    _ = gatherPoints smallSwapPoints [0] [rotationStage 1 z c] :=
      wire_step 1 [0] _ _ (rotateAt1 z c hz hc)
    _ = gatherPoints smallSwapPoints [] [rotationStage 0 z c] :=
      wire_step 0 [] _ _ (rotateAt0 z c hz hc)

    _ = _ := by simp [gatherPoints, rotationStage, Nat.mod_one]

def aged (x : Nat) := 2*(x%256) + (1-x/256)

theorem aged_lt (x : Nat) : aged x < 512 := by unfold aged; omega

theorem compulsory_axes (x y : Nat) (hx : x<512) (hy : y<512) :
    gatherPoints smallFlipPoints [0,9]
      (gatherPoints smallSwapPoints (List.range 17).reverse [x+512*y]) =
        [joinHalves (aged x) (aged y)] := by
  let z := x+512*(y%256)
  let c := y/256
  have hz : z<131072 := by dsimp [z]; omega
  have hc : c<2 := by dsimp [c]; omega
  have hi : x+512*y = 131072*c+z := by dsimp [z,c]; omega
  rw [hi,rotate_all _ _ hz hc]
  let low := 2*(x%256)+(1-c)
  let high := 2*(y%256)+(x/256)
  have hlo : low < 2^9 := by dsimp [low]; omega
  have hf : smallFlipPoints 0 (2*z+c) = [512*high+low] := by
    have size : 2*z+c<262144 := by omega
    have bit : (2*z+c).testBit 0 = c.testBit 0 :=
      Nat.testBit_two_pow_mul_add (i:=1) z hc 0
    simp only [smallFlipPoints,decide_eq_true size,bit,Bool.true_and,
      Nat.one_shiftLeft,pow_zero]
    have cx : c=0 ∨ c=1 := by omega
    rcases cx with h|h <;> simp [h,low,high,z] <;> omega
  have hf' : smallFlipPoints 9 (512*high+low) = [joinHalves (aged x) (aged y)] := by
    have size : 512*high+low <262144 := by dsimp [high,low]; omega
    have bit : (512*high+low).testBit 9 = (x/256).testBit 0 := by
      rw [show 512=2^9 by decide,Nat.testBit_two_pow_mul_add _ hlo]
      change (2^1*(y%256)+x/256).testBit 0 = _
      exact Nat.testBit_two_pow_mul_add _ (by omega) 0
    simp only [smallFlipPoints,decide_eq_true size,bit,Bool.true_and,
      Nat.one_shiftLeft,Nat.reducePow]
    have cx : x/256=0 ∨ x/256=1 := by omega
    rcases cx with h|h
    · simp [h]; dsimp [joinHalves,setLow,aged,high,low,c]; omega
    · have guard : 512 ≤ 512*high+low := by dsimp [high]; omega
      simp [h,guard]; dsimp [joinHalves,setLow,aged,high,low,c]; omega
  change (([2*z+c].flatMap (smallFlipPoints 0)).flatMap (smallFlipPoints 9)) = _
  simpa only [List.flatMap_cons,List.flatMap_nil,List.append_nil,hf,hf']
end A259782Packed
namespace A259782Packed.Axis

open OMA.P_oeis_a259776

private theorem code_member (s : Finset (Slot 8)) (j : Slot 8) :
    (slotCode s).testBit j.val = decide (j ∈ s) := by
  rw [testBit_slotCode]
  congr 1
  apply propext
  constructor
  · rintro ⟨i, hi, he⟩
    exact (Fin.ext he : i = j) ▸ hi
  · intro h
    exact ⟨j, h, rfl⟩

private def deleteBit (w j : Nat) := if w.testBit j then w ^^^ (1 <<< j) else w

private theorem erase_code (s : Finset (Slot 8)) (j : Slot 8) :
    slotCode (s.erase j) = deleteBit (slotCode s) j.val := by
  unfold deleteBit
  rw [code_member]
  by_cases h : j ∈ s
  · simp only [h, decide_true, Bool.true_eq, if_true]
    apply Nat.eq_of_testBit_eq
    intro i
    rw [Nat.testBit_xor, Nat.one_shiftLeft,Nat.testBit_two_pow]
    by_cases e : j.val = i
    · subst i
      simp [code_member,h]
    · simp only [e, decide_false,Bool.xor_false, testBit_slotCode]
      congr 1
      apply propext
      constructor
      · rintro ⟨k,hk,hki⟩
        exact ⟨k,(Finset.mem_erase.mp hk).2,hki⟩
      · rintro ⟨k,hk,hki⟩
        exact ⟨k,Finset.mem_erase.mpr ⟨fun he => e (he ▸ hki),hk⟩,hki⟩
  · simp [h,Finset.erase_eq_of_notMem h]

private def removeOption (w : Nat) : Option (Slot 8) → Nat
  | none => w
  | some j => deleteBit w j.val

private def consumed (w : Nat) (r c : Option (Slot 8)) : Nat :=
  let p := removeOption w r
  if c.isSome then deleteBit p 0 else p

private theorem consume_code (s : Finset (Slot 8)) (r c : Option (Slot 8)) :
    slotCode (consume s r c) = consumed (slotCode s) r c := by
  cases r <;> cases c <;> simp [consume,eraseChosen, consumed, removeOption, erase_code]

private def allowed (x y : Nat) : Option (Slot 8) → Bool
  | none => true
  | some i => i.val != 0 && x.testBit i.val && y.testBit 0

private theorem allowed_eq (s t : Finset (Slot 8)) (r : Option (Slot 8)) :
    allowed (slotCode s) (slotCode t) r = checkPart s t r := by
  cases r with
  | none => rfl
  | some j =>
    change (_ && _ && (slotCode t).testBit (0 : Slot 8).val) = _
    rw [code_member, code_member]
    apply Bool.eq_iff_iff.mpr
    simp only [checkPart, Bool.and_eq_true, bne_iff_ne, decide_eq_true_eq, and_assoc]
    have he : j.val ≠ 0 ↔ j ≠ 0 := not_congr ⟨fun h => Fin.ext h, fun h => congrArg Fin.val h⟩
    rw [he]

private theorem cart_filter {α β γ : Type*} (xs : List α) (ys : List β)
    (p : α → Bool) (q : β → Bool) (f : α × β → γ) :
    (((xs.filter p).product (ys.filter q)).map f) =
      (xs.product ys).filterMap (fun a => if p a.1 && q a.2 then some (f a) else none) := by
  have prod_cons (x : α) (l : List α) (v : List β) :
      (x::l).product v = (v.map fun y => (x,y)) ++ l.product v := rfl
  have row (x : α) (l : List β) :
      (l.filter q).map (fun y => f (x,y)) =
        l.filterMap (fun y => if q y then some (f (x,y)) else none) := by
    induction l with
    | nil => rfl
    | cons y ys ih => cases hy : q y <;> simp [List.filter_cons,hy,ih]
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    rw [prod_cons, List.filterMap_append, List.filterMap_map]
    cases hx : p x <;> simp [List.filter_cons,hx,prod_cons,List.map_append,List.map_map,
      Function.comp_def,ih,row]


def targets (x y : Nat) : List Nat :=
  let rows := allOptions.filter (allowed x y)
  let cols := allOptions.filter (allowed y x)
  (rows.product cols).map fun (r,c) => consumed x r c + 512 * consumed y c r

def fastPoints (s : Frontier 8) : List Nat :=
  let t := compulsory s
  targets (slotCode t.val.1) (slotCode t.val.2)

theorem fastPoints_eq (s : Frontier 8) : fastPoints s = actualPoints s := by
  unfold fastPoints targets actualPoints movesList
  rw [cart_filter, List.map_filterMap]
  apply List.filterMap_congr
  intro pair _
  rcases pair with ⟨r,c⟩
  simp only [allowed_eq]
  by_cases h : bothChoices (compulsory s) (r,c) = true
  · rw [show (checkPart _ _ r && checkPart _ _ c) = true from h]
    simp [tryMove,h,frontierCode,OMA.P_oeis_a259776.applyMove,consume_code]
  · have hf : bothChoices (compulsory s) (r,c) = false := Bool.eq_false_iff.mpr h
    rw [show (checkPart _ _ r && checkPart _ _ c) = false from hf]
    simp [tryMove,h]

private def flagSet (b : Bool) : Finset (Slot 8) := if b then {Fin.last 8} else ∅

def ageCode (x : Nat) (b : Bool) : Nat := (2*x)%512 + (if b then 0 else 1)

private def halfOK (a : Nat) : Bool :=
  let s := slots a
  (s.card == a.bitIndices.length) &&
    ([false, true].all fun b => slotCode (compulsoryPart s (flagSet b)) == ageCode a b)

set_option maxRecDepth 4096 in
set_option maxHeartbeats 0 in
private theorem halves_checked : (List.range 512).all halfOK = true := by decide +kernel

private theorem half_results (a : Nat) (ha : a < 512) :
    (slots a).card = a.bitIndices.length ∧
      ∀ b, slotCode (compulsoryPart (slots a) (flagSet b)) = ageCode a b := by
  have h := List.all_eq_true.mp halves_checked a (List.mem_range.mpr ha)
  simp only [halfOK, Bool.and_eq_true, beq_iff_eq, List.all_eq_true] at h
  exact ⟨h.1, fun b => h.2 b (by cases b <;> simp)⟩

private theorem weight_code (s : Finset (Slot 8)) : (slotCode s).bitIndices.length = s.card := by
  simpa only [slots_slotCode] using (half_results _ (slotCode_lt s)).1.symm

theorem age_code (s t : Finset (Slot 8)) :
    slotCode (compulsoryPart s t) = ageCode (slotCode s) ((slotCode t).testBit 8) := by
  have h := (half_results _ (slotCode_lt s)).2 ((slotCode t).testBit 8)
  rw [slots_slotCode] at h
  rw [← h]
  congr 1
  unfold compulsoryPart
  have hf : (slotCode t).testBit 8 = decide (Fin.last 8 ∈ t) := code_member t (Fin.last 8)
  rw [hf]
  by_cases ht : Fin.last 8 ∈ t
  · simp only [ht, decide_true, flagSet, if_true, Finset.mem_singleton_self]
  · simp only [ht, decide_false, flagSet, Bool.false_eq_true, if_false, Finset.notMem_empty]

private def options (a : Nat) := allOptions.filter (allowed a a)
private def output (a : Nat) (r : Option (Slot 8)) := consumed a r r
private def optionFlag (b : Bool) : Option (Slot 8) := if b then some 0 else none

private def lookupOK (a : Nat) : Bool :=
  (axisOut a).isPerm ((options a).map (output a)) &&
    ((options a).all fun r =>
      (output a r % 2 == if r.isSome then 0 else a%2) &&
      ((List.range 2).all fun flag => [false,true].all fun take =>
        consumed (setLow a flag) r (optionFlag take) ==
          setLow (output a r) (if take then 0 else flag)))

set_option maxHeartbeats 0 in
set_option maxRecDepth 20000 in
private theorem lookup_all : (List.range 512).all lookupOK = true := by decide +kernel

private theorem lookup (a : Nat) (ha : a<512) : lookupOK a = true :=
  List.all_eq_true.mp lookup_all a (List.mem_range.mpr ha)

private theorem option_perm (a : Nat) (ha : a<512) :
    (axisOut a).Perm ((options a).map (output a)) := by
  have h := lookup a ha
  simp only [lookupOK,Bool.and_eq_true] at h
  exact List.isPerm_iff.mp h.1

private theorem flag_results (a : Nat) (ha : a<512) (r : Option (Slot 8)) (hr : r ∈ options a) :
    output a r % 2 = (if r.isSome then 0 else a%2) ∧
    ∀ flag < 2, ∀ take : Bool, consumed (setLow a flag) r (optionFlag take) =
      setLow (output a r) (if take then 0 else flag) := by
  have h := lookup a ha
  simp only [lookupOK,Bool.and_eq_true,List.all_eq_true,beq_iff_eq,List.mem_range] at h
  have res := h.2 r hr
  exact ⟨res.1, fun f hf t => res.2 f hf t (by cases t <;> simp)⟩

private theorem join_consumed (a b : Nat) (ha : a<512) (hb : b<512)
    (r c : Option (Slot 8)) (hr : r ∈ options a) (hc : c ∈ options b) :
    consumed (setLow a b) r c = setLow (output a r) (output b c) := by
  have h := (flag_results a ha r hr).2 (b%2) (Nat.mod_lt _ (by decide)) c.isSome
  have he : setLow a (b%2) = setLow a b := by simp [setLow]
  rw [he] at h
  have he' : consumed (setLow a b) r c = consumed (setLow a b) r (optionFlag c.isSome) := by
    cases c <;> rfl
  rw [he',h]
  unfold setLow
  rw [(flag_results b hb c hc).1]
  cases c <;> simp

private theorem allowed_join (a b : Nat) (r : Option (Slot 8)) :
    allowed (setLow a b) (setLow b a) r = allowed a a r := by
  cases r with
  | none => rfl
  | some j =>
    have hf : setLow b a % 2 = a % 2 := by unfold setLow; omega
    by_cases hj : j.val=0 <;> simp [allowed,setLow_bit,hj,hf]

theorem option_matches (a b : Nat) (ha : a<512) (hb : b<512) :
    (gatherPoints smallMovePoints width9MoveBits [joinHalves a b]).Perm
      (targets (setLow a b) (setLow b a)) := by
  rw [optional_product a b ha hb]
  unfold targets
  have hf (x y : Nat) : allowed (setLow x y) (setLow y x) = allowed x x := funext (allowed_join x y)
  rw [hf a b,hf b a]
  change List.Perm _ (((options a).product (options b)).map _)
  rw [List.product, List.map_flatMap]
  apply (option_perm a ha).flatMap_right (fun x => (axisOut b).map (joinHalves x)) |>.trans
  rw [List.flatMap_map]
  apply List.Perm.flatMap_left
  intro r hr
  apply ((option_perm b hb).map _).trans
  simp only [List.map_map]
  apply List.Perm.of_eq
  apply List.map_congr_left
  intro c hc
  change 512*setLow (output b c) (output a r) + setLow (output a r) (output b c) =
    consumed (setLow a b) r c + 512 * consumed (setLow b a) c r
  rw [join_consumed a b ha hb r c hr hc,join_consumed b a hb ha c r hc hr]
  omega

end A259782Packed.Axis
namespace A259782Packed

open OMA.P_oeis_a259776
open Classical


def powerWord (pre : Layout) : Nat → Nat → Nat
  | 0, w => w
  | n+1, w => powerWord pre n (step pre w)

def momentsWord (pre : Layout) : Nat → Nat → Nat
  | 0, _ => 0
  | n+1, w => lane w 0 + 4 * momentsWord pre n (step pre w)

def radixMoment (word i : Nat) : Nat := (word >>> (2*i)) % 4

theorem radix_digit (word i : Nat) : radixMoment word i = (word / 4^i) % 4 := by
  simp only [radixMoment,Nat.shiftRight_eq_div_pow,pow_mul]
  rfl

theorem radix_next (word i : Nat) : radixMoment word (i+1) = radixMoment (word/4) i := by
  rw [radix_digit,radix_digit,Nat.div_div_eq_div_mul,pow_succ,Nat.mul_comm (4^i) 4]

theorem loop_spec (pre : Layout) (n w out place : Nat) :
    loop pre n w out place = out + place * momentsWord pre n w := by
  induction n generalizing w out place with
  | zero => simp [loop,momentsWord]
  | succ n ih =>
      rw [loop,ih,momentsWord,Nat.shiftLeft_eq]
      ring

theorem read_momentsWord (n i w : Nat) (hi : i < n) (hw : Valid 262144 w) :
    radixMoment (momentsWord (layout 9) n w) i =
      lane (powerWord (layout 9) i w) 0 := by
  induction i generalizing n w with
  | zero =>
      cases n with
      | zero => omega
      | succ n =>
          rw [powerWord,momentsWord,radix_digit,pow_zero,Nat.div_one,Nat.add_mul_mod_self_left]
          exact Nat.mod_eq_of_lt ((hw.2 0).trans (by decide))
  | succ i ih =>
      cases n with
      | zero => omega
      | succ n =>
          rw [powerWord,momentsWord,radix_next,Nat.add_mul_div_left _ _ (by decide),
            Nat.div_eq_of_lt ((hw.2 0).trans (by decide)),zero_add]
          exact ih n _ (by omega) (implements_step9 w hw).1

theorem powerWord_decode (i w : Nat) (hw : Valid 262144 w) :
    decodeWord (powerWord (layout 9) i w) = ((stepLin (layout 9)) ^ i) (decodeWord w) := by
  induction i generalizing w with
  | zero => simp [powerWord]
  | succ i ih =>
      obtain ⟨hv,he⟩ := implements_step9 w hw
      rw [powerWord,ih _ hv,he,pow_succ]
      rfl

theorem completion_step (s : Frontier 8) (n : Nat) :
    Fintype.card (Completion s (n+1)) =
      ∑ m : Moves (compulsory s), Fintype.card (Completion (OMA.P_oeis_a259776.applyMove _ m) n) := by
  rw [Fintype.card_congr (completionEquiv s), Fintype.card_sigma]
  exact Fintype.sum_equiv (picksEquiv s) _ _ (fun _ => rfl)

theorem powerWord_counts
    (h : ∀ s : Frontier 8, stepLin (layout 9) (single (frontierCode s)) =
      ∑ m : Moves (compulsory s), single (frontierCode (OMA.P_oeis_a259776.applyMove _ m)))
    (n : Nat) (s : Frontier 8) :
    ((stepLin (layout 9)) ^ n) (single (frontierCode s)) 0 =
      (Fintype.card (Completion s n) : Field3) := by
  induction n generalizing s with
  | zero =>
      rw [completion_zero,pow_zero]
      by_cases hs : s=empty 8
      · simp [hs,single,frontierCode_empty]
      · have hh : frontierCode s ≠ 0 :=
          fun he => hs (frontierCode_inj (he.trans frontierCode_empty.symm))
        simp [hs,single,Ne.symm hh]
  | succ n ih =>
      rw [pow_succ,completion_step]
      change ((stepLin (layout 9)) ^ n) (stepLin (layout 9) (single (frontierCode s))) 0 = _
      rw [h s,map_sum,Nat.cast_sum]
      simp only [Finset.sum_apply]
      exact Finset.sum_congr rfl (fun m _ => ih _)

theorem numerical_moments_count
    (h : ∀ s : Frontier 8, stepLin (layout 9) (single (frontierCode s)) =
      ∑ m : Moves (compulsory s), single (frontierCode (OMA.P_oeis_a259776.applyMove _ m)))
    (n i : Nat) (hi : i < n) :
    (radixMoment (moments 9 n) i : Field3) =
      (Fintype.card (Completion (empty 8) i) : Field3) := by
  have hw : Valid 262144 1 := valid_single 0 (by decide)
  have hc : decodeWord 1 = single (frontierCode (empty 8)) := by
    rw [frontierCode_empty]
    exact decode_single 0
  change (radixMoment (loop (layout 9) n 1 0 1) i : Field3) = _
  rw [loop_spec,one_mul,zero_add,read_momentsWord n i 1 hi hw]
  change decodeWord (powerWord (layout 9) i 1) 0 = _
  rw [powerWord_decode i 1 hw,hc,powerWord_counts h]

theorem card_completion_eq_sequence (n : Nat) :
    Fintype.card (Completion (empty 8) n) = OMA.S_oeis_a259782.sequence n := by
  have he := (count_completion (empty 8) n).trans (A259782Upper.count_transfer n).symm
  exact_mod_cast he

end A259782Packed
namespace A259782Packed
def orSwap (word : Nat) (entry : SwapEntry) : Nat :=
  let (same, low, high, shift) := entry
  (word &&& same) ||| ((word &&& low) <<< (3*shift)) ||| ((word &&& high) >>> (3*shift))

def orFlip (word : Nat) (entry : FlipEntry) : Nat :=
  let (low, high, shift) := entry
  ((word &&& low) <<< (3*shift)) ||| ((word &&& high) >>> (3*shift))

def orStep (pre : Layout) (word : Nat) : Nat :=
  let rotated := pre.swaps.foldl orSwap word
  let compelled := pre.flips.foldl orFlip rotated
  pre.moves.foldl (applyMove pre.ones) compelled

end A259782Packed
namespace A259782Packed

theorem eq_of_lanes {a b : Nat} (h : ∀ i, lane a i = lane b i) : a=b := by
  exact Nat.le_antisymm
    (lane_dominance (b+a) b a rfl (fun i => (h i).le))
    (lane_dominance (a+b) a b rfl (fun i => (h i).ge))

theorem madd_or_if_disjoint {n ones a b : Nat}
    (hon : ∀ i, lane ones i = if i<n then 1 else 0)
    (ha : Valid n a) (hb : Valid n b)
    (hdisj : ∀ i, lane a i=0 ∨ lane b i=0) :
    madd ones a b = a ||| b := by
  have hl (i : Nat) : lane ones i ≤ 1 := by rw [hon]; split <;> decide
  have hc (i : Nat) (h : lane ones i = 0) : lane a i + lane b i = 0 := by
    have hi : n ≤ i := by
      by_contra hn
      rw [hon, if_pos (by omega : i<n)] at h
      contradiction
    rw [ha.1 i hi,hb.1 i hi]
  apply eq_of_lanes
  intro i
  change lane (madd ones a b) i = _
  rw [show lane (madd ones a b) i = (lane a i + lane b i)%3 from
    lane_mod_add ones a b hl ha.2 hb.2 hc i, lane_or]
  rcases hdisj i with h|h
  · simp [h, Nat.mod_eq_of_lt (hb.2 i)]
  · simp [h, Nat.mod_eq_of_lt (ha.2 i)]

def SupportedIn (word mask : Nat) : Prop := ∀ i, lane mask i=0 → lane word i=0

theorem cut_supported (word mask : Nat) : SupportedIn (cutWord mask word) mask := by
  intro i h
  simp [cutWord, lane_and, h]

theorem left_supported (word mask s : Nat) :
    SupportedIn (leftWord mask s word) (mask <<< (3*s)) := by
  intro i h
  simp [leftWord, Nat.shiftLeft_and_distrib, lane_and, h]

theorem right_supported (word mask s : Nat) :
    SupportedIn (rightWord mask s word) (mask >>> (3*s)) := by
  intro i h
  simp [rightWord, Nat.shiftRight_and_distrib, lane_and, h]

theorem disjoint_lanes {a b m₁ m₂ : Nat}
    (ha : SupportedIn a m₁) (hb : SupportedIn b m₂) (h₁ : Sliced m₁) (h₂ : Sliced m₂)
    (h : m₁ &&& m₂ = 0) : ∀ i, lane a i=0 ∨ lane b i=0 := by
  intro i
  rcases h₁ i with hl|hl
  · exact Or.inl (ha i hl)
  rcases h₂ i with hr|hr
  · exact Or.inr (hb i hr)
  have he := congrArg (fun x => lane x i) h
  rw [lane_and,hl,hr] at he
  simp [lane_digit] at he

def swapDisjoint : SwapEntry → Bool
  | (same, low, high, s) => decide (
    same &&& (low <<< (3*s)) = 0 ∧ same &&& (high >>> (3*s)) = 0 ∧
    (low <<< (3*s)) &&& (high >>> (3*s)) = 0)

def flipDisjoint : FlipEntry → Bool
  | (low, high, s) => decide ((low <<< (3*s)) &&& (high >>> (3*s)) = 0)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem disjoint_layout9 :
    ((layout 9).swaps.all swapDisjoint && (layout 9).flips.all flipDisjoint)=true := by
  decide +kernel

theorem applySwap_eq_or {n ones w : Nat}
    (hon : ∀ i, lane ones i = if i<n then 1 else 0) (hw : Valid n w)
    (e : SwapEntry) (hs : Sliced e.1 ∧ Sliced e.2.1 ∧ Sliced e.2.2.1)
    (ho : swapMasksOK n e = true) (hd : swapDisjoint e = true) :
    applySwap ones w e = orSwap w e := by
  rcases e with ⟨same,lo,hi,s⟩
  have hl : same < 8^n ∧ (lo <<< (3*s)) < 8^n ∧ (hi >>> (3*s)) < 8^n :=
    of_decide_eq_true ho
  have hds :
      same &&& (lo <<< (3*s)) = 0 ∧ same &&& (hi >>> (3*s)) = 0 ∧
        (lo <<< (3*s)) &&& (hi >>> (3*s)) = 0 := of_decide_eq_true hd
  let a := cutWord same w
  let b := leftWord lo s w
  let c := rightWord hi s w
  have ha : Valid n a := (implements_cut hs.1 (outside_of_lt _ _ hl.1) w hw).1
  have hb : Valid n b := (implements_left hs.2.1 (outside_of_lt _ _ hl.2.1) w hw).1
  have hc : Valid n c := (implements_right hs.2.2 (outside_of_lt _ _ hl.2.2) w hw).1
  have hab := disjoint_lanes (cut_supported w same) (left_supported w lo s)
    hs.1 (hs.2.1.shl s) hds.1
  have hac := disjoint_lanes (cut_supported w same) (right_supported w hi s)
    hs.1 (hs.2.2.shr s) hds.2.1
  have hbc := disjoint_lanes (left_supported w lo s) (right_supported w hi s)
    (hs.2.1.shl s) (hs.2.2.shr s) hds.2.2
  have hmbc : madd ones b c = b ||| c := madd_or_if_disjoint hon hb hc hbc
  have hor : Valid n (b ||| c) := hmbc ▸ (madd_valid_decode hon hb hc).1
  have hd' (i : Nat) : lane a i=0 ∨ lane (b ||| c) i=0 := by
    rcases hab i with he|he
    · exact Or.inl he
    rcases hac i with hf|hf
    · exact Or.inl hf
    exact Or.inr (by simp [lane_or,b,c,he,hf])
  change madd ones a (madd ones b c) = (a ||| b) ||| c
  rw [hmbc, madd_or_if_disjoint hon ha hor hd', Nat.or_assoc]

theorem applyFlip_eq_or {n ones w : Nat}
    (hon : ∀ i, lane ones i = if i<n then 1 else 0) (hw : Valid n w)
    (e : FlipEntry) (hs : Sliced e.1 ∧ Sliced e.2.1)
    (ho : flipMasksOK n e = true) (hd : flipDisjoint e = true) :
    applyFlip ones w e = orFlip w e := by
  rcases e with ⟨lo,hi,s⟩
  have hl : (lo <<< (3*s)) < 8^n ∧ (hi >>> (3*s)) < 8^n := of_decide_eq_true ho
  have hds : (lo <<< (3*s)) &&& (hi >>> (3*s)) = 0 := of_decide_eq_true hd
  exact madd_or_if_disjoint hon
    (implements_left hs.1 (outside_of_lt _ _ hl.1) w hw).1
    (implements_right hs.2 (outside_of_lt _ _ hl.2) w hw).1
    (disjoint_lanes (left_supported w lo s) (right_supported w hi s)
      (hs.1.shl s) (hs.2.shr s) hds)

theorem foldl_agree_valid {α : Type*} {n : Nat} (f g : Nat → α → Nat)
    (xs : List α) (w : Nat) (hw : Valid n w)
    (h : ∀ e ∈ xs, ∀ a, Valid n a → Valid n (f a e) ∧ f a e = g a e) :
    Valid n (xs.foldl f w) ∧ xs.foldl f w = xs.foldl g w := by
  induction xs generalizing w with
  | nil => exact ⟨hw,rfl⟩
  | cons e es ih =>
    obtain ⟨hv,he⟩ := h e (by simp) w hw
    have hh := ih _ hv (fun q hq => h q (by simp [hq]))
    simpa only [List.foldl_cons, ← he] using hh

theorem orStep_layout (width : Nat)
    (h : layoutOK (1 <<< (2*width)) (layout width)=true)
    (hd : ((layout width).swaps.all swapDisjoint && (layout width).flips.all flipDisjoint)=true)
    (w : Nat) (hw : Valid (1 <<< (2*width)) w) :
    orStep (layout width) w = step (layout width) w := by
  have hon := lane_layout_ones width
  simp only [layoutOK, Bool.and_eq_true, List.all_eq_true] at h
  simp only [Bool.and_eq_true,List.all_eq_true] at hd
  have sw := foldl_agree_valid (applySwap (layout width).ones) orSwap (layout width).swaps w hw
    (fun e he u hu => ⟨(implements_swap hon e (layout_slice_swap width he) (h.1.1 e he) u hu).1,
      applySwap_eq_or hon hu e (layout_slice_swap width he) (h.1.1 e he) (hd.1 e he)⟩)
  have fl := foldl_agree_valid (applyFlip (layout width).ones) orFlip (layout width).flips _ sw.1
    (fun e he u hu => ⟨(implements_flip hon e (layout_slice_flip width he) (h.1.2 e he) u hu).1,
      applyFlip_eq_or hon hu e (layout_slice_flip width he) (h.1.2 e he) (hd.2 e he)⟩)
  simp only [orStep,step,← sw.2,← fl.2]

theorem orStep_eq (w : Nat) (hw : Valid 262144 w) : orStep (layout 9) w = step (layout 9) w :=
  orStep_layout 9 layout9_ok disjoint_layout9 w hw

end A259782Packed
namespace A259782Packed

def advanceSpec : ℕ → ℕ :=
  let copies := fun (w p n : ℕ) => Nat.rec w (fun k a => a ||| (a <<< (3*(p <<< k)))) n
  let span := fun (s : ℕ) => (1 <<< (3*s))-1
  let mask := fun (i : ℕ) => let s := 1 <<< i; copies ((span s) <<< (3*s)) (2*s) (18-(i+1))
  let full := span 262144
  let ones := copies 1 1 18
  let swaps := (List.range 17).reverse.map fun i =>
    let a := mask i; let b := mask (i+1)
    (full ^^^ (a ^^^ b), a &&& (full ^^^ b), b &&& (full ^^^ a), 1 <<< i)
  let flips := [0,9].map fun i => (full ^^^ mask i, mask i, 1 <<< i)
  let move := fun i j => (mask i &&& mask j, (1 <<< i)+(1 <<< j))
  let moves := (List.range 8).map (fun i => move (i+1) 9) ++ (List.range 8).map (fun i => move (9+i+1) 0)
  let advance := fun (w : ℕ) =>
    let u := swaps.foldl (fun z (a,b,c,s) =>
      (z &&& a) ||| ((z &&& b) <<< (3*s)) ||| ((z &&& c) >>> (3*s))) w
    let v := flips.foldl (fun z (a,b,s) => ((z &&& a) <<< (3*s)) ||| ((z &&& b) >>> (3*s))) u
    moves.foldl (fun z (m,s) => let q := z + ((z &&& m) >>> (3*s))
                                q - 3*(((q+ones) &&& (ones <<< 2)) >>> 2)) v
  advance

theorem repeatBlock_spec (w p n : ℕ) : repeatBlock w p n =
    Nat.rec w (fun k a => a ||| (a <<< (3*(p <<< k)))) n := by
  induction n with
  | zero => rfl
  | succ n ih => simp only [repeatBlock,ih]

theorem advanceSpec_eq : advanceSpec = orStep (layout 9) := by
  unfold advanceSpec orStep layout fullMask addressMask laneMask orSwap orFlip applyMove madd
  simp only [repeatBlock_spec]
  rfl
end A259782Packed

namespace A259782Packed.Axis

-- The two halves age independently. Exchanging their low bits supplies the physical flags.
private theorem aged_code (x y : Nat) (hx : x<512) (hy : y<512) :
    ageCode x (y.testBit 8) = setLow (aged x) (aged y) := by
  have lo (u : Nat) : aged u % 2 = 1-u/256 := by
    unfold aged
    rw [Nat.add_comm, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt (by omega)]
  have hi (u : Nat) : aged u / 2 = u%256 := by
    unfold aged
    rw [Nat.add_comm, Nat.add_mul_div_left _ _ (by decide), Nat.div_eq_of_lt (by omega), zero_add]
  unfold ageCode setLow
  rw [lo,hi,show 512 = 2*256 by decide,Nat.mul_mod_mul_left]
  congr 1
  rw [Nat.testBit_eq_decide_div_mod_eq]
  change (if decide (y/256%2=1) then 0 else 1) = _
  have hy' : y/256 < 2 := by omega
  rw [Nat.mod_eq_of_lt hy']
  split <;> rename_i h <;> simp only [decide_eq_true_eq] at h <;> omega

open Classical in
theorem exact_basis (s : OMA.P_oeis_a259776.Frontier 8) :
    stepLin (layout 9) (single (frontierCode s)) =
      ∑ m : OMA.P_oeis_a259776.Moves (OMA.P_oeis_a259776.compulsory s),
        single (frontierCode (OMA.P_oeis_a259776.applyMove _ m)) := by
  apply sparseBasis_sound
  simp only [sparseBasisCheck,frontier_roundtrip]
  apply List.isPerm_iff.mpr
  let x := slotCode s.val.1
  let y := slotCode s.val.2
  have hx : x<512 := slotCode_lt _
  have hy : y<512 := slotCode_lt _
  rw [stepPoints_small,smallStepPoints,←fastPoints_eq]
  change (gatherPoints smallMovePoints width9MoveBits
    (gatherPoints smallFlipPoints [0,9] (gatherPoints smallSwapPoints (List.range 17).reverse [x+512*y]))).Perm _
  rw [compulsory_axes x y hx hy]
  unfold fastPoints OMA.P_oeis_a259776.compulsory
  simp only [age_code]
  change _root_.List.Perm _ (targets (ageCode x (y.testBit 8)) (ageCode y (x.testBit 8)))
  rw [aged_code x y hx hy,aged_code y x hy hx]
  exact option_matches _ _ (aged_lt x) (aged_lt y)

end A259782Packed.Axis
namespace A259782Packed

theorem iterate_count (i : Nat) :
    ((advanceSpec^[i] 1 % 8 : ℕ) : ZMod 3) = (OMA.S_oeis_a259782.sequence i : ZMod 3) := by
  have iter (n w : Nat) (hw : Valid 262144 w) :
      advanceSpec^[n] w = powerWord (layout 9) n w := by
    induction n generalizing w with
    | zero => rfl
    | succ n ih =>
        rw [Function.iterate_succ_apply, show advanceSpec w = step (layout 9) w from congrFun advanceSpec_eq w |>.trans (orStep_eq w hw), powerWord]
        exact ih _ (implements_step9 w hw).1
  rw [iter i 1 (valid_single 0 (by decide)), ←card_completion_eq_sequence]
  change decodeWord (powerWord (layout 9) i 1) 0 = _
  rw [powerWord_decode i 1 (valid_single 0 (by decide)), show decodeWord 1 = single (frontierCode (OMA.P_oeis_a259776.empty 8)) from by rw [frontierCode_empty]; exact decode_single 0]
  apply powerWord_counts
  exact Axis.exact_basis
end A259782Packed
theorem OMA.solution : OMA.R_oeis_a259782_R1.H1 :=
  ⟨A259782Upper.upper_integer, A259782Packed.iterate_count⟩
