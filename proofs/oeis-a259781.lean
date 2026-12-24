import OMAStatements.S_oeis_a259781
import Mathlib

-- The general transfer proof below is by harryxo (open-math-agents PR #127108).
-- We specialize it to width eight and certify the Hankel lower bound over F₃.

-- We adapt our width-nine axis factorization to check two 256-element halves
-- in place of the full 65536-label transition table.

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


namespace A259781Upper

open OMA.P_oeis_a259776

open OMA.S_oeis_a259781 (sequence)

theorem distance (a b : Nat) : Int.natAbs ((a : ℤ)-b) = Nat.dist a b := by
  rcases le_total a b with h | h
  · rw [Int.natAbs_natCast_sub_natCast_of_le h,Nat.dist_eq_sub_of_le h]
  · rw [Int.natAbs_natCast_sub_natCast_of_ge h,Nat.dist_eq_sub_of_le_right h]

theorem band_iff (n : Nat) (p : Equiv.Perm (Fin n)) :
    BandOK 7 n p ↔ ∀ i : Fin n, p i ≠ i ∧ Nat.dist (p i).val i.val ≤ 8 := by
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

noncomputable def start : Symmetric 7 := canonical (empty 7)

theorem count_transfer (n : Nat) :
    (sequence n : ℤ) = (transition 7 ^ n) start start := by
  classical
  rw [start,← count_completion,completion_perm_card]
  congr 1
  unfold OMA.S_oeis_a259781.sequence
  exact (Fintype.card_of_subtype _ (by intro p; simp [band_iff])).symm

theorem upper_integer : ∃ c : Fin 6563 → ℤ, c 0 ≠ 0 ∧
    ∀ n : Nat, (sequence (n+6563) : ℤ) =
      ∑ j : Fin 6563, c j * (sequence (n+j.val) : ℤ) := by
  have hd : Fintype.card (Symmetric 7) = 6563 := by rw [card_symmetric]; decide
  have h := matrix_sequence_recurrence (transition 7) (transition_det_ne_zero 7) start start
  rw [hd] at h
  obtain ⟨c,⟨_,hc⟩,hrec⟩ := h
  refine ⟨c,hc,?_⟩
  intro n
  simpa only [←count_transfer] using hrec n

end A259781Upper


namespace A259781Rank

open Polynomial
open scoped BigOperators

def hankel {K : Type*} (d : Nat) (s : Nat → K) : Matrix (Fin d) (Fin d) K :=
  fun i j => s (i.val + j.val)

noncomputable def tabulate {K : Type*} [Semiring K] (d : Nat) (a : Fin d → K) : K[X] :=
  ∑ i : Fin d, monomial i.val (a i)

theorem coeff_tabulate {K : Type*} [Semiring K] {d : Nat} (a : Fin d → K) (n : Nat) :
    (tabulate d a).coeff n = if h : n < d then a ⟨n,h⟩ else 0 := by
  classical
  unfold tabulate
  rw [finsetSum_coeff]
  split
  · rename_i h
    rw [Finset.sum_eq_single (⟨n,h⟩ : Fin d)]
    · simp
    · intro i _ hne
      rw [coeff_monomial, if_neg]
      intro he
      exact hne (Fin.ext (by simpa [eq_comm] using he))
    · simp
  · rename_i h
    apply Finset.sum_eq_zero
    intro i _
    rw [coeff_monomial, if_neg]
    intro he
    have := i.isLt
    omega

theorem degree_tabulate {K : Type*} [Semiring K] {d : Nat} (a : Fin d → K) :
    (tabulate d a).natDegree ≤ d-1 := by
  unfold tabulate
  apply natDegree_sum_le_of_forall_le
  intro i _
  have hi := i.isLt
  exact (natDegree_monomial_le _).trans (by omega)

private theorem mul_rev_coeff {K : Type*} [Field K] {d : Nat}
    (s : K[X]) (v : Fin d → K) (i : Fin d) :
    (s * tabulate d (fun j => v j.rev)).coeff (i.val + (d - 1)) =
      ∑ j : Fin d, s.coeff (i.val + j.val) * v j := by
  unfold tabulate
  rw [Finset.mul_sum, finsetSum_coeff]
  calc
    _ = ∑ j : Fin d, s.coeff (i.val + j.rev.val) * v j.rev := by
      apply Finset.sum_congr rfl
      intro j _
      rw [show i.val + (d - 1) = i.val + j.rev.val + j.val by
            have hj := j.isLt
            simp only [Fin.val_rev]
            omega, coeff_mul_monomial]
    _ = _ := Equiv.sum_comp Fin.revPerm (fun j : Fin d => s.coeff (i.val+j.val) * v j)

theorem hankel_det_ne_zero {K : Type*} [Field K] {d : Nat}
    (hd : 2 ≤ d) (s q u a b : K[X])
    (hq : q.natDegree = d) (hu : u.natDegree < d)
    (htrunc : X ^ (2*d-1) ∣ s*q-u) (hbezout : a*q + b*u = 1) :
    (hankel d s.coeff).det ≠ 0 := by
  classical
  intro hdet
  obtain ⟨v,hv,hker⟩ := Matrix.exists_mulVec_eq_zero_iff.mpr hdet
  let c := tabulate d (fun j => v j.rev)
  let p := tabulate (d-1) (fun j => (s*c).coeff j.val)
  have hsc : X ^ (2*d-1) ∣ s*c-p := by
    rw [X_pow_dvd_iff]
    intro n hn
    rw [coeff_sub]
    dsimp only [p]
    rw [coeff_tabulate]
    split
    · simp
    · rename_i hn'
      let i : Fin d := ⟨n-(d-1),by omega⟩
      rw [sub_zero, show n = i.val + (d-1) by dsimp [i]; omega]
      rw [mul_rev_coeff]
      exact congrFun hker i
  have hqp : q*p = u*c := by
    have hdiv : X ^ (2*d-1) ∣ q*p-u*c := by
      have hsub := dvd_sub (dvd_mul_of_dvd_left htrunc c) (dvd_mul_of_dvd_left hsc q)
      convert hsub using 1 <;> ring
    by_contra hne
    have hl := natDegree_le_of_dvd hdiv (sub_ne_zero.mpr hne)
    rw [natDegree_X_pow] at hl
    have hc : c.natDegree ≤ d-1 := degree_tabulate _
    have hp : p.natDegree ≤ d-2 := by
      have hh := degree_tabulate (d := d-1) (fun j => (s*c).coeff j.val)
      dsimp only [p]
      omega
    have hqp_deg : (q*p).natDegree ≤ 2*d-2 :=
      (natDegree_mul_le_of_le hq.le hp).trans (by omega)
    have hu' : u.natDegree ≤ d-1 := by omega
    have huc_deg : (u*c).natDegree ≤ 2*d-2 :=
      (natDegree_mul_le_of_le hu' hc).trans (by omega)
    have hdeg := natDegree_sub_le_of_le hqp_deg huc_deg
    omega
  have hdc : q ∣ c := by
    refine ⟨a*c+b*p, ?_⟩
    calc
      c = (a*q+b*u)*c := by rw [hbezout,one_mul]
      _ = a*(q*c)+b*(u*c) := by ring
      _ = q*(a*c+b*p) := by rw [← hqp]; ring
  have hc : c = 0 := by
    by_contra hne
    have hl := natDegree_le_of_dvd hdc hne
    rw [hq] at hl
    have hh : c.natDegree ≤ d-1 := degree_tabulate _
    omega
  apply hv
  funext j
  have hzero : c.coeff j.rev.val = 0 := by
    rw [hc, coeff_zero]
  dsimp only [c] at hzero
  rw [coeff_tabulate, dif_pos j.rev.isLt] at hzero
  change v j.rev.rev = 0 at hzero
  simpa only [Fin.rev_rev, Pi.zero_apply] using hzero

end A259781Rank


namespace A259781Minimal

open scoped BigOperators
open Matrix

def hankel {K : Type*} (d : Nat) (a : Nat → K) : Matrix (Fin d) (Fin d) K :=
  fun i j => a (i.val+j.val)

theorem global_of_eventual {K : Type*} [Field K] (a : Nat → K)
    {d : Nat} (hd : 0 < d) (c : Fin d → K) (hc : c ⟨0,hd⟩ ≠ 0)
    (hupper : ∀ n, a (n+d) = ∑ j : Fin d, c j * a (n+j.val))
    {r N : Nat} (b : Fin r → K)
    (hevent : ∀ n, N ≤ n → a (n+r) = ∑ j : Fin r, b j * a (n+j.val)) :
    ∀ n, a (n+r) = ∑ j : Fin r, b j * a (n+j.val) := by
  let w := fun n => a (n+r) - ∑ j : Fin r, b j * a (n+j.val)
  have hrec (n : Nat) : w (n+d) = ∑ i : Fin d, c i * w (n+i.val) := by
    change a (n+d+r) - ∑ j : Fin r, b j * a (n+d+j.val) =
      ∑ i : Fin d, c i * (a (n+i.val+r) - ∑ j : Fin r, b j * a (n+i.val+j.val))
    rw [show n+d+r = (n+r)+d by omega,hupper (n+r)]
    have heq (j : Fin r) :
        a (n+d+j.val) = ∑ i : Fin d, c i * a (n+j.val+i.val) := by
      rw [show n+d+j.val = (n+j.val)+d by omega,hupper (n+j.val)]
    simp only [heq, mul_sub, Finset.sum_sub_distrib, Finset.mul_sum]
    congr 1
    · apply Finset.sum_congr rfl
      intro i _
      rw [show n+r+i.val = n+i.val+r by omega]
    · rw [Finset.sum_comm]
      apply Finset.sum_congr rfl
      intro i _
      apply Finset.sum_congr rfl
      intro j _
      rw [show n+j.val+i.val = n+i.val+j.val by omega]
      ring
  have hzero (t : Nat) : ∀ n, N ≤ n+t → w n = 0 := by
    induction t with
    | zero =>
        intro n h
        exact sub_eq_zero.mpr (hevent n (by simpa using h))
    | succ t ih =>
        intro n hn
        have hout := ih (n+d) (by omega)
        apply (mul_eq_zero.mp ?_).resolve_left hc
        have hs : (∑ i : Fin d, c i * w (n+i.val)) = c ⟨0,hd⟩ * w n := by
          classical
          rw [Finset.sum_eq_single (⟨0,hd⟩ : Fin d)]
          · simp
          · intro i _ hi
            have hpos : 0 < i.val :=
              Nat.pos_of_ne_zero (fun h => hi (Fin.ext h))
            rw [ih (n+i.val) (by omega),mul_zero]
          · simp
        rw [hrec,hs] at hout
        exact hout
  intro n
  exact sub_eq_zero.mp (hzero N n (by omega))

theorem order_ge_of_hankel {K : Type*} [Field K] (a : Nat → K) {d r : Nat}
    (hdet : (hankel d a).det ≠ 0)
    (b : Fin r → K) (hrec : ∀ n, a (n+r) = ∑ j : Fin r, b j * a (n+j.val)) :
    d ≤ r := by
  classical
  by_contra h
  have hr : r < d := by omega
  let z : Fin d := ⟨r,hr⟩
  let castIndex (i : Fin r) : Fin d := ⟨i.val, i.isLt.trans hr⟩
  let v : Fin d → K :=
    (Pi.single z 1 : Fin d → K) - ∑ j : Fin r, (Pi.single (castIndex j) (b j) : Fin d → K)
  have hv : v z = 1 := by
    have hs : (∑ j : Fin r, (Pi.single (castIndex j) (b j) : Fin d → K) z) = 0 := by
      apply Finset.sum_eq_zero
      intro j _
      apply Pi.single_eq_of_ne
      intro he
      have hval := congrArg Fin.val he
      change r = j.val at hval
      have := j.isLt
      omega
    simp [v, Finset.sum_apply, hs]
  have hk : (hankel d a) *ᵥ v = 0 := by
    dsimp only [v]
    rw [Matrix.mulVec_sub, Matrix.mulVec_sum]
    simp only [Matrix.mulVec_single]
    funext i
    simpa only [Pi.sub_apply, Finset.sum_apply, Pi.zero_apply, hankel, z, castIndex,
      sub_eq_zero, Pi.smul_apply, op_smul_eq_mul, Matrix.col, Matrix.transpose_apply,
      mul_one, mul_comm] using hrec i.val
  have hz := Matrix.eq_zero_of_mulVec_eq_zero hdet hk
  rw [hz,Pi.zero_apply] at hv
  exact zero_ne_one hv

theorem det_hankel_rat_of_mod_three (a : Nat → Int) {d : Nat}
    (h : (hankel d (fun n => (a n : ZMod 3))).det ≠ 0) :
    (hankel d (fun n => (a n : ℚ))).det ≠ 0 := by
  intro hq
  have hz : (hankel d a).det = 0 := by
    have hm := RingHom.map_det (Int.castRingHom ℚ) (hankel d a)
    have he : (Int.castRingHom ℚ).mapMatrix (hankel d a) =
        hankel d (fun n => (a n : ℚ)) := rfl
    rw [he, hq] at hm
    change ((hankel d a).det : ℚ) = 0 at hm
    exact_mod_cast hm
  apply h
  have hm := RingHom.map_det (Int.castRingHom (ZMod 3)) (hankel d a)
  have he : (Int.castRingHom (ZMod 3)).mapMatrix (hankel d a) =
      hankel d (fun n => (a n : ZMod 3)) := rfl
  rw [he,hz,map_zero] at hm
  exact hm.symm

end A259781Minimal


namespace A259781Numeric
open Polynomial

-- Decode two-bit digits as coefficients. Evaluation at 262144 computes their
-- convolution without carries throughout the part of each product we need.
noncomputable def decode : Nat → Nat → ℕ[X]
  | 0, _ => 0
  | n+1, w => decode n (w/4) * X + C (w%4)

def spread : Nat → Nat → Nat
  | 0, _ => 0
  | n+1, w => spread n (w/4) * 262144 + w%4

theorem eval_decode (n w : Nat) : (decode n w).eval 262144 = spread n w := by
  induction n generalizing w with
  | zero => simp [decode, spread]
  | succ n ih => simp [decode, spread, ih]

def digit (base w i : Nat) := w / base ^ i % base

theorem digit_succ (b w i : Nat) : digit b w (i+1) = digit b (w/b) i := by
  simp [digit, Nat.div_div_eq_div_mul, pow_succ, Nat.mul_comm]

theorem coeff_decode (n w i : Nat) :
    (decode n w).coeff i = if i < n then digit 4 w i else 0 := by
  induction n generalizing w i with
  | zero => simp [decode]
  | succ n ih =>
    cases i with
    | zero => simp [decode, digit]
    | succ i => simp [decode, coeff_mul_X, ih, digit_succ]

theorem small (n w i : Nat) : (decode n w).coeff i ≤ 3 := by
  rw [coeff_decode]
  split
  · exact Nat.le_of_lt_succ (Nat.mod_lt _ (by decide : 0 < 4))
  · decide

theorem eval_digit (p : ℕ[X]) (i : Nat) (h : ∀ j ≤ i, p.coeff j < 262144) :
    digit 262144 (p.eval 262144) i = p.coeff i := by
  induction i generalizing p
  all_goals
    have h0 := h 0 (Nat.zero_le _)
    have e : p.eval 262144 = p.divX.eval 262144 * 262144 + p.coeff 0 := by
      conv_lhs => rw [← X_mul_divX_add p]
      simp [Nat.mul_comm]
  case zero => simp [e, digit, Nat.mod_eq_of_lt h0]
  case succ i ih =>
    rw [digit_succ, e, Nat.add_comm, Nat.add_mul_div_right _ _ (by decide),
        Nat.div_eq_of_lt h0, Nat.zero_add]
    rw [ih p.divX (fun j hj => by rw [coeff_divX]; exact h (j+1) (by omega)), coeff_divX]

def agrees : Nat → Nat → Nat → Bool
  | 0, _, _ => true
  | n+1, a, b =>
    a%262144%3 == b%262144%3 && agrees n (a/262144) (b/262144)

theorem agrees_spec {n a b : Nat} (h : agrees n a b = true) (i : Nat) (hi : i < n) :
    digit 262144 a i % 3 = digit 262144 b i % 3 := by
  induction n generalizing a b i with
  | zero => omega
  | succ n ih =>
    simp only [agrees, Bool.and_eq_true, beq_iff_eq] at h
    cases i with
    | zero => simpa [digit] using h.1
    | succ i => simpa [digit_succ] using ih h.2 i (by omega)


noncomputable def modPoly (p : ℕ[X]) : (ZMod 3)[X] := p.map (Nat.castRingHom _)

theorem mod_coeff {n : Nat} (p q : ℕ[X])
    (hp : ∀ i < n, p.coeff i < 262144) (hq : ∀ i < n, q.coeff i < 262144)
    (ha : agrees n (p.eval 262144) (q.eval 262144) = true) (i : Nat) (hi : i < n) :
    (modPoly p).coeff i = (modPoly q).coeff i := by
  simp only [modPoly, coeff_map]
  apply (ZMod.natCast_eq_natCast_iff' (p.coeff i) (q.coeff i) 3).2
  have h := agrees_spec ha i hi
  rwa [eval_digit p i (fun j hj => hp j (by omega)),
    eval_digit q i (fun j hj => hq j (by omega))] at h

theorem decode_degree (n w : Nat) : (decode n w).natDegree ≤ n-1 := by
  apply natDegree_le_iff_coeff_eq_zero.mpr
  intro i hi
  rw [coeff_decode, if_neg (by omega)]

end A259781Numeric

def momentCode : Nat := 0x168a9112a808190168595a214a2899688a2a1a9980220559289821048a4859296a982a810691811a105169881a69a484a610619685850125441684099a94160111a61155250a44895965015896524a982042a129a69aa195086905254a1255856850864a98244814010a96a582054888244406688aa920868922aa16a8a595a91986aa2a15896941299225669882291869069aa185aa51681a5a6654a004902846620a40a0998aa446188644856a259a521486009a116215410490a4a585812aa61a9a22210429991561644129282025899a45249a256a6956916542044625961618a8455496610a6a0884a0956246858959a1aa1028a69a04992840466424804299a1a6025041a89825240889a269461622498a9462a048692a5604a69961998129462050086884492558a64a6a8a58592125056aa65124425192965992524a8444a265a156a6451506912482118961108456051042150a1a9122555a89a9914248a589281881990aa4a0891252698641008525551a28a919698151880198a2a0920086480628018680295a08280184a91919286296a2042461a25a24964a89a1028a2865505018206526484608684218652696114268544924a09a0a81599a215a4154a04104504a0682698281598aa4421468a264222a58551219256100425118249988541a8a09a66982190680a1a850600964991229199822915254a120a09a2064a55094099055491514a6a45862aa42686a02a089521a241654840649a8059a482a058018a911aa4a94566894451110969868221a25511a89402a42a0a0951284494991a4189852052226102499186928260069964164126949888495694241a868159a4a6a006245681a4862110656000a56421202286816942a2461652242a61499580a869585a02269aa422045995092a856002186890019a086805a5106aa8a82519802a4042995aa58151a9a064185a05629282851109556101525669800114a2098894a5850a9445029a1199990a90826a10a6001919598948218488502860a80a48141165082601254408545a1a0a50666845a4994066a18869a5a0060668a999620168595a4a2961a944a102890605a458a514426808620a452518516685814498a1128a489681856a96491202960a82118a662a9998914480950905a91a616142260811129894a668aa48a625a4488849055011659419201a189865208859820508909aa0aa9465a029aa09621a101a22898211165a6258454502286089254909602096410488808141a96566540558600612a41502a0446522544a5456202491981265016a89668a68022a52244660866941809064485146a195a68918aa5292216a9822a95290692814611a8a9498056888a8164549021694581a1614960a21815668068481a0225a58940a9a2a82a26a95051520215601a606260a961a0595999a8a9a01a489968415622901a4669040a959284106448a1256944102021a656668408994a428886442651285821641a61a268421861256a28811966a16425958a20840555151a94414292a466a6114992185aa69655185a60288988518159895a8221552069a08959504a844a52a1062289552526248882696886562aa21580a6600452aaa1081569881862848a52209a489802524119211505286581521648500221a8248aa6024801a02a22a8291252990420614560882119886601028829124046459526828264566625826a6aa0519510a455451a165a6150429aa5196228554695581a5666188985228a442916188845152620216945041829a62a441506a94a62120956801240894a8220144a6a1001886922811a91104624000a02086404a548914218206118402984219046491a829a45a141aa6944961590a14a54aa8969929a5684a6156a0906564a456109294a01a901229885168659059556a524a8a9612689aa061418a85a9a26a00045408a405854568964954695855a9659419284a460914225008696928aa66606a164a4098261200190a495665aa0846aa9052698a41a1189668168929065811524482a2925a011064500191a5aa2011005a09692aa6a1a88249246a80a52288429a92480456a64a496186805964a551450529a6180242016811580181881416600606499620a2842446890a219818995161929261122aa21469192195549564855491654011582aa65a8055998504614154958216482055649225066a12442182282a468450111245995224a6881092885055a808a50a91110400640289516001160a64544185885515191129948684215250aaa2688899251a50804902514a888a59a22406562a965054541060962155159189090088a69821222258a8aa1181201964000062821454a8190269222448661a620a9944aa48296581a229551854584914541462a4062861045a468aaa9196a822906545a49202405469968a0940028a9a92685142914662995a29859111204569a29aa849169506888169a498a108440aa90a44994aaa9a4249a41926951811669a6a40a18895a60612a8459a0a048628a6241506844055a128a02154565a662a1520069225a4082662242502806a6150005510205951886694658295655aa585948641a261046501290552812268969599a96aa10186561192a924068a411a6545250206222245422a89102196581a965040085a68022659105045644926118848482016698558048659a09a06196609826040852008584285981994955006221a4a45a80a6461250a5661524198998896616498188444a2811805400044a24899858222044948186a5419a81500854a56162aa52989612a116025049aaa488a6998aa012096104649a0505548a556801128954426669108a4524946aaa648596a084119211642455906a8169955a58464019012429a2495524a84a49151a6a26946664908a20025942aa1a50a0a4595854a1098a2696aa8691261261506552099816182a98a65246199549955150506a60aa512a10015825a952200590544490560a1698246400116696aa4255156a808a491006a50990110a025019559095605594491a854a1904219895540854811aa6aaa808aa400069a1148622a694401068966412a4a64181156a2561295654214496626000040084a5a5a5452066a25599552522405a48a8590984aa28a86a49220900a1880652855115665a0280090154629a6121651a06659a064494441942519451409465296a5a69a105624880aa49955a2125a02154926501a4a8445100206191856a98952455a446129a889aa6a926009290619096498460510548916865544645800488229128251165551628040a0004520a8949964885a8100145196426259225a128428621565a4885825a1451a65604245608a6810121a95850845180a6640a482180a024844629602191801a060268a2a95a2821902665598a02a09056819060905126844119824224490a981200295a9a501459528001910191889680854aa5045696254846262a52012918680a9140a2a4504026a104211a65905262492681105514a92800608200892958119848a115925a121a9955409610540024aa2854615a2889a5449859920912a2a29500455252126559a6a6915892061481a12925644a912889844a6141aa22a550140099980622915a1a09a58451250a5925529519228265996556a09a58292a255489895699950416826a4a60940a5860240a068886a149aa2881628855420264a92a922821524590a98114560928414809941a240658650190a1465222869845655946a115244a08a1018086904861515652212619aa4a50a8a2569a400a4950a5259aa44599059261944441a0a2095195120099980aa1a1a0a44a490192082182816541a8512a2616188525904621486a2926481a144a455150650a158aaa4440459019a0a0056a02456841445646422a190695505240a6a42aa28226849222211a6528809580642a6851548842a40469040252906804a29509429998440940019855262649452a52184a1268198219421404561545504a9265814a1954204280aa8a1294a419118459a25a8a88892820216458a5a28265946a8010a91569520602621419451a2908626508aa28195a112044800a21826148115262405448522905a1a9244a9aaa9a84046aa252a50404402889459a92890415aa5a9069465918292015102200aa689a2084a1058904806a6000801184611121a81264054095996865a960a8929994a195169254126054429009640a4296548a5499a519a859a585401994a05a50126000088658514a92914a8261a024660602251498204446402880a12291aa864a5151828010665401069819a54981926515a484a258a6580a2122a900289a95608961205962512298925944588a6012268a1210888980a869011904681668024458286586108625866952292608a54554856a58911a459a09a602252992225420296055a09a46a05614192a40482081992a090226aa00aa89668812689a49589440542564608a1585685a1661508854259018a086a4a0898190851a6a622166806a68216a0a1a88a061a6a248980112690149aaa80a5191891
def denominatorCode : Nat := 0x961601481a549488a282569851a558858291a6404a529a12896685014846a2612a8421a0120650a01a44492a542a84a8244259150510064850a5aaa08a89858089aa5a9622246aa019a90994866a449a421458490a54109625221900692a95a9616a08440640809011a12015512811946a26598689218aa46144a11a441594645a920aa144260982a952a60589909a09aa16619015565184859124822112285a950aa9465211224a51118909249014526a446106459499865a955541844892011a2a615882914a99495901521528a416645519980a460956a91a1069101a84150101265a6590968181626a558465192a416441949886a092258694aa01a50288024946199861121a58622a96a618261012941a85aa05a40864424680661200815a9a421099501902969455900926261a696211a568961125864a921950a41495285225810102a0045055486a8008519599129656264a41a5912a51440844822220012145254998449929549a205902842841001061a6825a24a5061196a01915a95128a8a4652011099525441a81559560218aa0059158441a992a69644520264906a1852a42948625221949048212081a62685985690a599a5a289644a225425052099651828a4a126505608299606956a021544966005526609648286a4a0496aa20694aa46a16a060995a851566a4a2064411806215466666414a85420498025458865002220a2226120996a80860a49a165288681005928942a14145028a5689548118a45281a0902566a448461299954524098191895924050210128810685aa01251294042a9610415064099646aa49950a659096659596a4901202410aa4142a8564a215494a6096664092416aa846a5126a01666a6682412586056008826699950a10145149950558221a59aa905926046905a164a690a0199a84045040656964aaaa11016a2194a1660542645109155890a2458a8524864445552044886229559a1560062249265264964942a18258995245850409212029446508a6a5402264450686986868129194900886545aa0a299541285a249669a525164a91691802652224104922aa812406429699528126698582a8a9059140498266929482aa8192886a61a2584920559090419a91a846224280552026a2686aa51950049a165a54480119a825a08a0898820a48a88414562005219081a1a24982016945604592a12550888a90408111961a56aa6a9486844888a645641518045980620048a18216011a9666525521540100400051140a55102129665698a4560188a2618295588244561690a252a929a6a296a844155654685482511a4aa59a9829461901a449104008a50510058508808494a8129a62958400198288589858aa885945a9816420984085a886599a11a1a8168490a92a2458816550960a2241412515258150056446241962548216a0545a8646222001840149419690a198150819450064585922820989404aa50a0418598aa258299902250855955a1944459a696a4452a8a884092a1845a49a04a90a282682169a0a5501a420aa0409468a98a155266882529888281a615688621a0a0585196810a861a409816a85a09a4915816554a09a441046a59841a29a2aa6541918a1240142a968455649902985506614652605650414a5144669542244a6019051521528a58852198a9581554566a91956a688940455a8986a2020a5081a960222141285941215a290816956662191aa48510904296900958a002602425544021a6826242222525196011082580a95aa45a426940a00991685000a88100565688214a222aa041900958a8194426a09a94a41544a2855482a8128926a5902522a9451846a9402010659902154950a9891a191aa9624914109211284a24a2112a51a65818a082a9210a45616824a16580552009aa5a944912411a848a422596a495586460628860204a60289669994686561a95a58882882642a950062258440804991a515a8620156015192068989629551412816a9289594552881889590452945415886a066898619821624195822aa28605a2284a55a6a8a58861040649484461212989a1a9a11420866018554910a65002552a98126a681964248640aa5a96a1106956051062281686005484421a11805a61255805604a4614666a06429405988422420295125a14920285100a950442a600a9919a92066084018482a926861a50410440688649280805851a2a6a28116601520969a1a29219168a2aa8a2942a05428854aa062541a14064458a5a862a0a928180910155119
def numeratorCode : Nat := 0x6141a58a49a1011612125495105a9229180428856a116265a565812541aa8269a215492a90245488a8490199418a22a59118168059911a668212a9942294962a0961a6064a19818161994a821610a6258892941146650010199510a1288a026a068a915294a444518908940911a0aa1485558140406204515a52222069241486564886528254022120a85025602658a286942a5a24001095011528a610989194618855a8200a996958805955a5469985926818168152066846086444168140806489021a0441415521561502199a6965a6a95556924a5295251896805862624108088921456981a81906a0488a28804258a54a2569824468988450858902251aa49a56a860616912148a822260a00096a4900495518a01190a8652956406500a922a190285926a96a6569141642a6a960a1510202885014a1981564aa5208a196855549221a9542884a464881a54809591a98906a894a442855811a0120aa648524564a409a16248a1226510aa62100625a025262010509221408898661198121159999461a2542a1548506640990516669a889251a61a05262219a2806825289945120225988259591481142259a1955060a1a82629642844a808820901141aa4818922a22640565960a8a8a951202096a1a12aa92554a26118858904598810a098a59461614a42a241a69519299414a9a0400480459225006248510669904916845662600246a99468101299028a25a459484a11aa6829600520950a94a592016614190146565118a085a8498901a10aa96a62aa0aaa55a9a9996618a8a019a64a25281559a44264964a8015115625a5528209100249590a1102212a2696aa514219aa0a912a9124a461292aa4aa14984a554991422190884569265a5124024a290285120444995a145012a16a69065854084a960a6190a2806202099a114a9598088066244605889112009a9180a410845495aa15948a562590955185824a4a80921414454a101061166a64585a05220808a9646126a450056042609a0160216484a4586a9045464216569a9080465088928684515a6a29510861989a81951aa51a401a9a024a252669866856a9250928281a100964a8292586516945900a80a20a00a8921912068588a8402408250a128125428464a50485685a895091500521049a1025aa21866541695924928409952108a224518265286062a68928a5861604114208981654548a5a524596609992a9850260848161991a4a14a982a612086115951148886a0115094445a2091268691914251416058091019155146450908a09a91922106092259510a2a0810a180209a2aaa08a216252285288421988268285a425a195629219aa8990088142585020890a8880854a50625601a52968a8082160a52a855a2a494844a48a901965a41068a98295a80822980229049681119209128445a61200a49089440620466a08289151288158192010029010202166522801094165618092908a24159062122929a4811440a8011449825002654a9859a4a19a954161a168400455412416aa54898022428812112569a51a104910a804060a82266a420125611a59548a866406a098441a8a49a804022422854962104600a16154aa8a91199068450291228a822069009500221865948110918aaaa9a269448665160484204a816895a4256a02282299626212664609428464a9060225916186a495a699161990490a0a6a259881124098905665164886012649842615aa5552851a1055506168029998200452044aa8062960a04459a229a86042a6504a90040a668508860a68145499502248596a021180558542911464a1645920655584262096121654480844611511a668805a6250946a406998a559402a121a14801882a92694846a152602212265a249a922484190a0059190a469884006460486240285a8a69a18286421018a559988a542096a9485265a568012a86051a6164091489118a224a5a91aa0990069246a5a240422182841050a9000202aaa0418048465068841204a6aa054a80a42262429926964651024a46a512188101550a598120a24a956502aa291215965a2554a4505296a082a451016982405a89556152a9a25156a616189925808a5865a6681026888a9048aa8949a4281a12649898808995696198a95561505a0a626859964020888a1a0a904162666a2a1688999a10a1a241a06542092594a609825656126692a95515a6890442206496994481412006495185064a802008a108596104860598a54a95954085248124694012a64255469
def bezoutDenominatorCode : Nat := 0x281a5558a18181514261a8628282590a05a40859500569150a105292909990285684582141129a6822a516969111216452006a0944185592490805544566a41096154461164a1948126a4009619a06691155a0666055809528090a58506221262126401595618860aa6a9028622626446922588695015488215a994a25511120925022991422549622a085422615488420119841016821454aa45186168424a96a0842a462156924a02a8852652084829242448a516a6a418240925589a20aa6aa48428a60562961949a46140a428a95915985985006824018498a144a940a008421609a21520a080425004255142656a51a0a0928091666a804280a6026aa951119a6085884886981a2122866915a801665845046a21506a58554aa6492424626294408a95499a51566a625840116a44515a45226241520a5895949a991881444415214aa9908924604225245aa21652a26889109860568991250501989606829420509460524882296aa100a91915902589844a061a504859a65490a5414582856455849861208a0500a2986905821106a815608508a1205099a5268552685020495861429a0942804468584590699045a90215a41155460a092a08a0042182814102a5852884a448649a258521268495990641a5144a211881a598802120096a8a2628165626992405a05aa2560488aaa209049899119698510124059695818914142859852604696645a5a6644aaa4506165944001515146106a0148aa26a40524a6446648912896a9960121598542a4245291482192145595646244a0a852201291552612845256560550054108a90824041192250a9089a1a2484962588468144185a8589505299426016458a0214112919219406299168159a688845a866085440a1262929210880a4a49158892a591a990aa21642a629925684a108a956092905564a8806881259116822a629850545452aa268250955a59002825995926a856602a68a048a8945910241481400206055559a002a6922882a2a0a66595aaa494248052682420292a9006554951285a496a68a555286481212a62458482915955899a9445089844569828942569264918862694282509a0516a10a9a6a242a401a511525188a5150996441806210a84a01a920921586811919a5110a16409aa664122aa641a849458a5940241595261a2094698a60606898a44286a461a95a164181528a62a060011219046482281656162aa9465660814a65815009984095a565506559499925495902588aa6558101421a025998a14589889416914849a111a1045800a908915a54122980a61420654145682264a805aa260159289aa66608046111a42a0655596025961625619522511116858500921525645a5098499489849952019aa88215004411888499529a8a9021a1515090145949056010440526016a00695a4a6688505685140991104906495819956029989486a59952514864956640516046a694421a90942185a1a488290415640a6040895565128480665841429a660649924215159195809a4115a8964469a6108591422950945895aa020098a52922a0aa89944196a6542580858a08aa5269486a980096848a18948162a0086048684510046141584a110a514a4a8422248058a9a08150a656614159952251189254024082a1929169894519a9521a28569694464a5250265a45aa01044959864144a62552a5921a04a92121904556146194924181112909968821290259a09201a22181a542142015a9640854a1018858629101482606a920a429a99459854090068214094224221415492616962a852124200468511602285120a2a9442810aa62924641850951228984a16042829a528590421429aa5a600884a919000928582a6626092211254256019912215565662806a056aa8124a968a90aa150490106664629845a04a441a888288a989106894a4a661528282988111961152106689228524008954a409a104568512a16201944405a6965aa6914266a081a425146648a061419869011861129a189092a2a2954a291816950a184819aaa561a6654251454912149a054418861a968815069984aa804518026095a804a2116220a22504890a6a98aa94598096644688a6a6600401598065a146600a12814810a69a941666401144066a4091248a882051426096198a45a2612612902a666924aa654546888949251a014016424a550661909109a24195851690194aa59aaa482252a4851681856a444a08260908a46029592a02aa69a014008aa814241245944a
def bezoutNumeratorCode : Nat := 0x2991119566a548898620052188418816986062124625990992588686511a46059024a02229041604229a14560054158456982160a80894944850a14169450620a25aa9a6281a802a68889500660524494800004489611252946108948a5464955111856262610119a066a09280168aa469896188089a2122669048104058a944596901219544956262106518a406855180809414522480080220224141591660988281994a62220a448499866649828455998a980522816a004204aa4a45420082959454400459092501101228a6086855856990916224541a0a51a28a01855024a1a10919a580999a169aa08089985a618196a298a20900952040615880895404a8649185888292084151aa5a4886626081a422a599a2825124096426699a55984024a0a6a4aaa611a08522121448a5245112226554aaa9845251105aaa11528a6909a501162862104964a00124255019294a8a5982148466164852980595125aa4920616562001969220455a981654128a5189aa659a24981a29498084690a1a08896400a08602949a2452482559a619a1996608065108105115a8825168a9a01622a5a06a452a59a06545649814aa46901059a14a40584a58195a594028048480596886628282a8981421a0a20959098288a54a4a00a8044a416499518841561498a8609952896444019000558926921a86022048496a46199406296011482542a4501920085016a49954a62229051514051580a5668149490514184689681895aa845084484a608a029960a991265541a291208506848a29055281604985090145a6844660992a450a05a62240a04252892910a681615a5a85660050412a62546a4218205a1144684822a64508a664056196a04405824a2498451185a8a908440aa485680a218414a55a946989a08604528a1482569841944595296621aa0a999480886905926215884120aa0618a016810845115110811504a19896a484aa125841a0a828296021254265a60a26595a41982a02501aa0969042a10268104041042402a99916956a40829940099a64454161651256460526a041a2525484115904555586105521982a40151841449a625956885aa2451966604499aaaa41296061599a0286255504a90615529222222252188549816550228192188405268042491100606012aa0a48804a68654266a62118555a58aa91486a852646a991a849a20184150166521a042195864224914a690480999a662a298190816565295008929992604569815616819aa2a812908699422050469940250222a4962551584898aa805a46505aa94a451590641466526998aa98aa648a65159458584a046a195151612a6989a9206a9aa9516242091169a2482a281a2084888254a11298451085192296466044100516691a61940a652a224896a814085528895692460610045845aa096a800695459024a626895594848494480005444249111655a40661988044420942899a120610a4459686890a402aa1908411a16122a40180a951060105482aa22961599621606858684926692250280a986264928251622019996294126aa510614206954410140a909a169460aa62155592505020290024199259696a8655950085054a0860942805a2a15a44508958a1260629060525112166969169555a8621582461012225452924091819958452465299a01565a240608a4498054602549850866a6a2a480816415520861606591980206820a090065aa09a84a18560819892aa99658a24056988650a56558a190294aa98a682a0992419a9621916a94511aaa9a66006a448009a52642405094149158140a4522901a060180906a25880658896811459a0954aa988818699248800191499a699926a69025a091969266860201a588a5254681606a45952260a0624595856a642a2400081984aa5a991582069a501848a02809a8455421a9554061a825089488112112954a41a480051819891066896a09261289440241490846241916112045698296959a615a598668026a511202681412881190a929459005041626544a196689059a80a95085689804a60019410551554802a5116969541a492256219509416546848148499a68229095a88a416200a2a15a465a85865aaa644695966a1200112126954298000968019289405665926062411a104626965552906a62052952561652444aa2a09480292995150a40424058a9a4614896404455a45a0629a65a889a4a1420166145682946a81202164026450a56a56a98a89148521a9224441846555a40a94aa991569680a5a

namespace A259781Numeric
open Polynomial

set_option maxRecDepth 100000 in
theorem concrete_agrees :
    agrees 13125 (spread 13126 momentCode * spread 6564 denominatorCode) (spread 6548 numeratorCode) = true ∧
    agrees 13126 (spread 6547 bezoutDenominatorCode * spread 6564 denominatorCode +
      spread 6563 bezoutNumeratorCode * spread 6548 numeratorCode) 1 = true := by decide +kernel



private theorem conv_bound (p q : ℕ[X]) (hp : ∀ i, p.coeff i ≤ 3) (hq : ∀ i, q.coeff i ≤ 3)
    (i : Nat) : (p*q).coeff i ≤ (i+1)*9 := by
  rw [coeff_mul]
  calc
    _ ≤ ∑ _x ∈ Finset.HasAntidiagonal.antidiagonal i, 9 := by
      exact Finset.sum_le_sum fun x _ => Nat.mul_le_mul (hp x.1) (hq x.2)
    _ = _ := by simp

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem rank_of_polys (d : Nat) (hd : 2 ≤ d) (cap : 2*d ≤ 13126) (S Q U A B : ℕ[X])
    (hs : ∀ i, S.coeff i ≤ 3) (hq : ∀ i, Q.coeff i ≤ 3) (hu : ∀ i, U.coeff i ≤ 3)
    (ha : ∀ i, A.coeff i ≤ 3) (hb : ∀ i, B.coeff i ≤ 3)
    (degQ : Q.natDegree ≤ d) (top : Q.coeff d = 2)
    (degU : U.natDegree < d) (leftDeg : A.natDegree + Q.natDegree < 2*d) (rightDeg : B.natDegree + U.natDegree < 2*d)
    (pade : agrees (2*d-1) ((S*Q).eval 262144) (U.eval 262144) = true)
    (bez : agrees (2*d) ((A*Q+B*U).eval 262144) 1 = true) :
    (A259781Rank.hankel d (modPoly S).coeff).det ≠ 0 := by
  refine A259781Rank.hankel_det_ne_zero (K:=ZMod 3) (d:=d) hd (modPoly S) (modPoly Q)
    (modPoly U) (modPoly A) (modPoly B) ?_ ?_ ?_ ?_
  · apply Nat.le_antisymm (natDegree_map_le.trans degQ)
    apply le_natDegree_of_ne_zero
    change ((Q.map (Nat.castRingHom (ZMod 3))).coeff d) ≠ 0
    rw [coeff_map, top]
    decide
  · exact natDegree_map_le.trans_lt degU
  · rw [X_pow_dvd_iff]
    intro i hi
    rw [coeff_sub, sub_eq_zero]
    have hp (j : Nat) (hj : j < 2*d-1) : (S*Q).coeff j < 262144 :=
      (conv_bound S Q hs hq j).trans_lt (by omega)
    have eqn := mod_coeff (S*Q) U hp (fun j _ => (hu j).trans_lt (by decide)) pade i hi
    simpa only [modPoly, Polynomial.map_mul] using eqn
  · let L := A*Q+B*U
    have bound (j : Nat) (hj : j < 2*d) : L.coeff j < 262144 := by
      dsimp only [L]
      rw [coeff_add]
      have h := Nat.add_le_add (conv_bound A Q ha hq j) (conv_bound B U hb hu j)
      omega
    have deg : L.natDegree < 2*d :=
      (natDegree_add_le _ _).trans_lt (max_lt
        (natDegree_mul_le.trans_lt leftDeg)
        (natDegree_mul_le.trans_lt rightDeg))
    have hL : modPoly L = modPoly 1 := by
      ext i
      by_cases hi : i < 2*d
      · apply mod_coeff (n:=2*d) L 1 bound _ _ i hi
        · intro j _
          rw [coeff_one]
          split <;> decide
        · rw [eval_one]
          exact bez
      · simp only [modPoly, coeff_map, coeff_eq_zero_of_natDegree_lt (deg.trans_le (Nat.le_of_not_gt hi)),
          coeff_one, if_neg (show i ≠ 0 by omega), map_zero]
    simpa only [L,modPoly,Polynomial.map_add,Polynomial.map_mul,Polynomial.map_one] using hL

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem rank_of_words (s q u a b : Nat) (top : digit 4 q 6563 = 2)
    (pade : agrees 13125 (spread 13126 s * spread 6564 q) (spread 6548 u) = true)
    (bez : agrees 13126 (spread 6547 a * spread 6564 q + spread 6563 b * spread 6548 u) 1 = true) :
    (A259781Rank.hankel 6563 (modPoly (decode 13126 s)).coeff).det ≠ 0 := by
  refine rank_of_polys 6563 (by decide) (by decide) (decode 13126 s) (decode 6564 q) (decode 6548 u) (decode 6547 a) (decode 6563 b)
    (small _ _) (small _ _) (small _ _) (small _ _) (small _ _) (decode_degree _ _) ?_
    ((decode_degree _ _).trans_lt (by decide))
    ((Nat.add_le_add (decode_degree 6547 a) (decode_degree 6564 q)).trans_lt (by decide))
    ((Nat.add_le_add (decode_degree 6563 b) (decode_degree 6548 u)).trans_lt (by decide)) ?_ ?_
  · rw [coeff_decode, if_pos (by decide), top]
  · rw [eval_mul, eval_decode, eval_decode, eval_decode]
    exact pade
  · rw [eval_add, eval_mul, eval_mul, eval_decode, eval_decode, eval_decode, eval_decode]
    exact bez

set_option maxRecDepth 100000 in
theorem certified_rank :
    (A259781Rank.hankel 6563 (modPoly (decode 13126 momentCode)).coeff).det ≠ 0 :=
  rank_of_words momentCode denominatorCode numeratorCode bezoutDenominatorCode bezoutNumeratorCode
    (by decide +kernel) concrete_agrees.1 concrete_agrees.2

end A259781Numeric

namespace A259781Finish
open A259781Numeric Polynomial
open OMA.S_oeis_a259781 (sequence)

theorem from_moments
    (hdata : ∀ i < 13126, ((digit 4 momentCode i : Nat) : ZMod 3) = (sequence i : ZMod 3)) :
    OMA.S_oeis_a259781.HasRecurrence 6563 0 ∧
    ∀ r N, OMA.S_oeis_a259781.HasRecurrence r N → 6563 ≤ r := by
  have hdet : (A259781Minimal.hankel 6563 (fun i => (sequence i : ZMod 3))).det ≠ 0 := by
    have he : A259781Minimal.hankel 6563 (fun i => (sequence i : ZMod 3)) =
        A259781Rank.hankel 6563 (modPoly (decode 13126 momentCode)).coeff := by
      ext i j
      change (sequence (i.val+j.val) : ZMod 3) = _
      have hij : i.val+j.val < 13126 := by have := i.isLt; have := j.isLt; omega
      rw [←hdata _ hij]
      simp only [A259781Rank.hankel, modPoly, coeff_map, coeff_decode, if_pos hij]
      rfl
    rw [he]
    exact certified_rank
  have hrat := A259781Minimal.det_hankel_rat_of_mod_three (fun i => (sequence i : ℤ))
    (d:=6563) (by simpa using hdet)
  obtain ⟨c,hc,recInt⟩ := A259781Upper.upper_integer
  let coeff : Fin 6563 → ℚ := fun j => c j
  have hcq : coeff 0 ≠ 0 := by dsimp only [coeff]; exact_mod_cast hc
  have recQ (n : Nat) : (sequence (n+6563) : ℚ) = ∑ j, coeff j * (sequence (n+j.val) : ℚ) := by
    dsimp only [coeff]
    exact_mod_cast recInt n
  constructor
  · exact ⟨coeff, fun n _ => recQ n⟩
  · intro r N h
    obtain ⟨b,hb⟩ := h
    have hglobal := A259781Minimal.global_of_eventual (fun n => (sequence n : ℚ))
      (d:=6563) (by decide) coeff hcq recQ b hb
    exact A259781Minimal.order_ge_of_hankel _ (by simpa using hrat) b hglobal

end A259781Finish


namespace A259781Packed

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

end A259781Packed

namespace A259781Packed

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

end A259781Packed

namespace A259781Packed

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

end A259781Packed

namespace A259781Packed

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

end A259781Packed

namespace A259781Packed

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
theorem layout8_ok : layoutOK 65536 (layout 8) = true := by decide +kernel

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

theorem implements_step8 : Implements 65536 (step (layout 8)) (stepLin (layout 8)) :=
  implements_layout 8 layout8_ok

end A259781Packed

namespace A259781Packed

open OMA.P_oeis_a259776

def slots (mask : Nat) : Finset (Slot 7) :=
  Finset.univ.filter (fun i => mask.testBit i.val)

def slotCode (s : Finset (Slot 7)) : Nat :=
  s.fold (· ||| ·) 0 (fun j => 1 <<< j.val)

theorem testBit_slotCode (s : Finset (Slot 7)) (i : Nat) :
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

theorem slotCode_lt (s : Finset (Slot 7)) : slotCode s < 256 := by
  apply Nat.lt_pow_two_of_testBit (n := 8)
  intro i hi
  rw [testBit_slotCode]
  apply decide_eq_false
  rintro ⟨j,_,rfl⟩
  exact Nat.not_le_of_gt j.isLt hi

theorem slots_slotCode (s : Finset (Slot 7)) : slots (slotCode s) = s := by
  ext i
  simp only [slots,Finset.mem_filter,Finset.mem_univ,true_and,testBit_slotCode,
    decide_eq_true_eq]
  constructor
  · rintro ⟨j,hj,hij⟩
    exact (Fin.ext (show j.val=i.val from hij) : j=i) ▸ hj
  · intro h
    exact ⟨i,h,rfl⟩

def frontierCode (s : Frontier 7) : Nat := slotCode s.val.1 + 256 * slotCode s.val.2

def frontierOfCode (i : Nat) : Option (Frontier 7) :=
  let a := slots (i%256)
  let b := slots (i/256)
  if h : a.card = b.card then some ⟨(a,b),h⟩ else none

theorem frontierCode_lt (s : Frontier 7) : frontierCode s < 65536 := by
  have ha := slotCode_lt s.val.1
  have hb := slotCode_lt s.val.2
  unfold frontierCode
  omega

theorem frontier_roundtrip (s : Frontier 7) : frontierOfCode (frontierCode s) = some s := by
  have ha := slotCode_lt s.val.1
  have hm : frontierCode s % 256 = slotCode s.val.1 := by
    rw [frontierCode,Nat.add_mul_mod_self_left,Nat.mod_eq_of_lt ha]
  have hd : frontierCode s / 256 = slotCode s.val.2 := by
    rw [frontierCode,Nat.add_mul_div_left _ _ (by decide),Nat.div_eq_of_lt ha,zero_add]
  simp [frontierOfCode,hm,hd,slots_slotCode,s.prop]

theorem frontierCode_inj : Function.Injective frontierCode := by
  intro s t h
  have he := congrArg frontierOfCode h
  simpa only [frontier_roundtrip, Option.some.injEq] using he

theorem frontierCode_empty : frontierCode (empty 7) = 0 := rfl

def checkPart (s t : Finset (Slot 7)) : Option (Slot 7) → Bool
  | none => true
  | some i => decide (i ≠ 0 ∧ i ∈ s ∧ (0 : Slot 7) ∈ t)

theorem checkPart_iff (s t : Finset (Slot 7)) (r : Option (Slot 7)) :
    checkPart s t r = true ↔ validPart s t r := by
  cases r <;> simp [checkPart,validPart]

def bothChoices (s : Frontier 7) (r : Option (Slot 7) × Option (Slot 7)) : Bool :=
  checkPart s.val.1 s.val.2 r.1 && checkPart s.val.2 s.val.1 r.2

theorem bothChoices_iff (s : Frontier 7) (r : Option (Slot 7) × Option (Slot 7)) :
    bothChoices s r = true ↔
      validPart s.val.1 s.val.2 r.1 ∧ validPart s.val.2 s.val.1 r.2 := by
  simp [bothChoices, checkPart_iff]

def allOptions : List (Option (Slot 7)) := none :: (List.finRange 8).map some

theorem allOptions_mem (x : Option (Slot 7)) : x ∈ allOptions := by
  cases x <;> simp [allOptions,List.mem_finRange]

theorem allOptions_nodup : allOptions.Nodup := by
  simp only [allOptions,List.nodup_cons]
  constructor
  · simp
  · exact (List.nodup_finRange _).map (fun _ _ h => Option.some.inj h)

def tryMove (s : Frontier 7) (q : Option (Slot 7) × Option (Slot 7)) : Option (Moves s) :=
  if h : bothChoices s q = true then some ⟨q,(bothChoices_iff s q).mp h⟩ else none

theorem tryMove_eq (s : Frontier 7) (q : Option (Slot 7) × Option (Slot 7)) (m : Moves s) :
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

def movesList (s : Frontier 7) : List (Moves s) :=
  (allOptions.product allOptions).filterMap (tryMove s)

theorem movesList_mem (s : Frontier 7) (m : Moves s) : m ∈ movesList s := by
  rw [movesList,List.mem_filterMap]
  exact ⟨m.val, List.mem_product.mpr ⟨allOptions_mem _,allOptions_mem _⟩,
    (tryMove_eq _ _ _).mpr rfl⟩

theorem movesList_nodup (s : Frontier 7) : (movesList s).Nodup := by
  unfold movesList
  apply List.Nodup.filterMap _ (allOptions_nodup.product allOptions_nodup)
  intro a b m ha hb
  have ha' := (tryMove_eq s a m).mp (Option.mem_def.mp ha)
  have hb' := (tryMove_eq s b m).mp (Option.mem_def.mp hb)
  exact ha'.trans hb'.symm

open Classical in
theorem movesList_sum {α : Type*} [AddCommMonoid α] (s : Frontier 7) (f : Moves s → α) :
    ((movesList s).map f).sum = ∑ m : Moves s, f m := by
  classical
  have he : (movesList s).toFinset = Finset.univ := by
    ext m
    simp [movesList_mem]
  rw [← he]
  exact (List.sum_toFinset f (movesList_nodup s)).symm

end A259781Packed

namespace A259781Packed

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

theorem valid_single (i : Nat) (hi : i < 65536) : Valid 65536 (singleWord i) := by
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

def rowWord (ones : Nat) (s : Frontier 7) : Nat :=
  let t := compulsory s
  (movesList t).foldl
    (fun acc m => madd ones acc (singleWord (frontierCode (OMA.P_oeis_a259776.applyMove t m)))) 0

open Classical in
theorem rowSum_decode (ones : Nat) (hon : ∀ i, lane ones i = if i < 65536 then 1 else 0)
    (s : Frontier 7) :
    decodeWord (rowWord ones s) =
      ∑ m : Moves (compulsory s), single (frontierCode (OMA.P_oeis_a259776.applyMove _ m)) := by
  let t := compulsory s
  let place : Moves t → Nat := fun m => frontierCode (OMA.P_oeis_a259776.applyMove t m)
  have aux (l : List (Moves t)) (seed : Nat) (hs : Valid 65536 seed) :
      Valid 65536 (l.foldl (fun w m => madd ones w (singleWord (place m))) seed) ∧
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
  let pre := layout 8
  (List.range count).all (fun k => basisCheck pre (first+k))

open Classical in
theorem stepLin_basis_of_checked (s : Frontier 7)
    (h : basisCheck (layout 8) (frontierCode s) = true) :
    stepLin (layout 8) (single (frontierCode s)) =
      ∑ m : Moves (compulsory s), single (frontierCode (OMA.P_oeis_a259776.applyMove _ m)) := by
  simp only [basisCheck,frontier_roundtrip,beq_iff_eq] at h
  have he := (implements_step8 _ (valid_single _ (frontierCode_lt s))).2
  rw [decode_single,h,rowSum_decode _ (lane_layout_ones 8)] at he
  exact he.symm

theorem basisCheck_of_basisRange {first count i : Nat} (h : basisRange first count = true)
    (hl : first ≤ i) (hr : i < first+count) :
    basisCheck (layout 8) i = true := by
  have hk : i-first ∈ List.range count := List.mem_range.mpr (by omega)
  have hi := List.all_eq_true.mp h (i-first) hk
  simpa only [Nat.add_sub_of_le hl] using hi

end A259781Packed

namespace A259781Packed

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

def actualPoints (s : Frontier 7) : List Nat :=
  let t := compulsory s
  (movesList t).map (fun m => frontierCode (OMA.P_oeis_a259776.applyMove t m))

def sparseBasisCheck (pre : Layout) (i : Nat) : Bool :=
  match frontierOfCode i with
  | none => true
  | some s => (stepPoints pre i).isPerm (actualPoints s)

def sparseBasisRange (first count : Nat) : Bool :=
  let pre := layout 8
  (List.range count).all (fun k => sparseBasisCheck pre (first+k))

open Classical in
theorem sparseBasis_sound (s : Frontier 7)
    (h : sparseBasisCheck (layout 8) (frontierCode s) = true) :
    stepLin (layout 8) (single (frontierCode s)) =
      ∑ m : Moves (compulsory s), single (frontierCode (OMA.P_oeis_a259776.applyMove _ m)) := by
  simp only [sparseBasisCheck, frontier_roundtrip] at h
  have perm :
      (stepPoints (layout 8) (frontierCode s)).Perm (actualPoints s) :=
    List.isPerm_iff.mp h
  rw [stepLin_points, show pointSum (stepPoints (layout 8) (frontierCode s)) =
      pointSum (actualPoints s) from (perm.map single).sum_eq]
  simp only [pointSum,actualPoints,List.map_map,Function.comp_def,movesList_sum]

theorem sparseBasis_from_range {first count i : Nat}
    (h : sparseBasisRange first count = true) (hl : first ≤ i) (hr : i < first + count) :
    sparseBasisCheck (layout 8) i = true := by
  have hk : i-first ∈ List.range count := List.mem_range.mpr (by omega)
  simpa only [Nat.add_sub_of_le hl] using List.all_eq_true.mp h (i-first) hk

end A259781Packed

namespace A259781Packed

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

theorem read_momentsWord (n i w : Nat) (hi : i < n) (hw : Valid 65536 w) :
    radixMoment (momentsWord (layout 8) n w) i =
      lane (powerWord (layout 8) i w) 0 := by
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
          exact ih n _ (by omega) (implements_step8 w hw).1

theorem powerWord_decode (i w : Nat) (hw : Valid 65536 w) :
    decodeWord (powerWord (layout 8) i w) = ((stepLin (layout 8)) ^ i) (decodeWord w) := by
  induction i generalizing w with
  | zero => simp [powerWord]
  | succ i ih =>
      obtain ⟨hv,he⟩ := implements_step8 w hw
      rw [powerWord,ih _ hv,he,pow_succ]
      rfl

theorem completion_step (s : Frontier 7) (n : Nat) :
    Fintype.card (Completion s (n+1)) =
      ∑ m : Moves (compulsory s), Fintype.card (Completion (OMA.P_oeis_a259776.applyMove _ m) n) := by
  rw [Fintype.card_congr (completionEquiv s), Fintype.card_sigma]
  exact Fintype.sum_equiv (picksEquiv s) _ _ (fun _ => rfl)

theorem powerWord_counts
    (h : ∀ s : Frontier 7, stepLin (layout 8) (single (frontierCode s)) =
      ∑ m : Moves (compulsory s), single (frontierCode (OMA.P_oeis_a259776.applyMove _ m)))
    (n : Nat) (s : Frontier 7) :
    ((stepLin (layout 8)) ^ n) (single (frontierCode s)) 0 =
      (Fintype.card (Completion s n) : Field3) := by
  induction n generalizing s with
  | zero =>
      rw [completion_zero,pow_zero]
      by_cases hs : s=empty 7
      · simp [hs,single,frontierCode_empty]
      · have hh : frontierCode s ≠ 0 :=
          fun he => hs (frontierCode_inj (he.trans frontierCode_empty.symm))
        simp [hs,single,Ne.symm hh]
  | succ n ih =>
      rw [pow_succ,completion_step]
      change ((stepLin (layout 8)) ^ n) (stepLin (layout 8) (single (frontierCode s))) 0 = _
      rw [h s,map_sum,Nat.cast_sum]
      simp only [Finset.sum_apply]
      exact Finset.sum_congr rfl (fun m _ => ih _)

theorem numerical_moments_count
    (h : ∀ s : Frontier 7, stepLin (layout 8) (single (frontierCode s)) =
      ∑ m : Moves (compulsory s), single (frontierCode (OMA.P_oeis_a259776.applyMove _ m)))
    (n i : Nat) (hi : i < n) :
    (radixMoment (moments 8 n) i : Field3) =
      (Fintype.card (Completion (empty 7) i) : Field3) := by
  have hw : Valid 65536 1 := valid_single 0 (by decide)
  have hc : decodeWord 1 = single (frontierCode (empty 7)) := by
    rw [frontierCode_empty]
    exact decode_single 0
  change (radixMoment (loop (layout 8) n 1 0 1) i : Field3) = _
  rw [loop_spec,one_mul,zero_add,read_momentsWord n i 1 hi hw]
  change decodeWord (powerWord (layout 8) i 1) 0 = _
  rw [powerWord_decode i 1 hw,hc,powerWord_counts h]

theorem card_completion_eq_sequence (n : Nat) :
    Fintype.card (Completion (empty 7) n) = OMA.S_oeis_a259781.sequence n := by
  have he := (count_completion (empty 7) n).trans (A259781Upper.count_transfer n).symm
  exact_mod_cast he

end A259781Packed

namespace A259781Packed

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

end A259781Packed
namespace A259781Packed

def smallSwapPoints (bit label : Nat) : List Nat :=
  let ok := decide (label < 65536)
  let lo := label.testBit bit
  let hi := label.testBit (bit+1)
  let shift := 1 <<< bit
  (if ok && (lo == hi) then [label] else []) ++
  (if ok && lo && !hi then [label+shift] else []) ++
  (if ok && hi && !lo && decide (shift ≤ label) then [label-shift] else [])

def smallFlipPoints (bit label : Nat) : List Nat :=
  let ok := decide (label < 65536)
  let enabled := label.testBit bit
  let shift := 1 <<< bit
  (if ok && !enabled then [label+shift] else []) ++
  (if ok && enabled && decide (shift ≤ label) then [label-shift] else [])

def smallMovePoints (bits : Nat × Nat) (label : Nat) : List Nat :=
  let shift := (1 <<< bits.1)+(1 <<< bits.2)
  label :: (if decide (label < 65536) && label.testBit bits.1 && label.testBit bits.2 &&
      decide (shift ≤ label) then [label-shift] else [])

def width8MoveBits : List (Nat × Nat) :=
  (List.range 7).map (fun i => (i+1,8)) ++ (List.range 7).map (fun i => (9+i,0))

def smallStepPoints (label : Nat) : List Nat :=
  gatherPoints smallMovePoints width8MoveBits
    (gatherPoints smallFlipPoints [0,8]
      (gatherPoints smallSwapPoints (List.range 15).reverse [label]))

def smallBasisCheck (label : Nat) : Bool :=
  match frontierOfCode label with
  | none => true
  | some s => (smallStepPoints label).isPerm (actualPoints s)

def smallBasisRange (first count : Nat) : Bool :=
  (List.range count).all (fun k => smallBasisCheck (first+k))

end A259781Packed
namespace A259781Packed

private theorem lane_full8 (label : Nat) :
    lane (fullMask 8) label = if label < 65536 then 7 else 0 :=
  lane_mask _ _

private theorem lane_addr8 (bit label : Nat) (hb : bit < 16) :
    lane (addressMask 8 bit) label =
      if label < 65536 ∧ label.testBit bit = true then 7 else 0 :=
  lane_addressMask 8 bit label hb

def swapEntry8 (i : Nat) : SwapEntry :=
  let full := fullMask 8
  let low := addressMask 8 i
  let high := addressMask 8 (i+1)
  (full ^^^ (low ^^^ high), low &&& (full ^^^ high),
    high &&& (full ^^^ low), 1 <<< i)

def flipEntry8 (i : Nat) : FlipEntry :=
  (fullMask 8 ^^^ addressMask 8 i, addressMask 8 i, 1 <<< i)

def moveEntry8 (ij : Nat × Nat) : MoveEntry :=
  (addressMask 8 ij.1 &&& addressMask 8 ij.2, (1 <<< ij.1)+(1 <<< ij.2))

theorem swapPoints_small (bit label : Nat) (hb : bit < 15) :
    swapPoints (swapEntry8 bit) label = smallSwapPoints bit label := by
  have h₀ : bit < 16 := by omega
  have h₁ : bit+1 < 16 := by omega
  simp only [swapPoints,swapEntry8,cutPoints,leftPoints,rightPoints,smallSwapPoints,
    lane_and,lane_xor,lane_full8,lane_addr8 bit label h₀,lane_addr8 (bit+1) label h₁]
  by_cases h : label < 65536 <;> cases a : label.testBit bit <;>
    cases b : label.testBit (bit+1) <;> simp [h,a,b]

theorem flipPoints_small (bit label : Nat) (hb : bit < 16) :
    flipPoints (flipEntry8 bit) label = smallFlipPoints bit label := by
  simp only [flipPoints,flipEntry8,leftPoints,rightPoints,smallFlipPoints,
    lane_xor,lane_full8,lane_addr8 bit label hb]
  by_cases h : label < 65536 <;> cases a : label.testBit bit <;> simp [h,a]

theorem movePoints_small (bits : Nat × Nat) (label : Nat)
    (h₀ : bits.1 < 16) (h₁ : bits.2 < 16) :
    movePoints (moveEntry8 bits) label = smallMovePoints bits label := by
  simp only [movePoints,moveEntry8,rightPoints,smallMovePoints,lane_and,
    lane_addr8 bits.1 label h₀,lane_addr8 bits.2 label h₁]
  by_cases h : label < 65536 <;> cases a : label.testBit bits.1 <;>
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

private theorem moveBits_bounded (p : Nat × Nat) (hp : p ∈ width8MoveBits) :
    p.1 < 16 ∧ p.2 < 16 := by
  rcases List.mem_append.mp hp with h|h <;>
    obtain ⟨i,hi,rfl⟩ := List.mem_map.mp h <;>
    have hh := List.mem_range.mp hi <;> simp <;> omega

private theorem moveEntries_layout : (layout 8).moves = width8MoveBits.map moveEntry8 := by
  simp only [layout,width8MoveBits,List.map_append,List.map_map,Function.comp_def,moveEntry8]
  congr 2
  funext i
  have he : 8+i+1 = 9+i := by omega
  simp only [he]

theorem stepPoints_small (label : Nat) : stepPoints (layout 8) label = smallStepPoints label := by
  have hs : (layout 8).swaps = ((List.range 15).reverse).map swapEntry8 := rfl
  have hf : (layout 8).flips = [0,8].map flipEntry8 := rfl
  rw [stepPoints,smallStepPoints,hs,hf,moveEntries_layout]
  rw [gatherPoints_map_eq swapEntry8 swapPoints smallSwapPoints _ _ (fun bit hb i =>
    swapPoints_small bit i (List.mem_range.mp (List.mem_reverse.mp hb)))]
  rw [gatherPoints_map_eq flipEntry8 flipPoints smallFlipPoints _ _ (fun bit hb i =>
    flipPoints_small bit i (by simp at hb; omega))]
  exact gatherPoints_map_eq moveEntry8 movePoints smallMovePoints _ _ (fun p hp i =>
    movePoints_small p i (moveBits_bounded p hp).1 (moveBits_bounded p hp).2)

end A259781Packed
namespace A259781Packed

def setLow (a b : Nat) := 2*(a/2) + b%2
def joinHalves (a b : Nat) := 256*setLow b a + setLow a b

theorem setLow_bit (a b j : Nat) : (setLow a b).testBit j =
    if j=0 then b.testBit 0 else a.testBit j := by
  unfold setLow
  rw [show 2 = 2^1 by decide, Nat.testBit_two_pow_mul_add _ (Nat.mod_lt _ (by decide))]
  cases j with
  | zero => simp [Nat.testBit_mod_two_pow]
  | succ j => simp [Nat.testBit_div_two]

theorem joinBit (a b j : Nat) (ha : a<256) :
    (joinHalves a b).testBit j = if j<8 then
      (if j=0 then b.testBit 0 else a.testBit j) else
      (if j-8=0 then a.testBit 0 else b.testBit (j-8)) := by
  have h : setLow a b < 2^8 := by unfold setLow; omega
  unfold joinHalves
  rw [show 256=2^8 by decide, Nat.testBit_two_pow_mul_add _ h, setLow_bit,setLow_bit]

def halfMove (j a : Nat) := a :: (if a.testBit j && a.testBit 0 then [a-(2^j+1)] else [])

theorem rowStep1 (a b : Nat) (ha : a < 256) (hb : b < 256) :
    smallMovePoints (1,8) (joinHalves a b) =
      (halfMove 1 a).map (fun z => joinHalves z b) := by
  have hsize : joinHalves a b < 65536 := by unfold joinHalves setLow; omega
  simp only [smallMovePoints,halfMove,joinBit a b _ ha, decide_eq_true hsize,
    Nat.reduceLT,Nat.reduceEqDiff,Nat.reduceSub, if_true,if_false,Bool.true_and,
    List.map_cons,Nat.one_shiftLeft,Nat.reducePow,Nat.reduceAdd]
  by_cases h : a.testBit 1 && a.testBit 0
  · simp only [Bool.and_eq_true] at h
    obtain ⟨hj,hz⟩ := h
    have hs := Nat.ge_two_pow_of_testBit hj
    have hz' : a%2=1 := Nat.mod_two_eq_one_iff_testBit_zero.mpr hz
    have hg : 258 ≤ joinHalves a b := by unfold joinHalves setLow; omega
    have he : joinHalves a b - 258 = joinHalves (a-3) b := by
      unfold joinHalves setLow; omega
    simp [hj,hz,hg,he]
  · simp only [Bool.eq_false_iff.mpr h, Bool.false_and, Bool.false_eq_true, if_false,List.map_nil]

theorem rowStep2 (a b : Nat) (ha : a < 256) (hb : b < 256) :
    smallMovePoints (2,8) (joinHalves a b) =
      (halfMove 2 a).map (fun z => joinHalves z b) := by
  have hsize : joinHalves a b < 65536 := by unfold joinHalves setLow; omega
  simp only [smallMovePoints,halfMove,joinBit a b _ ha, decide_eq_true hsize,
    Nat.reduceLT,Nat.reduceEqDiff,Nat.reduceSub, if_true,if_false,Bool.true_and,
    List.map_cons,Nat.one_shiftLeft,Nat.reducePow,Nat.reduceAdd]
  by_cases h : a.testBit 2 && a.testBit 0
  · simp only [Bool.and_eq_true] at h
    obtain ⟨hj,hz⟩ := h
    have hs := Nat.ge_two_pow_of_testBit hj
    have hz' : a%2=1 := Nat.mod_two_eq_one_iff_testBit_zero.mpr hz
    have hg : 260 ≤ joinHalves a b := by unfold joinHalves setLow; omega
    have he : joinHalves a b - 260 = joinHalves (a-5) b := by
      unfold joinHalves setLow; omega
    simp [hj,hz,hg,he]
  · simp only [Bool.eq_false_iff.mpr h, Bool.false_and, Bool.false_eq_true, if_false,List.map_nil]

theorem rowStep3 (a b : Nat) (ha : a < 256) (hb : b < 256) :
    smallMovePoints (3,8) (joinHalves a b) =
      (halfMove 3 a).map (fun z => joinHalves z b) := by
  have hsize : joinHalves a b < 65536 := by unfold joinHalves setLow; omega
  simp only [smallMovePoints,halfMove,joinBit a b _ ha, decide_eq_true hsize,
    Nat.reduceLT,Nat.reduceEqDiff,Nat.reduceSub, if_true,if_false,Bool.true_and,
    List.map_cons,Nat.one_shiftLeft,Nat.reducePow,Nat.reduceAdd]
  by_cases h : a.testBit 3 && a.testBit 0
  · simp only [Bool.and_eq_true] at h
    obtain ⟨hj,hz⟩ := h
    have hs := Nat.ge_two_pow_of_testBit hj
    have hz' : a%2=1 := Nat.mod_two_eq_one_iff_testBit_zero.mpr hz
    have hg : 264 ≤ joinHalves a b := by unfold joinHalves setLow; omega
    have he : joinHalves a b - 264 = joinHalves (a-9) b := by
      unfold joinHalves setLow; omega
    simp [hj,hz,hg,he]
  · simp only [Bool.eq_false_iff.mpr h, Bool.false_and, Bool.false_eq_true, if_false,List.map_nil]

theorem rowStep4 (a b : Nat) (ha : a < 256) (hb : b < 256) :
    smallMovePoints (4,8) (joinHalves a b) =
      (halfMove 4 a).map (fun z => joinHalves z b) := by
  have hsize : joinHalves a b < 65536 := by unfold joinHalves setLow; omega
  simp only [smallMovePoints,halfMove,joinBit a b _ ha, decide_eq_true hsize,
    Nat.reduceLT,Nat.reduceEqDiff,Nat.reduceSub, if_true,if_false,Bool.true_and,
    List.map_cons,Nat.one_shiftLeft,Nat.reducePow,Nat.reduceAdd]
  by_cases h : a.testBit 4 && a.testBit 0
  · simp only [Bool.and_eq_true] at h
    obtain ⟨hj,hz⟩ := h
    have hs := Nat.ge_two_pow_of_testBit hj
    have hz' : a%2=1 := Nat.mod_two_eq_one_iff_testBit_zero.mpr hz
    have hg : 272 ≤ joinHalves a b := by unfold joinHalves setLow; omega
    have he : joinHalves a b - 272 = joinHalves (a-17) b := by
      unfold joinHalves setLow; omega
    simp [hj,hz,hg,he]
  · simp only [Bool.eq_false_iff.mpr h, Bool.false_and, Bool.false_eq_true, if_false,List.map_nil]

theorem rowStep5 (a b : Nat) (ha : a < 256) (hb : b < 256) :
    smallMovePoints (5,8) (joinHalves a b) =
      (halfMove 5 a).map (fun z => joinHalves z b) := by
  have hsize : joinHalves a b < 65536 := by unfold joinHalves setLow; omega
  simp only [smallMovePoints,halfMove,joinBit a b _ ha, decide_eq_true hsize,
    Nat.reduceLT,Nat.reduceEqDiff,Nat.reduceSub, if_true,if_false,Bool.true_and,
    List.map_cons,Nat.one_shiftLeft,Nat.reducePow,Nat.reduceAdd]
  by_cases h : a.testBit 5 && a.testBit 0
  · simp only [Bool.and_eq_true] at h
    obtain ⟨hj,hz⟩ := h
    have hs := Nat.ge_two_pow_of_testBit hj
    have hz' : a%2=1 := Nat.mod_two_eq_one_iff_testBit_zero.mpr hz
    have hg : 288 ≤ joinHalves a b := by unfold joinHalves setLow; omega
    have he : joinHalves a b - 288 = joinHalves (a-33) b := by
      unfold joinHalves setLow; omega
    simp [hj,hz,hg,he]
  · simp only [Bool.eq_false_iff.mpr h, Bool.false_and, Bool.false_eq_true, if_false,List.map_nil]

theorem rowStep6 (a b : Nat) (ha : a < 256) (hb : b < 256) :
    smallMovePoints (6,8) (joinHalves a b) =
      (halfMove 6 a).map (fun z => joinHalves z b) := by
  have hsize : joinHalves a b < 65536 := by unfold joinHalves setLow; omega
  simp only [smallMovePoints,halfMove,joinBit a b _ ha, decide_eq_true hsize,
    Nat.reduceLT,Nat.reduceEqDiff,Nat.reduceSub, if_true,if_false,Bool.true_and,
    List.map_cons,Nat.one_shiftLeft,Nat.reducePow,Nat.reduceAdd]
  by_cases h : a.testBit 6 && a.testBit 0
  · simp only [Bool.and_eq_true] at h
    obtain ⟨hj,hz⟩ := h
    have hs := Nat.ge_two_pow_of_testBit hj
    have hz' : a%2=1 := Nat.mod_two_eq_one_iff_testBit_zero.mpr hz
    have hg : 320 ≤ joinHalves a b := by unfold joinHalves setLow; omega
    have he : joinHalves a b - 320 = joinHalves (a-65) b := by
      unfold joinHalves setLow; omega
    simp [hj,hz,hg,he]
  · simp only [Bool.eq_false_iff.mpr h, Bool.false_and, Bool.false_eq_true, if_false,List.map_nil]

theorem rowStep7 (a b : Nat) (ha : a < 256) (hb : b < 256) :
    smallMovePoints (7,8) (joinHalves a b) =
      (halfMove 7 a).map (fun z => joinHalves z b) := by
  have hsize : joinHalves a b < 65536 := by unfold joinHalves setLow; omega
  simp only [smallMovePoints,halfMove,joinBit a b _ ha, decide_eq_true hsize,
    Nat.reduceLT,Nat.reduceEqDiff,Nat.reduceSub, if_true,if_false,Bool.true_and,
    List.map_cons,Nat.one_shiftLeft,Nat.reducePow,Nat.reduceAdd]
  by_cases h : a.testBit 7 && a.testBit 0
  · simp only [Bool.and_eq_true] at h
    obtain ⟨hj,hz⟩ := h
    have hs := Nat.ge_two_pow_of_testBit hj
    have hz' : a%2=1 := Nat.mod_two_eq_one_iff_testBit_zero.mpr hz
    have hg : 384 ≤ joinHalves a b := by unfold joinHalves setLow; omega
    have he : joinHalves a b - 384 = joinHalves (a-129) b := by
      unfold joinHalves setLow; omega
    simp [hj,hz,hg,he]
  · simp only [Bool.eq_false_iff.mpr h, Bool.false_and, Bool.false_eq_true, if_false,List.map_nil]

theorem colStep1 (a b : Nat) (ha : a < 256) (hb : b < 256) :
    smallMovePoints (9,0) (joinHalves a b) =
      (halfMove 1 b).map (fun z => joinHalves a z) := by
  have hsize : joinHalves a b < 65536 := by unfold joinHalves setLow; omega
  simp only [smallMovePoints,halfMove,joinBit a b _ ha, decide_eq_true hsize,
    Nat.reduceLT,Nat.reduceEqDiff,Nat.reduceSub, if_true,if_false,Bool.true_and,
    List.map_cons,Nat.one_shiftLeft,Nat.reducePow,Nat.reduceAdd]
  by_cases h : b.testBit 1 && b.testBit 0
  · simp only [Bool.and_eq_true] at h
    obtain ⟨hj,hz⟩ := h
    have hs := Nat.ge_two_pow_of_testBit hj
    have hz' : b%2=1 := Nat.mod_two_eq_one_iff_testBit_zero.mpr hz
    have hg : 513 ≤ joinHalves a b := by unfold joinHalves setLow; omega
    have he : joinHalves a b - 513 = joinHalves a (b-3) := by
      unfold joinHalves setLow; omega
    simp [hj,hz,hg,he]
  · simp only [Bool.eq_false_iff.mpr h, Bool.false_and, Bool.false_eq_true, if_false,List.map_nil]

theorem colStep2 (a b : Nat) (ha : a < 256) (hb : b < 256) :
    smallMovePoints (10,0) (joinHalves a b) =
      (halfMove 2 b).map (fun z => joinHalves a z) := by
  have hsize : joinHalves a b < 65536 := by unfold joinHalves setLow; omega
  simp only [smallMovePoints,halfMove,joinBit a b _ ha, decide_eq_true hsize,
    Nat.reduceLT,Nat.reduceEqDiff,Nat.reduceSub, if_true,if_false,Bool.true_and,
    List.map_cons,Nat.one_shiftLeft,Nat.reducePow,Nat.reduceAdd]
  by_cases h : b.testBit 2 && b.testBit 0
  · simp only [Bool.and_eq_true] at h
    obtain ⟨hj,hz⟩ := h
    have hs := Nat.ge_two_pow_of_testBit hj
    have hz' : b%2=1 := Nat.mod_two_eq_one_iff_testBit_zero.mpr hz
    have hg : 1025 ≤ joinHalves a b := by unfold joinHalves setLow; omega
    have he : joinHalves a b - 1025 = joinHalves a (b-5) := by
      unfold joinHalves setLow; omega
    simp [hj,hz,hg,he]
  · simp only [Bool.eq_false_iff.mpr h, Bool.false_and, Bool.false_eq_true, if_false,List.map_nil]

theorem colStep3 (a b : Nat) (ha : a < 256) (hb : b < 256) :
    smallMovePoints (11,0) (joinHalves a b) =
      (halfMove 3 b).map (fun z => joinHalves a z) := by
  have hsize : joinHalves a b < 65536 := by unfold joinHalves setLow; omega
  simp only [smallMovePoints,halfMove,joinBit a b _ ha, decide_eq_true hsize,
    Nat.reduceLT,Nat.reduceEqDiff,Nat.reduceSub, if_true,if_false,Bool.true_and,
    List.map_cons,Nat.one_shiftLeft,Nat.reducePow,Nat.reduceAdd]
  by_cases h : b.testBit 3 && b.testBit 0
  · simp only [Bool.and_eq_true] at h
    obtain ⟨hj,hz⟩ := h
    have hs := Nat.ge_two_pow_of_testBit hj
    have hz' : b%2=1 := Nat.mod_two_eq_one_iff_testBit_zero.mpr hz
    have hg : 2049 ≤ joinHalves a b := by unfold joinHalves setLow; omega
    have he : joinHalves a b - 2049 = joinHalves a (b-9) := by
      unfold joinHalves setLow; omega
    simp [hj,hz,hg,he]
  · simp only [Bool.eq_false_iff.mpr h, Bool.false_and, Bool.false_eq_true, if_false,List.map_nil]

theorem colStep4 (a b : Nat) (ha : a < 256) (hb : b < 256) :
    smallMovePoints (12,0) (joinHalves a b) =
      (halfMove 4 b).map (fun z => joinHalves a z) := by
  have hsize : joinHalves a b < 65536 := by unfold joinHalves setLow; omega
  simp only [smallMovePoints,halfMove,joinBit a b _ ha, decide_eq_true hsize,
    Nat.reduceLT,Nat.reduceEqDiff,Nat.reduceSub, if_true,if_false,Bool.true_and,
    List.map_cons,Nat.one_shiftLeft,Nat.reducePow,Nat.reduceAdd]
  by_cases h : b.testBit 4 && b.testBit 0
  · simp only [Bool.and_eq_true] at h
    obtain ⟨hj,hz⟩ := h
    have hs := Nat.ge_two_pow_of_testBit hj
    have hz' : b%2=1 := Nat.mod_two_eq_one_iff_testBit_zero.mpr hz
    have hg : 4097 ≤ joinHalves a b := by unfold joinHalves setLow; omega
    have he : joinHalves a b - 4097 = joinHalves a (b-17) := by
      unfold joinHalves setLow; omega
    simp [hj,hz,hg,he]
  · simp only [Bool.eq_false_iff.mpr h, Bool.false_and, Bool.false_eq_true, if_false,List.map_nil]

theorem colStep5 (a b : Nat) (ha : a < 256) (hb : b < 256) :
    smallMovePoints (13,0) (joinHalves a b) =
      (halfMove 5 b).map (fun z => joinHalves a z) := by
  have hsize : joinHalves a b < 65536 := by unfold joinHalves setLow; omega
  simp only [smallMovePoints,halfMove,joinBit a b _ ha, decide_eq_true hsize,
    Nat.reduceLT,Nat.reduceEqDiff,Nat.reduceSub, if_true,if_false,Bool.true_and,
    List.map_cons,Nat.one_shiftLeft,Nat.reducePow,Nat.reduceAdd]
  by_cases h : b.testBit 5 && b.testBit 0
  · simp only [Bool.and_eq_true] at h
    obtain ⟨hj,hz⟩ := h
    have hs := Nat.ge_two_pow_of_testBit hj
    have hz' : b%2=1 := Nat.mod_two_eq_one_iff_testBit_zero.mpr hz
    have hg : 8193 ≤ joinHalves a b := by unfold joinHalves setLow; omega
    have he : joinHalves a b - 8193 = joinHalves a (b-33) := by
      unfold joinHalves setLow; omega
    simp [hj,hz,hg,he]
  · simp only [Bool.eq_false_iff.mpr h, Bool.false_and, Bool.false_eq_true, if_false,List.map_nil]

theorem colStep6 (a b : Nat) (ha : a < 256) (hb : b < 256) :
    smallMovePoints (14,0) (joinHalves a b) =
      (halfMove 6 b).map (fun z => joinHalves a z) := by
  have hsize : joinHalves a b < 65536 := by unfold joinHalves setLow; omega
  simp only [smallMovePoints,halfMove,joinBit a b _ ha, decide_eq_true hsize,
    Nat.reduceLT,Nat.reduceEqDiff,Nat.reduceSub, if_true,if_false,Bool.true_and,
    List.map_cons,Nat.one_shiftLeft,Nat.reducePow,Nat.reduceAdd]
  by_cases h : b.testBit 6 && b.testBit 0
  · simp only [Bool.and_eq_true] at h
    obtain ⟨hj,hz⟩ := h
    have hs := Nat.ge_two_pow_of_testBit hj
    have hz' : b%2=1 := Nat.mod_two_eq_one_iff_testBit_zero.mpr hz
    have hg : 16385 ≤ joinHalves a b := by unfold joinHalves setLow; omega
    have he : joinHalves a b - 16385 = joinHalves a (b-65) := by
      unfold joinHalves setLow; omega
    simp [hj,hz,hg,he]
  · simp only [Bool.eq_false_iff.mpr h, Bool.false_and, Bool.false_eq_true, if_false,List.map_nil]

theorem colStep7 (a b : Nat) (ha : a < 256) (hb : b < 256) :
    smallMovePoints (15,0) (joinHalves a b) =
      (halfMove 7 b).map (fun z => joinHalves a z) := by
  have hsize : joinHalves a b < 65536 := by unfold joinHalves setLow; omega
  simp only [smallMovePoints,halfMove,joinBit a b _ ha, decide_eq_true hsize,
    Nat.reduceLT,Nat.reduceEqDiff,Nat.reduceSub, if_true,if_false,Bool.true_and,
    List.map_cons,Nat.one_shiftLeft,Nat.reducePow,Nat.reduceAdd]
  by_cases h : b.testBit 7 && b.testBit 0
  · simp only [Bool.and_eq_true] at h
    obtain ⟨hj,hz⟩ := h
    have hs := Nat.ge_two_pow_of_testBit hj
    have hz' : b%2=1 := Nat.mod_two_eq_one_iff_testBit_zero.mpr hz
    have hg : 32769 ≤ joinHalves a b := by unfold joinHalves setLow; omega
    have he : joinHalves a b - 32769 = joinHalves a (b-129) := by
      unfold joinHalves setLow; omega
    simp [hj,hz,hg,he]
  · simp only [Bool.eq_false_iff.mpr h, Bool.false_and, Bool.false_eq_true, if_false,List.map_nil]

end A259781Packed
namespace A259781Packed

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
end A259781Packed
namespace A259781Packed

def axisKeys := (List.range 7).map (· + 1)
def axisOut (a : Nat) := gatherPoints halfMove axisKeys [a]

theorem half_keep (j a : Nat) (ha : a<256) : ∀ y ∈ halfMove j a, y<256 := by
  have hs : a-(2^j+1)<256 := (Nat.sub_le _ _).trans_lt ha
  unfold halfMove
  split <;> simp [ha,hs]

theorem gather_keeps {α : Type*} (p : α → Nat → List Nat) (xs : List Nat) (ks : List α)
    (hx : ∀ x ∈ xs, x<256) (hp : ∀ k x, x<256 → ∀ y ∈ p k x, y<256) :
    ∀ y ∈ gatherPoints p ks xs, y<256 := by
  induction ks generalizing xs with
  | nil => exact hx
  | cons k ks ih =>
    apply ih
    intro y hy
    obtain ⟨x,hx',hy'⟩ := List.mem_flatMap.mp hy
    exact hp k x (hx _ hx') _ hy'

theorem keys_bounds {j : Nat} (h : j ∈ axisKeys) : 1 ≤ j ∧ j ≤ 7 := by
  obtain ⟨x,hx,rfl⟩ := List.mem_map.mp h
  have := List.mem_range.mp hx
  omega

theorem row_gather (a b : Nat) (ha : a<256) (hb : b<256) :
    gatherPoints smallMovePoints (axisKeys.map (fun j => (j,8))) [joinHalves a b] =
      (axisOut a).map (fun z => joinHalves z b) := by
  apply gather_lift (fun j => (j,8)) smallMovePoints halfMove (fun z => joinHalves z b) axisKeys [a] (· < 256)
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
  · intro k _ x hx
    exact half_keep k x hx

theorem col_gather (a b : Nat) (ha : a<256) (hb : b<256) :
    gatherPoints smallMovePoints (axisKeys.map (fun j => (8+j,0))) [joinHalves a b] =
      (axisOut b).map (fun z => joinHalves a z) := by
  apply gather_lift (fun j => (8+j,0)) smallMovePoints halfMove (fun z => joinHalves a z) axisKeys [b] (· < 256)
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
  · intro k _ x hx
    exact half_keep k x hx

theorem optional_product (a b : Nat) (ha : a<256) (hb : b<256) :
    gatherPoints smallMovePoints width8MoveBits [joinHalves a b] =
      (axisOut a).flatMap (fun x => (axisOut b).map (joinHalves x)) := by
  have keys : width8MoveBits = axisKeys.map (fun j => (j,8)) ++ axisKeys.map (fun j => (8+j,0)) := by decide
  rw [keys]
  unfold gatherPoints
  rw [List.foldl_append]
  change gatherPoints _ _ (gatherPoints _ _ [joinHalves a b]) = _
  rw [row_gather a b ha hb, gather_flat, List.flatMap_map]
  apply List.flatMap_congr
  intro x hx
  have hx' : x<256 := gather_keeps halfMove [a] axisKeys (by simpa using ha) half_keep x hx
  exact col_gather x b hx' hb
end A259781Packed
namespace A259781Packed

def rotationStage (j z carry : Nat) := 2^j*(2*(z / 2^j)+carry) + z % 2^j

-- Swap the carry into position j, shifting the original bit at j up by one place.
theorem swap_wire (j lo a carry tail : Nat) (hlo : lo < 2^j) (ha : a<2) (hc : carry<2)
    (hsize : 2^j*(2*(2*tail+carry)+a)+lo < 65536) :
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

theorem rotateAt0 (z c : Nat) (hz : z<32768) (hc : c<2) :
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

theorem rotateAt1 (z c : Nat) (hz : z<32768) (hc : c<2) :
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

theorem rotateAt2 (z c : Nat) (hz : z<32768) (hc : c<2) :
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

theorem rotateAt3 (z c : Nat) (hz : z<32768) (hc : c<2) :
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

theorem rotateAt4 (z c : Nat) (hz : z<32768) (hc : c<2) :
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

theorem rotateAt5 (z c : Nat) (hz : z<32768) (hc : c<2) :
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

theorem rotateAt6 (z c : Nat) (hz : z<32768) (hc : c<2) :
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

theorem rotateAt7 (z c : Nat) (hz : z<32768) (hc : c<2) :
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

theorem rotateAt8 (z c : Nat) (hz : z<32768) (hc : c<2) :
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

theorem rotateAt9 (z c : Nat) (hz : z<32768) (hc : c<2) :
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

theorem rotateAt10 (z c : Nat) (hz : z<32768) (hc : c<2) :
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

theorem rotateAt11 (z c : Nat) (hz : z<32768) (hc : c<2) :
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

theorem rotateAt12 (z c : Nat) (hz : z<32768) (hc : c<2) :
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

theorem rotateAt13 (z c : Nat) (hz : z<32768) (hc : c<2) :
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

theorem rotateAt14 (z c : Nat) (hz : z<32768) (hc : c<2) :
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

end A259781Packed
namespace A259781Packed

private theorem wire_step (j : Nat) (ks : List Nat) (x y : Nat)
    (h : smallSwapPoints j x = [y]) :
    gatherPoints smallSwapPoints (j::ks) [x] = gatherPoints smallSwapPoints ks [y] := by
  change gatherPoints _ _ ([x].flatMap (smallSwapPoints j)) = _
  simp only [List.flatMap_cons,List.flatMap_nil,List.append_nil,h]

theorem rotate_all (z c : Nat) (hz : z<32768) (hc : c<2) :
    gatherPoints smallSwapPoints (List.range 15).reverse [32768*c+z] = [2*z+c] := by
  have init : rotationStage 15 z c = 32768*c+z := by
    unfold rotationStage
    norm_num only [Nat.reducePow]
    rw [Nat.div_eq_of_lt hz, Nat.mod_eq_of_lt hz]
    simp
  rw [←init]
  change gatherPoints smallSwapPoints [14, 13, 12, 11, 10, 9, 8, 7, 6, 5, 4, 3, 2, 1, 0] [rotationStage 15 z c] = _
  calc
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

def aged (x : Nat) := 2*(x%128) + (1-x/128)

theorem aged_lt (x : Nat) : aged x < 256 := by unfold aged; omega

theorem compulsory_axes (x y : Nat) (hx : x<256) (hy : y<256) :
    gatherPoints smallFlipPoints [0,8]
      (gatherPoints smallSwapPoints (List.range 15).reverse [x+256*y]) =
        [joinHalves (aged x) (aged y)] := by
  let z := x+256*(y%128)
  let c := y/128
  have hz : z<32768 := by dsimp [z]; omega
  have hc : c<2 := by dsimp [c]; omega
  have hi : x+256*y = 32768*c+z := by dsimp [z,c]; omega
  rw [hi,rotate_all _ _ hz hc]
  let low := 2*(x%128)+(1-c)
  let high := 2*(y%128)+(x/128)
  have hlo : low < 2^8 := by dsimp [low]; omega
  have hf : smallFlipPoints 0 (2*z+c) = [256*high+low] := by
    have size : 2*z+c<65536 := by omega
    have bit : (2*z+c).testBit 0 = c.testBit 0 :=
      Nat.testBit_two_pow_mul_add (i:=1) z hc 0
    simp only [smallFlipPoints,decide_eq_true size,bit,Bool.true_and,
      Nat.one_shiftLeft,pow_zero]
    have cx : c=0 ∨ c=1 := by omega
    rcases cx with h|h <;> simp [h,low,high,z] <;> omega
  have hf' : smallFlipPoints 8 (256*high+low) = [joinHalves (aged x) (aged y)] := by
    have size : 256*high+low <65536 := by dsimp [high,low]; omega
    have bit : (256*high+low).testBit 8 = (x/128).testBit 0 := by
      rw [show 256=2^8 by decide,Nat.testBit_two_pow_mul_add _ hlo]
      change (2^1*(y%128)+x/128).testBit 0 = _
      exact Nat.testBit_two_pow_mul_add _ (by omega) 0
    simp only [smallFlipPoints,decide_eq_true size,bit,Bool.true_and,
      Nat.one_shiftLeft,Nat.reducePow]
    have cx : x/128=0 ∨ x/128=1 := by omega
    rcases cx with h|h
    · simp [h]; dsimp [joinHalves,setLow,aged,high,low,c]; omega
    · have guard : 256 ≤ 256*high+low := by dsimp [high]; omega
      simp [h,guard]; dsimp [joinHalves,setLow,aged,high,low,c]; omega
  change (([2*z+c].flatMap (smallFlipPoints 0)).flatMap (smallFlipPoints 8)) = _
  simpa only [List.flatMap_cons,List.flatMap_nil,List.append_nil,hf,hf']
end A259781Packed
namespace A259781Packed.Axis

open OMA.P_oeis_a259776

private theorem code_member (s : Finset (Slot 7)) (j : Slot 7) :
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

private theorem erase_code (s : Finset (Slot 7)) (j : Slot 7) :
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

private def removeOption (w : Nat) : Option (Slot 7) → Nat
  | none => w
  | some j => deleteBit w j.val

private def consumed (w : Nat) (r c : Option (Slot 7)) : Nat :=
  let p := removeOption w r
  if c.isSome then deleteBit p 0 else p

private theorem consume_code (s : Finset (Slot 7)) (r c : Option (Slot 7)) :
    slotCode (consume s r c) = consumed (slotCode s) r c := by
  cases r <;> cases c <;> simp [consume,eraseChosen, consumed, removeOption, erase_code]

private def allowed (x y : Nat) : Option (Slot 7) → Bool
  | none => true
  | some i => i.val != 0 && x.testBit i.val && y.testBit 0

private theorem allowed_eq (s t : Finset (Slot 7)) (r : Option (Slot 7)) :
    allowed (slotCode s) (slotCode t) r = checkPart s t r := by
  cases r with
  | none => rfl
  | some j =>
    change (_ && _ && (slotCode t).testBit (0 : Slot 7).val) = _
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
  (rows.product cols).map fun (r,c) => consumed x r c + 256 * consumed y c r

def fastPoints (s : Frontier 7) : List Nat :=
  let t := compulsory s
  targets (slotCode t.val.1) (slotCode t.val.2)

theorem fastPoints_eq (s : Frontier 7) : fastPoints s = actualPoints s := by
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

private def flagSet (b : Bool) : Finset (Slot 7) := if b then {Fin.last 7} else ∅

def ageCode (x : Nat) (b : Bool) : Nat := (2*x)%256 + (if b then 0 else 1)

private def halfOK (a : Nat) : Bool :=
  let s := slots a
  (s.card == a.bitIndices.length) &&
    ([false, true].all fun b => slotCode (compulsoryPart s (flagSet b)) == ageCode a b)

set_option maxRecDepth 4096 in
set_option maxHeartbeats 0 in
private theorem halves_checked : (List.range 256).all halfOK = true := by decide +kernel

private theorem half_results (a : Nat) (ha : a < 256) :
    (slots a).card = a.bitIndices.length ∧
      ∀ b, slotCode (compulsoryPart (slots a) (flagSet b)) = ageCode a b := by
  have h := List.all_eq_true.mp halves_checked a (List.mem_range.mpr ha)
  simp only [halfOK, Bool.and_eq_true, beq_iff_eq, List.all_eq_true] at h
  exact ⟨h.1, fun b => h.2 b (by cases b <;> simp)⟩

private theorem weight_code (s : Finset (Slot 7)) : (slotCode s).bitIndices.length = s.card := by
  simpa only [slots_slotCode] using (half_results _ (slotCode_lt s)).1.symm

theorem age_code (s t : Finset (Slot 7)) :
    slotCode (compulsoryPart s t) = ageCode (slotCode s) ((slotCode t).testBit 7) := by
  have h := (half_results _ (slotCode_lt s)).2 ((slotCode t).testBit 7)
  rw [slots_slotCode] at h
  rw [← h]
  congr 1
  unfold compulsoryPart
  have hf : (slotCode t).testBit 7 = decide (Fin.last 7 ∈ t) := code_member t (Fin.last 7)
  rw [hf]
  by_cases ht : Fin.last 7 ∈ t
  · simp only [ht, decide_true, flagSet, if_true, Finset.mem_singleton_self]
  · simp only [ht, decide_false, flagSet, Bool.false_eq_true, if_false, Finset.notMem_empty]

private def options (a : Nat) := allOptions.filter (allowed a a)
private def output (a : Nat) (r : Option (Slot 7)) := consumed a r r
private def optionFlag (b : Bool) : Option (Slot 7) := if b then some 0 else none

private def lookupOK (a : Nat) : Bool :=
  (axisOut a).isPerm ((options a).map (output a)) &&
    ((options a).all fun r =>
      (output a r % 2 == if r.isSome then 0 else a%2) &&
      ((List.range 2).all fun flag => [false,true].all fun take =>
        consumed (setLow a flag) r (optionFlag take) ==
          setLow (output a r) (if take then 0 else flag)))

set_option maxHeartbeats 0 in
set_option maxRecDepth 20000 in
private theorem lookup_all : (List.range 256).all lookupOK = true := by decide +kernel

private theorem lookup (a : Nat) (ha : a<256) : lookupOK a = true :=
  List.all_eq_true.mp lookup_all a (List.mem_range.mpr ha)

private theorem option_perm (a : Nat) (ha : a<256) :
    (axisOut a).Perm ((options a).map (output a)) := by
  have h := lookup a ha
  simp only [lookupOK,Bool.and_eq_true] at h
  exact List.isPerm_iff.mp h.1

private theorem flag_results (a : Nat) (ha : a<256) (r : Option (Slot 7)) (hr : r ∈ options a) :
    output a r % 2 = (if r.isSome then 0 else a%2) ∧
    ∀ flag < 2, ∀ take : Bool, consumed (setLow a flag) r (optionFlag take) =
      setLow (output a r) (if take then 0 else flag) := by
  have h := lookup a ha
  simp only [lookupOK,Bool.and_eq_true,List.all_eq_true,beq_iff_eq,List.mem_range] at h
  have res := h.2 r hr
  exact ⟨res.1, fun f hf t => res.2 f hf t (by cases t <;> simp)⟩

private theorem join_consumed (a b : Nat) (ha : a<256) (hb : b<256)
    (r c : Option (Slot 7)) (hr : r ∈ options a) (hc : c ∈ options b) :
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

private theorem allowed_join (a b : Nat) (r : Option (Slot 7)) :
    allowed (setLow a b) (setLow b a) r = allowed a a r := by
  cases r with
  | none => rfl
  | some j =>
    have hf : setLow b a % 2 = a % 2 := by unfold setLow; omega
    by_cases hj : j.val=0 <;> simp [allowed,setLow_bit,hj,hf]

theorem option_matches (a b : Nat) (ha : a<256) (hb : b<256) :
    (gatherPoints smallMovePoints width8MoveBits [joinHalves a b]).Perm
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
  change 256*setLow (output b c) (output a r) + setLow (output a r) (output b c) =
    consumed (setLow a b) r c + 256 * consumed (setLow b a) c r
  rw [join_consumed a b ha hb r c hr hc,join_consumed b a hb ha c r hc hr]
  omega

end A259781Packed.Axis
namespace A259781Packed.Axis

-- The two halves age independently. Exchanging their low bits supplies the physical flags.
private theorem aged_code (x y : Nat) (hx : x<256) (hy : y<256) :
    ageCode x (y.testBit 7) = setLow (aged x) (aged y) := by
  have lo (u : Nat) : aged u % 2 = 1-u/128 := by
    unfold aged
    rw [Nat.add_comm, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt (by omega)]
  have hi (u : Nat) : aged u / 2 = u%128 := by
    unfold aged
    rw [Nat.add_comm, Nat.add_mul_div_left _ _ (by decide), Nat.div_eq_of_lt (by omega), zero_add]
  unfold ageCode setLow
  rw [lo,hi,show 256 = 2*128 by decide,Nat.mul_mod_mul_left]
  congr 1
  rw [Nat.testBit_eq_decide_div_mod_eq]
  change (if decide (y/128%2=1) then 0 else 1) = _
  have hy' : y/128 < 2 := by omega
  rw [Nat.mod_eq_of_lt hy']
  split <;> rename_i h <;> simp only [decide_eq_true_eq] at h <;> omega

open Classical in
theorem exact_basis (s : OMA.P_oeis_a259776.Frontier 7) :
    stepLin (layout 8) (single (frontierCode s)) =
      ∑ m : OMA.P_oeis_a259776.Moves (OMA.P_oeis_a259776.compulsory s),
        single (frontierCode (OMA.P_oeis_a259776.applyMove _ m)) := by
  apply sparseBasis_sound
  simp only [sparseBasisCheck,frontier_roundtrip]
  apply List.isPerm_iff.mpr
  let x := slotCode s.val.1
  let y := slotCode s.val.2
  have hx : x<256 := slotCode_lt _
  have hy : y<256 := slotCode_lt _
  rw [stepPoints_small,smallStepPoints,←fastPoints_eq]
  change (gatherPoints smallMovePoints width8MoveBits
    (gatherPoints smallFlipPoints [0,8] (gatherPoints smallSwapPoints (List.range 15).reverse [x+256*y]))).Perm _
  rw [compulsory_axes x y hx hy]
  unfold fastPoints OMA.P_oeis_a259776.compulsory
  simp only [age_code]
  change _root_.List.Perm _ (targets (ageCode x (y.testBit 7)) (ageCode y (x.testBit 7)))
  rw [aged_code x y hx hy,aged_code y x hy hx]
  exact option_matches _ _ (aged_lt x) (aged_lt y)

end A259781Packed.Axis

namespace A259781Packed

def chunkWidth : Nat := 512
def chunkCount : Nat := 26
def checkpointCodes : Array Nat := #[
  0x1,
  0x462891000a81998296965659a045921a0515868429161594a894080416018855aa60218a560a4a66082550a49404550665411212445a4842069818a55452408a9a18156a996a0165a819aaa644558091858665469914a6a44210268669a9201504008a929611a112aa82a68229654609a48a44969582955129858494044a062266222984466a902559658149aa099a065080504244a666008168a15a4a1045259525286625a10a6100aa466510668515100482051904680185940962456a4462a815199224a25651225a0aa6590040a0188a92469482046846604198a69654819a24019210aa206a64115a988a52686069416259a4285216aa9550a84515412295809aa899164551459451989691a6182a0a8a065409260145452a904910890824a8285588582156a44122681485084989160481561068266a228582a864222a64a515a99201610680a640488692129a2a064a44a86414421a254406558690aa46611821422912069a0294848411a5a922261aa904516a6595a918aa26200815581456515955528254204669099126148aa1948a85550160a8984415599414408a516224100a55455a49495464901094a42a4559451480200894554812005211442a10181a551849a00890242a4a05810a29828286405a1061282411811009106612194955a06049560a155100059065618815a859154492880aa12101665555a91a59612828a618484629188154a09886966a59554100205a15a241516509a89596850a8aa286224985649821114a4686269a49858588919168248a518192aaa0082a0440452054845820aa54a0056a254a28496962a400280068a26009185958a00a10116295526822a59a15591860212148025925902586a1816196604218a559a0682242950a159990416096855455629a606040a256a586262118558a402252498690aa6115a5aa159a684190265690101816a0a908884552a6a0a448100aa65a1649aa20019295851984866698654a54896165a51041514a0010969488a85a825140a9001690822084522191a628081869096692184996995068059511185282464404900481a26a561910aa96a1a50a802952a919a6921a590118056a994955504252a59659809566868209a6641459600a066a14125aa99694819aaa6595a4898266449a552a2888a659644258a6a5806858940512a81966654668616a0a212a42a552501496111881864091a5498681828241586a44a8a59988a65952092219429a884a6991108580a926208469248688869658008211822a518858660a55522a458a96aaa016110940985061428924109aaaa06a904669810a590299215689516141a49112aa0052a9422a02505560a961560204a2a200a80aa5419a0148814515049256a4a225488192218a201002611524226a0a698095009aaa919a4594a948618519909562680a88552565a929248429991a65a18848282904a8a215a952686166a99660956012a5106a84449a1a8251a895912a510424a2a1986a45509a621aa50846291a08899aa00064469108a8a80045612a682106951458a8008a955081565945961404902696886420559a0a6a586180942904a482a2956280986a6859960a86a85a1a516028100181915546042665521806562682616201a2415099aaa9a6282620685642a6a05a429968280a61869192891a0a51964069448259854580952529914841a109120400686184204962414648486106990101a6185689a249202a241618128299a105a4886110a5699669a548a0a50a006448859a546a8822a59848a1696981a6a5499158a45656a9060429090a8989168116552a42a8425aa8a15a1251540292015628a288154448918591156624aa96255a06492a598a020615a8054440555a80121a1266909a50146214824a94828986a624458406220a541a51145806291a216504958546608516606594542441096169422541690940865a601020969002899401180948a481465618aa2a840162402920620082181602440a64448669a596000519989529a40000258a94a9098a529469161814554891042899814a25849062294859605a251125864120290aa040815a440828a6a91484a599644a1010450648019605661924402259aa9a4054a695491561892154868615658206146a26a64100894021521a56a94686589a6994188612215120262964921a2681021092908609454a65112a10841a02884a898080a15a46aa055a6284515a6590290861a42084608992150849011489912941586569a4a829a6920,
  0x2a58a691406992415a822142052820862616069250a64492a52a684059a56420141650804912a08a9a81129000008454a040988a9119a8928125685916980662265510a66895604a289050506869455aa2416001415aa21509806125492249496646a61650a929100625805aa84a1a48956659195910a98494050a69241256a8684225610950949996650420688686aa8100560401021608a54a81450a212649a959064492004458084aa6a6a2069108296161205a6499814482856a19201085101198142a086168452862a2119125828a1408a102584811414288194169a456560065a19095920a0028489094a596401498a61926068912458aa8aa48a96a19181691806140a2995108602620095444640081a92516200109811050594a98068649688464046999a12a2a5a55122184590551a056060962664aa0916a4566020911444a92461905a8009546129008451144011686a91806181516a82084591098816a601060516a8200640a4009929118295669642a01a1056422284149188946518114a480664296829000005aa825416a94855a081811206000929800a041541a002892a46145a605191412100891a824294601a2622508885664100814814a185a92964142689194526096451a1545084801455609a2696a105a5104988926924845a410a4a890469580126659866481162026929a6a644a566896a20a4026465651288590569499902294492a0252a95655445196a95918a0022221a0820594118404492a9a45515911022228a558225a0a844a14886101a0589a51605206aa086898151196895204921069a012566522099962691165054249aa8981214226a1a566198a204662164498aa86a0a9680484665069a99544a69248565a81a594909a19a0005a46919482a48416269240828a64419186081a16561094a1a01a06118240a8811a52012aa05188029991040a4188115248818569a296aa50086929618956820100a512284a86a26114a99255545a9281205a4602856a20226461288528a558900012461049aa64220611254a99a2248a5185262451006951296a854912a1906625940865890960569a20aa0081aa5629201592414921844a6924128850a0268481251a989464486a1929965288050864110529448415aa1001a295a255a88262a9094192011a84199042a640801144010810102a190086a924042a1a28980520a14954492a1420016462a24189061240584a01a5aa992669211266098180a198606a255a026194a42a4a89a06882561611128a15a9a940841621045521669a26a581920998882448464a4a1406129401412a1a62048414901a65a4160218191a081960942514402949a410262911a418804821a21445028800949651a668a8126a226811061a9448a8a62900816405660648466aa62001950968128622855a1124415515545549444944400252584295610a654664410884a091a1a85a196862044a5925550292526510029a248255aa8029852a89a86444616818a861681990542a505066a4a420a1a6996102820049aa8196a29a6214049220929946a896a8186051aa198a51182805a26449418892026a0a0a00226015910082581240214545401904415624850a82255851a1586a52899a4a5052aa06485a4220608511a928469491518a4a18208626924852241056686a5581a2a5a294519216261a90499995905912a98a1018408098225a266059894a66949855529844022068145a190456a8012a868889a89526155822609681095411421a6568a4019541800a49a459288249294161902466485a50288404a565225a2048a65484194856504a9445699690a49a52806a16160654468145a12a666a9909904210955146262a55445a24820651a226a66808a45a62140569224001092596945980a520a6a98208912954aa18664544522a69985a4160519649656208250658129696686494a49259966a8a056424020a846562055a949a4452a2a860a1285918a8a66582a9661560498a25420a541a4028499608a852659115a4a5901158064196462444092155166290a249998959586165a6186a69089846a09042a515618009a22666824262114142596919685426694a0854152989a569621945aa225286515655688854a0a1958168a6554968a91a16096a6946590945a21869999465084899a055a0405569985a9916169268928264440a656aaaaa81104950a160a6994585924611a66025a6400a5426415182119a94218840968014526022059a120468a4658402215625a6989a,
  0x122955a42a480a952a80216102a184545aa62040682055900861604898146a84692a0211252501a5a4a8444541a8858124aa26264640921682596a6442291a2905241184918568266615489a4490a5a554059a1a9860152184418641a541544a54262542666689a58628a905145854054a9406955a429991296611625a862a6aa81a84a462849a1a02892a6942066a6465a5891a56844a1040645aa591a9586285862198609a515222641a85512a9169aa82a818949021460914161195050449562586249192a08904a5142115606aa44a5686692688962625511800a1699954124540088144695481461908112a01468a498a1116a6859511260120a1110666882a1a22412965469595a91556542190069948a429445469295288121a28a90aa11214649a85a99802508260a4262891148410088a21a850aa84010a0520a68102152180091902658a62844265906a54aa0508449a2014291226985989261a21260245882615aa5144a596a049288982152245102291591225824a525251a581420865220580a88662124a84595052a4451a66695a49aa1a84459441044600a45965165108a84040494a260681504a58564aa94184061a81459699268904aa4024540211156085955a21924495a62869984154204448259849048a190295299480500206a889160440020544a94428485911525058208901a5916a46a16291840a0828685aa2560406225a640042512a119a950a52251849454a65a0a208284aa8459496944816a949a6555505096911565088995096a50a402944a8996a265a06a0a46802614a694250a1149046214192249916aaaa099648424a598406651aa084498429500580096a69a2a9421a250662a81a04a256895a11881a41002552509012a481aa6555205a8411a1121aa948856a404480a4229485686464a86a4146450422656068194168aa850a69a91285a950096a04594a5611429258502696651584a565a49481988410256008825a0699100a60a020248a1646206856a2224268512a948a6950a61a15510565651a551a865261114608a49a68040165682495568600a09885666181286185014604482006544104482880a1188298262680a689424086a20082844592569a9212090099542524a880a406106049a98515002298a2246195059602685949941902a818148a65892149900506a0950664a69695851024849aa659224225114990890920848656aa8025046596141000510989196694964145048a224920525a9a5088580050416aa286a4a0295a2a519a6212162660100429594558289849a699aa6951508292026186a90826694896a4962654822a2a2869561852256405598192116a699044462612a292a409a6858a84528466866904984a9849a2659019408895698581944412949a592268a9605211858408558681152409a6040a19a4610a966821a12aa25288808162629594501a052644689212968160a825a810559a69120869a1892692089a2042016895660511654a250695a1600981850a2145082184a168129a1558284116548460644495200191104411a99584892884a9a604964428288688468521660a69494691869529500451666595911845094841856689160868299024408aa58801564094406620229a5695159624820511161828469a9621822a44a4295488498a516624aa910809a64182128685411964058454812480558a46410428119a49509215a288a0229251445640898195125a8214086989086958a084491a505609629469118696060481851212611a829a985848895409484a60885222498625584a205416980111294926245096809065210645166a0a419884892056569628169092401901908a06a46228a8a22294461085851261a8824842126454992a2541644861a8401115926a62619a8111549540406895a90086296860902664a90662800a988490a9896aaaa200a016091946a9009a66524a88028008626aa85021665186592499668aa846541666860944058a50824605a84168602a85a29a1861151925484405118a5488828a0022680446462910842949840125482214601a1621689511461a4821aa66424a88525aa21294888a0a69a22066a26922a1888560a9a110652222594950240018a6a24191611942a296a4a6091146aaa6a16194128159a8a84a042664a84266945a561a0981262084260460595944a6a61a04560aa8a6a1129095605019a25a1482484a194a1482486549151241801810a52818666802a966a558882289204214892a96465a,
  0x24498456a485602265515048450a556648a20294a5122a09184609406169a2524a04a419a4440108498a592a586a0104a2a4086a41926295880a5190424564a5a62a04aa49a126a548945608a2868606a5911186005605125a116080a24525809899a1054512529694a94a9629086528564540998052a59a80801280421065212905559805a104190a869806690568860a6a85966a24668690228604854511560498088249100a5664022194524a2458a41a011121461010024104516220241a50a89aaa418219059a45290599499691122146905a01426460426422556608022420128a89046066a15529548894990845042991aa0541a24811a49669a005212a4252848965a9944565aa4658600a89146a2502551281915a099885664865058520586aa5408696921aa489a28425096520605aaaa18a0109466484240a2259058891a84aa192a4015596284926a19145112605495912aa41a12580205589211680691401852a25a1288186650896810199a5215a86299454a212285920158619689616899492096995089a5448a08a148820a4618140a1281849a6a14a6562aa608406181405405a6469a218480a1065a2521a224458266290209a2991892a661642545921506161484091a061980041120212a6160484451841844a19540a266815665a85146585a5185182252482221551884064a92829a8866aa24289924a495141a1a1191401a4a45045125928a5150a894191a8819262169526048282444854952508058a2aa9428864a11a515a95a65108020019524984480492698552514584198841061464986252a8866a0460551651809989699a945256442a8105a80409501880125926455a022906482819588aa9254980512428126858964961890118948525491845998a29968280259826aa910211495596525a2815184801009185a0669892919609591a8a860a125a0968a298208008aa2082425a04460a0a8554a5a0a419098140662046a804494411612219629505859a089211a492988a96592925a0896954188499880520441408840020464146225958a42980448a691442955854521a02195196180449198292810199a850516a252a06a29a855a6822a22804965952265496692a64846229960849810a81114442909515888020120aa186951481018a10009896466a2129a8416a65889420465aaa9aa46154a90511560686a4a6a99208a006621a8a561a28101548a2981852aa81249aaa9592a15118560242642a41a4a6024182a42140998912295848a50066a095958208696684914a16a0508866a45a42026a0585a45a01606649818669494092452005428126aa5aa69150600a2a118169544a28466a69052295869945466a2091988225999969985a14692411151280926066128654a51104080a140646165a6109a2892401a244056205826228026988455526094a0a060aa4669269951496406a924520610a6058665092a2a1965119a8050940a901625502898954aa6416aaa901144906024889090646594084894a2142a698a1164804969a5a958562159a98198a014a801a808a0a04840046a89294068558982501015010884155080414804855411899041a1465a1152a016610224a0a86428210621815184a9826a2a9a522a4a5224490599a5a400aa5a44850a10065a489095a6684aaa5a21516a46858286455256292291052592620a900248554669aa91a4a2a102a40248a651969a0a5689154a8986a16666aa894666a2646a98165404185a2511a6560699aa89259a965856021261084599502615028454818554442a556880022445a484415554810584a45411908619516a4a152001262a2a8928a890929a49859a12a0596464809241561a68a426928a466006880510561a955165026a5291406026925652a2a824501648289a9699208128102a46116260a6525224999529182aa9a2906989209a422404556268a986454a50a58a2812512959961296814694a8a44a1820611598802858650550a211282109482498820211a81946454845496515a65aaa611a6959aa8450165989a5a4244119442a1a124a86040a81986608966025a21226501686164914aa49062120944565a51885402892445a66929494a150a455099654591954a456584a9aa68249a918594948546168419098944098291618a6485a525625a0164068620965802151a018695244224264001418408158968585a55596888a5a51a5452964212aaa82a01500561a04a1242522552a9868511a90252a9142a840129444166900,
  0x16956169a551505a489a148460a294152699041985928498919544610aa80a9a62a092152168249219640a94621656650aa59504a56a88164001485485a8961a00a512668408252865118a542598642688a452692822aa5886442a0aa616a94402881085a5668166a40592aa9905192981a428018955a9422828a60188921a642222601284025a42a5a41262659286999888920926609245491a8a5a41aa80859981699098996a69a542a118a5660198118522498045454248919694585a84414686009265895266a54884a551486a240021516a2a6842254659606249160210844204a12245005544650616656a8111409164415196a61120a8084649921629655a514511956545404001840004649948615420a2468a11916024660918020566222252688995805845509a886954a60165aaa960809559254982088211102161246651a94a54a5a51945524a65214560944452aa8a09500aa81a8a06a925810680a195860460a9144052619828a8a2950964229a8091555902665950024184a041aa186121904261952819891a0a469019a98656680084258621608150116a88565a84400468619022426548a8186484595656262a4188a446a2a554452046264a42095490902968106408a9892a152a4545a189652904051428845858515922860960a68585a01111296a9862088521464692564a215956052298621858421a9492a6596a8462985206a0168056564a6495109451965124261881a9989a4884a505499a69804816a81a581559122410a22002066184658960508a01216a88880169991298a421216901601846005a98a00a10a22256611164880a82456599518595442110142560204826400a849421215aa986512546405006695982aa4264266a2095a9844121aa95880451646045085588894a904516854242141510a4a415994aa15a2a6645a560145991104908156a4a5686a498a146925868495a5221122a0a9a2164109841aa6699a148a2080296802660564a1128aa11a65928521129a1102851504691810696680484a482962959840aa998461920891a92440a8a428666a04aa8150520415a6602010088680966909090a16646996a198408889129819281225000008aaa01206564a612599a058801aaa4a528144a6918245aa0a0a64a4298890019045649688a550a4a24a9591981628085548816a498904808a211081a911aaa590594865a096a424a640514658a02995a46499182824868a505241694954a860a9228592614a51a8695605059112428895a20848a856991866611450aa0a02258108551489995a191625406904648a4a81495606585601824985a0214099040122424a69688204944a909010886a021222a680444a122516205845425496561a81890484499641560841516541115292604284204a44660404682442160086081410160455968022944485a02602524a884582025941659905a16845446aa44a2582629440184801555400284a066a42912015a5280419450881684959a94aa449562541590a854240604958a650898554826a510585546566808a2a4a4814909919195515a8408a8501111182a9506612a01aa94a6621015559181a109245520a268a1269a5a02984a9a20011895a9409808260916816685824a4a5a45069aa690aa5a5158260256601925200664a660925800291a511812694aa5989022809125912a464a68226a258205612641622a84681225a6a5a462a1512524100a04915594000aaaa94a8504854882282084210aa4425655986469045564400811401a859625959920aa85412a8091a945886aa569606281514a02010504940289089622066058890206148525620969598819840a0805098062901081048a580a8a0852166a250855a849824982958205a04014258906909664104a5820102a1865698296120a116882a9a2a266595565505889a966a4a12641a02451546821541a2192989904a248256200846801611944a5402112a96a8a5945609249a045a0a9aa152a411a19565482a2565aa550144101610594555a486992852245a91858689264095a8606442a50500a86969089600a85122259694095a516499a9aa66941800554656096202501aa65a6049a8549aa28689922a96a40862682825a59012221962610895a1a192225596006658a21260599182188a010262585928290a25aa15a268229462252650626084911125401591458a990544265a665822248584040869a020a11810415a42a8695865554081082068551452495845a1a54580505a8,
  0x20991a4202840482a20962806580a015044a4a58a144118a5094496040251a8068642651682804062a62a40a682224446410881a216a95102a60865a22a91500294a116915149a69250a050428886509915818951220108a96a1159561912212561688229515501858aa010692204a945a46a96208449510686a8a9266084a892449a8894a91615966229982069288048519a90228499800855904420a45a9051198119495061a562a1819a4a04aa61a4216916884254162984a809994684a658090505a0a485a61526a05a94865594245494425a8106a15515011a612291a926a942921a8066865a19259a5aa6191551a92594626a6046652919622592660a8aa884109aa44a991512a26986104495a09556a045190125012892a90282a4064619595155a0a50622109a0489980a94969225148285920940486249284511a460492128465529886550015a1a1aa4459892146066819a054460999595068a154682a699414954992aa89482469885a88260261544064986aa09405460685a4625224a00265212051891a04281a060a6484056442a454446a25a92105586891a0942a95229a819144021845a9289594a158a6a192a69180a861a525296406186459101a062099655a5559822210a59122894899080806a411499512a61a8064a84226282665418829052498946840a628840a50984042195a1a4164158a9a91a29a22404250009861a9615215048668564425984519881810a56005a9980a08588460691696195494a942891aa52aa9a5489498458598112042a1a82201156109920582910a5888998295a488aa89a5a1822485a548128144058542195416920052aa29a1022298991a5a6182284641a4904205280a449a242a06a991590856641a045428806514801a92060a940a2255655519156261591a2669298425999996202252409560144206aa60a2600284991a5586506698914915001994459a865164844a612458902445124a8a52268a6298426946489685514588a455a206621580625895556582a20141a1954116064229884068a186a5595a90624965aa506488a9a290a202a89a4452918aa502062484960a44601a081a661665150a056045606520898505482aa4a24444810966660282a91208589095a81089a9869464a11aa9a024646218a4219114980962288948164526654a459a1450816a86811150184298585958418694a94694482144665a96a292664854a15a91004882a16581656a6aa422411499a9281818169459090445951086a1010412211486966146618009809665954189524a02945058464a550004a940a556856a6484a200485a28591410818a45591609418954608aa06442546185699282a512a524626a99048a915a99050058a5a61905065591449a028a6981288904688155205258224990846899424a4a45050aa11661811262604405994484a819112a642a4a5a506562a4a2a84228a0854a542aa0221224a98961a69510248118980212864559452694a44aa15a914661465129408a6a20a096aa25a0a1528626261814599961668912884a864a5994101480946660549824a9a0942aa2a81a561121956196655192981a101081a950166a1aa15656299289208188606958865299884418416159200058242086984659a89a4999466185004049a0829218a1526122691852209a269429268a95662269618494240168124aa5648a52282600609819498964229a294068698645549091408540245a29a80a5128422528a8266282216a488915a985859945419556555445215a910aa05509a9a689141a4610405220659a68a28a9444666159028564155a90a255a54a988a486a96a6084402a1824540986201a2856506a109a50524a8461258a168046690140a5a0a86206a0aa2290185060a918aaaa844516085496a8a582482565861a980095846a1a4268a169a688a682015584905066810048260821916a21aa126254124564802581a60481454248682a215064a451a926a24aa920021281264962182a00281402890418a0241a5a651961144010010a0196989a2640142104a05148918965891455405a20a99a91aa6a21a6626a84415924691951a46490612018090914a204668010a86294a68a240182898621045a601026a19664894a6491289a8a0121011861289216a6a208212884698a8006941455616508549a8958052401aa4aa62602028950251a9651288a15a12921699242689528520119896a8a2a1aa0929a0694214148600101251a401810264110896150096252121,
  0x826098559689662a24401a018a16186a2a88809a814a5a8a2602855584594885622422056a66191292a64a85244994628949651a820294888969194860911a812a116a625521556069964a1654aa215a6168a4452889614a12849442104a2a96655a18a9a0909995009152a82285918a0a9a662a112424a19a28a515815a18084825244854848994a9451629896a6a529554aa5251095a412410068401466920600529992408a15441460215040084685029919a089666285944a06228a1441202812014164814061125102660a408a8a512152044045218514a85901510451940468984245951819a498a092a15948922090121a5a14211259025615185554a090a5611a8812a8210aa00681a41254526912181412aa96116108695aa0025466901214508a492064a2452865a6a6452855252a0092100129919a49981185a59652590a15419a988445688519661546a84a895a1804182a44115a549680914682210551910a681624225060198a5111001941899a6a415a1a166840041828a000869502a884500a5894445a91646a49a82822552268691941181a566152a65aa45662568410815662a6900864200188540092a14a6616a120804246001490a06a280a5a9212615648822628582a4999860599912268111a6210299225128942a929a04a99aa8524481861a8610594a45a48544941aa1599a829aaa54a5811681a084aa1614828a460469a086885848080a291608a6009a948180820669215a8289855142540226a024a509091665a0496a6814150a18a51418601619a012544821291114081825926195a59aa89592a285100469460441a89529444a4a1294950992962a6a4020954a66a4a4058208184062284012851864442a20664282a6a998550a4211a48a511a4981926a2990660a646a945116486185868a8a2951269484555286101469a191516156054588a80a960a495568612698212a8042a18aa1160995624461aa95405868816a284a88489688856088a04850850290a54a494402942a6469118a2056095a812852180856a01a4021595699621a901090a61920689964015505aaa4a95100852806626159aa5a919601a54a90a61240a8a1600840119609a24a218a80681250496065a58055a05a166540aa68459584a094461a86aa0a8912962988a9625664615966585a55554449a6a61a64a2a029aa6556a966094106a050294226a6699060a18a692aa5915861a29a4805928a52a2444926551a0248062658a4a989a15920608856a296652004a05661246564a81800182a868064a58152a80615a25052220666656aaa6aa51428626151a6558684a8021062a8122462156a044298215619a0a64406465965645499a892aa6959505240a9a499644a9098aa1002a01286809908a8228169801665209222a58661245108565095a1120599898894a862a42a984990a0889941085946a54a5981122410a4a8105116082a45a0a9445a915a016a0198169699682452141149a0a2526892a2608a12080892616a622a529588a8619a12a186012412244600288669242009a2142011a0846a652615982894641540189892484aa9a20a6168292986150a88165220829108065186a00aa624202aa5a9a5284a5265592690002681154411194086154244a50140606a6585a558a9966415194124a906a1a015925182049802501681991269a211a8246a146241408624402691680a850222156259500892525119a9058250481845464a052a1954250a989a86884a012624150a0284a011012682a492992696420182469aa95512a98662460a5409662028144a98448216989858a4842a8a091902512851a8a54426098006529849191a2262551555888059542922451019661a910a9945146914410900292a1480295884194646829a5a60289128645a266466145625019124a814558814106585121aaa40a4046491451645a0812a50668640a80582a0a20a0844498499425a899052594150a162484a8a00410650981192642a6196256858a04a44a96091a608155a4500095a60206218a59958a2444a41590020520085154a1559899a690a62066926108a282a45a0a6512200aa94808121100419410214918260452a1a8090126a146421a91521881559560a92099a06a482922a691a099802806946594a284862a5404529a5050a60188244420522a1a20066542989055a501a1194208901621a66292a2a11664161a66686699849418a1a281921015528985406a1645098a16a556998461a9612985a68600250a2a82054291,
  0x864099484210988459a64266106460662905909a11a0a45a0160206061a1a8205a5a44494519582549160a226a9a68181450495146a9429505264480a80442982290192a0569856a26914418a8101a519209545a51a08595881006026180aa6516069a014221021a622050900641486028a128146142988841a552811094a815a90226191598a54a80548092540a08a04892a22218a020699006288a255155951091210a8aa6125a60424521aa64118a22a64899111525616aa22055448545121841a28258596919444494a980611a48564aa42220011822a29480956512549625528826688222412262a42a44a04420091548a0a549aa4220aa52aa026668685409900aa122196408a105601a40905686a2a4089519184401a4841856059a09005a4954a865a9a45448159950a519986549265506162666128964488091422a9864690108025185a1222a456628a1a680a114260066109102129a2a1458214aa128664900aa2aa4549a506988659581054a26412250460499a4129668020a2865086a1895694a514904115a651a21252915180565958682255a02a82144194a0a8aa012a85016a269a8258968441291a8044628055911954104954516a2196aa4450a00924216621016502a5062841a99458514685140661a015068844a848a81165190a948a401a58aa566285699a45225668118848a1014459a198a290066a164295060a61a96806589601010611806910285552aa0959150852a260a68659891896544181540699a281419560a816a4126005925560208946014a8519658641912a2422154a9aa6624252252825a649425a965022298804620544116186169164611201261a05a542962802866441a9904a606216158642aa682295a26a1a505541a44911012026aa00029180505251852a245094062aa5149145419255a18269a105802a104aa202a191a406992668a06868228242629644555959a02010955662924084656189a49a6929611a610441a682a0a1a844259552210126a95122a4969511a2a8542085651992125100699908969a58461461492a9560a40a95841a841a609598115898a81899a2006a62660158a415a15a102a9a64a08526a229699445145468628052966840a4490225a9414656955a40a2a9065566010a996155414a24449648568958582618a696a59a4115a068945a644900066141469aaa41954694a80585892a156a9a648265aa5a95962126a50091462008919994a14820990a0592604610424aa6540081aa21918a21018502568154062249169528559126a009a9605a512446985280a5098aa4154a41822005a6142928252a0666a2a84812282a60146864615990511a5901a6054016aa8895584448541826021515512910aa529911a6195486050541855015209162a9118041996588569881926021089461a122a92095598160842504215229090212502a5884901149506a14192a69921015869861056a0880955a055846442902886425895a2091a022928a1655041a1554109558a0a818a41a46009128059999106161a88191289a261a541262456a594066a18652aa485525541a0625260680aa144120166258195509462621a08a1954a94921448959a915665802056a692212554844604a098558550611646a64898654050082826115522164a9a5209402569a04a46919496885096a54141210659100161a5516a6521a494990091a8146a0691a20502a56980406558056505400102245024619205a4491421992a6411411a091809aa89a655458aa006a469255585624a94456590545a08169a86118a1584a0924119a8a2842421552a658586886894a450a661a94115182a65492205a06a6a0602852a10854514a81a6049aa22a58125a92a181a6256429085612448156406a1428801194a2411984aa22a90429929a19210a894a5989911189018911116289018842aa210529158a5106208125989592484526495192909954455aa189a8994664a4a92148146912015aa59561091285aa24664110600a220a165688446856016866a09a165906880549854065a08562558461498a5a968554a06249950926819224444624802549a0986a59202aa2696828104a429481199442452049959140288265aa89a4194520194202251884116281210988241525966a52092624942961a09229205959821805840a5085a20615a2818a95028488a461688a58669014a9a24110668a492a295058982a6585861081990099012545084088a50a124a151095a5049aa6652019601826600490,
  0x125aa260a4058285262484528296a996a605945996642a01a422518158a4801414425149852aa12659222455a66286981a9a5504a0a180258a151064288a550a64114698221095546656264962965602908969226a110426551088545486886509a2689588822a65a61a400245421922a484821540411995910228096650626a02a408146a5629655805a81964a149519464824040968588059a582804826a429969258464084586540406222486250a00625216a4906491a94846011859a9280218484a182228026565a89280544226919599259119aa0068a116a8984151450242149909a26a1891145285960091589452082aa6066189a64a219264425158148215015955195552508645a16945a491680660998888a92046889488295914188600a011966044662a99a092a22a600905481902450541a68155550885a012650812055810aa926959558505a428829420021524a8280256118614915aaa02661a0424901445884182412665828a910565a9911246298045286451118456516a4824086800a89016656982198aa58549148a0866a020848691105a2982400a4052114922145126a1510811116a85a4aa4249a6a194284a0951a92a1aa60a916a590154288a568a198a424096a880520982624149811516064000a2448042949261189051a2a5089a4026a26000a22a0294a2894114966459a5929186192986051852a89866a66992a8688859881a55022146864281909a8a8464a51550a19886a1a21689824a25241a889819a91555465a04016080996058a482299a6400a204550856a510909a104189555620890a4699906a691422515a955156428198185a201455556aa22414420581666a6a64814948985464899620886a4000641a695500051aa49a01a5816564891a45611a009855916889490508559828420859101924664a05a29a848889a46114801a2961a421aa8125292915690a011461016562881591128a09202194646186a29821598901425899a9082465545509100858851829692046a829065a55620820a91aaa02106a6a410852469a51008989a52088a9a08629a15824151251a8646601892962902411a922924529150685161a82042810420616a4a0aa2654a12202aa209888292a100042916666595a1a9a698a452694a816a622a8048944682062860626a59a2280591a29121182102451888a45a1a85094160a11662a40a66899686298a2905028124156501156568a0821069a14260020511aa0215a515150a45688899615840642481649a88a5aa6896a440286862540208056568988912611250a1a56a4882a5a664aa08106a10620a86018485448a49515a69aa144495a551a451680456a99629591621426829846660940805081168648246455a08656125541848a45a888560168945124099a6a128a9a86620514aa85aa12199840002aaa682505aa66255a6025264a448255059159482002522a08404091219546648080448502228448426a8466661a195a88558060149921240589a926419696a6a080916a4000a406892a2a98a2106495a26a0a98a92686a56815a68244088a52a404210491080154165696a68820a65a226551a9a2849a1862914561424622498495a581065a46014a4816251428920650221624516aa8125951549526206964a212249906416212058115484059a122500815098052514256920a1820982518a840918818612289a5299a4698a1186691461548526a0a51615096606192405228146655015a25184a844a64485292492609a426561468969616a5a2984aa4a6662a124a502a9504146950419a6421510082821094946418004a14a8906916a06294a086206a9005a6095022084090212a5096450a22150a1a28491a106558900884592986268a049689a81a5aaa2654a685608a24808a900445554061a228025905844069499a2245961959456a68855a1528086a60924564a440800a1a0a46026601650541401a2440450a4402859455021092156a45101146898542201566461288a6452505909524285244299a685685206804216490a88062a20608049150042a0426588010a5168092290080200a6a869210942688211a6045a10a840018266955a108902619996891a424a898991161969a96026152a049a0a459526a1269919a0180a8926446061529189a8419998594a8a45008261408a21a2529a859105458200996a9412446a554a50591196890028582691a2412a186662aa89a0a416965545a4a9a209004050515518050a0104551014aa008a60009,
  0x1a8a45016259195059a9026401210411204655aa9581562a552052281140810564844405151121565a82598206590946051154449a589912695815861112a8a9224191919442422a90155122188a150a90918200412164898880655618a85a8a4061924a08150529059a821498212002a9492646842485a590054958609a0282942490a882185945988668696622a64049600614484589a804a896a6502a40a9a6084858110a06a90209166006a948a285828a9689815649468009668a2841264616126a222612545211a169128a8a14a99865a1184091652146a5a5a0198aa02a08511a52228610625221a414148408a55a55952a06a050a589a44086222a2422912288491541562881055652402520a5601855426810826656696050a0aa19218026664821911aa854941810284681a9a5189100804046190290808504808942441412296458805596a08208858196a545509556662109869510a6aa0aa189214202089504246120149a12aa516891166aa48654a6a5260602a8209a1065521669189a184512598a502441465820890a46114108922804212546996125a5602a21208140152025586186568a0812455412a82a2098822428814069219944124211a988a249691664595110225501215222a48611544a6a55984084a5651a91590a99a51a1a4112625918a200a60854196828294051a611429945a444426546199a94259aa9a89888069a4619a0a1412828a50100a0141402456696a49092a8166a9508a6101a4a814208a8924842206096a2064086546689a00822a899601216a20162414889556648a9a102a48a99605221918a4aa26901824a9191556412520098069205205a9252698298405a0a9199660a00051202a16502000169a655a96216960140886a846894a140555a624a9a624604964195010409a1548a086580a014a641690a684169a82849a840420154542282880a612261802689018494a9448818895419a6a28100242a444a61960685106152250586191909288960662828864954054a4a62a5a0a65266129141848129264692296a1a15155516a165652aaa46a25292a1904956114a8509955284616964114044a4885aa190018800a29260129618552818550505aa6901aa9441569294161641585a82a558650296262281054126550524485964a9aa2165985aa2a02254641a854296a5951548169122540a4000aa4aa68a5648205986241509a288481a80596204108429104241404250865a918286580098880811568a05aa6298120aa5196a28a54029929a668516520a92662249409aa28569898898a8410a1186619844598269284a69269a228640441a45916a1242a40264129251419061a082091612146460a8a9242885488a1000a2488006689061692659a086aa202a11662096405211aa208004a6a5544446205a1148aa869452150a1842519421aa952a454914641429808a86111a1100022608aa01568946466614062662aa12a6a252282a2006144a515a91602581a2960a2a96a84a84682992965992044a005994a58a496599a59482599095a9599a208861a8944a9840528020a49a8160842286280192610550404a844955552450a6994a82a4656118a066a809a554642898254a9110a6456855598844a6258640526888584a92929aa9152118a89091a90aa4195aaa21226a4649522192649954041968400486164a8962242a2aaa2146456660889945a964465245994954a5556566466955256850a20a46069002019949a68268954220496122a59001614240414985884500120a52a668a0586662499254589a8094952220221a1491868950258a28412481a18644589a598a2006146a458185982a24002845965a6022a6520a224960608162aa0206698621a861880494919906646140a44600909185598a289a104506105699a1269169911a9a842124a1011529521100568948584a426590608a24651889108954828200804561616065196aa4858881a0816a8455a4a19a580159626692625560aaa080aa12509a19448285440986549129525496815421aaa9a5292a628159928a108a4a02066224a4959a55102aa80469191119a1112009868251402862a6820024199689609594592a500590a6162a84a519644999aaa12985a0221144614108886525011459a5011829626896a116a5568215a9289091689a516481aa65020545882184506195585426a188091259210868a605881a0a62962009216282a2499010049a28504980620a2119a4aa662590a98426948810a895054,
  0x11591590121589089611588251419a9968821880568aa1655906592446a15409498988850291904004495951a8601540629485806504a610206514969aa86808610584aa180684212a24a54024482526666040486651aa8059a6a40468a8aa815529162059565a9500821212660a516504a585a999212005446aa2a866460862549159884895a62a458294852869626491625818a9a644208951995194542aa64aa68a9225892840288560a96584a95aa82920695059a26498589a628122016951a6459951105288220021888208529959254a0591698649922688926a25506265848645568a660a18941226010a6a408228221516995455a55019068906209020a6185016609090020852168184280894808aa100842001a94a2659121062a11868a241a2454586029200501420494918952056a42a26a800960680565118aa81a624416a590108551284a1498841651124a445655812528469221492511421a0480444418299654289829458a622a059811446a614a8a6a9268251866489062064442245518208a6185010105a9620685a0258152a5082611150a6496a8612590a245500841a89905561a2819818904684808068245228a9095526699218858560a49a816a92a018292698aaa6a552a084aa54546812802840602199a54515519a4218820a9550a55665980195466926208a506a2192a90626620211a610288a045456629a511229850200aa98019116921a42a642a94a00046a002a45aa110065148589a9142586a2894a40a29211908660a4250666a48825864016052864060a694414a281952148528a192101850554180648608596a6154a606024506526821269562a04a168184a46811646005a6a105682a099100a46902460441652aa064116a865a9518120550602a4a62a101a92a64941058580a894860052005a54a62944a28986a658a8210a0412091152a0180802a6a05294a298286164266054909586524569a406a2280544444221a498a01a812828a51828042081560912000a12a906481819602065848504a2666480a96154061124009541a69149202656a940a1829525652a12661a1669468982aa9585592418492a94a64968204549695651a4621549500a2a0282a9069024a28628040a45208295a4618048259812005860a5559a26a544a514460042924211912861446080402468802a962a80668169550245645a46854aa662286181160846029a650a2a80194049598142a41a8290980aa844955898a8821208a010028a558aa898611a5a1a8561196a56198a8886a652922946220625891089a2084520424188981482a905065599168185840085611511801061a8a94581a5115929589241098111158406549605a224880201629546a81854625551156212412884250125aa565086624122969016440858886999a4815562a4a5590a910466646181196058464104451a25215902800194162a2999aa6518689992a2544861200181441540148512450452966446155a9882614841004a292a58998115a18065a2605806952104584650264652688618148a612a2145501086452926aa0659a80586865245a100aa49164059512a180a696a510510051820528602a221a5aa94a61a284818850658011410a80219456024811809858810a0a59880885561505691a202229812945489a1595942850526408818406a0564160064282599a1a6924415a0195908800486a06261812068652505a60a2282a65144880aaa199615a849155419a91659096004516660800096112246589509a8989a29526925502aa91a4a6a9a565269a891052a2018660256608856aa22a6a4218aa58a54665968582420a96601881452a9252510046698818094052a82882896a914114641a94a19958855044a8196a52060904062969a4819aa62920a5498244418908504412494821506182996082125425a069012a4195958968048a846aa025a01240a0a62221211065a886148aa442649829289091026a4428a126929040a9a2695802016906a0681118962a9a581606291158580801a15566a62418222969991a0a2695500151a5a499054995052254694510a881a894008066a0aa801924416004145596541400aa658698581108180aa01a9188842599009910151198a85525405246411122014a12011212415194600a564989a480a9612824641105004a858158a506998a0a866555a4884641204592a61059629a928151406a64125029a5a20a4a8612184198419555009801540694050810a89a482058a01452a5851,
  0x6029219a9090a1555064a01521145294a648225a089a2a4892465584946296aa99190a11a4119506590445a5891520099852226a15492a18a5895499a4aa6294144991244568a95502a09181591684512922912a81815496802511542a695229442a80156565228a8529241a8621100689060a895842294991104a4962a5a2450a2166949020888964949920a82882124298a8960961961492845149a5526560004808a469209466a894881485104149808512a859415288582a9441109a61544a01a44660824586a6a16684160aaa092904a448642a95aa182881a22a50494456022640189654a526a06461aaa51452148464982285a0826965042216191965141542491a86489208551059516515468115869909641244a9561126924248625a91611018a1452660086880601a204112852a5196984a5146619192989a1a26a25446029888619480426251558145102aa5209a298858a4280a961548aa62616a1555284996505549229251959245a68808955164a6a5040524aa8626a8a48686062511400059640a01a18550a4a964586644401519aaa2990012146442a6264456a2480805905025200219950860580a58a165410681a9191094661a5654a49162a05a9548a184029a9596082224162a84851812a910918186686a8969862418a9462802544016264595542995912892218a510a9a18a8a858182a15a592809115261a104966522990042a694a692a228a49122a862a2889469a02088265022282261905912891420a2a085a48a18525a9656258658661681452a501a2609112941149a56a85444101a616a2a25951199454559581212562a645406856811a6a2a4a648528821916540060511200210446246565821288a2552510a55421540112a91089595945a8065918a86554246022152050a8a15441668a5858416282018260a5a9408441a1058259a58998a8224664200a2a89585a865a049a0594425155a06811485291908a2869aa46aaa49018a861514a2a84401a541a4899982602661a490aa56a98492a665254089648084254640a221920a8146a8a156a9159512949a66848098685225160462a890a26a0a68080156a286060a4a98a902991aa622262a6958986a45481114062965664540850a00052542948952200622048950a005a226a59aa08055840402600a01214490981200954a90642862409612a642624aa460081a466922450014154118a18a114444289666116969294896225a10825694209221455552a9056840424469165aa0584a405519569198866a5218646aa2185a2491a5a21554094889289a9542aa9a4a86a968029804559948292944544a49658a98606a624a4a9540902602a062804a24468a950a44a804065806aa5029518aa95a04aa640526210a20498048a15410508041052aa10005a50252898042045528526259990892998804080490646410522945162a166481915605294562826699220812089a884529810699564810a56a2a60806a1859106828515862586a18246428aa0610a951569aa02a205896504425416a610588809498a189a4154a29252a4490585490290259619596166a464045509a45064410a449a48a1a02288600199058429a0a8012991a882660a066a9904a08555095aa55896666996a0916915586a49986196428409996a42a41954280048861868561116912aa621462149a2412501a9408509940682688295805092a209148498810519195082095185a9986a44860060a596042a120040a119640a5425894995884561a5198a58558648800568981a802520689945469a212a9a820205646100255109600029109505a099828a22a80a0a8992454552109628662915506026604a0956166259019a08a44aa21a488012868149aa445620482991a125252a01218821a22926906122a81491aa082898a9649994625540a10824566a629166500180a4088a15aa61656656860a62a6566862a5a960912498591a51140881861945846945a5264a21294485554841649062a5961046a158090226516042656988052111881266999880a58569288021862025a114999009880622412662212a96aaaa21101898a546291518882a2559581288245a554964166508a926510062a94a6a16a8625a158a2162a2845208a690a860928a6aa521448058950906265550aaa120024812620881022aa454820aa560219411a421a868146951a84a699a4854a0959894116560a1a0564a5299669628a692a882019858a162a0442a48629119402a6a0556569248150528022,
  0x45a2a926542266414424aa20909105265584a456024910120201a4245858a14925809058808455154a08054541a514948a9614a954691962202020462a24860101959a0aa85410501a6818414209025661a20509a449a14121861919a59441090915a4652484a4a5a2866069291909a11155128252442a58a825256a190568210911840124a56652aa0a6a52224128a21042281919806a98965242196109112442a6010040124186a24a6008158a201900199451054062a950228408996040066829a459421009094421869180a06645046459409442641288959848682999101a8a456521845514a4281669a200a0a255201156aa5a4a59aa86422a605a9a2a529648a461168226a29a052a081a6059a8a096656a0852025a0a164598429288696148088542945860a9952400404a68994991a21511156860a1644990a0a6a410a45812a6a0a1524521018891a10186259a060585569699924120981a61a228a04a022514411a099a4160001048510a2481992a6a0586999566a40014611960a6959246952009206144406a82051020a52850889410085a489921a40040a51286958a262914a96521148a2149122a61600a5469a86896691a80921a512509255689a092185a99289012895629a586120a9a9580a1026802a9915224515162629444864841810045582501116919258416892624aa158a68481642a5540a092151195020442952218a18a54268952545616a01a20219800a96545646286064162256a018914662599a1882011061481a5509621a249806826556a402611a99a90a28a580948890819a9aa54a56a8005a10a6119a90999452811058499a1219500186a44096659a9129564a11468a8a92a0a48108421a40981a044450089816642a1a0062204860aaa08401a92a9616254a4a6a40046061589108541a8a18aa056a600888540651494485590a4a8442916a802215a28658a10646451208649a48950258805885082148a945540295158968219568560586426999964a8650525aa2a1a9509a6991208a1a099569249a1a4816150624886249a006648992a805998941802115992424996a51a98102189922168a298620158861098a9294a96944a925508495829619262610016a86a08886668a59094a56a650261a8661a0206090a4284402aa861900159529414546a90560811111060a566862245a6856916620408582220261595658a41684996049910a142a86958454609a5599011560014806586104149851821980548a9256824089528860129588621a201a8020a2a29a2566452842158406201215412040241000884801895140881126964a5016151252a54a52a5596a282809162a656248648108494048582919024a828060629a99196a2665164220a42088a50a86aa1598a0a21261a0104801650a1842a6891990062aa865852a410601011609485204829205542159150521680994502284024a1829952594a84649849916864528091592428291952058414861a601922069898824058812a402a08822682848092aaa150a8589509891252242a199681118a889aa99a4a9a6a254a898aa906420982816422149049aa6a100a894a929a466860410066554a2098191169426824a2884a6408059616552668182952565291a22222212952a54a42589841024466912804a644651914a961486608a4521099a62a514495840aaa20612aa86a520465240850225144194189812a059920a654040a846182121a5a128566465414458a2120001682a048591a08868845609614410401485101854122a4869905a850416601a54999895a18a80a4901860152651695a96a548a1480aa15689200a285066968119252592a9422a4a005085196642225428019a8516522405a9914541994010482825089564550a45a84500885889904528484214a26414a852445858651968408a05498904608481a890249a10a0281059549289545209480900a02264616902251969255114661691a189008a10244a25902a9a9565aa0626044699a6a5aa0a61899482a1004654a6aa4441598228804950489a05402421819622962011945651059a0210526406496668064a1205928a68a2602444504001564402004001421a086481a8a48480a446589850984551818624526481282a4816446a5010908515a861455a49120a6419a0419555984a5064441186a60080626040908586264185448a2666a5a224586aa45a86266aaa6405610060891489642411195525899546410656506a5aa9a05095a45a155a061a42644826801,
  0x40a202268181a245a80a5a6a0a1284949a229296269688800465a580149a9152591599890092210a55098548542456618242120251100a6024842a540961260a20a8a99aa05544015619145500a029908428829a84a9628a101201612245026064a285121a44989a419519982442496a622a68a2660898059a14490884286068129a2aa205a0405558a58059695222a441504862a66909511a52414682aa21a0405a869a065a02258254559900814644192891a9820261161a005680051644080168a211889142296144999500955029554604802265851a06925a590450488611422a5982a659a8290a966096a698a012a066082a156226452659080464250996045a5510181a6296506264529822aa528594544581999915420690006848aa15605a9a9554a88556259002119401aa86aa01411521656682a148288100051062a9995845965829a4064942612965918a26166a5118051022a28892a58002266110aa911aa251954211862216a26128565a424640462584969a28242102054016928a696a581a16a5148448428020110a041049818a409612264282aa15a005629698444546556116068959551a85954a5a109a8945a1014498911aa49652a519458a4409566010485088666081a2264805520855110465050466451554125806165204a02125aa81006542559196421a16006598114a0a15a5a26146110869aa451001a19485018000096254215a42618926041964266a414262151055a2995815186085a5890861219a409aa2900150a0a6a540082426a1945406664088025a09a19aa91456192a644569219a96682480849604058124498145651909105954292450898a680a2008021046466820a4aa12990169020026960904961519010564a625061a11084250814914919424104a902aa6a2555a510899884a09406a2620290506a142520a6252aaa10656682a9a5565a042462829a12611292a40248a694108a821649a8a5a10688a1409621695a285a164a922659524281a68460a06960a1254564a62910028891a0a06682604105a822140458498056a8a49921884a1411064418aa809928622a598944200650085698910aa041a16a2a4a9a69658059a4661a411162555a5091626224225846489980080a48920a55680508a6520698a55504a24654a8154202aa14a55022899a5488156995599a9991828096651111989259545996668002209852814a568666629552095a65904199602981686248025a114a100080281419aa2208568a144510409a9058a01202a8552a56401924902851a0a6040165169628aa881202540150999a246924408a1056a5165440904694505889a45688529216188420564a9602489649904205a88a12a1222995a865810626a25522a60212925546210829611948046a1592009918a54808464a651648506986820a08a202180552690622a59216202548a0851a4a849009014120156046905414286a46545a194062555150a8810161a11a11466a4485495025a80a168815a9290a2654a8250051060900804046215102416992a8a2a06a8a109a9461a651648a991561516412059a119a8804880114006a20006a5262a92a6a165a116a652468222682820146290a409595984a122a42a9a82112559a9686a52461a112161016114184565251211865510a94508286a15924a985909a4106268a59825615a86665a9660444a11061121a08288a04999825220911849165a100a100a582500614221924991698550695509086458909a9a1628104512a882aa81144225180625692228628a61a65020a009882985492189656852a4416522445600541008aa04aa1588a904a5559251489a181284016208999a8054529844519aa9840a298060128105908a408129144a055559a005405588aa8600824a28851a980560a8959a62a8a91420a44659401402648295095044540224160984606095a889858aa5080840a8199295a8628586619a821a1165a9a8556891809a9948a05241680825145a6129568458018488266009588a908a10622215552609a645a46125945400692a8994514452a58858620568a045896a15540a42421a24a82211889182086a856066224842985581085964282648214215906045215aa850a2098894141069249aa5a0510889a42828655a064085a5829520098166048664a5a8a59a290688562128868545956640142549540a86a1aaa4419516950956a946164652992461025a0490aa152056456aa1804041590185a65a5198696966a6894a4a0499884a446,
  0xa6525686265869aa654240804926829120a9a2a50251552416809684a965a28a26250a29a8a5a5019a5226111605490061966029286a2904a1819115811a4110980548a989158122140a115665129569aa15158a40a25a88495098a6251056911549569a648418a1006a6860662501a69646540121118a015656aa1a2951006a5640004868a609a558464290580a484020485a82a508622656a0649190a5892a808290162900942990488145a15654169651000a8a58969a91a09669699116840282590648496818694559a41885996564865426858a41a816651262a04954156a2426aa252a289229468202420a8045a5221219a622028480542801888056a894025429a65892266058142955514194949a0988118668961588686100025112aa18a164a422095155514250886501264961942a68aa80a5a8a6521a5102110402000424a5a4a988158606019141215289a2169521011a12a52486a2a40659662262a8aa1529621914a9092489a540289669481895226a894116126592629000604901592000a99652854660169029a45942540a80249981686068820444a50a56524282a25a94a411625458a0a15094881a558121242629401859051189161a546461a06899080454916459598456094986082440962644249a958a499194aa0959981649a5a9512291aa910209906949985a5941620a08801a0696562a56a822a85a5a929192aa0155a2a6669212aa55424226082a6a804805995929015a0141aa948a458a6454a659a445a5a99150142990561629a1554155224a6018052055188882122516a241480465a52884008080508250210644a8564a209552855a651490299089a8289195a04a195622922591411514884441005520892591184a118226916a886042450485506654506889a52256aa18264446110418a49905181424162a558612622248a50804661a244051026aa841251a605469148215604960424909214441608450619016a102a6848255aa14502259544229122600854018564a160268a62220984a188a41612048a584950468215192024a956282290a9529908825990626610995894162a41a2461968281869285150200a14aa519454065810600504120525246052692810a609626010500081a19999a26a960506245415a9260095088414aa6096562489189224a4149201648a691402598055a09025999aa681a154469964894251241a68512590465464059962592486406668a29454984064922206416980880860a84a1a0a428a0a11289a465a5aa42a5694141948a48a6a621a80046614a61aa984141a1a69800a68a658808a80292a081252581a4088441612911264aa188a4866820069889a50658a00a5950241a029441168505585a4a41662a498608452145151299405186410896a9a6296662598a892552810584212542219aa0126945460528a91910a5804a2895a6055aa529998446996a684124960111480a4166490824066400a65900611aaa0a4286894a04a04646a91991299400146460508a9a62a6264958801505a9210242848a0896412921a066624a11a591191aa5841404582a98918052252982222a29548892165559991254501568010264114011864840002844a6aa5461988694440a2116518540548050a41041866a9a422892815501005144181541556186951a546100409282a40961086a8189a00891192a2258515066064060448515445a906a90946265a556a90904681402a44a014a98a196550281598959a8044a6a0459916a1615824884509a1a548501909a98265918029856185415569699665a000a25409a9815a1119529a21419615416502a5569220a2a46aa99504604585aaaa261958991192a40420501946261809826051a245600002141a229562626650592192581140949290a8a24411885121009a44a6aa869498099654244a019a8a2886882454a145929606148a6a14844255155240944084929668aa82a600a526269056a10a08a82a66185564505564a90026aa511a8200241245912089820045262610aa8244a980a6425049aa894998a10429186a181a820a4152108aa6a14694815825594825985a1aa426291208181a206a9819aa41449a48620a408a85a504a406069644610280564141696428a99a212819a01868a5a585589829611920256a528185026622a20124690a494a1026291a8620a5656408506655a64208aa5888186a610648a865855051499618448621690449aa584142a0598a5295440066494a2125a240a0a6a25962a594a165,
  0x2468860940024824a564404aa080694a816898668056a8920aa62a96a25882518251650112044542191522214619486915482aa180166844a99485aa05895a8a54a9a9a545a66a62a6229424955412a8210058020944491505089a8096580a14a6468848091099956a19944688416651821525028114a950812960825a8a1201629544616082221128525616a008160a4196892984826901412029250a0152561a99a060a4486a545068169209900890a1a146a54406152690a2914a426a225686805620482668a5a9690a16a52202048000081260a5680a4a590a22a6aa8882921415a8899190591845261a2a2555849952616069510a400a96849a52059264015aa81a4a52804685014619684082881442128125a0218965225465a12855100450890458224248495266015280999a0a496550a518201a4160225869005a0885a9688aa0a62201008aa21a20981a0026a5969266202184116452192a99549022565a951a16281516408606240580a2426554a6a6524a6a80820114250015220856894802a40002985229549a10560a0910551a4940094402611964044205224a4a44612998404862644a18066689069a891208145a85056656610696154085146a14626540aa201045284158646022a559414529a1a48841aa5a092256245910582460a6925a468915105aa0199a6286561494290664944a16a2299406688564449a82256492190a554a14a85a86800804a649685884428228925818961a5a49258a1404a41180845868181044959684201504829420084161025a0928a2a591588a406188a2954299164125194614a908152140a6458005841188486820680a806205506246aaa9059806a59008aa2222925205542a8a0501658889a9a489484a89960a48a080814484014aa965125606995512298a8149462566925814665205882889914a060560a882916aaa06aa8100881995085522810225069666a984a4268a521402906126a269154902a0128a5250240905a10aaa219a959510940020916880980244646604a88a041661284a906888aa582589952898664a1992094696929aa254981824295994126101266580506aa049902449aa2a5026a941225102188124a0504128a6089594046a422015816885a96428851862aa1aa66900a456605a96861249254248a40424882128009112668622101209110a15529009190040a85082105250162865150081919a210aa619a540854aaa526851451600a85a256428aa42a20a94a1a812502082295105084a101122684a2502860190aa11a9596825aa60861190854000a55a44220580654480046411298110265988812a5088990a6964948a040298a894a9a9290aa11094800199012a120245941869084558508496a4a85998069680594a62881a8542986919a1808188659881958922685644a6009a41a6115156696121122680a229126904a62924592a4266180968a816a44241168545211586159a221a4405894a49a2a559105246201a50208004409a5085189002290a095429928426696052524a561526290988846155985a024940642a61095821059698454a414681a585805a6966014616106261809aa9882489405a6a5a28a450550a496420460a882441992456496985801654221a28094561442886814a2909105a852980000926a56a656aa589642514995099551552562a2a5665a688009895604941498555a0a96a128599a2988aa8a910589020526159954105698581050600814819118a18a059296990a6a46845516864654918146914a1aaa965a6525584a889659066259006508905220484549416a52616864a4868428246256244a51858a0884144454a441a1451125605646a48041911a56a66224485026198a9606484899158862414110194500599884212106a98a6a9004050018999a65144a208520105121a48a908222a649806528088048028a1911aa44a46a991225684112128a592964a0882a6104505a064410868a125054886698859810a592a8a62a908446621029066a06899520046548698249aa1821862921a09682256aaa4009111229521556a92205806522a969219141658286a24610164849861448a50a24169aa00494524695698684a6088506289a499915424854a15288a266655510465415222081066a019a45a2044a625804a66292068a05a411152869aaa40955669484466598040aa202905a100a1112688012265680aa86a99660668a8548a212049202a4618016508582a28805461540540a99609452651144a06882496,
  0x118aa2054056912842695959855251416511a581581406001a815418209554092918122581690a6516a1514a0846a69a2052a0aa16aa1150112598596294054aa59a4a1a464494054201852816222128a08689005a10214551090969aa5824945a06a4a88062402119a604628112166a246144610448849842a259644aa6aa05102519a68022a81262a6265a904998515a10165226411581598a842a120185892a4188255989222949688aa82a1808580804a9626880aa8928024a66669a84542662240415949209a6198450591491898556a59aa65059a65886490492250296588121969896a5204a205652528210218466021402aa406919812062a601518a15818651428465906aa9608828892650611046a62555688219442a159a0111420a964501664a6565a4626065420522816446980a08661a95886246595225486126500141040a06161a612a6aa899102966a550152a9865954566046a148191091988962216268826218a2a50598622a052488466aa682448009991241522181841098029815956041aa5aa4644a0a646418a2164a262116a192648861546106a01615a02586291a429845882a8042401925691245101a0a51a5200908864449264628a9602a8640912180110250901242158422122885091922082a41264002648aa44a826a214040468aa0a1524220a88a1541646a998400149964602940591a4a2910864211241894188621aa1045068a1259989558882808160a045800a0aa089281690a6418440121a815294158106225592212159698a5296a4440a5a29691262268982590a542899a6855095009009545240606904105420881204411484a62956a8441005a1486a904161456508801505610a86aa259a94240182606292208410925a58566a61018458495a2562266290558480a8165a5981005455a5a6925000a60195819895441621815a48221905940a08a8514829446914a28988861a8686611a498a1a914a685112a86601a92221160851aa64a6016529a06684818a5466a86a062a012690280561142990801a540420856111266a000268285128a65a24441555626a15001951209102899921aa629415444926698021920992264452a4009246882aa1641a158a5802969454a86985a9589940444a52416492a65265619a80414802445822189a14200a29050a188956a9459919124a05a90114986a886890469505885608168860004206a05545029a1a441096a0699422849622501406a25989864945064a0062551012165524180698051a404660216861610118159129012829a5582065650055211444989a85568699619a195255660466495a465881526094525112540425a4655889116908024a9490a906805228060010aaa94481992a696626a0a1251a25992464904419001662485914681609152a8611922268524015629669a05968891504089156a81240192a5096081a90591a151a2502812089180a9584a458966409a8a0a42510aa52115a42902826a24461992a8604525a558950142988a8a4464458540440122829608684681a0a189986500120451518864a20829688a1241144981614a109548920a981960818929902526802961a901610685126044445408a0082a582528566aa551044019a608509129556121000a2a86220089669891516924811a04925255a6969651299410a980155a562149a59a886a6549255214a11a2518012a40809aa8622658421480906558009985a108542692568448159814955424665266889149094508258159268689625482a9254a192656160a925250986184188650a1a68004480111102a42220906a611880185529119516082066499540a00954a068aa504928020444842011818a225402a892944452951a05186484062446041252418a6604502010922142265564a51a2a85418019508556450402aa415594a919865a9a0409168064664800411682415556052844a064600a95a910268904081492526a6150085029582826165198065829660819181248564a80a5854161a2251a5a589a104000a85518404850885215a9841601804a050a40811299a2169206929522a450a188124295280a81429480aa069a049848865496856290989292602182a8980854a4120a86542a4426945a9a6852568501166662289804951a192204161126212480492521aa2296088682082a09951a922154980a6085901025185a88a215a56a0510044929584aa009a06844552245682a960a9556646898912012a05a5815190a55059a6a04580401a160,
  0x1116505821a85662a5aa10901102a140288286260525006414a9081490515a11a15906a6240150166009846a6a98954a94604a15454694694859218452a12441409aa564584889a984a40a51625554a25861a468686220404921899a42296a0929420211051658121a98964a65108598a41116a92a06a619a59a86509491108680922511984252295400020829a86010805808066904906882261549a9054246a6a05914185082489a2928a55295a0544a0010506154128855a6246865494a24628165004aa9aa820542144458a9980a849a1122a691a02408260a096061590a01885910541a8662516829086196006a5558046a89aa88a28a1669a0912498a6649a5a006125805560668496691461525596aa2a991602462a4a0181a9606691221a90616a55a429a0990a5626514888246aaa1a5611164a1140608095144414214429908446100126510a44a098085988584a02212a1692a9922a1854a9199891aa544164a14a9a4128966a9291246566262022a1a60664899a5194021a545124245816992815804244485666195512044a502aa960954541619a4464952a89948400a0a949906006219900412595a0812a600614609048902295820511164556620195266601666924468515644a84a4aa18416242a58aa6a9422926944212582044a21586125196601905558120015996a1a1966809069a965425261a66180604919a64182059588928a281582898a095208a2496226a849968124405401529016810aa6120a054a19a112a149164a429189524a2a98a191621668a240511a015a156269a56018808596985122a6a218006629069a088a424a024646a95285a888a552050925a29110a22a8115468820994a62aa84a0a2516696406a94442818514998a262a516988a19a42001916aa1414a0826290544199a44a0450a1664a26924249849051618a981901648a54a90a00509812962a5540a5451286a2552000060825519589204a1a6011902a95a1851654642aa29260699551551460699a90a0041486552a80a184899565a829014a4a591406a6a981180a166699981aa61a4566a6669aa4988221898929909299a6455426242441546651544446a089048968142091101016988204820a501a1459252262902652009a20a255109008641854a6a205426aa2500a92a524528a992a6aa189942269482a89442661524001156060691892005465892225115509a82486aa5a96866405088529569a0a16525294a290965825a9889618a4245a142a016642842a20a19806556206984911116a42a6a1a262020982158020595a9a25426515604989104804961515050194046a946140984a2554a481105a29a64289892288240a80216244485001a1654a0a258946a88141284a9868a9a592254086a29a69a1056a5a11a60a891899899145561206125218091a265551694555219566164a81658a5096061198a261aa60aa8a5052526585556a6a69555a6688566984a4a9246196120aa66189494814a4168a1168199286124586560252aa0849689a80984864665a92124445261668626aa06a048a4956aaa425681508042812665a1262104915900222968898596114085488aa1a5a2099021098449141569901a4546424a2605618904499009568185046a516945492a69196281818aa85804a642419968456594261901452a2266a591a68109a90a9599945914810a50891128a6259022409810699896458096089505509060451a664140846a5090a8205590a6101000811968856501a48240240980669585aaa2048609560a9a90a98618965016192954125259948005210848a0686455851a95850a916a01aa65486519466669998a96890441a0a185982a958292849021526129880280a02444802056648195454619a8080a1120418609a51a642852889418a8829a98a50900812aa508189826a008a18421020262a4942859246a10155a0066995585128168540a4a026aa4595669058aa01a49060640a89406149a52966615aaa20905690648a1aa402128a9941802a8965254928aa401619a29619866142a2641268a4a281606661591045518aa68468a24894019a51681400aaa0a04806651a5429980aa861998aa46a1590804856584882a810214a6284918a22a96261145650246906141016a4a998aa5401a2142a9405a81646061a91529a6a655885590856a0180096995951846480640a428624105a822a859401602924124196610400659980851a5965152a1128228114965a9a8a2918080848956268689085985960,
  0x21a846996062a05059a05a9a18548049a81021a9258428946a1152991844496aa1686a66a89996801600022a811a089052612555026460696128a0a8a6694a4246094495005a696518941566a4821886609880019655592646621084461260866aa2641809092449442824614145422055850851061a051100119548508a1900691a10460229595a2aa4090966068a566a8a81009a858a54a19196622a1a40a5a5681a00512a89149946458041a6a8420a962050950a9489281496528928aa2826000618468409a5500155864496581444985501640615182528aa840165a555059568a9aa2605a5441858a260626a8a4598910a429a190044985aa1416164a116a54124511a96956516265920500546940a52a81642a21296244820524802955981908068820552511814494162160a158002125aa15559616040a49026a9a44665294521258492a2114a5851a65060951015054492a6a14991944269098aa8849a81450014494422aa1262a2a199418400a9626520112a808a941186546121a20915602aa8824a408826a966829915a4a642802a64895a0180491a60054289848255a0915a5a429088a80a199468902062949551aa8511182221804a1925924682052820209049a2a65a10684499aa9168289a6004108805884249166a6802228a5664585a952504006850a55246012214a2500a25a1010162269a641151858012aa161680a004a145568292a42609654518100121a959808494a92826566262668016a146a8a08a4122859846a024589012108a4452549a20210a8a906a49a598a986a211680599921a2040992181942a8526a6505191698504400984426044a259a8a412694521108865089869a92648252a144048950281526a1691262924666964a928809891958859a520045252950a1aa062a9265a52aa64254299a6696088800a58559094281866a2015a4158252255a29a409069052459490a86a82a9069a8662aaaa118198a64048404928644641486511495a89505999a614098051812408a854884185421046292a455641a100415a0a209880a2a191984889509205401411611591029a04451581a49068868991aa400a22a42622495a6a65651926000a51509262481291a2910929aa659950694264a298858a442664246aa18450a50862160888404111a5694604029106915212856a20952554a218a69668208a45144004101864518448aa22a165020552a9966889546254a120686045186885a9504198121114619601155a2545a888a1a16808810848841a8a5a01289400a2aa61414890611259a8605429011904099515486aa8a2002a9458195665529149a481a01a45a265885a491445a09a1829110a96a64624624215001a985994606a8220095268a866a65a22566524aa9862881928a50246a9551249295a22081aa9506054a988122919456545911a9a215a4a10864212516192200842845982989488148984092a861a41165a1546a596415982519144200165a928a4164145522521a6a8445a16601a08855620244166944a854a2092a21054569945828104090505a2a252a495111951889a658a6a185849062911480a26018092042156224084919a4244a12942891820908220916aa0119080065a1065a816442252651a9a998a11aa566464248805841a848022150a5548a22550100481245180982a005162588998a151220a29155011aa505859854028564201142205288499898829010a0188682904a891885a86922055142116520212a02208586096040a09148465821289122a2164440a6240180282562480aa860669200440251a5422a8845559226154582aa88a451891298906252185099042640a66a9185a64558054558a2008261560164416661948aa820a422655a18168045961486964485a1095aa8a8661a58a858964204499504a819a009454a569169910162aa10651aa0a0656a02a45096a92621120614926805511aa84926628a850a40a96150842088629514a9844092550019602411598402160021aa92065101aa028224010541142a2250061258a66129a1259908911421a11222911121912414aaa294a6526899499245509641a4a4a45608590146a48499880260614284599a9a9a5042a0859a94020286021129aa591290945104846094026220611969009658066a68515098a582949a6404428258000a91629024a991468a945a66a1664a568659628189911285059609aa108aa9a6945682016106a2a84aa985522914569662461a554a152a80a856901145022a228096,
  0x1282229a8145285488982015562a25a60549916a1688046008258a61a18404286a414a604260aa1290621990a952a9898426598610a465a1980856a8089981814880a6969455995a02a668545681280a10404a64996458868125592615841540168998244980896621421a58a860aa24a1661a44100806698801814a660664aa58016a98621a28560298180a449551168058050092984414959a12082455918999061a942950869090a609aa8525244a94259a05885062a068982990a8200514614044841498a28a5a22aa12602054a8594a9966a0689891a0841a295685884859816905598a10694a48462681152120a95202001612924016818648a999a801a51084492aa560190182552984508455664601589aa11220199044159214565569904810559198624586891991a15901a1a450462160165586a665486824858a6986288aa0099422612412090055529a914199a54064094566840186a151a158054861a8989248988296a6549662942a802599018598a2012188968115685aa886506a5a4a51444141a96149a154488195aa894924a2a689468a590aa2290241626096a242905669986a18928aa58118981a4a1982986a610209286444695a2121a646452a016565489056288588285690189a8055a1546425420950052892186a05812410489684a12a5128560104180a18118a941916a654894aa1406195254249449064841a4191006820a4986a85450598196aa1461406a69a96005609a205004a901960829816905a12a1a642a966655a958622154a48a5215298208008205004264012a5a942111845585186094a862282059469255588459a168a946a11842405a90189801495012114a80a62266a9a46108949a5820a882684468994a845495aa66699611286802a255a80618221a6a28a005a40852589a12a695516019a8644911185190001011aa25a01a660969a90215610020412480a92544515a8440422a018248149898464508850a946666a8525054a00065a902294496688624000a89a2596890060a8a8556a0406a8a6058216116865569a5aa58552109068202261429264a1a6292a5592aa6110a9a94214a044550652925524088a446208826024a400168a14a8006a618864a6901a6601584004a268456a250666658aa656542a44641a6266a2901a04a2a528a125a51489a8911208565242a2486681818a8a022a092a865060666aa0a9620a40150168444210aa1841842218aa264861581240616a06a206a648a8a25624985a9651a541aa1560400996a45524084a988450a1421952a8a10896814a0a49aa58861409a6408584158616042a1951654991a585905285aa2556a4696554269a64416a06229481620556165894251608a11010569a405a65522686a114424952919118a00919a526515589228499a20411a0900520020961655401056a20242041a59a6064164a519a2125a15100a66486295442546094182685455a0408a5a8498a4a04895416a86594aa1968094418144a25200116a890098945109a418508002104aa151082a921409694699424a602a0925a80015a049a86810a959242108541025868451a49a186666890625091558181519a265014848152a8619852a596a4a9624a428866248a0400468106284091814825154a8a46699929994615a62242246586182026024869a92a545141440524544699a9552a0881aaa82aa059428001550a992120a002521161a6062a5842541a02a900881802a222155896864198685818909089a2524aaa5016011604254249468a141842a965459a840552041628269a11926141aa9649486081905596a16a169104860044258518a864492529a24954a0501266a211a11a020921814146884004a904a446150014096a48086a4a250549159680691109a0614a08185a6528a852a965a280189581aa526089428544a85512a201a4654844a4008560082541986195a822058a85585568455289a158010612844024a516a1880a96051618592041985a620a6a85029000828990181a9284aa4550a0944844085604a9889a44a2691616800816162a9225999a89812a5824aa9025420144401966169206022a495a2a191a1249001565264655090618252050544894690104200a8152a5012685988a9064206a6926215192092264050a16aa06612641aa65a6465811668460a69645959085515614a89458a805644506960081a881180aa01406682868409259291982628246a6a661a99161558662448060655488116a441992588990a12202aa005589,
  0x2a182188a0865481a294552112116491a284564611825182581414654a19698248a4846154a094129a40184202a05a4486452100644150a992281619a8aa6401942918458289a8105960081054965890582aa591691695a09820aa5882095619446a6a855159a2a855485a59aa04a4588595402545904a01190a858a5889592a1410aaa04a2aaaa0a4010602842a49900845410a551a01549449aa1959556945086805806409041261525088045811669861258595406a680a166a8051214006228462a0a22450aa60a5896200058a64645285116a054541858a598484146950a89214192a84a558a65a26291984025616080aa99112915450084928251844105a882809a82569562120829059a1122852662551419a540816244424889652a22551096200828994104a52021a558960a862958a2501aa18019a198626482021a156164a428500896155a19a56048a15619a10282a12940151486a90401906582596696110204a219045899602901a052a660692942251184619654169528a918460090a2802004a568a02a49952004a445a644852652564950598581099a81965515585a8601a492a28062969a640014298882a9a19840a449a906262121a829956888a64a4a0218050969a50a42a2261a5a421912285040a98a60058544951265805a1a1206209809262119a26599a0829528291a520a89566660951622a244181688224a5816965a6a024809411199112066a858499258046a401a54a9aa428259240aa22a05a9062444a2926561a596610a24601a610065428182482a8491015142a59a09a292489956188a8586a5614090a424a6a012225061a000480a160918a05a28a1195659861004121525640a21024a412aa96420825a110a415282228604589651510a24010129161664a864a666a588158204206500461042464802968986491646a24118559a05a406456564854189a6a4622419284a6a2964a4a014120454a5aaa012692869204604056a1a062211a5452918015505259a842926608199120a554254485a50221262616142204428a2a4241208628948929815626a1259a9845a9214124128aa15681a211800148450821510508a251a1a2914008904922086492155245a195a0122644a651592158019a8a65225950a599800a586662a40aa9a91a1a8220156260551556649064a290aa9225a2418941026154444861a248041650549190219121a1601245a405412a2296689089981556448511a569596625a62025a89a50685824890aa48aa9a64a4554112642a65a05a104aa2a02a951a542950661a52024015429192405a094a6a062a5161a9116268aa2a55268841284aa94268401662a0610669051a26a69966869282a092550952500a24808688644926140249698506408526804682a1a594486608084400a480004a4200452949688410246a06818484466a4124411426026086811252129450844045a44804aa6215a4691a956068668a660a49215096402115a1a011101041516112844252526aa00a662859905198a6a499215598426659591022a48a51628429040006655a848441621529998a1698180050a881a5a199560126a5451155142681aa09892448419898658614029a019a14a8411a44661a94a4815448a62494846902950018902295029a5264286961086426569065451540204519095a520250848486286a025648190641089425a41402952144402544961886869a1029451690845820448224644504aa6a822a2065684161419a02168029020960a066a4028a824a51656005104154406889199482a629202098a1026509a0a5a9aa8a18462609a098a5004024561a40595a805a514841104045964516a691246056265284288606a4a8951a8a9898840219260684142816408965816211aa0004a5808810114942590898496442150a552a549a504948951229a6661260494689294226468494991a01691825a198085011a009a5a8191404a6095111496902151461124a94a8452a0154a41054928008249158101465125841594a1866596a55601822980420086aa8a5555956544a84025a6912990824490a4105184190a6018a9244a4440848600020a191446468895016121695590412964a056440a851aa926984161569866021828925640a81241952a885a956050a4604a205225060a0152688a810a506858806184a2118229118a59921624882549200809228a8a9009050448865800028a04541a690652a899000a4029261a8968152122aa0289502166269a4541812504188459,
  0x282524a29a61a21800696910056558a88060198846a055802444294542641865504695a81210068269118051a546a255a4109680a18409125a95204a10505299680012122494165a1aa925962925090a049509aa92289aa9600a99689066225502a9110aa648868851a21a82854192962aa25a200685128a00561a9a1068845640102040225686a601202000940228206255406526a9889008865949508a0541690a1889a09a955a5a15228996418a426a1406460901056140806280540190014a699040a2192a29a4984050052929689081a584261454aaa04a5121066100812889a41a41891a1915595599566a66521159662586a624088946155aa550129a056990a1910669115a11652525561122218490208a619442962a4505285105108545292a1a99a022210804500a68aa25645865a1aa9aa2901a101251965a55415958089a880012041558592208546561a62858a058102090829a84aa5999a0926208945648a92004469851a220a81a90459048a456680086a4629624958941488551a1206250598a58469a0a1a8906824262288a8925a0984a4564a2155215a985024128098544998961024a49611a1a9880a821a05098a94a08451619092851a0814868569082088246421626499608552044212629519049180804a9a91565426590109aa9601549192015696998862288200a04a0542485a68aa62182910925920814824112a6889519211904a44294914186020a66064aa0511416a51a88a0a4aaaa20a90155588645a4a68818495059208644a481125646959929850425258a28a464a946a86191064142a941662652285064224696a98506a8220aaa522821566466895a669562920045204952180616288542680980546404466406064a612290a04451545a2240250668464a4a65865814616210505006241204804951a88a96862946509a15a1a006609126a066a82651981009222108562589a858065a200414205615a14a856196aa22984a19559822404a626061555549246000206650924052184a49a286892226a02455518a84162aa56964184909199aa4011aa6255a2a9150014248911150a811901192602a5182612a68242989441019819a15195260641542489266a06422898521151218aa25122081245a82548061101a0484110aa11880556440aa461a159946a04199819688098aa410191a41014215a408168242a899a00a0956594a4a5892146489519886a810a8110a1a816a424aa16591696261152a5124220949a20a026540840a9650495545248295a56108249440a549a680a9a9906150a641668624919990a9a42a06542452451001046495609546a6986160a125a2a1441121109a4119a1a2a608515a0a411a1892129145848194299914264819669159458a95a012aa86a92012aa522810012484a008665298285401a11285062059118a6a959591a1846a8116204241519a6951899601541a40509484065595169a6a8625246456a0544455496856055648886104069499a0958489a16896944159045a80a664469a682681921125955654280491581a1015992989808486461882569126582aa4aa2062451a40550a2528aa922186a2004696aa66a96892a9a844855268a210494014489911a054a0609812105028929064819405a12869464144690868a524614140a2802824405605994850490a25029285156a89618021a91a986a54a26608064661620200924650190896585090a8584a809a125a4916515a446804a4a61194166954812a5252190605968049158628460905585059a9a86826006a51669492918915006500909988990a556451544680a6a94008892918161414488566615a5aa41212054a1aa4125995a4862285204a1402655660482805162869a419a6a5a9256a95a6488046195299a8085425920044a28104128a925a4588a54446655094115054829418098164aa04a2451a962814925920a69629a08445641660141aa16014185a642826942545a510595985428a0610298454006221808a1491092001a92a2924a9594425a2885899a29286a286a25a20a5211965524098286942a65425955815925a294aa66a54008695499a4989989a18a59a191040615129604450056a8068110980616951a9451aaaa8a54a48454620025a55181208a6a88a465a49890881688110654918205a6654510222a96111989642661045401125091655211a4a20640491a2129a09492410a6a55846296205002545a1294a458511812a21454a6040a5aa94a625164aaa4206152811044620,
  0x6a0855021652aa0261a1048414660020252895a69116a2225155825a904099116196014952600580568486a911251546010a5686a59415294a1024044824286a6185aa6498246592a099086580208a2a0a98566459620a669aa0128612949a906860609aa15154960a254a0a864094126855020100186509829612920884a1609609625010000904a66514816aa054100940495561409aa56aa5610a846aa120941606192a9a124a8992425a162a414521142921869862a60268a5846a19a51015124858a2a58586914024005612a801050a165a11a94442159924802908951409469a90585506a98495966a96296a0a49440492654954011a56441286a821882410aa0266240454542a9916260026a99142a0496988289444a865654aa45565a8948a1046a019a446605a965a82696895558869455a654a56a9508a20a04612099a12258a48029588106415625126145080215695a8861866090a906100981a0264a840221a4815559aa8269640518898aa29568429082809054558441965818a42422096a81558660966561948a6428149022a69a05202250984045a0484044028819995928589416a0411095995912611209422684908525004102214241a46112522864a222001925510691806581655a0602609611885a96025290661a1094a11629456a6156501921180959a9592062564149196429246609915806501959405954a6425121a0a142a6a1a841969a4919802894088069596268162051641640646954a5694492024a60946284619068a2a61446842492926584400a9519a6258455a425288022868841598211488a44450694982a46069a486101801198206a458690585168215420482aa546461695121456019906091a1252a818049898955865a1410129a1a8a5280144098192265804a261411a898a0228289a649219a219952664281105821952440610a0a051800100442a80a5062606606442a46698685a80182a959856a6691058092822980182612a0056802521a44969266586214624a442060668a4291a98451149225a0509549a8884816a69242a260a626542060a40a8a2aa80048218a841016818a5a549158812902a522a62989840919158622a920a26aa5266284a992905a6961819a696294852288125a042528426900201198164104542a59420686a65a609691056151a1a20401506125a6548845926a2a0241118259809648029050298111280464559856a49112a088a6a215859818822688465aaa02141614a091028501a9150588a9115a4226a4644505606590254a85a84514969562694900689a9a61224548a5112461954129a144606492209aa8089486565612206608116512494998aa569809a6009252820698454502622a964424564868041a81aa5210244568402a46a2806a558285406414450226069162082165a89016982144065646511a528894000629151862115660480a40a66955a586426160662a4050214626626211048519a508844688866951102090665116858045099621028986421842a140462aa601866a4902262a25a0415421161a91482060a290a1a416082524462655420112894240689405485a0605a11694221222165659691944520611425402111681050a2a852989a902614010060605811802188904409641a209264a2449928426994461228050045956a91491a864514aa5098680610916286968529a966112490829a1a84516140295829a8652a9224582628945159589aa294142a92856089a00405544220890aa98081225098691a2621854408816904aaa9262a88504994529a815118182262489862562910516a40190840152649411558611182a4941941a5496a948a08921598a55a149a12a6205a4956a18260a15506501192a56604621a8451a9a10904a2a948456a8a01495892551528a9816496a1a919956064a4202502a58692244982500a84666621129198058190a442169025858064866500198990584481960aa8459988855a6898a9054816a42086881865591a120425a524441a865620550a129400011909652025014a64a0508a41940598960610249a454a4129a161284a9a5624280a892566529855441805552a51a868614a9405956811520499698025468464681a50020010122616294110a841804620a216611a84aa06600528651662a029562a4a918019110866a594846246a10110a45921a464a20848200850152a6600819906025959a51518802066059880611a52021611858615996016a6a1454851a548a941542456686494,
  0x2688454129811299956122626815989256a062a0295500a058656411861486a215852002025865804542806414994a66110124568595858908919205065492414546495994896a929904a58511992485905888492a451620509a94815a2a88aa158a4949906069109a2a641468a0455414a6890a16252a9460014422990081954a584a862906252a4185509058529024801209410004a9a15a68115141885045a914889a419929404805112214609aa08260648a61990908800994a9285020a9221a6a290691548a4a848456a01a5160202a0144946189919a2104a026015186a082a8058029968a622991a26214a2280854861a25a1986a26926011918a81829551616a009a2456616a49289821505020622180816182096a01286908868a19291046162028592694866602a9880248885155a64484a4969096968a54598841019926a19261005824459914684aa0255514958185982aa0a551918a1a8018610a95952921a25009668218060424a218aaa24544555942409515168490aa2aa46a2a48421a6240229000965599519694450aa998221a411a14800129158122552882a144409840888594946a698065609895a81199100aa919601081551864649862429a119824051595486841451919019a095a8840148a2855585aa51a08025449489a2680a588568a22849288514411a8416a2224049a55824140568659a4a09556a04422122a614098aa6448a602446550588155084821448800456a0a0010494a45519810890861082a095026809a24485900664068098a9aa14101958a90a52862115a2008821842a95208514a6085a81a9262a66656409a0a8905a246298650226609054166989191085164919258aa409126141026a4a9056919a15a0959211504a0882a25262060a8a2a402254915820954a1549a161942614622498862a98a8292aaa05549898265a58a11250150a458569514812a94609121291290aa426a549224511616666a5055220a8a244219800a41908a044666aaa99198aa860aa242a22a016980558888005215009a88802a85485085555282245069a1040559064951151506651110a849892521909222824421148551800662066a42684695500809a94186928860a0646a214658021228858268a21866140a6080929546868590a99a890a685184816424440a21856588001819218229aaa89186a12498940a95984a4054008605821858664191682a65294255a0092111865612a6aa641a0a6991805509958a4a9a419288a141988a9985aa5581905a22111211505a828961680619a54605881285201920148a19a2a506929928054659942a8061868869059aaa111096291a86109a45051862996105a026454a5240068155642a1114180241104552a6569a056251920508090915992861558a02110a880a54924150a082259624422584a06290622164a6a5a46a11502504a5112a6a980a926851694408959484289aa4a120a699a5a126862526a949618949091055a2412668166280a2128a6149594086a888264a189122a9591616a955a4a2920608a85226840212098565496950066a494a62005425896642401595548104126896299446811a0a464516625519065908a2866585641885205421455892521999219615624aa052a505a92a19228910641848186422a14148088a9a98542a020084092504595a0621585006a6244524a0450448159205a82a998a5260512451a26a4a95168484899145058461022845249246a1249295802694894689982518a04419845024009206925281a194a450896840225800696092aa56920995824158504a62901228a911092a8a9416280a64992888aa50502909869a985a45064460499904a05195298029411a8a408946401541aa4446a281005a091512198485a69a891625548556995219252508a9800996554a22099591a6089a942a2a6a58912a029000041121624a45569411a28a559a55082a8011522a8250186452898a0485145844884a09a4019616a0494400528920901820206655491a180a00998690a426a49908a54aa489095886811801489a0549605645616584a644929a455125921125982a041250810805159869105a4aa6526966504954a66a4992129909aa00962888224618191555518a22291250a12a449292625080a95866592184065020585255884609206029561050a4628aa6115a9958059404155401948a92468059a91a912589a98186942680aa29686419448a80245944525a64418656408510689506449666164218240a0a29,
  0x2840521429850984aa61968201080aaa01989a8221864a405429401664a1a1545a15082212aa5208462050241629420012094118021811094584208628165858545956a50886492461161a05886a502a4164214560a9580960a1a624940aa4a844541a0a16a584a0610125254949040aa5aa1556968260105820909615558a49469196a086845a9a82416980a10590a940556a22629a102506245061a954195a108440a2890025155256984881110150455051684110a01a621a551412854a45a6020a5685996400151585100941aa82614811561588688a569226589a490a9a94a9a0425488402680a209028960119a6095694a8556aa4660450964850aa6956616061292949658800099689590a822461119685469a46a0508aa912552a11a82a14a59a982494141900922a5a1855095a19569a91a018165856920445161144846516a51515a994200489205255a5a020462a968562a6609520a9a8949020055599591685a90999a50a452419628161928422664166a042442a41548942008805918a402014585540a116a58442a0081901060462811a6095284a1451442545528a214452109088811800446422611002100a8261260299910a5286299851a81a19825a8984424902666a450982108a5529695a855242055866a41220191165511451162896081286a419602180a59868154605492622106a21620610958269254861aa0598565944a0510495a14a40889101608028909549488a00695059808a84659561062066aa0122882506688a48228260142092a16a48a5a8402a66045482aa4805141650658018942452a00888a24112206108894a021209845505888899960468a1aa8529a069a21905500064a49a18012824002864192112969682684444aa54a114964458226909a6a24081164425854059a019a01462644a26299a09a58912aa526922a950a811a44a802a9a0662542210504a90421a29455a8041210522492198408095a2a24a0665a5a0901a984605494088954852421886a4258a54296455821549a8949089a18a842165a108588529a91646929952a9905210924554a60661aa192a1a860a05a6198a1892854488a966a1165181a14609a92228a626145090548a59541608061a4208041155816a0a424289aaaa09092a259086a86161040691a025a8080a9a61a00569521952856419056a42aa8a09649269929469a640489941284aa415aa9a1aa29651aa2a0809552695998808860a8988080261a60141a18a10a05a22886920a60456a01498818201819984691065661150a5a952a0a848650a56254052906a11681980a42815a500589a949a225090210425051a9492856666a114965a6049510a45949442a5a286424424a426184a115026409aa22506a82a481969645608910094180a605446949a1a84aa8048080501856048089a5198494249a1145a1919056096a092829052aa264415a1a1429598a8461495825106444605406464011428918a991aa2928506421041a05850a8152845a49a4251252126409085122a42299086a6058289540159a682a0151a15041a49611868011884859460009580a4212125282861410554185846621142a02a2951642599098101609411522688949446909924628401008249689925255051909268a585164a089612a6929856566a0982554991548a6246a95284a6610498091659684908aa8a4914421599214a159412a4918a5556460456422426245924a1a6202a1a09911966256185418455404942aa448a959a15621aa005289955286608895aa11995440a5a2525120962922418aa86645640a115586a166199440509a4080540298241a81562159414511255a14692aa454105998412606856888119aa50182526a1964524415aa1855a044280296a092511552814544468a666090899a545aaa9a006998124964244151016a501059592868558111518692986084a42552a9845105aa25229118a4818950181555158861856566056854805654a0981005a225a61a6a440059962552859898aa1a481184494405aa242a0a88659085454959895296606496298a1029491080121918652195508209401406a6059890521a486995425aa84845a600841144686600018624a1056510248414a258a49a46516a1a0689648409568948516452a4101a9965aa2016115685495a25010625549aa5586658aa5822218820921428a90485668220840451a20024969486882201802050552952462894108a8906158a6659881480214146a465a65488064a518a19159620,
  0x2944222811222490225486a61a08a6a2a2952219a51516081414026280a10281590968650190518220442a6a4644602549558aa5491855509299a6a2089492228514288189a5a12a28842a05a86964554640a106045190912986565582099119a59a9280420954a2a59401842601a82856848640646945228646a6a2210101505509a02a20428a95108a91949aaa02254a268055106a41981900026249aa41550a89185aa2824922a16146924884062a88aa62a00410aa886026189a94254618605558299a6146a5a05261656a486a65945049060080002851a60aa6081804aa4610a896aa428402215062091005612010a858000a54129216605815a4288969550598846015588481555950660a552a004850a60652255a62628454621825a8a21942068a9408506a586049041a59004891252008528a2a2a6048108a456029895588528224261221909024015160162815022a041994504489a88259a54662a210840aaa6188861a014529a6aa89011110825046008425800a01146a688a594064454052a6560824986984228114822868a86aa986110a516529225666651465462626206952469951a92161a495861a00aa48629428190a6620a918509a805420960596a99a24280684195266a1a486100590a6858490aaa8942006a405a4466601546048944920a6620a581668a564aa04a2196142269540255a210689a99802654a0a1a2919858882a05026568205412a1842921540a09202856590092819621669028254112a920a6100268160825900666a2244695aaa606a55845a81a1096264608218a8485266264469411682a518651209441590244596202196495890a16880562826856042a98a2a4504590a6a0969a5016669512666968992204828929495901a2516a252598184a2022194284864a1a5545568014620012a0a889aa2119a269050a800496011588482226044249002aa441906098484650a22095102546644895894955a504119a964158094aa64088aa902a20a19902684441a4a4a50aa650210699950506226249201051058aaa51a10992064a2426041656a6aa644455859a8a961696652660941a8450a860a5609161aa4868a225855965a241529a98a65651916299004a8599a92294296a48a416a1080054a460199299196a19895081650511a62140561a608a28691a02a4a2519a98686a445990105aa6955905041a6215a81986921886a949224058829602520920a95a4a90868a81624552a5a405a18965896195492525526a0892511289922520598684005655958a18629210826245840016a18845941a4028896425645918206958528099829894142a9485654655a864640886122099905086481aa2852a61892292142695985452682129488682461a02592055a50151406112804856a916a62646948696609142a2a2aa8496089651025224a04a95a644024262696a1aa91696911148010428999120186946085a2486560a041a81989201021916665224219aa808a2182a1085a18aa08910880a545524280916488a11689148696a60002185a1040614946114505028426aa51264a21642280a86a02444914809164004665259650aa51a1822a49010881a2268801566691a605022868069a2a1695a84a8911a55900925a66a0629a0649a90648800191050a4901409a1941040212194662154449110409a129944504a24041214a4920889124668a90a2a4488006451a28112a95055412a8a2158a810a1a28954a908862a51261a98a0066aa1122501880621045aa9924090600881240185694858114640565aa82550518428950142949210424186800619624a8950a5956065a612049948161a2540545a5612624564484164618549582a848611a6a101902084894816218a500a892111681019a090965652488145890188580040a582026654aa0151684aa168808881294058a819aa9206681a21696a82520295a8526998914840209012a44a2aa1856184a85995891091909822954559a80a4102a18890490906402a20851904581108a406aaa65a0665599144aa1188815106991621952a5625420a810a10818249059564a06562040a41802a1a9054284841a2562a2452a19a209a261921aa66896266486a46a9204228402681a090a4981481682aa449458618696025669142229a60956086269a9a155aa618a0026420a8a490901a290084195900982600991414416a1202a05429a129028085950454a656a6845450aa649aaaa5522941896528564922294116969a955828a56aa8884a90551
]

end A259781Packed

namespace A259781Packed

def decodeRows (code : Nat) : Nat :=
  let groups := ((List.range 9).map fun w =>
    (List.range 256).filter fun a => a.bitIndices.length == w).toArray
  let out := (List.range 256).foldl (fun (carry,word) b =>
    let smaller := groups[b.bitIndices.length]!.takeWhile (· ≤ b)
    let rowBase := 4^smaller.length
    let row := smaller.foldl (fun (rem,localWord) a =>
      let digit := rem%4
      (rem/4, if digit=0 then localWord else localWord ||| (digit <<< (3*a))))
      (carry % rowBase,0)
    (carry / rowBase, word ||| (row.2 <<< (3*256*b)))) (code,0)
  out.2

def transpose8 (word : Nat) : Nat :=
  let full := fullMask 8
  (List.range 8).foldl (fun packed i =>
    let lo := addressMask 8 i
    let hi := addressMask 8 (i+8)
    let shift := 3 * ((1 <<< (i+8))-(1 <<< i))
    let same := full ^^^ (lo ^^^ hi)
    let up := lo &&& (full ^^^ hi)
    let down := hi &&& (full ^^^ lo)
    (packed &&& same) ||| ((packed &&& up) <<< shift) ||| ((packed &&& down) >>> shift)) word

def expandCheckpoint (code : Nat) : Nat :=
  let triangle := decodeRows code
  triangle ||| transpose8 triangle

def checkpoint (k : Nat) : Nat :=
  if k = 0 then 1 else expandCheckpoint checkpointCodes[k]!

def momentSlice (code start count : Nat) : Nat :=
  (code >>> (2*start)) % (1 <<< (2*count))

def chunkLength (k : Nat) : Nat := min chunkWidth (13126-k*chunkWidth)

def segment (pre : Layout) : Nat → Nat → Nat → Nat → Nat × Nat
  | 0, w, out, _ => (w,out)
  | n+1, w, out, place =>
    segment pre n (step pre w) (out+lane w 0 * place) (place <<< 2)

def checkChunk (k : Nat) : Bool :=
  let count := chunkLength k
  let result := segment (layout 8) count (checkpoint k) 0 1
  (result.1 == checkpoint (k+1)) && (result.2 == momentSlice momentCode (k*chunkWidth) count)

end A259781Packed

namespace A259781Packed

open OMA.P_oeis_a259776
open Classical


theorem segment_spec (pre : Layout) (n w out place : Nat) :
    segment pre n w out place = (powerWord pre n w, loop pre n w out place) := by
  induction n generalizing w out place with
  | zero => rfl
  | succ n ih => simp only [segment, powerWord, loop, ih]

theorem powerWord_append (pre : Layout) (m n w : Nat) :
    powerWord pre (m+n) w = powerWord pre n (powerWord pre m w) := by
  induction m generalizing w with
  | zero => simp only [Nat.zero_add, powerWord]
  | succ m ih =>
      rw [Nat.succ_add, powerWord, powerWord, ih]

theorem powerWord_preserves {P : Nat → Prop} (pre : Layout)
    (hstep : ∀ w, P w → P (step pre w)) (i w : Nat) (hw : P w) :
    P (powerWord pre i w) := by
  induction i generalizing w with
  | zero => exact hw
  | succ i ih =>
      rw [powerWord]
      exact ih (step pre w) (hstep w hw)

theorem powerWord_valid (i w : Nat) (hw : Valid 65536 w) :
    Valid 65536 (powerWord (layout 8) i w) :=
  powerWord_preserves (P := Valid 65536) (layout 8)
    (fun u hu => (implements_step8 u hu).1) i w hw

theorem read_slice (code start count i : Nat) (hi : i<count) :
    radixMoment (momentSlice code start count) i = radixMoment code (start+i) := by
  unfold radixMoment momentSlice
  rw [Nat.one_shiftLeft, show 4 = 2^2 by decide]
  apply Nat.eq_of_testBit_eq
  intro j
  simp only [Nat.testBit_mod_two_pow, Nat.testBit_shiftRight, Nat.mul_add]
  by_cases h : j < 2
  · simp [h, show 2*i+j < 2*count by omega, Nat.add_assoc]
  · simp [h]

theorem checked_endpoints (k : Nat) (h : checkChunk k = true) :
    powerWord (layout 8) (chunkLength k) (checkpoint k) = checkpoint (k+1) ∧
    momentsWord (layout 8) (chunkLength k) (checkpoint k) =
      momentSlice momentCode (k*chunkWidth) (chunkLength k) := by
  simpa only [checkChunk, Bool.and_eq_true, beq_iff_eq, segment_spec,loop_spec,
    Prod.fst,Prod.snd,one_mul,zero_add] using h

theorem checkpoint_prefix (h : ∀ k : Fin chunkCount, checkChunk k.val = true)
    (k : Nat) (hk : k < chunkCount) :
    powerWord (layout 8) (k*chunkWidth) 1 = checkpoint k := by
  induction k with
  | zero => rfl
  | succ k ih =>
      have hlt : k < chunkCount := by omega
      have hfull : chunkLength k = chunkWidth := by
        apply min_eq_left
        change 512 ≤ 13126-k*512
        change k+1 < 26 at hk
        omega
      have he := (checked_endpoints k (h ⟨k,hlt⟩)).1
      rw [Nat.succ_mul, powerWord_append, ih hlt, ← hfull]
      exact he

theorem moment_lane_of_chunks (h : ∀ k : Fin chunkCount, checkChunk k.val = true)
    (i : Nat) (hi : i < 13126) :
    radixMoment momentCode i = lane (powerWord (layout 8) i 1) 0 := by
  let k := i/chunkWidth
  let r := i%chunkWidth
  have hkr : k*chunkWidth+r=i := by
    exact Nat.div_add_mod' i chunkWidth
  have hk : k < chunkCount := by
    change i/512 < 26
    omega
  have hr : r < chunkLength k := by
    change i%512 < min 512 (13126-i/512*512)
    omega
  have he := (checked_endpoints k (h ⟨k,hk⟩)).2
  have hw : Valid 65536 (checkpoint k) := by
    rw [← checkpoint_prefix h k hk]
    exact powerWord_valid _ _ (valid_single 0 (by decide))
  have hread := read_momentsWord (chunkLength k) r (checkpoint k) hr hw
  rw [he, read_slice _ _ _ _ hr, hkr] at hread
  rw [← checkpoint_prefix h k hk, ← powerWord_append, hkr] at hread
  exact hread

theorem moment_eq_of_chunks
    (h : ∀ k : Fin chunkCount, checkChunk k.val = true)
    (hstep : ∀ s : Frontier 7, stepLin (layout 8) (single (frontierCode s)) =
      ∑ m : Moves (compulsory s), single (frontierCode (OMA.P_oeis_a259776.applyMove _ m)))
    (i : Nat) (hi : i < 13126) :
    (radixMoment momentCode i : ZMod 3) = (OMA.S_oeis_a259781.sequence i : ZMod 3) := by
  have hc : decodeWord 1 = single (frontierCode (empty 7)) := by
    rw [frontierCode_empty]
    exact decode_single 0
  rw [moment_lane_of_chunks h i hi, ← card_completion_eq_sequence]
  change decodeWord (powerWord (layout 8) i 1) 0 = _
  rw [powerWord_decode i 1 (valid_single 0 (by decide)), hc, powerWord_counts hstep]

end A259781Packed

namespace A259781Packed

open OMA.P_oeis_a259776
open Classical

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem momentBlock0 : checkChunk 0 = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem momentBlock1 : checkChunk 1 = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem momentBlock2 : checkChunk 2 = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem momentBlock3 : checkChunk 3 = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem momentBlock4 : checkChunk 4 = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem momentBlock5 : checkChunk 5 = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem momentBlock6 : checkChunk 6 = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem momentBlock7 : checkChunk 7 = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem momentBlock8 : checkChunk 8 = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem momentBlock9 : checkChunk 9 = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem momentBlock10 : checkChunk 10 = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem momentBlock11 : checkChunk 11 = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem momentBlock12 : checkChunk 12 = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem momentBlock13 : checkChunk 13 = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem momentBlock14 : checkChunk 14 = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem momentBlock15 : checkChunk 15 = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem momentBlock16 : checkChunk 16 = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem momentBlock17 : checkChunk 17 = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem momentBlock18 : checkChunk 18 = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem momentBlock19 : checkChunk 19 = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem momentBlock20 : checkChunk 20 = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem momentBlock21 : checkChunk 21 = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem momentBlock22 : checkChunk 22 = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem momentBlock23 : checkChunk 23 = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem momentBlock24 : checkChunk 24 = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem momentBlock25 : checkChunk 25 = true := by decide +kernel

private theorem checkedNumerics :
    (∀ k : Fin chunkCount, checkChunk k.val = true) := by
  · intro k
    fin_cases k
    · exact momentBlock0
    · exact momentBlock1
    · exact momentBlock2
    · exact momentBlock3
    · exact momentBlock4
    · exact momentBlock5
    · exact momentBlock6
    · exact momentBlock7
    · exact momentBlock8
    · exact momentBlock9
    · exact momentBlock10
    · exact momentBlock11
    · exact momentBlock12
    · exact momentBlock13
    · exact momentBlock14
    · exact momentBlock15
    · exact momentBlock16
    · exact momentBlock17
    · exact momentBlock18
    · exact momentBlock19
    · exact momentBlock20
    · exact momentBlock21
    · exact momentBlock22
    · exact momentBlock23
    · exact momentBlock24
    · exact momentBlock25

theorem moment_eq (i : Nat) (hi : i < 13126) :
    ((radixMoment momentCode i : Nat) : ZMod 3) = (OMA.S_oeis_a259781.sequence i : ZMod 3) := by
  exact moment_eq_of_chunks checkedNumerics Axis.exact_basis i hi

end A259781Packed

theorem OMA.solution : type_of% @OMA.S_oeis_a259781.main :=
  A259781Finish.from_moments fun i hi => by
    change (((momentCode / 4^i) % 4 : Nat) : ZMod 3) = _
    rw [← A259781Packed.radix_digit]
    exact A259781Packed.moment_eq i hi
