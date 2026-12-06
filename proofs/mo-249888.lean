import OMAStatements.S_mo_249888
import Mathlib

open OMA.S_mo_249888
namespace EditTable
variable {m : ℕ} (s : Word m) (k : ℕ)

lemma length_bounds (w : Word m) (j : ℕ) :
    w.length ≤ j + lev s w j ∧ j ≤ w.length + lev s w j := by
  induction w, j using lev.induct with
  | case1 j => simp [lev]
  | case2 a w => simp [lev]
  | case3 a w j h₁ h₂ h₃ =>
    simp only [lev, List.length_cons] at *
    omega

def encoded (w : Word m) : State k :=
  fun i => small k (lev s w (w.length-k+i.val))

lemma read_encoded (w : Word m) (j : ℕ) :
    readCell k w.length (encoded s k w) j = min (k+1) (lev s w j) := by
  unfold readCell
  split
  · rename_i h
    simp only [encoded,small]
    congr 2
    omega
  · rename_i h
    have := length_bounds s w j
    omega

lemma cell_encoded (a : Fin m) (w : Word m) (j : ℕ) :
    cell s k w.length (encoded s k w) a j = min (k+1) (lev s (a::w) j) := by
  induction j with
  | zero =>
    simp only [cell,read_encoded,lev]
    have h : lev s w 0 = w.length := by cases w <;> simp [lev]
    omega
  | succ j ih =>
    simp only [cell,read_encoded,ih,lev]
    omega

lemma step_encoded (w : Word m) (a : Fin m) :
    step s k w.length (encoded s k w) a = encoded s k (a::w) := by
  funext i
  apply Fin.ext
  simp only [step,cell_encoded,encoded,List.length_cons,small]
  omega

lemma initial_encoded : initial k = encoded s k [] := by
  funext i
  simp [initial,encoded,lev]

end EditTable

open OMA.S_mo_249888
namespace EditTable
variable {m : ℕ}

lemma words_mem (b : ℕ) (w : Word m) : w ∈ strings m b ↔ w.length ≤ b := by
  induction b generalizing w with
  | zero => simp [strings]
  | succ b ih =>
    cases w with
    | nil => simp [strings]
    | cons a w =>
      simp only [strings, Finset.mem_insert, List.cons_ne_nil, false_or,
        Finset.mem_image, Finset.mem_product, Finset.mem_univ, true_and,List.length_cons]
      constructor
      · rintro ⟨⟨x,v⟩,hv,eq⟩
        cases eq
        exact Nat.succ_le_succ ((ih _).mp hv)
      · exact fun hw => ⟨(a,w),(ih w).mpr (Nat.le_of_succ_le_succ hw),rfl⟩

lemma weighted (F : Word m → ℕ) (b : ℕ) :
    (∑ p ∈ strings m (b+1), F p) = F [] + ∑ a : Fin m, ∑ p ∈ strings m b, F (a::p) := by
  classical
  rw [strings, Finset.sum_insert (by simp)]
  congr 1
  rw [Finset.sum_image (by intro x _ y _ h; exact Prod.ext (List.cons.inj h).1 (List.cons.inj h).2)]
  rw [Finset.sum_product]

lemma cap_eq (a k : ℕ) : min (k+1) a = k ↔ a = k := by omega

lemma correct (s : Word m) (k b : ℕ) (w : Word m) :
    count s k b w.length (encoded s k w) =
      ∑ p ∈ strings m b, if lev s (p.reverse ++ w) s.length = k then 1 else 0 := by
  induction b generalizing w with
  | zero =>
    simp only [count,read_encoded,strings,Finset.sum_singleton,List.reverse_nil,List.nil_append]
    by_cases hh : lev s w s.length = k <;> simp [cap_eq,hh]
  | succ b ih =>
    rw [count,weighted]
    simp only [read_encoded,step_encoded, List.reverse_nil,List.nil_append]
    congr 1
    · by_cases hh : lev s w s.length = k <;> simp [cap_eq,hh]
    · apply Finset.sum_congr rfl
      intro a _
      change count s k b (a::w).length (encoded s k (a::w)) = _
      rw [ih]
      apply Finset.sum_congr rfl
      intro p _
      simp [List.reverse_cons,List.append_assoc]

end EditTable

theorem OMA.solution : type_of% @OMA.S_mo_249888.main := by
  intro m k s
  refine ⟨?_, EditTable.words_mem, ?_, ?_⟩
  · intro w h
    have lo := (EditTable.length_bounds s w.reverse s.length).1
    simpa only [List.length_reverse, ← h, OMA.S_mo_249888.editDist] using lo
  · simp [OMA.S_mo_249888.State]
  · rw [EditTable.initial_encoded s k]
    have h := EditTable.correct s k (s.length+k) []
    simp only [List.length_nil, List.append_nil, Finset.sum_boole, Nat.cast_id] at h
    refine h.trans ?_
    apply congrArg Finset.card
    ext w
    simp [OMA.S_mo_249888.editDist]
    exact ⟨fun hw => Finset.mem_filter.mpr hw, fun hw => Finset.mem_filter.mp hw⟩
