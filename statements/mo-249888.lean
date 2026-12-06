import Mathlib

/-!
# Counting strings at exact Levenshtein distance

MathOverflow 249888 asks for an efficient algorithm in target length n, alphabet
size m and edit radius k. We give an exact fixed-parameter algorithm, polynomial
in n and m for each k. The Levenshtein automaton approach was pointed out by
John Machacek, citing Schulz and Mihov. Formalization by @brownjasonlee.

A state retains capped distances for only 2k+1 consecutive prefix lengths.
The recurrence counts words, including the empty word, with a separate
transition per symbol. It can be evaluated as a table with n+k+1 layers and
at most (k+2)^(2k+1) states per layer. Each cell has m possible next symbols.
The dependence on k is exponential. The independent specification counts the
finite set of distinct words using ordinary unit-cost Wagner–Fischer distance.
-/

namespace OMA.S_mo_249888
variable {m : ℕ}
abbrev Word (m : ℕ) := List (Fin m)

def cost (s : Word m) (a : Fin m) (j : ℕ) : ℕ := if s[j]? = some a then 0 else 1

/-- The second argument is read last letter first. -/
def lev (s : Word m) : Word m → ℕ → ℕ
  | [], j => j
  | _::w, 0 => w.length+1
  | a::w, j+1 => min (lev s w (j+1)+1) (min (lev s (a::w) j+1) (lev s w j+cost s a j))
termination_by w j => w.length+j

def editDist (s w : Word m) := lev s w.reverse s.length

def strings (m : ℕ) : ℕ → Finset (Word m)
  | 0 => {[]}
  | b+1 => insert [] ((Finset.univ ×ˢ strings m b).image (fun p => p.1 :: p.2))

abbrev State (k : ℕ) := Fin (2*k+1) → Fin (k+2)

def small (k a : ℕ) : Fin (k+2) := ⟨min (k+1) a, by omega⟩

def readCell (k l : ℕ) (r : State k) (j : ℕ) : ℕ :=
  if h : l-k ≤ j ∧ j-(l-k) < 2*k+1 then r ⟨j-(l-k),h.2⟩ else k+1

def initial (k : ℕ) : State k := fun i => small k i.val

/-- Update a single entry of the capped Wagner–Fischer row. -/
def cell (s : Word m) (k l : ℕ) (r : State k) (a : Fin m) : ℕ → ℕ
  | 0 => min (k+1) (readCell k l r 0 + 1)
  | j+1 => min (k+1) (min (readCell k l r (j+1)+1)
      (min (cell s k l r a j+1) (readCell k l r j+cost s a j)))

def step (s : Word m) (k l : ℕ) (r : State k) (a : Fin m) : State k :=
  fun i => small k (cell s k l r a ((l+1-k)+i.val))

def count (s : Word m) (k : ℕ) : ℕ → ℕ → State k → ℕ
  | 0, l, r => if readCell k l r s.length = k then 1 else 0
  | b+1, l, r => (if readCell k l r s.length = k then 1 else 0) +
       ∑ a : Fin m, count s k b (l+1) (step s k l r a)

theorem main : ∀ (m k : ℕ) (s : Word m),
    (∀ w : Word m, editDist s w = k → w.length ≤ s.length+k) ∧
    (∀ b (w : Word m), w ∈ strings m b ↔ w.length ≤ b) ∧
    Fintype.card (State k) = (k+2)^(2*k+1) ∧
    count s k (s.length+k) 0 (initial k) =
      ((strings m (s.length+k)).filter (fun w => editDist s w = k)).card := by
  sorry
end OMA.S_mo_249888
