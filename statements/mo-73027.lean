import Mathlib

/-!
# Packing congruent spherical curves

J. M.'s MathOverflow question 73027 asks for conditions on a parametrized
spherical curve that permit n disjoint copies. Coordinates may be obtained from
longitude and colatitude. We use ordinary rotations about the sphere's center.
Formalization by @brownjasonlee.

Each compact subarc is supplied by any sequence of points dense in it. The
trace is the union of these closed subarcs; the whole curve need not be closed.
For a single compact curve the same subarc can be used throughout. Every
continuous parametrization on a real interval admits such an exhaustion.

The criterion tests successively larger finite samples. Fix a positive
clearance for each pair of subarcs on distinct copies. At every finite stage
the rotation matrices may be chosen afresh. Each test consists of finitely many
real polynomial constraints on 9n bounded entries: max-coordinate distance at
least d is a disjunction of six linear inequalities. The equivalence gives an
exact criterion even if the distance between two entire open curves is zero.
For a compact curve with known sample covering radii tending to zero, the
second criterion needs just one successful finite stage. The final construction
places arbitrarily many copies of every curve having at most one point at each
height and missing the poles. In particular this applies to pole-free spirals.
-/

namespace OMA.S_mo_73027
open Set
abbrev Point := Fin 3 → ℝ
abbrev Entry := Set.Icc (-1 : ℝ) 1
abbrev Box := Fin 3 → Fin 3 → Entry

def mat (b : Box) : Matrix (Fin 3) (Fin 3) ℝ := fun i j => b i j
def proper (b : Box) : Prop :=
  (∀ i j, (∑ k, mat b k i * mat b k j) = if i = j then 1 else 0) ∧
  (mat b).det = 1
abbrev Rot := {b : Box // proper b}
def act (b : Rot) (x : Point) : Point := fun i => ∑ j, mat b.val i j * x j
def onSphere (x : Point) : Prop := ∑ i, (x i)^2 = 1

def arc (q : ℕ → ℕ → Point) (r : ℕ) := closure (range (q r))
def traceSet (q : ℕ → ℕ → Point) := ⋃ r, arc q r
def fits (n : ℕ) (S : Set Point) : Prop :=
  ∃ R : Fin n → Rot, ∀ i j, i ≠ j → Disjoint (act (R i) '' S) (act (R j) '' S)

def passes {n : ℕ} (q : ℕ → ℕ → Point) (d : Fin n → Fin n → ℕ → ℕ → ℝ)
    (m : ℕ) (R : Fin n → Rot) : Prop :=
  ∀ i j, i ≠ j → ∀ r ≤ m, ∀ s ≤ m, ∀ a ≤ m, ∀ b ≤ m,
    d i j r s ≤ dist (act (R i) (q r a)) (act (R j) (q s b))

def generalTest (n : ℕ) (q : ℕ → ℕ → Point)
    : Prop := (∀ r a, onSphere (q r a)) → (
    fits n (traceSet q) ↔
      ∃ d : Fin n → Fin n → ℕ → ℕ → ℝ, (∀ i j r s, 0 < d i j r s) ∧
        ∀ m, ∃ R : Fin n → Rot, passes q d m R)

def compactTest (n : ℕ) (u : ℕ → Point) (e : ℕ → ℝ) : Prop :=
  let C := closure (range u)
  (∀ a, onSphere (u a)) → Filter.Tendsto e Filter.atTop (nhds 0) →
  (∀ m x, x ∈ C → ∃ a ≤ m, dist x (u a) ≤ e m) →
  (fits n C ↔ ∃ m, ∃ R : Fin n → Rot, ∀ i j, i ≠ j → ∀ a ≤ m, ∀ b ≤ m,
    6 * e m < dist (act (R i) (u a)) (act (R j) (u b)))

theorem main : (∀ n q, generalTest n q) ∧ (∀ n u e, compactTest n u e) ∧
    (∀ (S : Set Point) (n : ℕ), Set.InjOn (fun x : Point => x 2) S →
      (∀ x ∈ S, 0 < (x 0)^2 + (x 1)^2) → fits n S) := by
  sorry

end OMA.S_mo_73027
