import Mathlib
/-!
# Equal-diameter triangular dissections of a convex polygon
Source: https://mathoverflow.net/questions/392596
A counterclockwise polygon is given by its ordinary fan from a vertex.
A dissection is a list of positive-area triangles with the same winding
multiplicity as this fan. This standard planar-chain convention permits
subdivision points on shared edges. Horizontal-ray winding is one in a
counterclockwise triangle's interior and zero outside. Thus equality gives
exact coverage and disjoint interiors, with shared boundaries allowed.
Squared Euclidean diameter is the maximum of the three squared edge lengths.
-/
namespace OMA.S_mo_392596
abbrev Pt := ℝ × ℝ
structure Tile where
  a : Pt
  b : Pt
  c : Pt
def turn (a b c : Pt) := (b.1-a.1)*(c.2-a.2)-(b.2-a.2)*(c.1-a.1)
def sqDist (a b : Pt) := (b.1-a.1)^2+(b.2-a.2)^2
noncomputable def sizeSq (t : Tile) := max (sqDist t.a t.b) (max (sqDist t.b t.c) (sqDist t.c t.a))
def oriented (t : Tile) := 0<turn t.a t.b t.c
noncomputable def ray (a b z : Pt) : ℤ :=
  (if a.2≤z.2 ∧ z.2<b.2 ∧ 0<turn a b z then 1 else 0) -
  (if b.2≤z.2 ∧ z.2<a.2 ∧ 0<turn b a z then 1 else 0)
noncomputable def wind (t : Tile) (z : Pt) := ray t.a t.b z+ray t.b t.c z+ray t.c t.a z
noncomputable def coverage (ts : List Tile) (z : Pt) := (ts.map (fun t => wind t z)).sum
def valid (input pieces : List Tile) (diam : ℝ) := 0<diam ∧
  (∀ t ∈ pieces, oriented t ∧ sizeSq t=diam^2) ∧ ∀ z, coverage pieces z=coverage input z

theorem main : ∀ input : List Tile, (∀ t ∈ input, oriented t) →
    (∀ᶠ m : ℕ in Filter.atTop, ∃ pieces, valid input pieces (1/m)) ∧
    (∃ (best : List Tile) (d : ℝ), valid input best d ∧
      ∀ (other : List Tile) (e : ℝ), valid input other e → best.length ≤ other.length) := by sorry
end OMA.S_mo_392596
