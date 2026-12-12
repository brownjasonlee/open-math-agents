import Mathlib

/-!
# The Gömböc and monostatic objects

Source: https://mathoverflow.net/questions/32068
Credit: Robin Saunders, formalization by @brownjasonlee

All the unit-volume candidates tie. The safety margin vanishes for each one.
We state this in epsilon form with a strict uniform bound for the one-sided
boundary distance. Competitors, as in the question, need not have unit volume.

Use the usual convex defining function description of a smooth convex solid
containing the origin in its interior. The body is F ≤ 1, the boundary F = 1.
This permits the Minkowski gauge of any such body, smooth off the origin
by radial transversality. Conversely convexity and F(0) = 0 make 1 a regular
level (the outward radial derivative there is at least one). The choice of a
defining function carries no weight in the distance or centroid.

Translate the given solid to its centroid. The comparison solids also contain
the origin and their own centers of mass are computed anew with uniform density.
Stable means a local minimum, without a nondegeneracy or strictness requirement.
-/

namespace OMA.S_mo_32068
open MeasureTheory Set
open scoped ContDiff
noncomputable section

abbrev E := EuclideanSpace ℝ (Fin 3)
def body (F : E → ℝ) := {x | F x ≤ 1}
def skin (F : E → ℝ) := {x | F x = 1}
def center (F : E → ℝ) : E :=
  (volume.real (body F))⁻¹ • ∫ x in body F, x
structure Solid (F : E → ℝ) : Prop where
  zero : F 0 = 0
  cont : Continuous F
  smooth : ∀ x, x ≠ 0 → ContDiffAt ℝ ∞ F x
  cvx : ConvexOn ℝ univ F
  compact : IsCompact (body F)
def stable (F : E → ℝ) (p : E) : Prop :=
  p ∈ skin F ∧ IsLocalMinOn (fun x => dist x (center F)) (skin F) p

theorem main : ∀ F : E → ℝ, Solid F → volume.real (body F) = 1 →
    center F = 0 → (∃! p, stable F p) →
    ∀ ε : ℝ, 0 < ε → ∃ G : E → ℝ, Solid G ∧
      (∃ p q, stable G p ∧ stable G q ∧ p ≠ q) ∧
      ∃ r : ℝ, r < ε ∧ ∀ x ∈ skin F, ∃ y ∈ skin G, dist x y ≤ r := by
  sorry
end
end OMA.S_mo_32068
