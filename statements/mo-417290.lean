import Mathlib

/-!
# Diameter of an independent uniform spherical sample

Source: Uzu Lim, https://mathoverflow.net/questions/417290 (CC BY-SA 4.0).
Formalization credit: @brownjasonlee.

The question asks for the probability that every pair of n independent uniform
points on the unit d-sphere has chordal distance at most r. The formula below
uses only finite counts in an ordinary Euclidean lattice. In the limit their
ratio gives the exact probability, including equality at the specified radius.
The counts grow rapidly with dimension and sample size.
-/
namespace OMA.S_mo_417290
open Set MeasureTheory Metric Filter
open scoped ENNReal Topology InnerProductSpace

abbrev Space (d : ℕ) := EuclideanSpace ℝ (Fin (d+1))
abbrev Sphere (d : ℕ) := Metric.sphere (0 : Space d) 1
abbrev Node (d q : ℕ) := Fin (d+1) → Fin q

/-- Normalized surface measure on the unit sphere. -/
noncomputable def uniform (d : ℕ) : Measure (Sphere d) :=
  let σ := (volume : Measure (Space d)).toSphere
  (σ univ)⁻¹ • σ

noncomputable def center {d q : ℕ} (a : Node d q) : Space d :=
  WithLp.toLp 2 (fun j => (2 * (a j : ℝ) + 1) / q - 1)

/-- Count ordered n-tuples of grid centers. The squared-norm and dot-product
tests include explicit allowances for the displacement from a point to its center. -/
noncomputable def count (n d q : ℕ) (t : ℝ) : ℕ := by
  classical
  let ε := 2*((d:ℝ)+1)/q
  exact (Finset.univ.filter (fun a : Fin n → Node d q =>
    (∀ i, ‖center (a i)‖^2-1 ≤ ε) ∧
    (∀ i j, t*(‖center (a i)‖*‖center (a j)‖)-⟪center (a i),center (a j)⟫_ℝ ≤ 2*ε))).card

/-- At t = -1 the pair test is automatic, so the denominator counts all
ordered tuples of eligible ball centers. The product law on the right is iid. -/
theorem main : ∀ (n d : ℕ), 0 < n → ∀ r : ℝ, 0 < r →
    Tendsto (fun k : ℕ => (count n d (k+1) (1-(min r 2)^2/2) : ℝ) / count n d (k+1) (-1))
      atTop (𝓝 ((Measure.pi fun _ : Fin n => uniform d).real
        {u | ∀ i j, dist (u i) (u j) ≤ r})) := by
  sorry

end OMA.S_mo_417290
