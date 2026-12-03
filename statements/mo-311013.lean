import Mathlib
/-! Source: https://mathoverflow.net/questions/311013
Formalization credit: @brownjasonlee. Elkies's given existence theorem supplies
an interior point with the prescribed ratios. This result computes its
normalized barycentrics from the vertices and weights, starting at (1,1,1).
The input triangle can be constructed from its sides by the cosine law. -/
namespace OMA.S_mo_311013
open Filter
open scoped Topology
noncomputable section
abbrev Plane := EuclideanSpace ℝ (Fin 2)
abbrev Vec := Fin 3 → ℝ
def firstEdge (T : Fin 3 → Plane) (i : Fin 3) := T i - T (i+1)
def secondEdge (T : Fin 3 → Plane) (i : Fin 3) := T i - T (i+2)
def portion (T : Fin 3 → Plane) (u : Vec) (i : Fin 3) : ℝ :=
  let e := firstEdge T i
  let f := secondEdge T i
  ‖e-f‖*(u i+u (i+1)+u (i+2)) + ‖u i • e + u (i+2) • (e-f)‖ +
    ‖u i • f + u (i+1) • (-(e-f))‖
def update (T : Fin 3 → Plane) (w u : Vec) : Vec := fun i => w i * portion T u i
def coordinate (T : Fin 3 → Plane) (w : Vec) (n : ℕ) (i : Fin 3) : ℝ :=
  let u := (update T w)^[n] (fun _ => 1)
  u i / ∑ j, u j
def proper (T : Fin 3 → Plane) := ∀ i, let e := firstEdge T i; let f := secondEdge T i
  0 < ‖e‖ ∧ 0 < ‖f‖ ∧ 0 < ‖e-f‖ ∧ ‖e‖ < ‖f‖+‖e-f‖ ∧ ‖f‖ < ‖e‖+‖e-f‖
/-- The common twice-area of the full triangle cancels from the inradius ratios. -/
theorem main : ∀ (T : Fin 3 → Plane) (w : Vec), proper T → (∀ i, 0 < w i) →
    ∀ (v : Vec), (∀ i, 0 < v i) → (∑ i, v i) = 1 →
    (∃ r : ℝ, 0 < r ∧ ∀ i, v i / portion T v i = r*w i) →
    ∀ i, Tendsto (fun n => coordinate T w n i) atTop (𝓝 (v i)) := by sorry
end
end OMA.S_mo_311013
