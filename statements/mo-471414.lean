import Mathlib

/-!
# How powerful are sequences of Steiner symmetrizations?

Source: https://mathoverflow.net/questions/471414
Credit: cnikbesku, formalization by @brownjasonlee

We address the deterministic question in the post, with T the existence of
the limit in the stated symmetric-difference distance. The post invites a
condition C and specifically proposes a constant angle between consecutive
directions. We give both a sufficient condition and a counterexample to
that proposed condition. There is no probability law in this version.

Use unit representatives of projective directions and the standard centered
open interval of the prescribed length on each parallel line. The first
conclusion is exact eventual stationarity for every order from a fixed
finite orthogonal family, even with repetitions and sign changes. The
second gives an open ball in dimension three and unit normals making the
same angle π/2 at every step, with no limit even in measure. The positive
result concerns existence of the limit, not its being a ball.
-/

namespace OMA.S_mo_471414
open MeasureTheory Set Filter Topology
open scoped RealInnerProductSpace ENNReal symmDiff
noncomputable section

abbrev Space (n : ℕ) := EuclideanSpace ℝ (Fin n)
variable {n : ℕ}

def proj (p x : Space n) := x - ⟪p,x⟫ • p
def slice (p : Space n) (A : Set (Space n)) (x : Space n) :=
  {t : ℝ | proj p x + t • p ∈ A}
def steiner (p : Space n) (A : Set (Space n)) :=
  {x : Space n | ENNReal.ofReal (2 * |⟪p,x⟫|) < volume (slice p A x)}
def runS (p : ℕ → Space n) (A : Set (Space n)) : ℕ → Set (Space n)
  | 0 => A
  | k+1 => steiner (p k) (runS p A k)

theorem main :
    (∀ (n : ℕ) (D : Finset (Space n)), (∀ d ∈ D, ‖d‖ = 1) →
      (∀ d ∈ D, ∀ e ∈ D, d ≠ e → ⟪d,e⟫ = 0) →
      ∀ p : ℕ → Space n, (∀ k, ∃ d ∈ D, p k = d ∨ p k = -d) →
      ∀ A : Set (Space n), ∃ N : ℕ, ∀ k ≥ N, runS p A k = runS p A N) ∧
    (∃ (p : ℕ → Space 3) (c : Space 3) (r : ℝ), 0 < r ∧
      0 < volume (Metric.ball c r) ∧ volume (Metric.ball c r) < ∞ ∧
      (∀ k, ‖p k‖ = 1) ∧ (∀ k, ⟪p k,p (k+1)⟫ = 0) ∧
      ∀ Y : Set (Space 3), ¬ Tendsto
        (fun k => volume (runS p (Metric.ball c r) k ∆ Y)) atTop (𝓝 0)) := by
  sorry
end
end OMA.S_mo_471414
