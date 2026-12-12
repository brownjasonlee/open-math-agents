import Mathlib

/-!
# Failure of equioscillation in planar minimax approximation

Source: https://mathoverflow.net/questions/164903
Credit: @brownjasonlee

Use the edited question's directed Euclidean distance to the implicit
curve, with fixed endpoints. At every degree bound there is a continuous
implicit equation with both endpoints on the same path component for which
an optimal polynomial has strictly one-sided error on the open interval
and a single point of maximum distance. Thus even two alternating extrema
are not necessary in the stated generality.

We compare squared distances directly. Every competitor has a parameter
at distance at least one from the entire zero set. The displayed minimizer
has distance strictly below one except at the midpoint, where it is one.
-/

open Set Polynomial
noncomputable section
namespace OMA.S_mo_164903

def admissible (d : ℕ) (u v : ℝ[X]) : Prop :=
  u.natDegree ≤ d ∧ v.natDegree ≤ d ∧
  u.eval 0 = -1 ∧ v.eval 0 = 0 ∧ u.eval 1 = 1 ∧ v.eval 1 = 0

def sqDist (x y : ℝ) (p : ℝ × ℝ) : ℝ :=
  (x - p.1)^2 + (y - p.2)^2

theorem main : ∀ d : ℕ, 1 ≤ d →
    ∃ f : ℝ × ℝ → ℝ, Continuous f ∧
      JoinedIn {p | f p = 0} (-1, 0) (1, 0) ∧
      (∀ u v, admissible d u v → ∃ t ∈ Icc (0 : ℝ) 1,
        ∀ p, f p = 0 → 1 ≤ sqDist (u.eval t) (v.eval t) p) ∧
      ∃ u v, admissible d u v ∧
        (∀ t ∈ Ioo (0 : ℝ) 1, f (u.eval t, v.eval t) < 0) ∧
        (∀ t ∈ Icc (0 : ℝ) 1, ∃ p, f p = 0 ∧
          sqDist (u.eval t) (v.eval t) p ≤ 1 ∧
          (t ≠ 1/2 → sqDist (u.eval t) (v.eval t) p < 1)) ∧
        (∀ p, f p = 0 → 1 ≤ sqDist (u.eval (1/2)) (v.eval (1/2)) p) := by
  sorry

end OMA.S_mo_164903
