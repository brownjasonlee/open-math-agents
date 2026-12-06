import Mathlib

/-!
# Measuring distances in a discrete-time smooth dynamical system

In MathOverflow 292215 the question is when the dynamics can supply a distance
compatible with the original topology. A distance determined by the map alone
should be invariant under smooth changes of coordinates which commute with the
map. The smooth dilation x ↦ 2x on the real line already precludes this: even
the weaker requirement that one step never increase distance is impossible.

There is a sharp positive result given any background distance for the
manifold topology. On compact spaces the forward iterates are equicontinuous at every point if
and only if there exists a compatible metric for which one step never
increases distances. The following supremum formula constructs one such
metric directly, without a compactness assumption. Truncation at one makes
the supremum finite on unbounded spaces. Formalization by @brownjasonlee.
-/

namespace OMA.S_mo_292215

variable {X : Type} [MetricSpace X]

def forwardEquicontinuous (f : X → X) : Prop :=
  ∀ x : X, ∀ ε : ℝ, 0 < ε → ∃ δ : ℝ, 0 < δ ∧ ∀ y : X, dist x y < δ →
    ∀ n : ℕ, dist ((f^[n]) x) ((f^[n]) y) < ε

def admissible (f : X → X) (D : X → X → ℝ) : Prop :=
  (∀ x, D x x = 0) ∧ (∀ x y, 0 ≤ D x y) ∧
  (∀ x y, D x y = 0 → x = y) ∧ (∀ x y, D x y = D y x) ∧
  (∀ x y z, D x z ≤ D x y + D y z) ∧
  (∀ x, ∀ ε : ℝ, 0 < ε → ∃ δ : ℝ, 0 < δ ∧ ∀ y, dist x y < δ → D x y < ε) ∧
  (∀ x, ∀ ε : ℝ, 0 < ε → ∃ δ : ℝ, 0 < δ ∧ ∀ y, D x y < δ → dist x y < ε) ∧
  (∀ x y, D (f x) (f y) ≤ D x y)

noncomputable def orbitDist (f : X → X) (x y : X) : ℝ :=
  ⨆ n : ℕ, min 1 (dist ((f^[n]) x) ((f^[n]) y))

theorem main :
    (∀ (X : Type) [MetricSpace X] (f : X → X),
      forwardEquicontinuous f ↔ admissible f (orbitDist f)) ∧
    (∀ (X : Type) [MetricSpace X] [CompactSpace X] (f : X → X),
      forwardEquicontinuous f ↔ ∃ D, admissible f D) ∧
    (¬ ∃ D, admissible (fun x : ℝ => 2*x) D) := by
  sorry
end OMA.S_mo_292215
