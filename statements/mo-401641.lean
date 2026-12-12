import Mathlib

/-!
# The critical parameter for the full Dirichlet problem in polar coordinates

Source: https://mathoverflow.net/questions/401641
Credit: @brownjasonlee

The answer for the stated boundary condition is that the set of positive
parameters admitting a bounded nonnegative classical solution is empty.
In particular it cannot have a positive threshold of the proposed kind.

We read the displayed value at the rim in the usual classical Dirichlet
sense, with zero interior trace at every angle. Only a radial limit for
each fixed angle is required. A kinetic exit problem prescribing only
outgoing data, or assigning zero at the boundary with no interior trace,
is a different question. The singular differential operator is imposed
only for 0 < r < 1. Angles are periodically extended. No regularity at
the center beyond bounded values is imposed.
-/

open Real Set Filter Topology
namespace OMA.S_mo_401641

def interiorEquation (β γ : ℝ) (T : ℝ → ℝ → ℝ) : Prop :=
  ContinuousOn (Function.uncurry T) (Ioo (0:ℝ) 1 ×ˢ univ) ∧
  ∀ r ∈ Ioo (0:ℝ) 1, ∀ ψ : ℝ,
    DifferentiableAt ℝ (fun t => T t ψ) r ∧
    DifferentiableAt ℝ (T r) ψ ∧
    DifferentiableAt ℝ (deriv (T r)) ψ ∧
    cos ψ * deriv (fun t => T t ψ) r +
      (γ-1)/r * sin ψ * deriv (T r) ψ +
      β/2 * deriv (deriv (T r)) ψ = -1

def boundedSolution (β γ : ℝ) (T : ℝ → ℝ → ℝ) : Prop :=
  interiorEquation β γ T ∧
  (∃ M : ℝ, ∀ r ∈ Icc (0:ℝ) 1, ∀ ψ, 0 ≤ T r ψ ∧ T r ψ ≤ M) ∧
  (∀ r ∈ Icc (0:ℝ) 1, Function.Periodic (T r) (2*π)) ∧
  (∀ ψ, T 1 ψ = 0 ∧ Tendsto (fun r => T r ψ) (𝓝[<] (1:ℝ)) (𝓝 0))

theorem main : ∀ β γ : ℝ, 0 < β → 0 < γ → ¬ ∃ T, boundedSolution β γ T := by
  sorry

end OMA.S_mo_401641
