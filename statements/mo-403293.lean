import Mathlib

/-!
# Singular perturbation in a polar transport equation

Source: https://mathoverflow.net/questions/403293
Credit: GilbertDu, formalization by @brownjasonlee

The requested classical nonnegative solution does not exist for any
positive diffusion. This answers the perturbation question before taking
the limit. In the accompanying proof we also give a quantitative bound
on the error of approximations uniform as the diffusion tends to zero.

We use periodic angular coordinates and the ordinary Dirichlet meaning
of the rim values, with convergence along each fixed radial line. Merely
assigning zero at the rim without requiring that trace, or prescribing
only outgoing data, would give different problems. We impose the PDE
only away from the polar singularity and the outer boundary.

At tolerance η we allow values down to -η, error at most η in the PDE
and rim values of absolute value at most η. Thus tolerance zero encodes
the exact data. No uniform upper bound on u is assumed.
-/

namespace OMA.S_mo_403293
open Real Set Filter Topology

def approximates (ε γ η : ℝ) (u : ℝ → ℝ → ℝ) : Prop :=
  ContinuousOn (Function.uncurry u) (Ioo (0:ℝ) 1 ×ˢ univ) ∧
  (∀ r ∈ Ioo (0:ℝ) 1, ∀ ψ : ℝ,
    DifferentiableAt ℝ (fun t => u t ψ) r ∧
    DifferentiableAt ℝ (u r) ψ ∧
    DifferentiableAt ℝ (deriv (u r)) ψ ∧
    |cos ψ * deriv (fun t => u t ψ) r +
      γ/r * sin ψ * deriv (u r) ψ +
      ε * deriv (deriv (u r)) ψ + 1| ≤ η) ∧
  (∀ r ∈ Icc (0:ℝ) 1, ∀ ψ, -η ≤ u r ψ) ∧
  (∀ r ∈ Icc (0:ℝ) 1, Function.Periodic (u r) (2*π)) ∧
  (∀ ψ, |u 1 ψ| ≤ η ∧ Tendsto (fun r => u r ψ) (𝓝[<] (1:ℝ)) (𝓝 (u 1 ψ)))

theorem main : ∀ ε γ : ℝ, 0 < ε → 0 < γ → ¬ ∃ u, approximates ε γ 0 u := by
  sorry

end OMA.S_mo_403293
