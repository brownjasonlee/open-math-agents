import Mathlib

/-!
# Opposite boundary values and the proposed Fourier limit

Source: https://mathoverflow.net/questions/373409
Credit: @brownjasonlee

The unrestricted distributional transform in the question need not
exist. Failure of weak convergence in tempered distributions already
precludes the proposed general formula, even with positive real powers.

Here d = n+2. Use time x₀ and spatial coordinates (x₁+x₀,x₂,...).
This shear has determinant one. In these coordinates the phase in
the question is the ordinary Fourier phase at dual coordinates
((E-p₁)/(2π),-p₁/(2π),-p₂/(2π),...). The fixed invertible reindexing
does not affect existence in tempered distributions. Mathlib uses
the negative sign and cycles per unit. The dual pairing is bilinear.

To allow any possible issue at the origin, require only that each
regularized distribution agree with the displayed integrand against
smooth compact tests supported off zero. No restriction is imposed
on terms supported at the origin. We ask for convergence only against
each fixed Schwartz test. No subtraction on the nonzero light cone
or continuation in the exponents is part of the displayed limit.
-/

open Filter Topology MeasureTheory
open scoped FourierTransform
noncomputable section
namespace OMA.S_mo_373409

abbrev Space (n : ℕ) := EuclideanSpace ℝ (Fin (n+2))

def form {n : ℕ} (x : Space n) : ℝ :=
  (x 1 + x 0)^2 + (∑ j : Fin n, x j.succ.succ ^ 2) - (x 0)^2

def kernel {n : ℕ} (α Δ ε : ℝ) (x : Space n) : ℂ :=
  ((form x : ℂ) - Complex.I * ε * x 0) ^ (-(α:ℂ)) *
  ((form x : ℂ) + Complex.I * ε * x 0) ^ (-(Δ:ℂ))

def agrees {n : ℕ} (α Δ ε : ℝ) (T : TemperedDistribution (Space n) ℂ) : Prop :=
  ∀ φ : SchwartzMap (Space n) ℂ,
    HasCompactSupport (φ : Space n → ℂ) → (0 : Space n) ∉ tsupport (φ : Space n → ℂ) →
    Integrable (fun x => φ x * kernel α Δ ε x) ∧
    T φ = ∫ x, φ x * kernel α Δ ε x

def hasLimit (n : ℕ) (α Δ : ℝ) : Prop :=
  ∃ (T : ℝ → TemperedDistribution (Space n) ℂ) (U : TemperedDistribution (Space n) ℂ),
    (∀ ε, 0 < ε → agrees α Δ ε (T ε)) ∧
    ∀ φ : SchwartzMap (Space n) ℂ,
      Tendsto (fun ε => T ε (𝓕 φ)) (𝓝[>] (0:ℝ)) (𝓝 (U φ))

theorem main : ¬ ∀ (n : ℕ) (α Δ : ℝ), 0 < α → 0 < Δ → hasLimit n α Δ := by
  sorry

end OMA.S_mo_373409
