import Mathlib

/-!
# Numerical analytic continuation and asymptotics from a finite Taylor jet

Source: https://mathoverflow.net/questions/446163
Credit: @brownjasonlee

The question asks for a method, with freely chosen order, not a prescribed
rate. We give a finite estimator with convergence in exact arithmetic.
The vertical line of possible poles meets the real axis at a regular point
(the function is finite there). We use only the limits as the real part
goes to either infinity implied by the stated exponential estimates.
The method needs neither the decay rates nor the line location, and works
regardless of monotonicity, reality or coefficient growth. In particular
this covers the increasing tanh illustration as well as decreasing examples.

Use the derivative convention for the input jet (multiply the coefficient
of degree k by k!). Under z = -s log(1-w), the triangular recurrence computes
the transformed derivatives at zero. Each order N sum reads only indices < N.
-/

open Filter Topology
noncomputable section
namespace OMA.S_mo_446163

def row (jet : ℕ → ℂ) (s : ℝ) : ℕ → ℕ → ℂ
  | 0, k => jet k
  | n + 1, k => s * row jet s n (k + 1) + n * row jet s n k

def point (s t : ℝ) := 1 - Real.exp (-t / s)

def estimate (jet : ℕ → ℂ) (s t : ℝ) (N : ℕ) : ℂ :=
  ∑ n ∈ Finset.range N, (n.factorial : ℂ)⁻¹ * ((point s t : ℂ) ^ n * row jet s n 0)

/-- Ratio to an intermediate Cauchy circle. -/
def ratio (s t : ℝ) := point s t / ((1 + point s t) / 2)

/-- First order passing a geometric tail test. -/
def order (s t : ℝ) : ℕ :=
  sInf {N : ℕ | ratio s t ^ N < s * (1 - ratio s t)}

/-- One universal schedule. The intermediate estimate also works with any
sufficiently small positive scale and any nonnegative target distance. -/
def predict (jet : ℕ → ℂ) (n : ℕ) : ℂ :=
  let s : ℝ := 1 / (n + 1 : ℝ)
  estimate jet s n (order s n)

theorem main :
    ∀ (f : ℂ → ℂ) (a : ℝ) (L M : ℂ),
    (∀ z : ℂ, z.re ≠ a → AnalyticAt ℂ f z) →
    AnalyticAt ℂ f (a : ℂ) →
    Tendsto f (comap Complex.re atTop) (𝓝 L) →
    Tendsto f (comap Complex.re atBot) (𝓝 M) →
    let jet := fun k => iteratedDeriv k f 0
    (∃ δ C : ℝ, 0 < δ ∧ 0 < C ∧ ∀ s : ℝ, 0 < s → s < δ →
      ∀ t : ℝ, 0 ≤ t → ∀ N : ℕ, order s t ≤ N →
        ‖estimate jet s t N - f t‖ ≤ C * s) ∧
    Tendsto (predict jet) atTop (𝓝 L) := by
  sorry

end OMA.S_mo_446163
