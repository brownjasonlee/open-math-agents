import Mathlib

/-!
# Summing the residues at infinity of the iterated lacunary series

Source: https://mathoverflow.net/questions/443733
Credit: @brownjasonlee

We compute the total specified by the question by transforming it to
an absolutely convergent sum of ordinary simple-pole coefficients.
Take x = exp a, with re a < 0. This covers 0 < |x| < 1 with any
consistent choice of logarithm. The forward sum is ordinary and the
second sum uses the Cesàro means of its partial sums, starting at zero.
The endpoint correction is -x/2. A zero coefficient means the apparent
pole is removable. No individual contours at infinity need be assigned
a value.
-/

open Filter Topology Finset
noncomputable section
namespace OMA.S_mo_443733

def tower (a : ℂ) (t : ℝ) : ℂ :=
  Complex.exp (a * (Real.exp (Real.log 2 * Real.exp (Real.log 2 * t)) : ℂ))

def kernel (a : ℂ) (t : ℝ) : ℂ := tower a (2*t) - tower a (2*t+1)

def point (m : ℤ) : ℂ := 2 * (Real.pi : ℂ) * (m : ℂ) * Complex.I

def numerator (a z : ℂ) : ℂ :=
  ∫ t : ℝ, Complex.exp (-z * (t : ℂ)) * kernel a t

def transform (a z : ℂ) : ℂ := numerator a z / (1 - Complex.exp (-z))

theorem main : ∀ a : ℂ, a.re < 0 →
    Summable (fun n : ℕ => (-1 : ℂ)^n * tower a n) ∧
    Summable (fun m : ℤ => numerator a (point m)) ∧
    (∀ m : ℤ, AnalyticAt ℂ (numerator a) (point m) ∧
      HasDerivAt (fun z : ℂ => 1 - Complex.exp (-z)) 1 (point m) ∧
      1 - Complex.exp (-point m) = 0 ∧
      Tendsto (fun z => (z - point m) * transform a z)
        (𝓝[≠] (point m)) (𝓝 (numerator a (point m)))) ∧
    Tendsto (fun N : ℕ => (N : ℂ)⁻¹ * ∑ j ∈ range N, ∑ n ∈ range j,
      (-1 : ℂ)^(n+1) * tower a (-((n+1 : ℕ) : ℝ))) atTop
        (𝓝 ((∑' m : ℤ, numerator a (point m)) - Complex.exp a/2 -
          (∑' n : ℕ, (-1 : ℂ)^n * tower a n))) := by
  sorry

end OMA.S_mo_443733

