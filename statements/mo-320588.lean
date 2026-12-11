import Mathlib

/-!
# A finite sanity check for Miller ratios of Kummer functions

Source: https://mathoverflow.net/questions/320588
Credit: @brownjasonlee

Take b to be the lower denominator parameter of the two adjacent functions,
so in the question's notation b here is −b−1 there. The defining power
series is DLMF 13.2.2. We work over the reals away from parameter poles.

Transport the residual M(a,b+1,z) − r M(a,b,z), rather than an approximate
solution. The test uses just arithmetic on the input and a pair of weights.
Once the terminal parameter is large enough, center ± radius encloses the
true residual and the radius tends to zero. Thus every wrong proposed ratio
is rejected at finite depth, even if it satisfies a three-term recurrence
to high precision. Enclosing a residual also permits tolerance tests without
requiring exact equality in floating-point arithmetic.
-/

open Real Filter Topology
noncomputable section
namespace OMA.S_mo_320588

def coeff (a b z : ℝ) : ℕ → ℝ
  | 0 => 1
  | k+1 => coeff a b z k * ((a+k)*z / ((b+k)*(k+1 : ℝ)))

def M (a b z : ℝ) := ∑' k, coeff a b z k

def weights (a b z r : ℝ) : ℕ → ℝ × ℝ
  | 0 => (1,-r)
  | n+1 =>
    let t := b+n
    let w := weights a b z r n
    (-w.2 * (z/t) * ((t+1-a)/(t+1)), w.1 + w.2*(1+z/t))

def center (a b z r : ℝ) (n : ℕ) :=
  (weights a b z r n).1 + (weights a b z r n).2

def scale (a z : ℝ) := 2 * (|a|+1) * |z|

def radius (a b z r : ℝ) (n : ℕ) :=
  (|(weights a b z r n).1| + |(weights a b z r n).2|) * (scale a z / (b+n))

def ready (a b z : ℝ) (n : ℕ) := 0 < b+n ∧ scale a z ≤ b+n

theorem main :
    ∀ a b z r : ℝ, (∀ k : ℕ, b+k ≠ 0) →
    (∀ n : ℕ, ready a b z n →
      |M a (b+1) z - r * M a b z - center a b z r n| ≤ radius a b z r n) ∧
    Tendsto (radius a b z r) atTop (𝓝 0) ∧
    (M a b z ≠ 0 →
      (r ≠ M a (b+1) z / M a b z ↔
        ∃ n : ℕ, ready a b z n ∧ radius a b z r n < |center a b z r n|)) := by
  sorry

end OMA.S_mo_320588
