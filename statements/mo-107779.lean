import Mathlib

/-!
# Recovering the greatest integer from an oscillatory Bessel series

Source: https://mathoverflow.net/questions/107779
Credit: @brownjasonlee

The author specifies "as an infinite sum of Bessel functions". We use
a Schlömilch series (integer-spaced arguments), not an expansion at the
zeros of J. The first conclusion evaluates the series in the opposite
direction using the fractional part, t minus its greatest integer.
The second expresses the greatest integer using the same series at
four translated arguments, with no floors or fractional parts on the input
side. The series converge absolutely. The sign and zero of sin(πx)
distinguish the two halves of a period and the values at the jumps.
-/

open Real
noncomputable section
namespace OMA.S_mo_107779

/-- Elementary half-integer formula for J_{3/2} on nonnegative arguments,
with value zero at the origin (DLMF 10.47.3 and 10.49.3). -/
def bessel (z : ℝ) : ℝ := √(2 / (π * z)) * (sin z / z - cos z)

/-- For t ≠ 0 this is π t √|t| times J_{3/2}(2πn|t|) / n^(3/2).
At n = 0 the term is zero, so the sum starts at n = 1. -/
def term (t : ℝ) (n : ℕ) : ℝ :=
  let z := |2 * π * n * t|
  t / n ^ 2 * (√(π * z / 2) * bessel z)

def paired (x : ℝ) (n : ℕ) : ℝ :=
  (term (x/2) n - term (x/2 + 1) n) -
    (term ((x+1)/2) n - term ((x+1)/2 + 1) n)

def floorTerm (x : ℝ) (n : ℕ) : ℝ :=
  if sin (π * x) = 0 then 0
  else (if 0 < sin (π * x) then 2 else -2) / π ^ 2 * paired x n

theorem main :
    (∀ t : ℝ, HasSum (term t)
      (π ^ 2 * (bernoulliFun 3 (Int.fract t) / 3 - t * bernoulliFun 2 (Int.fract t)))) ∧
    (∀ x : ℝ, HasSum (floorTerm x)
      ((⌊x⌋ : ℝ) - x + if sin (π * x) = 0 then 0 else 1/2)) := by
  sorry

end OMA.S_mo_107779
