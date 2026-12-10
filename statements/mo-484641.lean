import Mathlib

/-!
# An oscillatory tail integral (MathOverflow 484641)

The question asks for the value of the outer integral of the absolute value
of a specified cosine tail. Here it is a limit of explicit approximations
with a truncation error bound. All sine integrals on the right have finite
endpoints. Each cell uses the largest value on a finite equally spaced grid and the
two endpoint values. The mesh and truncation errors are bounded separately.
Source: https://mathoverflow.net/questions/484641
-/

open Set Filter MeasureTheory
open scoped Topology
noncomputable section
namespace OMA.S_mo_484641

def raw (x : ℝ) : ℝ :=
  Real.cos (2 * Real.pi * x) * (1 / (x + 1 / 4) - 1 / (x - 1 / 4))

def originalTail (x : ℝ) : ℝ := ∫ t in Ioi x, raw t

def a : ℝ := Real.pi / 2

def sineIntegral (z : ℝ) : ℝ := ∫ t in (0 : ℝ)..z, Real.sinc t

def grid : ℕ → ℝ
  | 0 => 0
  | n + 1 => ((n + 1 : ℕ) : ℝ) * Real.pi + a

def finitePrimitive (X z : ℝ) : ℝ :=
  z * ((sineIntegral (X+a) - sineIntegral (z+a)) +
       (sineIntegral (X-a) - sineIntegral (z-a))) +
  a * (sineIntegral (z-a) - sineIntegral (z+a))

def orientedPrimitive (X : ℝ) (n : ℕ) (z : ℝ) : ℝ :=
  (-1 : ℝ)^n * finitePrimitive X z

def meshPoint (l r : ℝ) (N i : ℕ) : ℝ :=
  l + (i : ℝ) * ((r - l) / (N : ℝ))

def meshMax (f : ℝ → ℝ) (l r : ℝ) (N : ℕ) : ℝ :=
  (Finset.range (N + 1)).sup' ⟨0, Finset.mem_range.2 (Nat.zero_lt_succ N)⟩
    (fun i => f (meshPoint l r N i))

def sampledCell (X : ℝ) (n m : ℕ) : ℝ :=
  2 * meshMax (orientedPrimitive X n) (grid n) (grid (n+1)) m -
    orientedPrimitive X n (grid n) - orientedPrimitive X n (grid (n+1))

def sampledApprox (N m : ℕ) : ℝ :=
  (2 * Real.pi)⁻¹ * ∑ n ∈ Finset.range N, sampledCell (grid N) n m

def meshSize (N : ℕ) : ℕ := ⌈grid N ^ 3⌉₊ + 1

theorem main :
    Tendsto (fun N => sampledApprox N (meshSize N)) atTop
      (𝓝 (∫ t in Ioi (0 : ℝ), |originalTail t|)) ∧
    ∀ N m : ℕ, 0 < N → 0 < m →
      |(∫ t in Ioi (0 : ℝ), |originalTail t|) - sampledApprox N m| ≤
        8 / (3 * grid N) + 2 * grid N ^ 2 / (Real.pi * m) := by
  sorry

end OMA.S_mo_484641
