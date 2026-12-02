import Mathlib

/-!
# Hitting a binary string by uniform adjacent transpositions

Source: https://mathoverflow.net/questions/124640 (user16215, CC BY-SA).
Formalization credit: @brownjasonlee.

A string is the set of sites occupied by ones. There are N = n+2 sites
and N-1 bonds. Swapping equal bits consumes one time step. The first hit
includes time zero and takes the value infinity if the target is never
reached. For lengths zero and one equal-weight strings always coincide.

The mean is a ratio of determinants of an explicit matrix of integers,
viewed over the reals. In addition, any route of L adjacent swaps from
the starting string to the target bounds the mean by
L * (N-1) * (choose(N,k)-1), including a shortest route.
-/

namespace OMA.S_mo_124640
noncomputable section
section



abbrev Config (n k : ℕ) := {s : Finset (Fin (n+2)) // s.card = k}

def act {n k : ℕ} (p : Equiv.Perm (Fin (n+2))) (s : Config n k) : Config n k :=
  ⟨s.1.map p.toEmbedding, by simp [s.2]⟩

def step {n k : ℕ} (s : Config n k) (i : Fin (n+1)) : Config n k :=
  act (Equiv.swap i.castSucc i.succ) s
end

section
open Finset Matrix
variable {n k : ℕ}

abbrev degree (n : ℕ) : ℝ := n+1

def D (y : Config n k) : Matrix (Config n k) (Config n k) ℝ :=
  Matrix.of fun x z => (if x = z then degree n else 0) -
    (if x = y then 0 else ∑ i : Fin (n+1), if step x i = z then 1 else 0)

def rhs (y x : Config n k) : ℝ := if x=y then 0 else degree n

def value (y x : Config n k) : ℝ := Matrix.cramer (D y) (rhs y) x / (D y).det
end

section
open Set Filter MeasureTheory ProbabilityTheory
open scoped ENNReal Topology
variable {n k : ℕ}

def position (x : Config n k) (a : ℕ → Fin (n+1)) : ℕ → Config n k
  | 0 => x
  | t+1 => position (step x (a 0)) (fun j => a (j+1)) t

def firstHit (y x : Config n k) (a : ℕ → Fin (n+1)) : ℝ≥0∞ := by
  classical
  exact if h : ∃ t, position x a t = y then (Nat.find h : ℝ≥0∞) else ⊤
end

open MeasureTheory ProbabilityTheory
open scoped ENNReal
theorem main :
    ∀ (n k : ℕ) (x y : Config n k),
      (D y).det ≠ 0 ∧
      (∀ {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω) [IsProbabilityMeasure μ]
        (A : ℕ → Ω → Fin (n+1)), (∀ j, Measurable (A j)) → iIndepFun A μ →
        (∀ j i, μ (A j ⁻¹' {i}) = ((n:ℝ≥0∞)+1)⁻¹) →
        (∫⁻ ω, firstHit y x (fun j => A j ω) ∂μ) = ENNReal.ofReal (value y x)) ∧
      (∃ route : List (Fin (n+1)), route.foldl step x = y) ∧
      (∀ route : List (Fin (n+1)), route.foldl step x = y →
        value y x ≤ (route.length:ℝ) * (degree n * (((n+2).choose k:ℝ)-1))) := by
  sorry

end
end OMA.S_mo_124640
