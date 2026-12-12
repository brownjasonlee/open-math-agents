import Mathlib

/-!
# Convergent quadratures for the nonlinear van der Pol initial value problem

Source: https://mathoverflow.net/questions/401978
Credit: @brownjasonlee

For arbitrary real coefficients and data, slow physical time by a
positive rational factor depending on position and velocity. The
quadratures converge for every real auxiliary time, with a geometric
tail bound. Inverting a single increasing scalar clock gives the
solution in physical time. The range of the clock is an open interval
containing zero. This is a convergent representation, with no assumption
of an elementary closed form or global existence in physical time.
-/

open Real Set Filter Topology
noncomputable section
namespace OMA.S_mo_401978

abbrev Phase := ℝ × ℝ

def slow (p : Phase) := 1 / ((1+p.1^2)*(1+p.2^2))

def field (a b c : ℝ) (p : Phase) : Phase :=
  (slow p * p.2, slow p * (-(a + b*p.1^2)*p.2 - c*p.1))

def iter (a b c : ℝ) (p : Phase) : ℕ → ℝ → Phase
  | 0 => fun _ => p
  | n+1 => fun s => p + ∫ t in (0:ℝ)..s, field a b c (iter a b c p n t)

def clock (q : ℝ → Phase) (s : ℝ) := ∫ t in (0:ℝ)..s, slow (q t)

def rate (a b c : ℝ) := 8 * (1 + |a| + |b| + |c|)

theorem main : ∀ (a b c : ℝ) (p : Phase), ∃ q : ℝ → Phase,
    (∀ s, Tendsto (fun n => iter a b c p n s) atTop (𝓝 (q s))) ∧
    (∀ s n, dist (iter a b c p n s) (q s) ≤
      2 * (exp (rate a b c * s) + exp (-(rate a b c * s))) * (1/2:ℝ)^n) ∧
    Continuous q ∧ StrictMono (clock q) ∧ clock q 0 = 0 ∧
    IsOpen (range (clock q)) ∧ IsPreconnected (range (clock q)) ∧
    let sol := fun t => q (Function.invFun (clock q) t)
    sol 0 = p ∧ ∀ t ∈ range (clock q),
      HasDerivAt (fun r => (sol r).1) (sol t).2 t ∧
      HasDerivAt (fun r => (sol r).2) (-(a + b*(sol t).1^2)*(sol t).2 - c*(sol t).1) t := by
  sorry

end OMA.S_mo_401978
