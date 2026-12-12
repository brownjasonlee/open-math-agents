import Mathlib

/-!
# A separated estimate for the Catalan sum of the minimal DAG problem

Source: https://mathoverflow.net/questions/208524
Credit: @brownjasonlee

Put w = 4z, so that 4 z^(p+1) = 4^(-p) w^(p+1). The source D(z)
is the sum of original w for p ≥ 1 times 2/w. Use the principal square
root throughout. The substitution proposed in the question has a finite
error. In fact the error in D tends to 2 even for complex approaches
inside the closed disk. The singular point itself is excluded.

We also give an exact harmonic sum decomposition for the frozen sum
at t = 1-w > 0. Subtract the explicit leading term at infinity to
obtain a genuine strip of absolute convergence and Mellin factorization.
This answers the request for a separated estimate. It does not repeat
the known coefficient asymptotic or infer it from a radial limit.
-/

noncomputable section
open Filter Topology
namespace OMA.S_mo_208524

def original (w : ℂ) (p : ℕ) : ℂ :=
  (catalan p : ℂ) * (Complex.sqrt (1-w + (4⁻¹ : ℂ)^p * w^(p+1)) - Complex.sqrt (1-w))

def frozen (t : ℂ) (p : ℕ) : ℂ :=
  (catalan p : ℂ) * (Complex.sqrt (t + (4⁻¹ : ℂ)^p) - Complex.sqrt t)

def error (w : ℂ) : ℂ := 2/w *
  ((∑' n : ℕ, frozen (1-w) (n+1)) - (∑' n : ℕ, original w (n+1)))

def weight (n : ℕ) : ℝ := (catalan (n+1) : ℝ) * (2⁻¹ : ℝ)^(n+1)

def g (t : ℝ) : ℝ := Real.sqrt (1+t) - Real.sqrt t - 1/(2*Real.sqrt t)

def harmonic (t : ℝ) : ℂ :=
  ∑' n : ℕ, (weight n : ℂ) * (g (4^(n+1) * t) : ℂ)

def dirichlet (s : ℂ) (n : ℕ) : ℂ :=
  (weight n : ℂ) * ((4:ℂ)^(n+1) : ℂ)^(-s)

theorem main :
    (∀ w : ℂ, ‖w‖ ≤ 1 → w ≠ 1 →
      Summable (fun n : ℕ => original w (n+1)) ∧
      Summable (fun n : ℕ => frozen (1-w) (n+1))) ∧
    Tendsto error (𝓝[{w : ℂ | ‖w‖ ≤ 1 ∧ w ≠ 1}] 1) (𝓝 2) ∧
    (∀ t : ℝ, 0 < t →
      HasSum (fun n : ℕ => frozen (t : ℂ) (n+1))
        ((1/(2*Real.sqrt t) : ℝ) + harmonic t)) ∧
    (∀ s : ℂ, 1/2 < s.re → s.re < 3/2 →
      MellinConvergent (fun t => (g t : ℂ)) s ∧ MellinConvergent harmonic s ∧
      Summable (dirichlet s) ∧
      mellin harmonic s = (∑' n, dirichlet s n) * mellin (fun t => (g t : ℂ)) s) := by
  sorry

end OMA.S_mo_208524
