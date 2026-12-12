import Mathlib

/-!
# A transformation for the nonautonomous pendulum

Source: https://mathoverflow.net/questions/409592
Credit: @brownjasonlee

We answer the closing question asking for a transformation that solves
ω''(t) = t sin(ω(t)) in terms of the initial angle and velocity at an
arbitrary real a. The transformation is a nonlocal Volterra map. It
sends exactly these trajectories to affine functions. The inverse is
given on all continuous inputs by explicit convergent quadratures,
with a geometric error estimate. No elementary closed form or local
Bäcklund pair is asserted.
-/

open Real Filter Topology
noncomputable section
namespace OMA.S_mo_409592

abbrev Phase := ℝ × ℝ

def impulse (a : ℝ) (q : ℝ → ℝ) (t : ℝ) : ℝ :=
  ∫ s in a..t, s * sin (q s)

def transform (a : ℝ) (q : ℝ → ℝ) (t : ℝ) : ℝ :=
  q t - ∫ s in a..t, impulse a q s

def step (a : ℝ) (h : ℝ → ℝ) (p : ℝ → Phase) (t : ℝ) : Phase :=
  (h t + ∫ s in a..t, (p s).2, impulse a (fun s => (p s).1) t)

def iter (a : ℝ) (h : ℝ → ℝ) : ℕ → ℝ → Phase
  | 0 => fun t => (h t, 0)
  | n+1 => step a h (iter a h n)

def scale (t : ℝ) := t + t^3/3
def weight (a t : ℝ) :=
  exp (2*(scale t - scale a)) + exp (-(2*(scale t - scale a)))

def solves (a u v : ℝ) (q : ℝ → ℝ) : Prop :=
  q a = u ∧ deriv q a = v ∧ ∀ t,
    DifferentiableAt ℝ q t ∧ HasDerivAt (deriv q) (t * sin (q t)) t

theorem main :
    (∀ (a : ℝ) (h : ℝ → ℝ), Continuous h → ∃ q : ℝ → ℝ,
      Continuous q ∧ transform a q = h ∧
      (∀ r, Continuous r → transform a r = h → r = q) ∧
      (∀ t, Tendsto (fun n => (iter a h n t).1) atTop (𝓝 (q t))) ∧
      (∀ n t, |(iter a h n t).1 - q t| ≤ 2 * weight a t * (1/2:ℝ)^n)) ∧
    (∀ (a u v : ℝ) (q : ℝ → ℝ), solves a u v q ↔
      Continuous q ∧ transform a q = fun t => u + v*(t-a)) := by
  sorry

end OMA.S_mo_409592
