import Mathlib

/-!
# Cauchy data for pseudospherical sine-Gordon angles

Source: https://mathoverflow.net/questions/236442
Credit: Narasimham, formalization by @brownjasonlee

The author's clarification asks for data for the angle, allowing the PDE.
Use characteristic coordinates u,v, space x = u+v and time t = u-v.
Thus θᵤᵥ = sin θ means θₓₓ - θₜₜ = sin θ. The displayed ODE in the
question is its stationary reduction. The initial line is u=v=s. Give
θ and its transverse derivative θᵤ there (equivalently give the velocity
θₜ = θᵤ - (d/ds)θ(s,s)/2). We use signed angles, including along singular
curves of the surface, and center the profiles at the origin.

The targets below use the classical angle formulas. For Kuen see
Saji, Umehara and Yamada, The geometry of fronts, Example 2.8.
Dini uses the boosted one-kink, including the untwisted pseudosphere.
Stationary means time independent, allowing *any* solution of the ODE.
The question concerns the angle, not the subsequent immersion into space.
-/

namespace OMA.S_mo_236442
open Real
noncomputable section

abbrev SGField := ℝ → ℝ → ℝ

def Solves (f p : SGField) : Prop :=
  Continuous (Function.uncurry f) ∧
  ∀ u v : ℝ, HasDerivAt (fun r => f r v) (p u v) u ∧
    HasDerivAt (p u) (sin (f u v)) v

/-- The prescribed data characterize the given global angle uniquely. -/
def Generates (value slope : ℝ → ℝ) (target : SGField) : Prop :=
  ∀ f : SGField,
    (∃ p, Solves f p ∧ ∀ s, f s s = value s ∧ p s s = slope s) ↔ f = target

def kuen : SGField := fun u v => 4 * arctan (-(u-v) / cosh (u+v))

def breather (k w : ℝ) : SGField := fun u v =>
  4 * arctan ((-(k/w) * sin (w*(u-v))) / cosh (k*(u+v)))

def dini (a b : ℝ) : SGField := fun u v =>
  4 * arctan (exp (b*(u+v) + a*(u-v)))

theorem main :
    Generates (fun _ => 0) (fun s => -4 / cosh (2*s)) kuen ∧
    (∀ k w : ℝ, 0 < k → 0 < w → k^2 + w^2 = 1 →
      Generates (fun _ => 0) (fun s => -4*k / cosh (2*k*s)) (breather k w)) ∧
    (∀ a b : ℝ, b^2 - a^2 = 1 →
      Generates (fun s => 4 * arctan (exp (2*b*s)))
        (fun s => 2*(a+b) / cosh (2*b*s)) (dini a b)) ∧
    (∀ g h : ℝ → ℝ, (∀ x, HasDerivAt g (h x) x) →
      (∀ x, HasDerivAt h (sin (g x)) x) →
      Generates (fun s => g (2*s)) (fun s => h (2*s)) (fun u v => g (u+v))) := by
  sorry

end
end OMA.S_mo_236442
