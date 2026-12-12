import Mathlib

/-!
# Best smoothing for the Prime Number Theorem?

Source: https://mathoverflow.net/questions/433103
Credit: H. A. Helfgott, formalization by @brownjasonlee

There is no minimizer, even for a fixed positive coefficient and cutoff.
Use the ordinary complex derivative of the Mellin transform on its open
strip of absolute convergence containing Re s = 1. The weight exp(a|log x|)
in the strip condition is max(x^a, x^(-a)), so this just asks for absolute
convergence on two lines on either side of 1. The objective is finite.
Only values on the positive ray enter the integrals. Use real functions on
the whole line as representatives, with no restriction on negative inputs.

We prove more than needed. Even for every continuous candidate on the
positive ray there is a strictly better one obtained by adding a smooth
function of compact support contained in the positive ray. In particular
the perturbation preserves boundedness and differentiability on [0,∞),
including at zero, if imposed as in the question. We impose no condition
fixing f on [0,1]. This does not address different functionals defined
via boundary values or analytic continuation outside the convergence strip.
-/

namespace OMA.S_mo_433103
open MeasureTheory Real Set
open scoped FourierTransform ContDiff
noncomputable section

def strip (f : ℝ → ℝ) : Prop :=
  ∃ a : ℝ, 0 < a ∧ IntegrableOn (fun x => exp (a * |log x|) * |f x|) (Ioi 0)
def err (f : ℝ → ℝ) (x : ℝ) := |f x - (if x ≤ 1 then 1 else 0)|
def tailTerm (T : ℝ) (f : ℝ → ℝ) (t : ℝ) :=
  ‖deriv (mellin (fun x => (f x : ℂ))) (1 + t * Complex.I)‖ * (t - T)
def finite (T : ℝ) (f : ℝ → ℝ) : Prop :=
  IntegrableOn (err f) (Ioi 0) ∧ IntegrableOn (tailTerm T f) (Ioi T)
def objective (c T : ℝ) (f : ℝ → ℝ) :=
  (∫ x in Ioi 0, err f x) + c * ∫ t in Ioi T, tailTerm T f t

theorem main : ∀ c T : ℝ, 0 < c → 0 ≤ T →
    ∀ f : ℝ → ℝ, ContinuousOn f (Ioi 0) → strip f → finite T f →
      ∃ u : ℝ → ℝ, ContDiff ℝ ∞ u ∧ HasCompactSupport u ∧ tsupport u ⊆ Ioi 0 ∧
        strip (f + u) ∧ finite T (f + u) ∧ objective c T (f + u) < objective c T f := by
  sorry
end
end OMA.S_mo_433103
