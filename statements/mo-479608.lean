import Mathlib

/-!
# 3/2 Sobolev norm on the boundary of a bounded open subset of Euclidean space

Source: https://mathoverflow.net/questions/479608
Credit: Himanshu Garg, formalization by @brownjasonlee

The question asks for equality of squared norms, not equivalence. A negative
answer needs only one bounded open set and one order. We use the unit disk,
its boundary (cos t, sin t) in arclength coordinates, and s = 3/2 as in the title.
Use the question's exact unnormalized fractional norm at 1/2, so n−1+2s = 2
there and the distance is the Euclidean chord. The diagonal has measure zero.

There is no canonical normalization at 3/2 specified in the question.
With the displayed ambient multiindices the right side does not even descend
to boundary traces of smooth functions. With intrinsic arclength derivative
instead, we compare to the usual spectral norm of (1−Δ)^(3/4), in the real
Fourier basis. Of course one could *define* a norm by the proposed right side
with tangential derivatives. That gives equality by convention.
-/

namespace OMA.S_mo_479608
open MeasureTheory Real
open scoped ContDiff
noncomputable section

abbrev Wave := ℝ → ℝ
def ltwo (u : Wave) : ℝ := ∫ t in (0 : ℝ)..2 * π, u t ^ 2
def kernel (u : Wave) (t r : ℝ) : ℝ :=
  (u t - u r)^2 / ((cos t - cos r)^2 + (sin t - sin r)^2)
def semin (u : Wave) : ℝ :=
  ∫ t in (0 : ℝ)..2 * π, ∫ r in (0 : ℝ)..2 * π, kernel u t r
def half (u : Wave) : ℝ := ltwo u + semin u
def oneSq (u : Wave) : ℝ := ltwo u + ltwo (deriv u)

abbrev PlaneFn := ℝ × ℝ → ℝ
def restriction (f : PlaneFn) : Wave := fun t => f (cos t, sin t)
def dx (f : PlaneFn) : Wave := fun t => deriv (fun x => f (x, sin t)) (cos t)
def dy (f : PlaneFn) : Wave := fun t => deriv (fun y => f (cos t, y)) (sin t)
def ambient (f : PlaneFn) : ℝ :=
  oneSq (restriction f) + (half (dx f) + half (dy f))

def modeSq (u : Wave) (n : ℕ) : ℝ :=
  let c := (∫ t in (0 : ℝ)..2 * π, u t * cos (n * t)) / π
  let s := (∫ t in (0 : ℝ)..2 * π, u t * sin (n * t)) / π
  π * (Real.sqrt (1 + (n : ℝ)^2))^3 * (c^2 + s^2)
def spectral (u : Wave) : ℝ :=
  (∫ t in (0 : ℝ)..2 * π, u t)^2 / (2 * π) + ∑' n : ℕ, modeSq u (n + 1)

theorem main :
    (¬ ∃ N : Wave → ℝ, ∀ f : PlaneFn, ContDiff ℝ ∞ f → N (restriction f) = ambient f) ∧
    (∃ u : Wave, Function.Periodic u (2 * π) ∧ ContDiff ℝ ∞ u ∧
      Summable (fun n : ℕ => modeSq u (n + 1)) ∧
      spectral u < oneSq u + half (deriv u)) := by
  sorry

end
end OMA.S_mo_479608
