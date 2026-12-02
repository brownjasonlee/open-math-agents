import Mathlib

/-!
# Planar linkage tracing a whole circle from its exterior

Source: Joseph O'Rourke, https://mathoverflow.net/questions/157016 (CC BY-SA).
Formalization credit: @brownjasonlee.

We model fixed-length straight bars by triples of joint indices and a positive
length. Bar crossings are allowed by the source; only the open unit disk must
stay free of bars. Two distinct points are pinned and all joints belong to the
same connected linkage. Its tracer belongs to the unit circle in every realization.
A continuous motion runs through one entire turn at constant angular speed, while
every point of every bar remains outside the open disk (tangencies are allowed).
The other joints may end in a different configuration after the tracer returns.
-/

namespace OMA.S_mo_157016
open Set
abbrev Rods (J : Type) := List (J × J × ℝ)
def realized {J : Type} (L : Rods J) (f : J → ℂ) := ∀ e∈L, dist (f e.1) (f e.2.1)=e.2.2
def connectedTo {J : Type} (L : Rods J) (root : J) := ∀ S : Set J, root∈S →
  (∀ e∈L, (e.1∈S ↔ e.2.1∈S)) → ∀ j, j∈S
open Set Real
open scoped unitInterval
theorem main :
    ∃ (J : Type) (_ : Fintype J) (L : Rods J) (A B T : J) (a b : ℂ)
      (motion : unitInterval → J → ℂ),
      a ≠ b ∧ connectedTo L A ∧ (∀ e∈L, 0 < e.2.2) ∧
      (∀ f : J → ℂ, f A=a → f B=b → realized L f → ‖f T‖=1) ∧
      (∀ j, Continuous (fun t => motion t j)) ∧
      (∀ t, motion t A=a ∧ motion t B=b ∧ realized L (motion t) ∧
        ∀ e∈L, ∀ s∈Icc (0:ℝ) 1, 1 ≤ ‖motion t e.1+(s:ℂ)*(motion t e.2.1-motion t e.1)‖) ∧
      (range (fun t => motion t T) = Metric.sphere 0 1) ∧
      ∀ t, motion t T = Complex.exp (((2*π*(t:ℝ)-π:ℝ):ℂ)*Complex.I) := by
  sorry

end OMA.S_mo_157016
