import Mathlib

/-!
# Pullbacks of couplings
MathOverflow 351214 asks for a category realizing composition by a measured
pullback. We use measurable spaces with a measure and measurable
measure-preserving maps. All statements apply to probability measures.
The set-theoretic pullback of the two coordinate projections is the triple
product; its candidate measure must have the two prescribed adjacent marginals.
We characterize its universal property, compute the result for a deterministic
backward kernel, and give a two-coin obstruction even over a one-point base.
Formalization by @brownjasonlee.
-/
namespace OMA.S_mo_351214
open MeasureTheory
variable {X Y Z : Type} [MeasurableSpace X] [MeasurableSpace Y] [MeasurableSpace Z]
def first (w : X × Y × Z) : X × Y := (w.1, w.2.1)
def last (w : X × Y × Z) : Y × Z := w.2
def outer (w : X × Y × Z) : X × Z := (w.1, w.2.2)

def joint (a : Measure (X × Y)) (b : Measure (Y × Z)) (q : Measure (X × Y × Z)) : Prop :=
  q.map first = a ∧ q.map last = b

def universal (a : Measure (X × Y)) (b : Measure (Y × Z)) (q : Measure (X × Y × Z)) : Prop :=
  joint a b q ∧ ∀ (W : Type) [MeasurableSpace W] (μ : Measure W)
    (f : W → X × Y) (g : W → Y × Z), MeasurePreserving f μ a →
    MeasurePreserving g μ b → (∀ w, (f w).2 = (g w).1) →
    ∃! h : W → X × Y × Z, MeasurePreserving h μ q ∧
      (∀ w, first (h w) = f w) ∧ (∀ w, last (h w) = g w)

def graphLift (k : Y → X) (yz : Y × Z) : X × Y × Z := (k yz.1, yz)

theorem main :
    (∀ (a : Measure (X × Y)) (b : Measure (Y × Z)) (q : Measure (X × Y × Z)),
      universal a b q ↔ joint a b q ∧ ∀ q', joint a b q' → q' = q) ∧
    (∀ [MeasurableEq X] (k : Y → X), Measurable k → ∀ (b : Measure (Y × Z)),
      let q := b.map (graphLift k)
      universal (q.map first) b q ∧ q.map outer = b.map (fun yz => (k yz.1, yz.2))) ∧
    (∃ (a : Measure (Bool × Unit)) (b : Measure (Unit × Bool)),
      IsProbabilityMeasure a ∧ IsProbabilityMeasure b ∧
      (∃ q, joint a b q) ∧ ¬ ∃ q, universal a b q) ∧
    (∀ (A B C W : Type) [MetricSpace A] [MetricSpace B] [MetricSpace C] [MetricSpace W],
      LipschitzWith 1 (first : A × B × C → A × B) ∧
      LipschitzWith 1 (last : A × B × C → B × C) ∧
      ∀ (f : W → A × B) (g : W → B × C), LipschitzWith 1 f → LipschitzWith 1 g →
        LipschitzWith 1 (fun w => ((f w).1, g w))) := by
  sorry
end OMA.S_mo_351214
