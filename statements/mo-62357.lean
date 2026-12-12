import Mathlib

/-!
# Two endpoint derivatives and the normal term in product coordinates

Source: https://mathoverflow.net/questions/62357
Credit: @brownjasonlee

Use arbitrary product charts on M × M and N × N, at a pair where the
ambient distance is smooth (off the diagonal and cut locus). In these
charts i is the product embedding, d the ambient distance and n the
coordinate vector of (νₓ,0) along i. First variation as given in the
question identifies the requested inner product with normalTerm.
The formulas hold for every choice of local data of the indicated
regularity. In particular no derivatives of a normal extension off
the submanifold are required.

D f v is differentiation along a constant coordinate vector v.
Thus D (D f v) u is the mixed coordinate second derivative.
For the intrinsic Hessian subtract D f (Γ(u,v)) at the point, using
the Christoffel symbols of the product metric in the chosen chart.
-/

noncomputable section
namespace OMA.S_mo_62357

variable {E F : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F]

def D (f : E → F) (v x : E) := fderiv ℝ f x v

def normalTerm (d : F → ℝ) (i n : E → F) (x : E) :=
  -(fderiv ℝ d (i x) (n x))

theorem main :
    ∀ (U V : Type) [NormedAddCommGroup U] [NormedSpace ℝ U]
      [NormedAddCommGroup V] [NormedSpace ℝ V]
      (d : V → ℝ) (i n : U → V) (x u v : U),
    ContDiffAt ℝ 3 d (i x) → ContDiffAt ℝ 2 i x → ContDiffAt ℝ 2 n x →
    let p := i x
    let a := D i u x
    let b := D i v x
    let c := D (D i v) u x
    ContDiffAt ℝ 2 (normalTerm d i n) x ∧
    D (d ∘ i) v x = D d b p ∧
    D (D (d ∘ i) v) u x = D (D d b) a p + D d c p ∧
    D (normalTerm d i n) v x = -(D (D d (n x)) b p + D d (D n v x) p) ∧
    D (D (normalTerm d i n) v) u x =
      -(D (D (D d (n x)) b) a p + D (D d (n x)) c p +
        D (D d (D n u x)) b p + D (D d (D n v x)) a p +
        D d (D (D n v) u x) p) := by
  sorry

end OMA.S_mo_62357
