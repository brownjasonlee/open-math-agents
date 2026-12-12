import Mathlib

/-!
# Fixed-area flux and the single-contour constraint

Source: https://mathoverflow.net/questions/281095
Credit: @brownjasonlee

Normalize the specified rectangle by an affine change of coordinates and the
area by its total. H is a continuous real field. Only its restriction to the
closed square matters (extend by clamping both coordinates). Half-open edges
give unambiguous disjoint pieces and do not change area or flux.

For the fixed-area maximization problem we ask for the sharp bound, its
attainment criterion and the corresponding minimum by changing the sign.
The relaxed class consists of all measurable regions. To see sharpness even
for a single loop, we ask for every strictly intermediate flux to be realized
by the following explicit family of orthogonal polygons in the interior.
A vertical spine carries n separated rows, each a stepped graph above
a common baseline with n strictly positive heights. The closure fills in
the edges. One traces its boundary by following the spine, taking each
row's bottom edge out, its stepped top back and continuing to the next
row. Positive heights and positive gaps between rows prevent crossings.

The final assertion also answers the author's zero-flux application in the
comments. Restoring the original integral is a different objective from
maximizing it. The area fraction is arbitrary strictly between zero and one.
-/

namespace OMA.S_mo_281095
open MeasureTheory Set
noncomputable section
abbrev Pt := ℝ × ℝ
def box (a b c d : ℝ) : Set Pt := Set.Ioc a b ×ˢ Set.Ioc c d
def Q := box 0 1 0 1
def mass (S : Set Pt) := volume.real S
def flux (H : Pt → ℝ) (S : Set Pt) := ∫ p in S, H p
def fits (a : ℝ) (S : Set Pt) := MeasurableSet S ∧ S ⊆ Q ∧ mass S = a

def cutoff (H : Pt → ℝ) (c : ℝ) (S : Set Pt) :=
  ∀ᵐ p ∂(volume.restrict Q), (c < H p → p ∈ S) ∧ (p ∈ S → c ≤ H p)

def optimum (H : Pt → ℝ) (a c : ℝ) (E : Set Pt) :=
  fits a E ∧ cutoff H c E ∧ ∀ S, fits a S →
    flux H S ≤ flux H E ∧ (flux H S = flux H E ↔ cutoff H c S)

def stem (s : ℝ) := box s (2*s) s (1-s)
def tooth {n : ℕ} (s : ℝ) (i j : Fin n) (r : ℝ) :=
  let w := (1-3*s)/n
  let h := (1-2*s)/n
  box (2*s+i.val*w) (2*s+(i.val+1:ℝ)*w) (s+j.val*h) (s+(j.val+r)*h)

def comb {n : ℕ} (s : ℝ) (r : Fin n → Fin n → ℝ) :=
  stem s ∪ ⋃ i, ⋃ j, tooth s i j (r i j)

def polygon (S : Set Pt) :=
  ∃ (n : ℕ) (_ : 0 < n) (s : ℝ) (_ : 0 < s) (_ : s < 1/3)
    (r : Fin n → Fin n → ℝ), (∀ i j, r i j ∈ Set.Ioo (0:ℝ) 1) ∧ S = comb s r

theorem main : ∀ (H : Pt → ℝ), Continuous H → ∀ a : ℝ, 0 < a → a < 1 →
    (∃ c E, optimum H a c E) ∧ (∃ c E, optimum (-H) a c E) ∧
    (∀ E F, fits a E → fits a F → ∀ t : ℝ, flux H E < t → t < flux H F →
      ∃ S, polygon S ∧ fits a S ∧ flux H S = t) ∧
    (flux H Q = 0 → ∃ S, polygon S ∧ fits a S ∧ flux H S = 0) := by
  sorry

end
end OMA.S_mo_281095
