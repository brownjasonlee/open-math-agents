import Mathlib

/-!
# Flat conformal Chebyshev nets

Source: https://mathoverflow.net/questions/429782
Credit: Daniel Castro, formalization by @brownjasonlee

We solve the angle equation (*) with (**) in the post. Writing p = Ωᵤ,
q = Ωᵥ, r = Ωᵤᵥ and using Ωᵤᵤ + Ωᵥᵥ = 0 gives γᵤᵥ = rhs below.
The argument works for arbitrary continuous coefficient triples, so in
particular for every harmonic conformal factor. The last assertion checks
the coefficients and a nonconstant solution directly on the whole disk for
a member of the requested Möbius family.

Use characteristic rectangles with translated lower corner (0,0). The
data are the common corner angle and arbitrary continuous derivatives of
the two boundary traces. This parametrizes all compatible C¹ traces.
Functions are written on the ambient spaces, with the equation imposed
only on the rectangle. As usual on closed rectangles the indicated
derivatives use continuous extensions. A solution has continuous first
and mixed partials. Without traces there is no uniqueness assertion.

For all such data we ask for local existence, uniqueness on every given
rectangle, and a convergent construction that detects precisely when the
solution exists there. The test uses iterates run from zero, clipping the
angle and both first derivatives in the nonlinearity only. This is a
limit criterion and need not decide existence in finite time.
-/

namespace OMA.S_mo_429782
open Set Real
noncomputable section

abbrev P := ℝ × ℝ
abbrev Field := P → ℝ
def rect (A B : ℝ) := Set.Icc (0,0) (A,B)

structure Data where
  c : ℝ
  a : ℝ → ℝ
  b : ℝ → ℝ
  p : Field
  q : Field
  r : Field
  ca : Continuous a
  cb : Continuous b
  cp : Continuous p
  cq : Continuous q
  cr : Continuous r

def rhs (p q r θ u v : ℝ) : ℝ :=
  2*cos θ*r/sin θ - ((q-cos θ*p)*u + (p-cos θ*q)*v)/(sin θ)^2

def jet (θ u v h : Field) (z : P) :=
  HasDerivAt (fun x => θ (x,z.2)) (u z) z.1 ∧
  HasDerivAt (fun y => θ (z.1,y)) (v z) z.2 ∧
  HasDerivAt (fun y => u (z.1,y)) (h z) z.2 ∧
  HasDerivAt (fun x => v (x,z.2)) (h z) z.1

def solves (D : Data) (A B : ℝ) (θ u v h : Field) :=
  Continuous θ ∧ Continuous u ∧ Continuous v ∧ Continuous h ∧
  θ (0,0) = D.c ∧ (∀ x ∈ Set.Icc 0 A, u (x,0) = D.a x) ∧
  (∀ y ∈ Set.Icc 0 B, v (0,y) = D.b y) ∧
  ∀ z ∈ rect A B, jet θ u v h z ∧ θ z ∈ Set.Ioo 0 π ∧
    h z = rhs (D.p z) (D.q z) (D.r z) (θ z) (u z) (v z)

def U (D : Data) (h : Field) (z : P) := D.a z.1 + ∫ t in (0:ℝ)..z.2, h (z.1,t)
def V (D : Data) (h : Field) (z : P) := D.b z.2 + ∫ t in (0:ℝ)..z.1, h (t,z.2)
def G (D : Data) (h : Field) (z : P) :=
  D.c + (∫ t in (0:ℝ)..z.2, D.b t) + ∫ t in (0:ℝ)..z.1, U D h (t,z.2)

def trim (a b x : ℝ) := max a (min b x)
def update (D : Data) (δ M : ℝ) (h : Field) (z : P) :=
  rhs (D.p z) (D.q z) (D.r z) (trim δ (π-δ) (G D h z))
    (trim (-M) M (U D h z)) (trim (-M) M (V D h z))

def inside (D : Data) (δ M : ℝ) (h : Field) (z : P) :=
  G D h z ∈ Set.Icc δ (π-δ) ∧ U D h z ∈ Set.Icc (-M) M ∧ V D h z ∈ Set.Icc (-M) M

def limitOn (D : Data) (A B δ M : ℝ) (h : Field) :=
  Continuous h ∧ ∃ C : ℝ, 0 < C ∧ ∀ (n : ℕ) (z : P), z ∈ rect A B →
    |((update D δ M)^[n] (0 : Field)) z - h z| ≤ C * (1/2)^n

def disk := {z : P | z.1^2 + z.2^2 < 1}
def mobius (z : P) := -log (((z.1-2)^2+(z.2-2)^2)/8)

def exampleAngle :=
  ∃ Ωu Ωv Ωuv θ u v h : Field,
    θ (0,0) ≠ θ (1/2,0) ∧
    ∀ z ∈ disk, jet mobius Ωu Ωv Ωuv z ∧
      (∃ w : ℝ, HasDerivAt (fun x => Ωu (x,z.2)) w z.1 ∧
                  HasDerivAt (fun y => Ωv (z.1,y)) (-w) z.2) ∧
      jet θ u v h z ∧ θ z ∈ Set.Ioo 0 π ∧
      h z = rhs (Ωu z) (Ωv z) (Ωuv z) (θ z) (u z) (v z)

theorem main :
    (∀ D : Data, D.c ∈ Set.Ioo 0 π →
      (∃ l : ℝ, 0 < l ∧ ∃ θ u v h, solves D l l θ u v h) ∧
      ∀ A B : ℝ, 0 < A → 0 < B →
        (∀ δ M : ℝ, δ ∈ Set.Ioo 0 (π/2) → 0 < M → ∃ h, limitOn D A B δ M h) ∧
        (∀ θ u v h θ' u' v' h', solves D A B θ u v h → solves D A B θ' u' v' h' →
          Set.EqOn θ θ' (rect A B)) ∧
        (∀ θ : Field, (∃ u v h, solves D A B θ u v h) →
          ∃ δ M h, δ ∈ Set.Ioo 0 (π/2) ∧ 0 < M ∧ limitOn D A B δ M h ∧
            (∀ z ∈ rect A B, inside D δ M h z) ∧ Set.EqOn θ (G D h) (rect A B)) ∧
        (∀ δ M h, δ ∈ Set.Ioo 0 (π/2) → 0 < M → limitOn D A B δ M h →
          (∀ z ∈ rect A B, inside D δ M h z) → solves D A B (G D h) (U D h) (V D h) h)) ∧
    exampleAngle := by
  sorry

end
end OMA.S_mo_429782
