import Mathlib

/-!
# Jacobi fields along non-geodesics

Source: https://mathoverflow.net/questions/360093
Credit: @brownjasonlee

The source asks for a geometric interpretation, specifically about
geodesic curvature. Work in a local frame on a two-parameter variation
(s,t), at the central curve s = 0. V and J are the velocity and
variation fields, Dt and Ds the two pullback covariant derivatives.
Use the curvature convention R(J,V)X = Ds(Dt X) - Dt(Ds X).
We need only torsion-freeness on the variation and the three instances
of metric compatibility for the Gram matrix of velocity and acceleration.
These hypotheses are listed explicitly, so the result works in any
dimension without requiring a particular manifold implementation.

The squared norm of geodesic curvature is the Gram determinant divided
by speed to the sixth. At unit speed its first variation under a Jacobi
field includes a change-of-speed term. We include a flat counterexample
to unconditional invariance.
-/

noncomputable section
namespace OMA.S_mo_360093

abbrev Field2 (E : Type) := ℝ → ℝ → E

structure Data (E : Type) where
  V : Field2 E
  J : Field2 E
  Dt : Field2 E → Field2 E
  Ds : Field2 E → Field2 E
  metric : ℝ → ℝ → E → E → ℝ

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
namespace Data

def acc (p : Data E) := p.Dt p.V

def gram (p : Data E) (X Y : Field2 E) (s t : ℝ) :=
  p.metric s t (X s t) (Y s t)

def riem (p : Data E) (X : Field2 E) (s t : ℝ) :=
  p.Ds (p.Dt X) s t - p.Dt (p.Ds X) s t

def jacobi (p : Data E) (t : ℝ) :=
  p.Dt (p.Dt p.J) 0 t + p.riem p.V 0 t = 0

def ksq (p : Data E) (t s : ℝ) :=
  (p.gram p.V p.V s t * p.gram p.acc p.acc s t - (p.gram p.V p.acc s t)^2) /
    (p.gram p.V p.V s t)^3

def compatible (p : Data E) (t : ℝ) : Prop :=
  p.Ds p.V = p.Dt p.J ∧
  (∀ x, p.metric 0 t x 0 = 0) ∧
  HasDerivAt (fun s => p.gram p.V p.V s t) (2*p.gram (p.Ds p.V) p.V 0 t) 0 ∧
  HasDerivAt (fun s => p.gram p.acc p.acc s t) (2*p.gram p.acc (p.Ds p.acc) 0 t) 0 ∧
  HasDerivAt (fun s => p.gram p.V p.acc s t)
    (p.gram (p.Ds p.V) p.acc 0 t + p.gram p.V (p.Ds p.acc) 0 t) 0

end Data

-- The flat variation ((1+s)t, t²/2), Jacobi field (t,0).
def surface (s t : ℝ) : ℝ × ℝ := ((1+s)*t, t^2/2)

def plane : Data (ℝ × ℝ) where
  V s t := (1+s, t)
  J _ t := (t, 0)
  Dt X s t := deriv (X s) t
  Ds X s t := deriv (fun r => X r t) s
  metric _ _ x y := x.1*y.1 + x.2*y.2

theorem main :
    (∀ (F : Type) [NormedAddCommGroup F] [NormedSpace ℝ F] (p : Data F) (t : ℝ),
      p.compatible t →
      (p.jacobi t ↔ p.Ds p.acc 0 t = 0) ∧
      (p.jacobi t → p.gram p.V p.V 0 t = 1 → p.gram p.V p.acc 0 t = 0 →
        HasDerivAt (p.ksq t) (-4 * p.ksq t 0 * p.gram (p.Dt p.J) p.V 0 t) 0)) ∧
    (∀ s t, HasDerivAt (surface s) (plane.V s t) t ∧
      HasDerivAt (fun r => surface r t) (plane.J s t) s) ∧
    (∀ t, plane.compatible t ∧ plane.jacobi t) ∧
    plane.ksq 0 0 = 1 ∧ HasDerivAt (plane.ksq 0) (-4) 0 := by
  sorry

end OMA.S_mo_360093
