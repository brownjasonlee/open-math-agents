import Mathlib

/-!
# Gerver's sofa: horizontal length and average height

Source: https://mathoverflow.net/questions/267283
Credit: user84105, formalization by @brownjasonlee

Use Dan Romik, Differential equations and exact solutions in the moving
sofa problem, https://arxiv.org/abs/1606.08111, (8), Theorem 3 and §4.
The two inputs p = φ and t = θ are the transition angles of Gerver's sofa.
As in that construction the path is left-right symmetric and A(0)=(1,0)
is a contact. The three analytic pieces on the first half are SOL1–SOL3
after (31)–(34). Join their positions and ordinary derivatives at p and t.
The second half of the intersection of moving hallways is the reflected
first half. These are data of the construction, not a claim of optimality.

The problem asks how to obtain the dimensions. Eliminate all remaining
path constants, giving a formula in the two angles. This is valid for any
such data with initial contact and nonempty interior, so the additional
equations selecting the actual transition angles are unnecessary here.
Angles and area may be evaluated from the existing construction. By
average height we mean mean material length on a vertical line, as in
the author's computation using the area. We use both actual extremes
of the horizontal projection in defining the average.
-/

namespace OMA.S_mo_267283
open Real Set MeasureTheory
noncomputable section

abbrev P := ℝ × ℝ
structure Params where
  a : ℝ
  b : ℝ
  c : ℝ
  d : ℝ
  k : P
  l : P

def rot (s : ℝ) (z : P) : P :=
  (cos s*z.1 - sin s*z.2, sin s*z.1 + cos s*z.2)
def x₁ (D : Params) (s : ℝ) : P :=
  (1-D.a,1/4) + rot s (D.a*cos s-sin s/4-1,cos s/4+D.a*sin s-1/2)
def x₂ (D : Params) (s : ℝ) : P :=
  D.k + rot s (-s^2/4+D.b*s+D.d,s/2-D.b-1)
def x₃ (D : Params) (s : ℝ) : P :=
  D.l + rot s (D.c-s,D.c-π/2+s)
def joins (p t : ℝ) (D : Params) :=
  x₁ D p = x₂ D p ∧ deriv (x₁ D) p = deriv (x₂ D) p ∧
  x₂ D t = x₃ D t ∧ deriv (x₂ D) t = deriv (x₃ D) t

def path (p t : ℝ) (D : Params) (s : ℝ) : P :=
  if s < p then x₁ D s else if s < t then x₂ D s else x₃ D s
def axis (D : Params) := (x₃ D (π/4)).1
def reflect (a : ℝ) (z : P) : P := (2*a-z.1,z.2)
def hall (z : P) := z.1 ≤ 1 ∧ z.2 ≤ 1 ∧ (0 ≤ z.1 ∨ 0 ≤ z.2)
def halfHall (p t : ℝ) (D : Params) (z : P) :=
  z.1 ≤ 1 ∧ z.2 ∈ Icc (0:ℝ) 1 ∧
  ∀ s ∈ Icc 0 (π/4), hall (rot (-s) (z - path p t D s))
def sofa (p t : ℝ) (D : Params) : Set P :=
  {z | halfHall p t D z ∧ halfHall p t D (reflect (axis D) z)}

def α (p t : ℝ) :=
  (π/2-t+(t^2-p^2)/4-(2+t-p)*(p/2-(1+cos p)/4)+sin p/2) /
    (2*cos p-(2+t-p)*sin p)
def β (p t : ℝ) := p/2-α p t*sin p-(1+cos p)/4
def span (p t : ℝ) := 2*α p t*(1+(cos p)^2) + sin p*(1-cos p)/2 -
  cos p - cos t + (2+2*β p t-t)*sin t

def left (S : Set P) : ℝ := sInf (Prod.fst '' S)
def right (S : Set P) : ℝ := sSup (Prod.fst '' S)
def height (S : Set P) (x : ℝ) := ∫ y : ℝ, S.indicator (fun _ => (1:ℝ)) (x,y)
def meanHeight (S : Set P) :=
  (∫ x in Icc (left S) (right S), height S x) / (right S - left S)

theorem main : ∀ p t : ℝ, 0 < p → p < t → t < π/4 →
    (∃! D, joins p t D) ∧
    ∀ D, joins p t D → (1,0) ∈ sofa p t D → (interior (sofa p t D)).Nonempty →
      0 < span p t ∧
      IsLeast (Prod.fst '' sofa p t D) (1 - span p t) ∧
      IsGreatest (Prod.fst '' sofa p t D) 1 ∧
      right (sofa p t D) - left (sofa p t D) = span p t ∧
      meanHeight (sofa p t D) = volume.real (sofa p t D) / span p t := by
  sorry
end
end OMA.S_mo_267283
