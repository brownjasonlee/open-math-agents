import Mathlib

/-!
# Euclidean surface area with three independent superellipsoid powers

Source: https://mathoverflow.net/questions/349306

Positive parameters a,b,c are the semiaxes. Positive α,β,γ are the
reciprocals of the three exponents in the absolute-power equation. On the
open unit square the chart parametrizes the open positive octant. Its area
integral uses the ordinary Euclidean norm of the cross product of its partial
derivatives. The eight congruent octants together give the full surface area.
The approximation below requires only finite arithmetic, square roots and
Euler gamma values. It also covers the nonconvex positive-power cases.
-/
namespace OMA.S_mo_349306
open Real MeasureTheory Set Finset Polynomial Filter
open scoped Topology
noncomputable section

structure Surface where
  a : ℝ
  b : ℝ
  c : ℝ
  α : ℝ
  β : ℝ
  γ : ℝ

def Surface.Positive (p : Surface) := 0 < p.a ∧ 0 < p.b ∧ 0 < p.c ∧ 0 < p.α ∧ 0 < p.β ∧ 0 < p.γ

def chart (p : Surface) (s t : ℝ) : Fin 3 → ℝ :=
  ![p.a*s^p.α, p.b*(1-s)^p.β*t^p.β, p.c*(1-s)^p.γ*(1-t)^p.γ]

def areaDensity (p : Surface) (s t : ℝ) : ℝ :=
  let u := fun i => deriv (fun x => chart p x t i) s
  let v := fun i => deriv (fun x => chart p s x i) t
  sqrt ((u 1*v 2-u 2*v 1)^2 + (u 2*v 0-u 0*v 2)^2 + (u 0*v 1-u 1*v 0)^2)

def area (p : Surface) : ℝ := 8 * ∫ s in Ioo (0:ℝ) 1, ∫ t in Ioo (0:ℝ) 1, areaDensity p s t

abbrev Powers := Fin 4 → ℝ
def exponents (p : Surface) : Fin 3 → Powers :=
  ![![0,p.β+p.γ-1,p.β-1,p.γ-1], ![p.α-1,p.γ,0,p.γ-1], ![p.α-1,p.β,p.β-1,0]]

def factors (p : Surface) : Fin 3 → ℝ :=
  ![p.b*p.β*p.c*p.γ,p.a*p.α*p.c*p.γ,p.a*p.α*p.b*p.β]

def base (p : Surface) : Powers := fun j =>
  min (exponents p 0 j) (min (exponents p 1 j) (exponents p 2 j))

def scaleSq (p : Surface) := ∑ i, (factors p i)^2

def shift (p : Surface) (i : Fin 3) : Powers := fun j => 2*(exponents p i j-base p j)

/-- Gamma moment of a power of the normalized squared area factor. -/
def moment (p : Surface) : ℕ → Powers → ℝ
  | 0, e => ProbabilityTheory.beta (e 0+1) (e 1+1) * ProbabilityTheory.beta (e 2+1) (e 3+1)
  | n+1, e => ∑ i, (factors p i)^2/scaleSq p * moment p n (e+shift p i)

/-- Bernstein polynomial of the square root, with the sample nodes k/n. -/
def approxPoly (n : ℕ) : ℝ[X] :=
  ∑ k : Fin (n+1), C (sqrt ((k:ℝ)/n)) * bernsteinPolynomial ℝ n k

def gammaArea (p : Surface) (n : ℕ) : ℝ :=
  8*sqrt (scaleSq p)*(approxPoly n).sum (fun k c => c*moment p k (base p))

theorem main : ∀ p : Surface, p.Positive →
    (∀ x : Fin 3 → ℝ,
      (∃ s ∈ Ioo (0:ℝ) 1, ∃ t ∈ Ioo (0:ℝ) 1, chart p s t=x) ↔
        (∀ i, 0 < x i) ∧
        (x 0/p.a)^(1/p.α)+(x 1/p.b)^(1/p.β)+(x 2/p.c)^(1/p.γ)=1) ∧
    Tendsto (gammaArea p) atTop (𝓝 (area p)) := by sorry

end
end OMA.S_mo_349306
