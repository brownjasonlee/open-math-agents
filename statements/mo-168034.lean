import Mathlib

/-!
# A spherical integral formula for the punctured finite cylinder

Source: https://mathoverflow.net/questions/168034
Credit: @brownjasonlee

We give an explicit limit of finite iterated integrals for the requested
solution. We read the boundary conditions in the continuous Dirichlet
sense, so the data on the side walls vanish at the rims. Continuous
functions on the respective height intervals may be extended constantly
beyond their endpoints. As the question asks for a formula for the solution,
we assert a representation for every such solution, with uniform convergence
on the whole closed shell. Existence for continuous compatible data on
this Lipschitz domain is a separate standard Dirichlet theorem.

Harmonicity is expressed by the spherical mean value characterization in
three Cartesian dimensions. Averaging antipodal pairs gives the same mean.
The domain and data are rotationally invariant. The representation also
gives uniqueness, so no symmetry restriction on the solution is needed.
-/

open MeasureTheory Set Filter
noncomputable section
namespace OMA.S_mo_168034

abbrev E := EuclideanSpace ℝ (Fin 3)
abbrev S := ↥(Metric.sphere (0 : E) 1)

def radial (x : E) : EuclideanSpace ℝ (Fin 2) :=
  WithLp.toLp 2 ![x 0, x 1]

def gauge (x : E) : ℝ := max ‖radial x‖ |x 2|

def shell : Set E := {x | gauge x ∈ Icc 1 2}

def step (x : E) : ℝ := min (gauge x - 1) (2 - gauge x) / 2

def surface : Measure S := (volume : Measure E).toSphere

def law : Measure S := (surface univ)⁻¹ • surface

def mean (f : E → ℝ) (x : E) (h : ℝ) : ℝ :=
  ∫ v : S, (f (x + h • (v : E)) + f (x - h • (v : E))) / 2 ∂law

def liftData (a b : ℝ → ℝ) (x : E) : ℝ :=
  let r := max 1 (gauge x)
  (2 - r) * a (x 2 / r) + (r - 1) * b (2 * x 2 / r)

def series (F : E → ℝ) : ℕ → E → ℝ
  | 0 => F
  | n+1 => fun x => F x + mean (series F n) x (step x)

def formula (a b : ℝ → ℝ) (n : ℕ) (x : E) : ℝ :=
  series (liftData a b) n x / ((n : ℝ) + 1)

theorem main :
    ∀ a b : ℝ → ℝ, Continuous a → Continuous b →
    a (-1) = 0 → a 1 = 0 → b (-2) = 0 → b 2 = 0 →
    ∀ u : E → ℝ, ContinuousOn u shell →
    (∀ x : E, gauge x = 1 → u x = a (x 2)) →
    (∀ x : E, gauge x = 2 → u x = b (x 2)) →
    (∀ x : E, ∀ h : ℝ, 0 < h →
      (∀ y ∈ Metric.closedBall x h, gauge y ∈ Ioo 1 2) →
      mean u x h = u x) →
    TendstoUniformlyOn (formula a b) u atTop shell := by
  sorry

end OMA.S_mo_168034

