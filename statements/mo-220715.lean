import Mathlib

/-!
# Can the time derivative in a degenerate diffusion equation fail to be a function?

Source: https://mathoverflow.net/questions/220715
Credit: Pace, formalization by @brownjasonlee

The comments allow degenerate nonlinearities and smooth dependence on
time. We answer the regularity question in that generality by asking for
a counterexample, even with zero right hand side and zero initial data.
The law is continuous, nondecreasing, flat on [0,1], nonlinear, smooth
in time and time dependent even up to multiplication by a scalar. This
does not address strictly increasing porous medium laws.

We use (0,1) in space and time, with H = L² in space. The post specifies
no spatial boundary condition. The test functions below vanish at both
ends. We express C([0,1],L²) by the usual integral metric squared. The
spatial weak derivative of β(t,u) is v. Joint measurability and a uniform
spatial H¹ bound in particular give the requested L² in time with values
in H¹. The equation is in its spatially tested weak form.

We use the integrated characterization of an L¹ time derivative for a
continuous L¹-valued curve. At each t the solution must equal its initial
value plus the integral of that derivative as an L¹ class in space. The
exceptional set in space can depend on t. Failure also excludes L² on
this finite cylinder.
-/

namespace OMA.S_mo_220715
open MeasureTheory Set Filter Topology
noncomputable section

abbrev I := Icc (0:ℝ) 1
abbrev μ := volume.restrict I

def law (β : ℝ → ℝ → ℝ) :=
  ContinuousOn (Function.uncurry β) (I ×ˢ univ) ∧
  (∀ s : ℝ, ContDiffOn ℝ ⊤ (fun t => β t s) I) ∧
  (∀ t ∈ I, Monotone (β t) ∧ β t 0 = 0 ∧ β t 1 = 0 ∧ 0 < β t 2) ∧
  β 0 2 * β 1 3 ≠ β 1 2 * β 0 3

def profile (u : ℝ → ℝ → ℝ) :=
  (∀ x ∈ I, u 0 x = 0) ∧ (∀ t ∈ I, MemLp (u t) 2 μ) ∧
  ∀ s ∈ I, Tendsto (fun t => ∫ x, (u t x - u s x)^2 ∂μ) (𝓝[I] s) (𝓝 0)

def test (φ : ℝ → ℝ) :=
  ContDiff ℝ 1 φ ∧ φ 0 = 0 ∧ φ 1 = 0

def energy (w v : ℝ → ℝ → ℝ) :=
  Measurable (Function.uncurry w) ∧ Measurable (Function.uncurry v) ∧
  (∃ C : ℝ, ∀ t ∈ I, MemLp (w t) 2 μ ∧ MemLp (v t) 2 μ ∧
    (∫ x, (w t x)^2 + (v t x)^2 ∂μ) ≤ C) ∧
  ∀ t ∈ I, ∀ φ, test φ →
    (∫ x, w t x * deriv φ x ∂μ) = -∫ x, v t x * φ x ∂μ

def equation (u v : ℝ → ℝ → ℝ) :=
  ∀ t ∈ Ioo (0:ℝ) 1, ∀ φ, test φ →
    HasDerivAt (fun s => ∫ x, u s x * φ x ∂μ) (-(∫ x, v t x * deriv φ x ∂μ)) t

def integrableTimeDerivative (u : ℝ → ℝ → ℝ) :=
  ∃ g : ℝ → ℝ → ℝ, Integrable (Function.uncurry g) (μ.prod μ) ∧
    ∀ t ∈ I, ∀ᵐ x ∂μ, u t x = u 0 x + ∫ s in (0:ℝ)..t, g s x

theorem main : ∃ β u v : ℝ → ℝ → ℝ, law β ∧ profile u ∧
    energy (fun t x => β t (u t x)) v ∧ equation u v ∧
    ¬ integrableTimeDerivative u := by
  sorry
end
end OMA.S_mo_220715
