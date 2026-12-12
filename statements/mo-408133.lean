import Mathlib

/-!
# Curvature and movable blow-up in first-order equations

Source: https://mathoverflow.net/questions/408133
Credit: @brownjasonlee

The source asks for *a* geometric explanation. We use signed Euclidean
curvature of the projected characteristic (the solution graph), with
the physical time direction distinguished. This is a global test for
real escape as in the examples, with no contact-invariance claim.

Parameterize a rising graph by height y, writing (t(y), y). Its ODE
is dy/dt = 1/g(y), where g = dt/dy > 0. We take the tail y ≥ 1
(the height origin can be freely translated). Assume the tangent tends
to vertical. No convexity or sign condition on curvature is imposed.
A finite time asymptote is equivalent to boundedness above of the
truncated signed curvature moments, integrated in height. Resetting
time to zero at different heights then moves the singularity.
-/

open Real Set Filter Topology
noncomputable section
namespace OMA.S_mo_408133

def curvature (g d : ℝ → ℝ) (y : ℝ) :=
  -d y / (√(1 + (g y)^2))^3

def test (g d : ℝ → ℝ) : Prop :=
  ∃ B : ℝ, ∀ R : ℝ, 1 ≤ R → (∫ y in (1:ℝ)..R, (y-1)*curvature g d y) ≤ B

def Graph (t g d : ℝ → ℝ) : Prop :=
  (∀ y ≥ (1:ℝ), HasDerivAt t (g y) y ∧ HasDerivAt g (d y) y ∧ 0 < g y) ∧
  ContinuousOn d (Ici 1) ∧ Tendsto g atTop (𝓝 0)

theorem main :
    (∀ t g d : ℝ → ℝ, Graph t g d →
      (test g d ↔ ∃ T : ℝ, Tendsto t atTop (𝓝 T) ∧
        StrictAntiOn (fun a => T - t a) (Ici 1) ∧
        ∀ a ≥ (1:ℝ), 0 < T - t a ∧
          Tendsto (fun y => t y - t a) atTop (𝓝 (T - t a)))) ∧
    -- y' = y
    (Graph log (fun y => y⁻¹) (fun y => -(y^2)⁻¹) ∧
      ¬ test (fun y => y⁻¹) (fun y => -(y^2)⁻¹)) ∧
    -- y' = y²
    (Graph (fun y => -y⁻¹) (fun y => (y^2)⁻¹) (fun y => -2 / y^3) ∧
      test (fun y => (y^2)⁻¹) (fun y => -2 / y^3) ∧
      ∀ a ≥ (1:ℝ), Tendsto (fun y => -y⁻¹ + a⁻¹) atTop (𝓝 a⁻¹)) := by
  sorry

end OMA.S_mo_408133
