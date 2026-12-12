import Mathlib

/-!
# An all-orders expansion of the Maass-form contour integral

Source: https://mathoverflow.net/questions/178250
Credit: @brownjasonlee

The counterclockwise unit circle is cut at −1. Powers use principal
branches. Set u = exp(−ix) and reverse integration bounds, which gives
the factor i u in the integrand. Both endpoints independently approach
the cut from inside the arc. No regularity at the singular point is assumed.

We compute the coefficients by a fixed vertical segment and two
decaying rays. The theorem proves convergence of each coefficient
and an error bound after every order in exp(−R) = t⁻².
-/

noncomputable section
open Complex Real Filter Topology
namespace OMA.S_mo_178250

def amp (p q x : ℂ) : ℂ :=
  Complex.exp (-p * Complex.log (2+x) + q * (1+x) * Complex.exp (-(Complex.log (2+x))/2))

def weight (p z : ℂ) := Complex.exp (Complex.exp z + (1-p)*z)

def kernel (p : ℂ) (R : ℝ) (z : ℂ) : ℂ :=
  weight p z * amp p (Complex.exp (-z/2)) (Complex.exp (z-R))

def vertical (f : ℂ → ℂ) (R : ℝ) :=
  I * ∫ y in -π..π, f (R + y*I)

def ray (f : ℂ → ℂ) (y R : ℝ) := ∫ x in (0:ℝ)..R, f (x + y*I)

def hankel (f : ℂ → ℂ) (R : ℝ) :=
  vertical f 0 + ray f π R - ray f (-π) R

def mode (p : ℂ) (j : ℕ) (z : ℂ) : ℂ :=
  weight p z * (Real.exp z.re : ℂ)^j *
    ((j.factorial : ℂ)⁻¹ * iteratedDeriv j
      (fun x : ℝ => amp p (Complex.exp (-z/2)) (Complex.exp (z-z.re)*x)) 0)

/-- The source integrand including the angular differential. -/
def circle (η : ℂ) (t x : ℝ) : ℂ :=
  let u := Complex.exp (-(x:ℂ)*I)
  let r := (1+u)^((1:ℂ)/2)
  I * u * Complex.exp (r * (1/(t:ℂ) + (t:ℂ)^2 / (u ^ ((1:ℂ)/2)))) * u ^ η / r

def arc (η : ℂ) (t : ℝ) (ab : ℝ × ℝ) :=
  ∫ x in ab.1..ab.2, circle η t x

def endpointsFilter : Filter (ℝ × ℝ) := 𝓝[>] (-π) ×ˢ 𝓝[<] π

theorem main : ∀ η : ℂ, ∃ J : ℝ → ℂ, ∃ c : ℕ → ℂ,
    (∀ t > 0, Tendsto (arc η t) endpointsFilter (𝓝 (J t))) ∧
    (∀ j, Tendsto (hankel (mode (η+3/2) j)) atTop (𝓝 (c j))) ∧
    (∀ N : ℕ, ∃ C : ℝ, 0 < C ∧ ∀ t : ℝ, 1 ≤ t →
      ‖J t / (2 * Complex.exp ((t:ℂ)^2) * (t:ℂ)^(2*η+1)) -
        ∑ j ∈ Finset.range (N+1), ((t:ℂ)^2)⁻¹ ^ j * c j‖ ≤
        C * ((t^2)⁻¹)^(N+1)) := by
  sorry

end OMA.S_mo_178250
