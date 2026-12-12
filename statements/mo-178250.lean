import Mathlib

/-!
# An all-orders expansion of the Maass-form contour integral

Source: https://mathoverflow.net/questions/178250
Credit: @brownjasonlee

We use the counterclockwise contour with principal branches and endpoint
limits at −1. The statement uses logarithmic contour coordinates. Put
p = η + 3/2, R = log(t²), w = t²(√(1+1/u)−1), z = log w.
After dividing by 2 exp(t²) exp((p−1)R), the integral is the integral
of kernel p R dz from R−πi to R+πi. The sign of the Jacobian has
reversed the endpoints. The lift may be straightened in Re z ≤ R
since 2+exp(z−R) has positive real part there. See the change of
variables in the submission. No saddle-point assumption is used.

We also verify path independence for every C¹ lift in a box containing
the transformed contour. Indeed v = exp(iθ)/(1+√(1+exp(iθ))) yields
z = R+iθ−log(1+√(1+exp(iθ))). The denominator has modulus between
1 and 3. The imaginary part of z has absolute value at most 2π.
A quadratic reparametrization at each end removes the square-root
endpoint singularities.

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

theorem main : ∀ η : ℂ, let p := η + 3/2
    (∀ (R : ℝ) (γ v : ℝ → ℂ), γ 0 = R - π*I → γ 1 = R + π*I →
      ContinuousOn v (Set.Icc 0 1) →
      (∀ s ∈ Set.Icc (0:ℝ) 1, HasDerivAt γ (v s) s ∧
        R-2 ≤ (γ s).re ∧ (γ s).re ≤ R ∧ |(γ s).im| ≤ 8) →
      (∫ s in (0:ℝ)..1, v s * kernel p R (γ s)) = vertical (kernel p R) R) ∧
    ∃ c : ℕ → ℂ,
      (∀ j, Tendsto (hankel (mode p j)) atTop (𝓝 (c j))) ∧
      (∀ N : ℕ, ∃ C : ℝ, 0 < C ∧ ∀ R : ℝ, 0 ≤ R →
        ‖vertical (kernel p R) R -
          ∑ j ∈ Finset.range (N+1), (Real.exp (-R) : ℂ)^j * c j‖ ≤
            C * (Real.exp (-R))^(N+1)) := by
  sorry

end OMA.S_mo_178250
