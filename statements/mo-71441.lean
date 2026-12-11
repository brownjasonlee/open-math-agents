import Mathlib

/-!
# A numerical scheme for two coupled switching equations

Source: https://mathoverflow.net/questions/71441
Credit: @brownjasonlee

The source asks for a scheme and specifies twice continuously differentiable
unknowns on the entire line. The first result shows why a classical target
cannot be promised, even with smooth admissible data. The second gives a
numerical scheme on any finite uniform grid with supplied boundary values.
We prove convergence of the simultaneous iteration to a solution of the
discretized minimum equations. No boundary values at infinity are given in
the question. The theorem makes no assertion of a classical continuum limit.
-/

open Filter Topology Real
noncomputable section
namespace OMA.S_mo_71441

def residual (μ σ ρ lam : ℝ) (g f : ℝ → ℝ) (x : ℝ) : ℝ :=
  ρ * f x - ((μ - σ^2/2) * deriv f x + σ^2/2 * deriv (deriv f) x + lam * (g x - f x))

def classical (μ σ ρ lam D₁ D₂ : ℝ) (g₁ g₂ : ℝ → ℝ) : Prop :=
  ∃ f₁ f₂ : ℝ → ℝ, ContDiff ℝ 2 f₁ ∧ ContDiff ℝ 2 f₂ ∧ ∀ x : ℝ,
    min (residual μ σ ρ lam g₁ f₁ x) (f₁ x - f₂ x + exp x * D₁) = 0 ∧
    min (residual μ σ ρ lam g₂ f₂ x) (f₂ x - f₁ x - exp x * D₂) = 0

abbrev Grid (n : ℕ) := Fin n → ℝ × ℝ

/-- The two continuation values, after moving diagonal terms to the left.
Use the positive off-diagonal drift stencil and centered diffusion. -/
def cont {n : ℕ} (μ σ ρ lam h x₀ : ℝ) (g₁ g₂ : ℝ → ℝ)
    (lo hi : ℝ × ℝ) (v : Grid n) (i : Fin n) : ℝ × ℝ :=
  let x := x₀ + i.val * h
  let l := σ^2 / (2*h^2) + max (σ^2/2 - μ) 0 / h
  let r := σ^2 / (2*h^2) + max (μ - σ^2/2) 0 / h
  let d := ρ + lam + l + r
  let a := if i.val = 0 then lo else v ⟨i.val - 1, by omega⟩
  let b := if hj : i.val + 1 < n then v ⟨i.val + 1, hj⟩ else hi
  ((l*a.1 + r*b.1 + lam*g₁ x)/d, (l*a.2 + r*b.2 + lam*g₂ x)/d)

def step {n : ℕ} (c : Grid n → Grid n) (x₀ h D₁ D₂ : ℝ) (v : Grid n) : Grid n :=
  fun i =>
    let p := exp (x₀ + i.val * h)
    let y := c v i
    (max y.1 (y.2 - p*D₁), max y.2 (y.1 + p*D₂))

theorem main :
    (∃ (μ σ ρ lam D₁ D₂ C₁ C₂ : ℝ) (g₁ g₂ : ℝ → ℝ),
      0 < μ ∧ 0 < σ ∧ 0 < ρ ∧ 0 < lam ∧ 0 < D₂ ∧ D₂ < D₁ ∧
      0 < C₁ ∧ 0 < C₂ ∧ ContDiff ℝ 2 g₁ ∧ ContDiff ℝ 2 g₂ ∧
      (∀ x, 0 ≤ g₁ x ∧ g₁ x ≤ C₁ ∧ 0 ≤ g₂ x ∧ g₂ x ≤ exp x * C₂) ∧
      ¬ classical μ σ ρ lam D₁ D₂ g₁ g₂) ∧
    (∀ (n : ℕ) (μ σ ρ lam D₁ D₂ h x₀ : ℝ) (g₁ g₂ : ℝ → ℝ) (lo hi : ℝ × ℝ),
      0 < μ → 0 < σ → 0 < ρ → 0 < lam → 0 < D₂ → D₂ < D₁ → 0 < h →
      let c : Grid n → Grid n := cont μ σ ρ lam h x₀ g₁ g₂ lo hi
      ∃ u : Grid n, (∀ v : Grid n,
        Tendsto (fun k : ℕ => (step c x₀ h D₁ D₂)^[k] v) atTop (𝓝 u)) ∧
        ∀ i : Fin n, let p := exp (x₀ + i.val * h)
                     min ((u i).1 - (c u i).1) ((u i).1 - (u i).2 + p*D₁) = 0 ∧
                     min ((u i).2 - (c u i).2) ((u i).2 - (u i).1 - p*D₂) = 0) := by
  sorry

end OMA.S_mo_71441
