import Mathlib

/-!
# Trapped billiard trajectories on nonconvex tables
Source: Matthias Ludewig, MathOverflow 203620. Credit: @brownjasonlee.
A smooth boundary is locally the regular zero set of a smooth defining
function positive inside. A trajectory is specified by its successive impact
positions, positive flight times and Euclidean unit velocities. Between impacts
it is parametrized by p + t v. The dot-product reflection formula uses an
unnormalized normal and divides by its squared length. One may start in the
interior halfway along the first flight. Summable times give a finite terminal
time and the impacts converge to a boundary point.
-/
namespace OMA.S_mo_203620
open Set Filter
open scoped Topology ContDiff
abbrev Pt := ℝ × ℝ
def dot (a b : Pt) := a.1*b.1 + a.2*b.2
noncomputable def normal (φ : Pt → ℝ) (p : Pt) : Pt :=
  (fderiv ℝ φ p (1,0), fderiv ℝ φ p (0,1))
def defines (Ω : Set Pt) (p : Pt) (φ : Pt → ℝ) : Prop :=
  ContDiff ℝ ∞ φ ∧ φ p = 0 ∧ normal φ p ≠ 0 ∧
  ∀ᶠ z in 𝓝 p, z∈Ω ↔ 0 < φ z
def reflects (u v N : Pt) : Prop :=
  v = u - (2*dot u N / dot N N) • N

theorem main : ∃ (Ω : Set Pt), IsOpen Ω ∧ IsPreconnected Ω ∧ ¬Convex ℝ Ω ∧
    (∀ p ∈ frontier Ω, ∃ φ, defines Ω p φ) ∧
    ∃ (p v : ℕ → Pt) (dt : ℕ → ℝ) (q : Pt),
      q∈frontier Ω ∧ Tendsto p atTop (𝓝 q) ∧ Summable dt ∧
      (∀ n, 0 < dt n ∧ dot (v n) (v n) = 1 ∧ p n∈frontier Ω ∧
        p (n+1) = p n + dt n • v n ∧
        ∀ t : ℝ, 0<t → t<dt n → p n + t • v n ∈ Ω) ∧
      ∀ n, ∃ φ, defines Ω (p (n+1)) φ ∧ reflects (v n) (v (n+1)) (normal φ (p (n+1))) := by
  sorry
end OMA.S_mo_203620
