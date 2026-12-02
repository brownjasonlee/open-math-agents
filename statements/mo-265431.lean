import Mathlib

/-!
# Random rotations about a moving centroid

Source: https://mathoverflow.net/questions/265431, Joseph O'Rourke (CC BY-SA).
Formalization credit: @brownjasonlee.

The source asks for geometric conditions giving a disk or extinction with high
probability. Angles are independent and uniform on a turn. The plane is ℂ and
regions are closed and bounded. The shrinking limit is the intersection over
all stages. The centroid is the area average, with value zero on null sets.

The first two conclusions give quantitative sufficient conditions for the two
outcomes. The final conclusions classify limits for shapes with connected
complement and exclude finite extinction for convex bodies. Radius zero in
the classification is allowed. Positive limiting radius for every convex
body is a further question.
-/
namespace OMA.S_mo_265431
open Set Filter Real MeasureTheory ProbabilityTheory
open scoped ENNReal Topology
noncomputable section

def polar (r t : ℝ) : ℂ := (r : ℂ) * (Circle.exp t : ℂ)

def ribbon (w : ℝ) : Set ℂ :=
  {z | ∃ t ∈ Icc (-π) π, ∃ r : ℝ, 0 < r ∧
    1 + π + t ≤ r^3 ∧ r^3 ≤ 1 + π + t + w ∧ z = polar r t}

def turn (θ : ℝ) (z : ℂ) : ℂ := (Circle.exp θ : ℂ) * z

def centroid (S : Set ℂ) : ℂ := (volume.real S)⁻¹ • ∫ z in S, z

def rotationAbout (c : ℂ) (θ : ℝ) (z : ℂ) := c + turn θ (z-c)

def nextRegion (S : Set ℂ) (θ : ℝ) := S ∩ rotationAbout (centroid S) θ '' S

def process (S : Set ℂ) (angles : ℕ → ℝ) : ℕ → Set ℂ
  | 0 => S
  | n+1 => nextRegion (process S angles n) (angles n)

def sectors (δ : ℝ) : Set ℂ := {z | ∃ r : ℝ, 0 < r ∧
  ∃ t ∈ Icc (-δ) δ, ∃ k : ℤ, z = polar r (t+k*π)}

def limitSet (K : Set ℂ) (angles : ℕ → ℝ) := ⋂ n, process K angles n

def angleLaw : Measure ℝ := cond volume (Icc 0 (2*π))

theorem main :
    (∀ w : ℝ, 0 < w → w < π →
      IsCompact (ribbon w) ∧ (interior (ribbon w)).Nonempty ∧
      Nonempty (↥(Icc (-π) π ×ˢ Icc (0:ℝ) w) ≃ₜ ↥(ribbon w)) ∧
      angleLaw.real {θ | nextRegion (ribbon w) θ = ∅} = 1-w/π) ∧
    (∀ {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω) [IsProbabilityMeasure μ]
      (A : ℕ → Ω → ℝ) (S : Set ℂ) (r δ : ℝ),
      Measurable (A 0) → μ.map (A 0) = angleLaw → 0 < r → 0 ≤ δ → 4*δ ≤ π →
      centroid S = 0 → Metric.closedBall (0:ℂ) r ⊆ S →
      S \ Metric.closedBall (0:ℂ) r ⊆ sectors δ →
      ∃ E : Set Ω, MeasurableSet E ∧ μ.real E = 1-4*δ/π ∧
        ∀ ω ∈ E, ∀ n, process S (fun k => A k ω) (n+1) = Metric.closedBall 0 r) ∧
    (∀ {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω) [IsProbabilityMeasure μ]
      (A : ℕ → Ω → ℝ), (∀ n, Measurable (A n)) → iIndepFun A μ →
      (∀ n, μ.map (A n) = angleLaw) → ∀ K : Set ℂ, IsCompact K →
      (IsPreconnected Kᶜ → ∀ᵐ ω ∂μ, (∃ n, process K (fun k => A k ω) n = ∅) ∨
        ∃ (c : ℂ) (r : ℝ), 0 ≤ r ∧ limitSet K (fun k => A k ω) = Metric.closedBall c r) ∧
      (Convex ℝ K → (interior K).Nonempty →
        (∀ (a : ℕ → ℝ) (n : ℕ), (interior (process K a n)).Nonempty) ∧
        ∀ᵐ ω ∂μ, ∃ (c : ℂ) (r : ℝ), 0 ≤ r ∧
          limitSet K (fun k => A k ω) = Metric.closedBall c r)) := by
  sorry

end
end OMA.S_mo_265431
