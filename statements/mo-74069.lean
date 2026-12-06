import Mathlib

/-!
# Polynomial signal-flow graphs
MathOverflow 74069 asks how to model a network that sums incoming polynomials
before applying a node polynomial, including convergent feedback. This is a
nonlinear signal-flow graph. See "Signal Flow Graph Solutions of Nonlinear
Algebraic Equations and Their Applications", Journal of Applied Sciences (2004).
Formalization by @brownjasonlee.

Source nodes receive the external indeterminate. A rank increasing along edges
is a topological ordering, with ties permitted. In this case synchronous symbolic
propagation recovers the unique network polynomial at each node after at most
one more step than its rank. Evaluation commutes with every propagation step.
For arbitrary wiring, every convergent real orbit solves the feedback equations;
on an invariant complete state space a contraction gives the unique response.
-/
namespace OMA.S_mo_74069
open Polynomial Filter
open scoped Polynomial
structure Net (n : ℕ) where
  pred : Fin n → Finset (Fin n)
  gate : Fin n → ℝ[X]

noncomputable def symbolic {n} (G : Net n) (y : Fin n → ℝ[X]) (v : Fin n) : ℝ[X] :=
  (G.gate v).comp (if (G.pred v).Nonempty then ∑ u ∈ G.pred v, y u else X)
noncomputable def step {n} (G : Net n) (x : ℝ) (y : Fin n → ℝ) (v : Fin n) : ℝ :=
  (G.gate v).eval (if (G.pred v).Nonempty then ∑ u ∈ G.pred v, y u else x)

theorem main : ∀ (n : ℕ) (G : Net n),
    (∀ (p : Fin n → ℝ[X]) (x : ℝ) (t : ℕ) (v : Fin n),
      (((symbolic G)^[t] p v).eval x) = (step G x)^[t] (fun u => (p u).eval x) v) ∧
    (∀ r : Fin n → ℕ, (∀ v, ∀ u ∈ G.pred v, r u < r v) →
      ∃! q : Fin n → ℝ[X], symbolic G q = q ∧
        ∀ p t v, r v < t → (symbolic G)^[t] p v = q v) ∧
    (∀ x y z, Tendsto (fun t : ℕ => (step G x)^[t] y) atTop (nhds z) → step G x z = z) ∧
    (∀ (x : ℝ) (s : Set (Fin n → ℝ)) [Nonempty s] [CompleteSpace s]
      (h : Set.MapsTo (step G x) s s) (K : NNReal),
      ContractingWith K (h.restrict (step G x) s s) →
      ∃! z : s, step G x z = z.val ∧
        ∀ y : s, Tendsto (fun t : ℕ => (step G x)^[t] y.val) atTop (nhds z.val)) := by
  sorry
end OMA.S_mo_74069
