import OMAStatements.S_mo_74069
import Mathlib

open OMA.S_mo_74069 Polynomial Filter
open scoped Polynomial
private theorem stabilizes {n} (G : Net n) (r : Fin n → ℕ)
    (h : ∀ v, ∀ u ∈ G.pred v, r u < r v)
    (t s : ℕ) (p q : Fin n → ℝ[X]) (v : Fin n) (ht : r v < t) (hs : r v < s) :
    (symbolic G)^[t] p v = (symbolic G)^[s] q v := by
  induction t generalizing s v with
  | zero => omega
  | succ t ih =>
    cases s with
    | zero => omega
    | succ s =>
      simp only [Function.iterate_succ_apply', symbolic]
      split
      · congr 1
        apply Finset.sum_congr rfl
        intro u hu
        have := h v u hu
        exact ih s u (by omega) (by omega)
      · rfl

theorem OMA.solution : type_of% @OMA.S_mo_74069.main := by
  intro n G
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro p x t
    induction t with
    | zero => intro v; rfl
    | succ t ih =>
      intro v
      simp only [Function.iterate_succ_apply', symbolic, step, Polynomial.eval_comp]
      split
      · simp [Polynomial.eval_finsetSum, ih]
      · simp
  · intro r h
    let N := (∑ v, r v) + 1
    have bound (v : Fin n) : r v < N := by
      have a := Finset.single_le_sum (f := r) (fun _ _ => Nat.zero_le _) (Finset.mem_univ v)
      dsimp [N]; omega
    let q := (symbolic G)^[N] (0 : Fin n → ℝ[X])
    refine ⟨q, ⟨?_, ?_⟩, ?_⟩
    · funext v
      simpa only [Function.iterate_succ_apply', q] using
        stabilizes G r h (N+1) N 0 0 v (by have := bound v; omega) (bound v)
    · intro p t v ht
      exact stabilizes G r h t N p 0 v ht (bound v)
    · intro z hz
      funext v
      exact (hz.2 0 N v (bound v)).symm
  · intro x y z H
    apply isFixedPt_of_tendsto_iterate H
    apply Continuous.continuousAt
    apply continuous_pi
    intro v
    unfold step
    split
    · exact (G.gate v).continuous.comp (by fun_prop)
    · exact continuous_const
  · intro x s _ _ h K hf
    refine ⟨hf.fixedPoint _ , ⟨congrArg Subtype.val hf.fixedPoint_isFixedPt, ?_⟩, ?_⟩
    · intro y
      simpa only [Function.comp_def, h.coe_iterate_restrict] using
        (continuous_subtype_val.tendsto _).comp (hf.tendsto_iterate_fixedPoint y)
    · intro z hz
      exact hf.fixedPoint_unique (Subtype.ext hz.1)
