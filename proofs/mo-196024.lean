import OMAStatements.S_mo_196024
-- Source: https://github.com/lefttosolve2/open-math-agents/blob/68aaf0ae7bd4d587db7f52aa85c8c7df704dda35/proofs/mo-196024.lean (via LTS Wiki)
-- Adapted from jacksundaynature's shorter proof. First proof by harryxo in PR #110996.
-- In particular the span argument and the collinear obstruction are retained.
open Finset OMA.S_mo_196024 ComplexConjugate

def F (k : ℕ) (z : ℂ) : Fin (k + 1) × Fin (k + 1) → ℂ := fun ij => z ^ ij.1.val * conj z ^ ij.2.val

-- Multiplication by one circle equation only shifts the two exponents by zero or one.
theorem row {k : ℕ} (c : Fin k → ℂ) (r : Fin k → ℝ) (s : Finset (Fin k)) :
    ∀ i j : ℕ, i + #s ≤ k → j + #s ≤ k →
    ∃ L : (Fin (k + 1) × Fin (k + 1) → ℂ) →ₗ[ℂ] ℂ, ∀ z, L (F k z) =
      z ^ i * conj z ^ j * ∏ a ∈ s, ((z - c a) * conj (z - c a) - (r a : ℂ)^2) := by
  induction s using Finset.induction_on with
  | empty =>
    intro i j hi hj
    simp at hi hj
    exact ⟨LinearMap.proj (⟨i, by omega⟩, ⟨j, by omega⟩), fun z => by simp [F]⟩
  | @insert a s ha ih =>
    intro i j h g
    rw [card_insert_of_notMem ha] at h g
    obtain ⟨A, hA⟩ := ih i j (by omega) (by omega)
    obtain ⟨B, hB⟩ := ih (i+1) j (by omega) (by omega)
    obtain ⟨C, hC⟩ := ih i (j+1) (by omega) (by omega)
    obtain ⟨D, hD⟩ := ih (i+1) (j+1) (by omega) (by omega)
    refine ⟨D - conj (c a) • B - c a • C + (c a * conj (c a) - (r a : ℂ)^2) • A, fun z => ?_⟩
    simp only [LinearMap.add_apply, LinearMap.sub_apply, LinearMap.smul_apply, smul_eq_mul,
      hA, hB, hC, hD, prod_insert ha, map_sub, pow_succ]
    ring

-- For the lower bound it suffices to pair up an even number of points.
theorem sc (k : ℕ) : ∀ s : Finset ℂ, #s = 2 * k → Covered k s := by
  induction k with
  | zero => intro s h; simp at h; subst s; exact ⟨0, 0, nofun, by simp⟩
  | succ k ih =>
    intro s h
    obtain ⟨t, ht, he⟩ := exists_subset_card_eq (show 2 ≤ #s by omega)
    obtain ⟨c, r, hr, H⟩ := ih (s \ t) (by rw [card_sdiff_of_subset ht]; omega)
    obtain ⟨x, y, hxy, rfl⟩ := card_eq_two.mp he
    let a := (x + y) / 2
    have hp : 0 < ‖x-a‖ := norm_pos_iff.mpr fun e => hxy (by dsimp [a] at e; linear_combination 2 * e)
    refine ⟨Fin.cons a c, Fin.cons ‖x-a‖ r, Fin.cases (by simpa using hp) (by simpa), fun z hz => ?_⟩
    by_cases e : z ∈ ({x,y} : Finset ℂ)
    · refine ⟨0, ?_⟩
      simp only [Fin.cons_zero, ← Complex.normSq_eq_norm_sq]
      rcases mem_insert.mp e with rfl | h'
      · rfl
      rw [mem_singleton.mp h', show y-a = -(x-a) by dsimp [a]; ring, Complex.normSq_neg]
    obtain ⟨i, hi⟩ := H z (mem_sdiff.mpr ⟨hz,e⟩)
    exact ⟨i.succ, by simpa⟩

theorem OMA.solution : type_of% @OMA.S_mo_196024.main := by
  intro k hk
  refine ⟨fun s hs hcov => ?_, fun n h => ?_⟩
  · obtain ⟨b, hb, hcard, hspan, -⟩ :=
      Submodule.exists_finset_span_eq_linearIndepOn ℂ (s.image (F k) : Set (Fin (k + 1) × Fin (k + 1) → ℂ))
    have hF : ∀ z w, F k z = F k w → z = w := fun z w e => by
      simpa [F] using congrFun e (⟨1, by omega⟩, 0)
    obtain ⟨u, htu, hus, hu⟩ := exists_subsuperset_card_eq (filter_subset (fun z => F k z ∈ b) s)
      ((card_le_card_of_injOn (F k) (fun z hz => (mem_filter.1 hz).2) fun z _ w _ => hF z w).trans
        (hcard ▸ (Submodule.finrank_le _).trans (by simp [pow_two]))) hs
    obtain ⟨c, r, h0, hc⟩ := hcov u hus hu
    obtain ⟨L, hL⟩ := row c r univ 0 0 (by simp) (by simp)
    have hz (z : ℂ) : L (F k z) = 0 ↔ ∃ i, Complex.normSq (z - c i) = r i ^ 2 := by
      rw [hL]
      simp only [pow_zero, one_mul, prod_eq_zero_iff, mem_univ, true_and, sub_eq_zero,
        Complex.mul_conj, ← Complex.ofReal_pow, Complex.ofReal_inj]
    have hker : Submodule.span ℂ (b : Set _) ≤ LinearMap.ker L := Submodule.span_le.2 fun v hv => by
      obtain ⟨z, hz', rfl⟩ := mem_image.1 (hb hv)
      exact (hz z).2 (hc z (htu (mem_filter.2 ⟨hz', hv⟩)))
    exact ⟨c, r, h0, fun z hz' => (hz z).1
      (hker (hspan ▸ Submodule.subset_span (mem_image_of_mem _ hz')))⟩
  by_contra! hn
  obtain ⟨c, r, -, hc⟩ := h ((range (2 * k + 1)).image (Nat.cast : ℕ → ℂ))
    (by rw [card_image_of_injective _ Nat.cast_injective, card_range]; omega)
    fun t ts ht => by
      obtain ⟨u, htu, _, hu⟩ := exists_subsuperset_card_eq ts (show #t ≤ 2*k by omega)
        (by rw [card_image_of_injective _ Nat.cast_injective, card_range]; omega)
      obtain ⟨c, r, hr, H⟩ := sc k u hu
      exact ⟨c, r, hr, fun z hz => H z (htu hz)⟩
  choose i hi using fun m (hm : m ∈ range (2 * k + 1)) => hc m (mem_image_of_mem _ hm)
  have := card_le_card_of_injOn (s := (range (2 * k + 1)).attach) (t := univ)
    (fun m => (i m.1 m.2, decide ((c (i m.1 m.2)).re ≤ m.1))) (by simp) fun m _ m' _ e => by
    simp only [Prod.mk.injEq, decide_eq_decide] at e
    have h1 := hi m.1 m.2
    have h2 := hi m'.1 m'.2
    have e2 := e.2
    rw [e.1] at h1 e2
    simp [Complex.normSq_apply] at h1 h2
    refine Subtype.ext (Nat.cast_injective (R := ℝ) ?_)
    rcases le_or_gt (c (i m'.1 m'.2)).re m.1 with h | h <;>
      [have := e2.1 h; have := mt e2.2 (not_le.2 h)] <;> nlinarith
  simp at this
  omega
