import OMAStatements.S_mo_506780
import Mathlib

/-!
Group integers by least prime divisor, then share the truncated recursion
across all roots. The two external streams use the same capped histogram.
-/

open Finset OMA.S_mo_506780
namespace SharedSieve

def rough (N p : ℕ) := (Icc 2 N).filter fun n => p ≤ n.minFac
def comp (N : ℕ) := (Icc 2 N).filter fun n => ¬n.Prime

lemma fibre (N p : ℕ) :
    #((comp N).filter fun n => n.minFac = p) =
      if p.Prime then #(rough (N/p) p) else 0 := by
  split_ifs with hp
  · symm
    refine card_bij (fun m _ => m*p) ?_ ?_ ?_
    · intro m hm
      obtain ⟨⟨hm, hN⟩, h⟩ : (2 ≤ m ∧ m ≤ N/p) ∧ p ≤ m.minFac := by
        simpa only [rough, mem_filter, mem_Icc] using hm
      have he : (m*p).minFac = p := by
        refine le_antisymm (Nat.minFac_le_of_dvd hp.two_le (dvd_mul_left _ _)) ?_
        have aux : m*p = 1 ∨ p ≤ (m*p).minFac := by
          apply Nat.le_minFac.mpr
          intro q hq hdiv
          rcases hq.dvd_mul.mp hdiv with h1 | h1
          · exact h.trans (Nat.minFac_le_of_dvd hq.two_le h1)
          exact ((Nat.prime_dvd_prime_iff_eq hq hp).mp h1).symm.le
        exact aux.resolve_left (by nlinarith [hp.two_le])
      simp only [comp, mem_filter, mem_Icc, Nat.prime_def_minFac, he]
      exact ⟨⟨⟨by nlinarith [hp.two_le], (Nat.le_div_iff_mul_le hp.pos).mp hN⟩,
        by rintro ⟨_,hbad⟩; nlinarith [hp.two_le]⟩, trivial⟩
    · intro m _ n _ he
      exact Nat.eq_of_mul_eq_mul_right hp.pos he
    intro n hn
    simp only [comp, mem_filter, mem_Icc] at hn
    obtain ⟨⟨⟨hn, hnN⟩, hnp⟩, he⟩ := hn
    have hd : p ∣ n := he ▸ Nat.minFac_dvd n
    have e := Nat.div_mul_cancel hd
    refine ⟨n/p, ?_, e⟩
    have hb := Nat.minFac_le_div (by omega : 0 < n) hnp
    rw [he] at hb
    have h2 : 2 ≤ n/p := hp.two_le.trans hb
    rw [rough, mem_filter, mem_Icc]
    refine ⟨⟨h2, Nat.div_le_div_right hnN⟩, ?_⟩
    apply he.ge.trans
    apply Nat.minFac_le_of_dvd (Nat.minFac_prime (by omega : n/p ≠ 1)).two_le
    exact (Nat.minFac_dvd _).trans (dvd_of_mul_right_eq _ e)
  apply card_eq_zero.mpr
  apply eq_empty_of_forall_notMem
  intro n hn
  simp only [comp, mem_filter, mem_Icc] at hn
  exact hp (hn.2 ▸ Nat.minFac_prime (by omega : n ≠ 1))

lemma allFibre (N p : ℕ) :
    #((Icc 2 N).filter fun n => n.minFac = p) =
      if p.Prime ∧ p ≤ N then 1 + #(rough (N/p) p) else 0 := by
  by_cases hp : p.Prime ∧ p ≤ N
  · rw [if_pos hp]
    have hset : ((Icc 2 N).filter fun n => n.minFac = p) =
        insert p ((comp N).filter fun n => n.minFac = p) := by
      ext n
      simp only [comp, mem_insert, mem_filter, mem_Icc]
      by_cases he : n = p
      · subst n
        simp [hp.1.two_le, hp.2, (Nat.prime_def_minFac.mp hp.1).2]
      by_cases hn : n.Prime
      · simp [he, (Nat.prime_def_minFac.mp hn).2]
      simp [he, hn]
    rw [hset, card_insert_of_notMem (by simp [comp, hp.1]), fibre, if_pos hp.1, add_comm]
  rw [if_neg hp]
  apply card_eq_zero.mpr
  apply eq_empty_of_forall_notMem
  intro n hn
  simp only [mem_filter, mem_Icc] at hn
  apply hp
  rw [← hn.2]
  exact ⟨Nat.minFac_prime (by omega), (Nat.minFac_le_of_dvd hn.1.1 (dvd_refl n)).trans hn.1.2⟩

lemma rowFormula (N p : ℕ) :
    #(rough N p) = N - 1 - ∑ q ∈ range p, if q.Prime ∧ q ≤ N then
      1 + #(rough (N/q) q) else 0 := by
  simp_rw [← allFibre]
  rw [sum_card_fiberwise_eq_card_filter]
  have h := card_filter_add_card_filter_not (s := Icc 2 N) (fun n => p ≤ n.minFac)
  simp only [not_le, Nat.card_Icc] at h
  simp only [rough, mem_range]
  omega

lemma rootFormula (N : ℕ) :
    Nat.primeCounting N = N - 1 - ∑ p ∈ range (N.sqrt+1),
      if p.Prime then #(rough (N/p) p) else 0 := by
  simp_rw [← fibre]
  have sub : Set.MapsTo Nat.minFac (↑(comp N) : Set ℕ) (↑(range (N.sqrt+1)) : Set ℕ) := by
    intro n hn
    simp only [comp, mem_coe, mem_filter, mem_Icc] at hn
    simp only [mem_coe, mem_range, Nat.lt_succ_iff, Nat.le_sqrt, ← pow_two]
    exact (Nat.minFac_sq_le_self (by omega) hn.2).trans hn.1.2
  rw [← card_eq_sum_card_fiberwise sub]
  have eq : (range (N+1)).filter Nat.Prime = (Icc 2 N).filter Nat.Prime := by
    ext n
    simp only [mem_filter, mem_range, mem_Icc]
    constructor
    · rintro ⟨h, hp⟩
      exact ⟨⟨hp.two_le, by omega⟩,hp⟩
    rintro ⟨h,hp⟩
    exact ⟨by omega, hp⟩
  rw [Nat.primeCounting, Nat.primeCounting', Nat.count_eq_card_filter_range, eq, comp]
  have h := card_filter_add_card_filter_not (s := Icc 2 N) Nat.Prime
  rw [Nat.card_Icc] at h
  omega


lemma external {x y d p : ℕ} (hx : x < (y+1)^3) (hd : y < d*p) :
    (x/d)/p < (y+1)^2 := by
  rw [Nat.div_div_eq_div_mul, Nat.div_lt_iff_lt_mul (by omega)]
  exact hx.trans_le (by rw [pow_succ]; exact Nat.mul_le_mul_left _ hd)

lemma histEq (y t p : ℕ) (hp : p ≤ y+1) : hist y t p = #(rough t p) := by
  simp [hist, rough, hp]

lemma leafEq {y N p : ℕ} (he : N/p < (y+1)^2) (hp : p ≤ y+1 ∨ p ≤ N/p) :
    leaf y N p = #(rough (N/p) p) := by
  unfold leaf
  by_cases h : y+1 < p
  · rw [if_pos h, min_eq_right h.le, histEq _ _ _ le_rfl, histEq _ _ _ le_rfl]
    have hb : p ≤ N/p := hp.resolve_left (not_le.mpr h)
    have eq : ∀ n ∈ rough (N/p) (y+1), n.minFac = n := by
      intro n hn
      simp only [rough, mem_filter, mem_Icc] at hn
      by_cases hh : n.Prime
      · exact (Nat.prime_def_minFac.mp hh).2
      have hsq := Nat.minFac_sq_le_self (by omega : 0 < n) hh
      have hle := Nat.pow_le_pow_left hn.2 2
      omega
    have e1 : (rough (N/p) (y+1)).filter (fun n => p ≤ n.minFac) = rough (N/p) p := by
      ext n
      simp only [rough, mem_filter, mem_Icc]
      omega
    have e2 : (rough (N/p) (y+1)).filter (fun n => ¬ p ≤ n.minFac) = rough (p-1) (y+1) := by
      ext n
      rw [mem_filter]
      constructor
      · rintro ⟨hn, hl⟩
        rw [eq n hn] at hl
        simp only [rough, mem_filter, mem_Icc] at hn ⊢
        omega
      intro hn
      have hm : n ∈ rough (N/p) (y+1) := by
        simp only [rough, mem_filter, mem_Icc] at hn ⊢
        omega
      rw [eq n hm]
      simp only [rough, mem_filter, mem_Icc] at hn
      exact ⟨hm, by omega⟩
    have hc := card_filter_add_card_filter_not (s := rough (N/p) (y+1))
      (fun n => p ≤ n.minFac)
    rw [e1, e2] at hc
    omega
  rw [if_neg h, min_eq_left (le_of_not_gt h), tsub_zero, histEq _ _ _ (le_of_not_gt h)]

lemma cellEq {x y : ℕ} (hx : x < (y+1)^3) (p a : ℕ) (ha : 1 ≤ a) (hb : a*p ≤ y) :
    cell x y a p = #(rough (x/(a*p)) p) := by
  induction p using Nat.strong_induction_on generalizing a with
  | h p ih =>
    rw [cell, rowFormula]
    congr 1
    refine sum_congr rfl ?_
    intro q hq
    have hqp := mem_range.mp hq
    rw [dif_pos hqp]
    by_cases hp : q.Prime ∧ q ≤ x/(a*p)
    · rw [if_pos hp, if_pos hp]
      congr 1
      have hd : 1 ≤ a*p := Nat.mul_pos ha (by omega)
      split_ifs with ht
      · rw [ih q hqp (a*p) hd ht, Nat.div_div_eq_div_mul]
      exact leafEq (external hx (lt_of_not_ge ht))
        (.inl (by have := Nat.le_mul_of_pos_left p ha; omega))
    rw [if_neg hp, if_neg hp]

lemma solve {x y : ℕ} (hx : x < (y+1)^3) (d : ℕ) (hd : 1 ≤ d) :
    output x y d = Nat.primeCounting (x/d) := by
  rw [output, rootFormula]
  congr 1
  refine sum_congr rfl ?_
  intro p hp
  by_cases h : p.Prime
  · rw [if_pos h, if_pos h]
    split_ifs with ht
    · rw [cellEq hx p d hd ht, Nat.div_div_eq_div_mul]
    exact leafEq (external hx (lt_of_not_ge ht)) (.inr
      ((Nat.le_div_iff_mul_le h.pos).mpr (Nat.le_sqrt.mp (Nat.le_of_lt_succ (mem_range.mp hp)))))
  rw [if_neg h, if_neg h]


lemma harmonic (B y : ℕ) :
    (∑ a ∈ Icc 1 y, B/a) ≤ 2*B*(Nat.log 2 y + 1) := by
  have e : Icc 1 y = Ico 1 (y+1) := by ext; simp
  rw [e]
  clear e
  induction y using Nat.strong_induction_on with
  | h y ih =>
    by_cases hh : 2 ≤ y
    · rw [← sum_Ico_consecutive (fun a => B/a) (n := y/2+1) (by omega) (by omega)]
      have first := ih (y/2) (by omega)
      rw [Nat.log_div_base, Nat.sub_add_cancel (Nat.log_pos (by norm_num) hh)] at first
      have second : (∑ a ∈ Ico (y/2+1) (y+1), B/a) ≤ 2*B := by
        calc
          _ ≤ ∑ _a ∈ Ico (y/2+1) (y+1), B/(y/2+1) :=
            sum_le_sum fun a ha => Nat.div_le_div_left (mem_Ico.mp ha).1 (by omega)
          _ = (y+1-(y/2+1)) * (B/(y/2+1)) := by rw [sum_const, Nat.card_Ico, smul_eq_mul]
          _ ≤ (y/2+1) * (B/(y/2+1)) := Nat.mul_le_mul_right _ (by omega)
          _ ≤ 2*B := (Nat.mul_div_le _ _).trans (by omega)
      rw [mul_add, mul_one]
      exact Nat.add_le_add first second
    interval_cases y <;> norm_num
    omega

lemma rootsBound {x y d : ℕ} (hx : x < (y+1)^3) (hd : 1 ≤ d) (hd' : d ≤ y) :
    (x/d).sqrt ≤ (y+1)^2 / d := by
  rw [Nat.le_div_iff_mul_le hd]
  have hsq := (Nat.mul_le_mul_right d (Nat.sqrt_le (x/d))).trans (Nat.div_mul_le_self x d)
  have h := (Nat.mul_le_mul_right d (hsq.trans hx.le)).trans
    (Nat.mul_le_mul_left ((y+1)^3) (show d ≤ y+1 by omega))
  by_contra! bad
  have ht := Nat.mul_self_lt_mul_self bad
  nlinarith only [h, ht]

lemma work {x y : ℕ} (hx : x < (y+1)^3) :
    visits x y ≤ 5*(y+1)^2*(Nat.log 2 y + 1) := by
  have roots : (∑ d ∈ Icc 1 y, ((x/d).sqrt + 1)) ≤ 2*(y+1)^2*(Nat.log 2 y + 1) + y := by
    rw [sum_add_distrib, sum_const, Nat.card_Icc, smul_eq_mul, mul_one, Nat.add_sub_cancel]
    exact Nat.add_le_add_right (le_trans (sum_le_sum (fun d hd =>
      rootsBound hx (mem_Icc.mp hd).1 (mem_Icc.mp hd).2)) (harmonic _ _)) _
  have rows : (∑ a ∈ Icc 1 y, ∑ p ∈ Icc 1 (y/a), p) ≤ 2*y*(Nat.log 2 y + 1)*y := by
    calc
      _ ≤ ∑ a ∈ Icc 1 y, ∑ _p ∈ Icc 1 (y/a), y := by
        exact sum_le_sum fun a _ => sum_le_sum fun p hp =>
          (mem_Icc.mp hp).2.trans (Nat.div_le_self _ _)
      _ = (∑ a ∈ Icc 1 y, y/a)*y := by
        simp only [sum_const, Nat.card_Icc, Nat.add_sub_cancel, smul_eq_mul, sum_mul]
      _ ≤ _ := Nat.mul_le_mul_right _ (harmonic y y)
  unfold visits
  exact (Nat.add_le_add roots rows).trans (by
    have hl := Nat.zero_le (Nat.log 2 y)
    nlinarith [Nat.zero_le (y * Nat.log 2 y), Nat.zero_le (y^2 * Nat.log 2 y)])

lemma advance (y t p : ℕ) : hist y (t+1) p = hist y t p +
    if 2 ≤ t+1 ∧ p ≤ min (t+1).minFac (y+1) then 1 else 0 := by
  unfold hist
  split_ifs with h
  · have e : ((Icc 2 (t+1)).filter fun n => p ≤ min n.minFac (y+1)) =
        insert (t+1) ((Icc 2 t).filter fun n => p ≤ min n.minFac (y+1)) := by
      ext n
      simp only [mem_filter, mem_Icc, mem_insert]
      by_cases he : n = t+1
      · subst n; simp [h.1, h.2]
      omega
    rw [e, card_insert_of_notMem (by simp)]
  rw [add_zero]
  congr 1
  ext n
  simp only [mem_filter, mem_Icc]
  by_cases he : n = t+1
  · subst n; omega
  omega

end SharedSieve

open SharedSieve

theorem OMA.solution : type_of% @OMA.S_mo_506780.main := by
  intro x y _ _ hx
  refine ⟨fun d hd => solve hx d (mem_Icc.mp hd).1, ?_, ?_, ?_,
    advance y, harmonic y y, work hx, harmonic _ _⟩
  · intro d p hd _ hp
    refine ⟨fun h => ⟨(Nat.le_div_iff_mul_le hd).mpr (by rwa [mul_comm]),
      Nat.mul_pos hd (by omega), h⟩, external hx, ?_⟩
    intro h
    exact (Nat.sub_le _ _).trans ((Nat.le_div_iff_mul_le (by omega : 0 < p)).mpr
      (Nat.le_sqrt.mp h))
  · intro d i hi j _ h
    exact Nat.div_le_div_left h hi
  intro t ht
  split_ifs with h
  · obtain ⟨p,hp,hdiv⟩ := h
    exact min_eq_left ((Nat.minFac_le_of_dvd (mem_Icc.mp hp).1 hdiv).trans
      ((mem_Icc.mp hp).2.trans (by omega)))
  apply min_eq_right
  by_contra! he
  apply h
  have h2 := (mem_Icc.mp ht).1
  exact ⟨t.minFac, mem_Icc.mpr ⟨(Nat.minFac_prime (by omega : t ≠ 1)).two_le, by omega⟩,
    Nat.minFac_dvd t⟩
