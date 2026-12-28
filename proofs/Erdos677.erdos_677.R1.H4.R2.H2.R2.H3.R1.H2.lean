import OMAReductions.R_Erdos677_erdos_677_R1_H4_R2_H2_R2_H3_R1
import Mathlib

/-
If every odd prime-power hit transfers, each of the first five entries
divides a common multiple of a short window of differences, with an 8
for the two-part. Conversely any common multiple of these entries is at
least their product divided by 4!. The two estimates do not overlap.
-/

namespace IntervalGap

private def block (a : ℕ) : ℕ → ℕ
  | 0 => 1
  | j+1 => a * block (a+1) j

private theorem last (a j : ℕ) : block a (j+1) = (a+j) * block a j := by
  induction j generalizing a with
  | zero => simp [block]
  | succ j ih =>
    rw [block, ih (a+1), show a+1+j = a+(j+1) by omega, mul_left_comm]
    rfl

-- Subtracting the two endpoint multiples gives the next factorial.
private theorem spread (a j c : ℕ) (h : ∀ i ≤ j, a+i ∣ c) :
    block a (j+1) ∣ j.factorial * c := by
  induction j generalizing a with
  | zero => simpa [block] using h 0 le_rfl
  | succ j ih =>
    have l := ih a (fun i hi => h i (by omega))
    have r := ih (a+1) (fun i hi => by
      rw [show a+1+i = a+(i+1) by omega]
      exact h (i+1) (by omega))
    have x : block a (j+1+1) ∣ (a+(j+1)) * (j.factorial*c) := by
      rw [last a (j+1)]
      exact Nat.mul_dvd_mul_left _ l
    have y : block a (j+1+1) ∣ a * (j.factorial*c) := by
      rw [block]
      exact Nat.mul_dvd_mul_left _ r
    have z := Nat.dvd_sub x y
    rwa [add_mul, Nat.add_sub_cancel_left, ← mul_assoc, ← Nat.factorial_succ] at z

private theorem lower (a j : ℕ) (h : 1024 ≤ a) : 1024 ^ j ≤ block a j := by
  induction j generalizing a with
  | zero => simp [block]
  | succ j ih =>
    rw [pow_succ', block]
    exact Nat.mul_le_mul h (ih (a+1) (by omega))

-- Each entry is a common multiple for the indicated shift band.
private def cap (d : ℕ) : ℕ :=
  if d ≤ 24 then 2329089562800 else
  if d ≤ 30 then 7600186994400 else
  if d ≤ 34 then 46460273539680 else
  if d ≤ 36 then 21895071438240 else 30370582962720

private theorem table (d : ℕ) (hd : 18 ≤ d) (hu : d ≤ 38) :
    0 < cap d ∧ 24 * cap d < 1024^5 ∧ 8 ∣ cap d ∧
    ∀ x : ℕ, d ≤ x+4 → x ≤ d+6 → x ∣ cap d := by
  have cert : ∀ s : Fin 39, 18 ≤ s.val →
      0 < cap s.val ∧ 24 * cap s.val < 1024^5 ∧ 8 ∣ cap s.val ∧
      ∀ t : Fin 11, s.val-4+t.val ∣ cap s.val := by decide +kernel
  obtain ⟨hp, hb, h2, hm⟩ := cert ⟨d, by omega⟩ hd
  refine ⟨hp,hb,h2,?_⟩
  intro x hx ht
  have h : d-4+(x+4-d) ∣ cap d := hm ⟨x+4-d, by omega⟩
  rwa [show d-4+(x+4-d) = x by omega] at h

private theorem jump {n k x q : ℕ} (hp : 0 < q) (hl : n < x) (hu : x ≤ n+k)
    (hd : q ∣ x) : n / q < (n+k) / q := by
  apply lt_of_lt_of_le (b := x / q)
  · rw [Nat.div_lt_iff_lt_mul hp, Nat.div_mul_cancel hd]
    exact hl
  · exact Nat.div_le_div_right hu

private theorem distinguish (n m k : ℕ) (hn : 1024 ≤ n)
    (hk : 5 ≤ k) (hu : k ≤ 7) (hl : n+18 ≤ m) (hh : m ≤ n+38)
    (ht : n / 16 = (n+k) / 16) :
    ∃ p a : ℕ, p.Prime ∧ p ≠ 2 ∧
      (n / p ^ a < (n+k) / p ^ a ↔ ¬ m / p ^ a < (m+k) / p ^ a) := by
  by_contra bad
  obtain ⟨pos, small, two, window⟩ := table (m-n) (by omega) (by omega)
  have divides (i : ℕ) (hi : i ≤ 4) : n+1+i ∣ cap (m-n) := by
    apply (Nat.dvd_iff_prime_pow_dvd_dvd _ _).mpr
    intro p a hp hd
    by_cases h : p = 2
    · subst p
      by_cases h3 : a ≤ 3
      · exact dvd_trans (Nat.pow_dvd_pow 2 h3) two
      have h16 : 16 ∣ n+1+i := dvd_trans (Nat.pow_dvd_pow 2 (show 4 ≤ a by omega)) hd
      have := jump (n:=n) (k:=k) (by decide) (by omega) (by omega) h16
      omega
    have hq := pow_pos hp.pos a
    have first := jump (n:=n) (k:=k) hq (by omega) (by omega) hd
    have second : m / p^a < (m+k) / p^a := by
      by_contra no
      exact bad ⟨p,a,hp,h,iff_of_true first no⟩
    let y := (m+k) / p^a * p^a
    have hy : m < y := (Nat.div_lt_iff_lt_mul hq).mp second
    have hy' : y ≤ m+k := Nat.div_mul_le_self _ _
    exact dvd_trans (Nat.dvd_sub (show p^a ∣ y from dvd_mul_left _ _) hd)
      (window _ (by omega) (by omega))
  have hsmall : block (n+1) 5 ≤ 24 * cap (m-n) :=
    Nat.le_of_dvd (by omega) (spread (n+1) 4 _ divides)
  exact (not_lt_of_ge ((lower (n+1) 5 (by omega)).trans hsmall)) small

end IntervalGap


theorem OMA.solution : OMA.R_Erdos677_erdos_677_R1_H4_R2_H2_R2_H3_R1.H2 := by
  intro n m k hk hu hn sep left right low cells high
  exact IntervalGap.distinguish n m k (by omega) hk hu (by omega) (by omega) (by omega)
