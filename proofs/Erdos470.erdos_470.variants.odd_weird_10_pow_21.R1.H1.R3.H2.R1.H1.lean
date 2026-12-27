import OMAReductions.R_Erdos470_erdos_470_variants_odd_weird_10_pow_21_R1_H1_R3_H2_R1

/-!
Central interval of proper divisor sums for primitive abundant multiples of 15
below 10^21 without factor 7. This treats the interval part of the proof.
After initial branches chosen by an Euler product cap, extend subset sums
through fresh and repeated prime powers. A deficit estimate certified by
prime-power recursion controls the cost of the next new layer. The small
excess cases require separate arguments.
-/

open Finset
namespace DenseH1
abbrev weight (S : Finset ℕ) := ∑ x ∈ S, x
def Reach (S : Finset ℕ) (L : ℕ) : Prop :=
  ∀ t : ℕ, L ≤ t → t + L ≤ weight S → ∃ T ⊆ S, weight T = t
def Gap (D : Finset ℕ) : Prop := ∀ S : Finset ℕ, ¬ D ⊆ S →
  ∃ x ∈ D, x ∉ S ∧ x ≤ weight S + 12
structure Ready (A : ℕ) (L : ℕ) : Prop where
  reach : Reach A.properDivisors L
  gap : Gap A.properDivisors
def Residues (A : ℕ) := ∀ p : ℕ, p.Prime → p ∣ A → ∀ i : ℕ, i < p →
    ∃ T ⊆ A.properDivisors, (∀ x ∈ T, ¬p ∣ x) ∧ weight T % p = i ∧
      weight T + p*249+249 ≤ weight A.properDivisors

def Afford : Prop := ∀ n A r : ℕ, n < 10^21 → Odd n → 15 ∣ n → ¬7 ∣ n →
    n.Abundant → (∀ d ∈ n.properDivisors, d.Deficient) →
    6435 ≤ A → 15 ∣ A → A ≤ 2 * weight A.properDivisors → A*r = n → 1 < r →
    (if A = 9405 ∨ A = 40365 ∨ A = 106425 then 2 else 12)*r.minFac + 497 ≤ weight A.properDivisors
end DenseH1

open Finset
namespace DenseH1
abbrev sigmaD (a : ℕ) := weight a.divisors

lemma extractBlock {v : ℕ} (hv : 1 < v) :
    ∃ p a w : ℕ, p = v.minFac ∧ p.Prime ∧ 1 ≤ a ∧ 0 < w ∧ v = p^a*w ∧
        ¬ p ∣ w ∧ (∀ r : ℕ, r.Prime → r ∣ w → p < r) := by
  let p := v.minFac
  have pp : p.Prime := Nat.minFac_prime (by omega)
  have pd : p ∣ v := Nat.minFac_dvd v
  obtain ⟨a,w,hw,he⟩ := Nat.exists_eq_pow_mul_and_not_dvd (show v ≠ 0 by omega) p pp.ne_one
  refine ⟨p,a,w,rfl,pp,?_,?_,he,hw,?_⟩
  · by_contra! h
    have ha : a = 0 := by omega
    simp [ha] at he
    exact hw (he ▸ pd)
  · rw [he] at hv
    exact Nat.pos_of_mul_pos_left (by omega : 0 < p^a*w)
  · intro r hr hd
    have dd : r ∣ v := by rw [he]; exact dvd_mul_of_dvd_right hd _
    exact lt_of_le_of_ne (Nat.minFac_le_of_dvd hr.two_le dd) (by
      exact fun e => hw (e.symm ▸ hd))

lemma eulerLayer {p q a w : ℕ} (hp : p.Prime) (hw : ¬ p ∣ w)
    (hq : 2 ≤ q) (hl : q ≤ p) :
    (q-1) * sigmaD (p^a*w) ≤ q * p^a * sigmaD w := by
  have cp := (hp.coprime_iff_not_dvd.mpr hw).pow_left a
  have g : (p-1) * sigmaD (p^a) + 1 = p * p^a := by
    unfold sigmaD weight
    rw [Nat.sum_divisors_prime_pow hp, mul_comm, mul_comm p, ← pow_succ]
    have h := geom_sum_mul_add (p-1) (a+1)
    rw [Nat.sub_add_cancel hp.one_le] at h
    exact h
  have h : (q-1) * sigmaD (p^a) ≤ q * p^a := by
    apply le_of_mul_le_mul_left _ (show 0 < p-1 by omega)
    have m : (q-1)*p ≤ (p-1)*q := by
      rw [Nat.sub_mul,Nat.sub_mul,one_mul,one_mul,mul_comm q]
      omega
    calc
      _ = (q-1)*((p-1)*sigmaD (p^a)) := by ring
      _ ≤ (q-1)*(p*p^a) := Nat.mul_le_mul_left _ (by omega)
      _ = (q-1)*p*p^a := by ring
      _ ≤ (p-1)*q*p^a := Nat.mul_le_mul_right _ m
      _ = _ := by ring
  have e : sigmaD (p^a*w) = sigmaD (p^a) * sigmaD w := cp.sum_divisors_mul
  rw [e, ← mul_assoc]
  exact Nat.mul_le_mul_right _ h

lemma tailRatio (k q v : ℕ) (hq : 2 ≤ q) (hv : 0 < v)
    (hl : ∀ p : ℕ, p.Prime → p ∣ v → q ≤ p) (hs : v < q^(k+1)) :
    (q-1)^k * sigmaD v ≤ q^k * v := by
  induction k generalizing v with
  | zero =>
    by_cases e : v = 1
    · simp [e,sigmaD,weight]
    have h := hl _ (Nat.minFac_prime e) (Nat.minFac_dvd v)
    have b := Nat.le_of_dvd hv (Nat.minFac_dvd v)
    rw [pow_one] at hs
    omega
  | succ k ih =>
    by_cases h : v = 1
    · simpa [h,sigmaD,weight] using Nat.pow_le_pow_left (Nat.sub_le q 1) (k+1)
    obtain ⟨p,a,w,ep,pp,ha,hw,he,hn,hm⟩ := extractBlock (show 1 < v by omega)
    have u := hl _ pp (ep.symm ▸ Nat.minFac_dvd v : p ∣ v)
    have pa : q ≤ p^a := u.trans (Nat.le_self_pow (by omega) _)
    have ws : w < q^(k+1) := by
      by_contra! z
      rw [he,pow_succ q (k+1),mul_comm (q^(k+1))] at hs
      exact hs.not_ge (Nat.mul_le_mul pa z)
    have b := ih w hw (fun r hr d => u.trans (hm r hr d).le) ws
    rw [he,pow_succ,pow_succ]
    calc
      _ = (q-1)^k*((q-1)*sigmaD (p^a*w)) := by ring
      _ ≤ (q-1)^k*(q*p^a*sigmaD w) := Nat.mul_le_mul_left _ (eulerLayer pp hn hq u)
      _ = q*p^a*((q-1)^k*sigmaD w) := by ring
      _ ≤ q*p^a*(q^k*w) := Nat.mul_le_mul_left _ b
      _ = _ := by ring


def Thin (l b x y : ℕ) : Prop := ∀ v : ℕ, 0 < v → b*v < 10^21 →
    (∀ r : ℕ, r.Prime → r ∣ v → l ≤ r) → x * sigmaD v ≤ y * v

lemma Thin.last {l b x y k : ℕ} (hl : 2 ≤ l)
    (bound : 10^21 ≤ b*l^(k+1)) (ratio : x*l^k ≤ y*(l-1)^k) : Thin l b x y := by
  intro v hv hb hvp
  have t : v < l^(k+1) := lt_of_mul_lt_mul_left (hb.trans_le bound) (Nat.zero_le b)
  have u := tailRatio k l v hl hv hvp t
  apply le_of_mul_le_mul_left _ (pow_pos (by omega : 0 < l-1) k)
  calc
    _ = x*((l-1)^k*sigmaD v) := by ring
    _ ≤ x*(l^k*v) := Nat.mul_le_mul_left _ u
    _ = x*l^k*v := by ring
    _ ≤ y*(l-1)^k*v := Nat.mul_le_mul_right _ ratio
    _ = _ := by ring

lemma thinLeft {l b x y p a w : ℕ} (hp : p.Prime) (lp : l ≤ p)
    (lo : 2 ≤ l) (ha : 1 ≤ a) (_hw : 0 < w) (nw : ¬ p ∣ w)
    (bound : b*(p^a*w) < 10^21)
    (tail : b*l*w < 10^21 → (x*l)*sigmaD w ≤ (y*(l-1))*w) :
    x*sigmaD (p^a*w) ≤ y*(p^a*w) := by
  have h : b*l*w < 10^21 := by
    rw [mul_assoc]
    exact lt_of_le_of_lt (Nat.mul_le_mul_left _
      (Nat.mul_le_mul_right _ (lp.trans (Nat.le_self_pow (by omega) p)))) bound
  have t := tail h
  apply le_of_mul_le_mul_left _ (by omega : 0 < l-1)
  calc
    _ = x*((l-1)*sigmaD (p^a*w)) := by ring
    _ ≤ x*(l*p^a*sigmaD w) := Nat.mul_le_mul_left _ (eulerLayer hp nw lo lp)
    _ = (x*l*sigmaD w)*p^a := by ring
    _ ≤ (y*(l-1)*w)*p^a := Nat.mul_le_mul_right _ t
    _ = _ := by ring

lemma Thin.step {l l' b x y : ℕ} (hl : 2 ≤ l)
    (h : ∀ r : ℕ, l < r → r.Prime → l' ≤ r)
    (hx : x ≤ y) (s : Thin l' (b*l) (x*l) (y*(l-1))) : Thin l b x y := by
  intro v hv hb hvp
  by_cases e : v = 1
  · simpa [e,sigmaD,weight] using hx
  obtain ⟨p,a,w,_,pp,ha,hw,he,hn,hm⟩ := extractBlock (show 1 < v by omega)
  have hlp : l ≤ p := hvp _ pp (by rw [he]; exact dvd_mul_of_dvd_left (dvd_pow_self _ (by omega)) _)
  rw [he] at hb ⊢
  exact thinLeft pp hlp hl ha hw hn hb (fun c => s w hw c
    (fun r pr rd => h _ (lt_of_le_of_lt hlp (hm r pr rd)) pr))

end DenseH1

open Finset
namespace DenseH1.Near
abbrev cap : ℕ := 200000000000

noncomputable def power (a b p : ℕ) (f : ℕ → ℕ → Bool) : ℕ → ℕ → ℕ → Bool :=
  Nat.rec (motive := fun _ => ℕ → ℕ → Bool) (fun _ _ => false) (fun _ g y t =>
    decide (cap < a*y) ||
    (f (a*y) (b*t) && g (y*p) (t*p+1)))

def ratioCheck (a b l k : ℕ) : Bool :=
  decide (cap < a*l^(k+1)) &&
  decide ((b*l^k*l^2 + 179*(l-1)^k) < 2*a*(l-1)^k*l^2)

def cut (a b l : ℕ) : Bool :=
  (decide (100000000 < a*l^2) && decide (27 < Nat.gcd (2*a) b)) ||
  decide (cap < a*l^2) || ratioCheck a b l 2 || ratioCheck a b l 3 ||
  ratioCheck a b l 4 || ratioCheck a b l 5 || ratioCheck a b l 6 ||
  ratioCheck a b l 8 || ratioCheck a b l 10 || ratioCheck a b l 13

noncomputable def walk (a b : ℕ) (f : ℕ → ℕ → ℕ → Bool) : ℕ → ℕ → Bool :=
  Nat.rec (motive := fun _ => ℕ → Bool) (fun _ => false) (fun _ g l =>
    cut a b l ||
    ((decide (l%2 = 0) || decide (l%3 = 0) || decide (l%5 = 0) || decide (l%7 = 0) ||
      power a b l (fun c d => f c d (l+2)) 18 l (l+1)) && g (l+1)))

def need (a : ℕ) :=
  if a = 9405 ∨ a = 40365 ∨ a = 106425 then 40 else if a ≤ 12000 then 180 else
  if a ≤ 500000 then 135 else if a ≤ 100000000 then 80 else 28

noncomputable def lastTry (a b : ℕ) : ℕ → ℕ → Bool :=
  Nat.rec (motive := fun _ => ℕ → Bool) (fun _ => false) (fun _ g q =>
    decide (cap < a*q) || decide (b+179 < (2*a-b)*q) ||
    ((decide (q%2 = 0) || decide (q%3 = 0) || decide (q%5 = 0) || decide (q%7 = 0) ||
      decide (b+need (a*q) ≤ (2*a-b)*q)) && g (q+1)))

noncomputable def lastCheck (a b l : ℕ) := lastTry a b 8 (max l (6434/a + 1))

noncomputable def test : ℕ → ℕ → ℕ → ℕ → Bool :=
  Nat.rec (motive := fun _ => ℕ → ℕ → ℕ → Bool) (fun _ _ _ => false) (fun _ g a b l =>
    decide (2*a ≤ b) || (
    let u := max l (b/(2*a-b)+1)
    (decide (a<6435) || decide (b+need a ≤ 2*a)) && lastCheck a b u &&
      walk a b g 680 u))

noncomputable def row (a b : ℕ) := power a b 5 (fun c d => test 11 c d 11) 18 5 6
noncomputable def verify : Bool := power 1 1 3 row 25 3 4
end DenseH1.Near

open Finset
namespace DenseH1.Near

structure Stage (a b l v : ℕ) : Prop where
  ha : 0 < a
  hv : 0 < v
  hl : 11 ≤ l
  lo : 6435 ≤ a*v
  hi : a*v ≤ cap
  defic : b*sigmaD v < 2*a*v
  close : 2*a*v ≤ b*sigmaD v + 179
  far : a*v ≤ 100000000 ∨ 2*a*v ≤ b*sigmaD v + 27
  bad : 2*a*v < b*sigmaD v + need (a*v)
  rough : ∀ p : ℕ, p.Prime → p ∣ v → l ≤ p

variable {a b l v : ℕ}

lemma noRatio (h : Stage a b l v) (hs : l^2 ≤ v) (k : ℕ)
    (hh : ratioCheck a b l k = true) : False := by
  simp only [ratioCheck, Bool.and_eq_true, decide_eq_true_eq] at hh
  have bound : v < l^(k+1) := by
    by_contra! n
    exact hh.1.not_ge ((Nat.mul_le_mul_left _ n).trans h.hi)
  have r := tailRatio k l v (by have := h.hl; omega) h.hv h.rough bound
  have f := Nat.mul_lt_mul_of_pos_right hh.2 h.hv
  have x := Nat.mul_le_mul_left (b*l^2) r
  have y := Nat.mul_le_mul_left (179*(l-1)^k) hs
  have z := Nat.mul_le_mul_left ((l-1)^k*l^2) h.close
  nlinarith only [f,x,y,z]

lemma noCut (h : Stage a b l v) (hs : l^2 ≤ v) (hh : cut a b l = true) : False := by
  simp only [cut,Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq] at hh
  rcases hh with (((((((((e|e)|e)|e)|e)|e)|e)|e)|e)|e)
  · have r := e.1.trans_le (Nat.mul_le_mul_left a hs)
    have s := h.far.resolve_left r.not_ge
    have dv : Nat.gcd (2*a) b ∣ 2*a*v - b*sigmaD v := Nat.dvd_sub
      (dvd_mul_of_dvd_left (Nat.gcd_dvd_left _ _) _)
      (dvd_mul_of_dvd_left (Nat.gcd_dvd_right _ _) _)
    have := Nat.le_of_dvd (Nat.sub_pos_of_lt h.defic) dv
    omega
  · exact e.not_ge ((Nat.mul_le_mul_left _ hs).trans h.hi)
  all_goals exact noRatio h hs _ e

lemma notSmall {p : ℕ} (hp : p.Prime) (lb : 11 ≤ p) :
    ¬(p%2 = 0 ∨ p%3 = 0 ∨ p%5 = 0 ∨ p%7 = 0) := by
  rintro (e|e|e|e)
  all_goals have t := (Nat.dvd_prime hp).mp (Nat.dvd_of_mod_eq_zero e); omega

lemma greater (h : Stage a b l v) (hv : 1 < v) :
    b < 2*a ∧ b/(2*a-b)+1 ≤ v.minFac := by
  let p := v.minFac
  have hp : p.Prime := Nat.minFac_prime (by omega)
  have hd : p ∣ v := Nat.minFac_dvd v
  obtain ⟨k,hk⟩ := hd
  have hk0 : 0 < k := Nat.pos_of_mul_pos_left (show 0 < p*k by omega)
  have hlt : k < v := by have := hp.two_le; nlinarith
  have sub : ({k,v} : Finset ℕ) ⊆ v.divisors := by
    intro x hx
    simp only [mem_insert,mem_singleton] at hx
    apply Nat.mem_divisors.mpr
    refine ⟨?_, h.hv.ne'⟩
    rcases hx with rfl | rfl
    · rw [hk]; exact dvd_mul_left _ _
    · exact dvd_refl _
  have w : k+v ≤ sigmaD v := by
    simpa [sum_insert, hlt.ne] using sum_le_sum_of_subset (f:=fun x => x) sub
  have u := lt_of_le_of_lt (Nat.mul_le_mul_left b w) h.defic
  have e : b + b*p < 2*a*p := by
    apply lt_of_mul_lt_mul_right _ (Nat.zero_le k)
    rw [add_mul, mul_assoc b, mul_assoc (2*a), ← hk, ← mul_add]
    exact u
  have hb : b < 2*a := by
    by_contra! j
    have := Nat.mul_le_mul_right p j
    omega
  refine ⟨hb, (Nat.div_lt_iff_lt_mul (by omega : 0 < 2*a-b)).mpr ?_⟩
  change b < p * (2*a-b)
  rw [mul_comm,Nat.sub_mul]
  omega

lemma noLast (h : Stage a b l v) (pp : v.Prime)
    (hcheck : lastCheck a b l = true) : False := by
  let q := max l (6434/a+1)
  have vl := h.rough v pp (dvd_refl _)
  have qv : q ≤ v := max_le vl (by
    apply (Nat.div_lt_iff_lt_mul h.ha).mpr
    rw [mul_comm]
    exact h.lo)
  have e := h.close
  rw [show sigmaD v = v+1 from pp.sum_divisors, mul_add,mul_one] at e
  have r : (2*a-b)*v ≤ b+179 := by rw [Nat.sub_mul]; omega
  have bad := h.bad
  rw [show sigmaD v = v+1 from pp.sum_divisors, mul_add,mul_one] at bad
  have strict : (2*a-b)*v < b+need (a*v) := by
    have pos : 0 < need (a*v) := by unfold need;split_ifs <;> decide
    rw [Nat.sub_mul]; omega
  suffices ∀ i t, t ≤ v → lastTry a b i t = true → False by
    exact this 8 q qv hcheck
  intro i
  induction i with
  | zero => simp [lastTry]
  | succ i ih =>
    intro t tv ok
    rw [lastTry] at ok
    have hi := (Nat.mul_le_mul_left a tv).trans h.hi
    have m := (Nat.mul_le_mul_left (2*a-b) tv).trans r
    have bnd := Bool.and_eq_true_iff.mp ((Bool.or_eq_true_iff.mp ok).resolve_left (by
      simp only [Bool.or_eq_true,decide_eq_true_eq];omega))
    rcases tv.eq_or_lt with e'|e'
    · subst t
      have := notSmall pp (h.hl.trans vl)
      have z := bnd.1
      simp only [Bool.or_eq_true,decide_eq_true_eq] at z
      exact strict.not_ge (by tauto)
    exact ih _ e' bnd.2

lemma power_ok {p i : ℕ} {f : ℕ → ℕ → Bool} (pp : p.Prime) (ip : 1 ≤ i)
    (bd : a*p^i ≤ cap) {k : ℕ} (ok : power a b p f k p (p+1) = true) :
    f (a*p^i) (b*sigmaD (p^i)) = true := by
  suffices ∀ j ≤ i, power a b p f k (p^j) (sigmaD (p^j)) = true →
      f (a*p^i) (b*sigmaD (p^i)) = true by
    exact this 1 ip (by rw [pow_one,show sigmaD p = p+1 from pp.sum_divisors]; exact ok)
  clear ok
  induction k with
  | zero => simp [power]
  | succ k ih =>
    intro j hj hh
    rw [power] at hh
    have ll := (Nat.mul_le_mul_left a (Nat.pow_le_pow_right pp.pos hj)).trans bd
    have w := Bool.and_eq_true_iff.mp ((Bool.or_eq_true_iff.mp hh).resolve_left
      (fun e => ll.not_gt (of_decide_eq_true e)))
    rcases hj.eq_or_lt with e|e
    · subst j; exact w.1
    refine ih (j+1) e ?_
    have g : sigmaD (p^(j+1)) = sigmaD (p^j)*p+1 := by
      unfold sigmaD weight
      rw [Nat.sum_divisors_prime_pow pp, Nat.sum_divisors_prime_pow pp, geom_sum_succ]
      ring
    rw [g, pow_succ]
    exact w.2

lemma walk_ok {p i w j : ℕ} {f : ℕ → ℕ → ℕ → Bool}
    (hv : 1 < v) (np : ¬v.Prime) (ep : p = v.minFac) (pp : p.Prime)
    (ip : 1 ≤ i) (wp : 0 < w) (eq : v = p^i*w) (h : Stage a b l v)
    (ok : walk a b f j l = true) :
    f (a*p^i) (b*sigmaD (p^i)) (p+2) = true := by
  induction j generalizing l with
  | zero => simp [walk] at ok
  | succ j ih =>
    have pd : p ∣ v := ep.symm ▸ Nat.minFac_dvd v
    have pl := h.rough p pp pd
    have hs : l^2 ≤ v :=
      (Nat.pow_le_pow_left (pl.trans_eq ep) 2).trans (Nat.minFac_sq_le_self (by omega) np)
    rw [walk] at ok
    have s := Bool.and_eq_true_iff.mp ((Bool.or_eq_true_iff.mp ok).resolve_left (noCut h hs))
    rcases pl.eq_or_lt with e|e
    · subst l
      have m := s.1
      simp only [Bool.or_eq_true, decide_eq_true_eq] at m
      apply power_ok pp ip _ (m.resolve_left (by have := notSmall pp h.hl; tauto))
      apply le_trans _ h.hi
      rw [eq, ← mul_assoc]
      exact Nat.le_mul_of_pos_right _ wp
    · refine ih ⟨h.ha,h.hv,by have := h.hl;omega,h.lo,h.hi,h.defic,h.close,h.far,h.bad,?_⟩ s.2
      intro r pr rd
      exact e.trans_le (ep.trans_le (Nat.minFac_le_of_dvd pr.two_le rd))

lemma test_ok {k : ℕ} (h : Stage a b l v) (ok : test k a b l = true) : False := by
  induction k generalizing a b l v with
  | zero => simp [test] at ok
  | succ k ih =>
    rw [test] at ok
    by_cases e : v = 1
    · subst v
      have lo := h.lo
      have c := h.bad
      have d := h.defic
      simp only [show sigmaD 1 = 1 by simp [sigmaD,weight], mul_one] at lo c d
      have u := (Bool.and_eq_true_iff.mp ((Bool.and_eq_true_iff.mp ((Bool.or_eq_true_iff.mp ok).resolve_left
        (fun j => d.not_ge (of_decide_eq_true j)))).1)).1
      simp only [Bool.or_eq_true,decide_eq_true_eq] at u
      omega
    have hv : 1 < v := by have := h.hv; omega
    obtain ⟨hB,low⟩ := greater h hv
    have c := Bool.and_eq_true_iff.mp ((Bool.or_eq_true_iff.mp ok).resolve_left
      (fun j => hB.not_ge (of_decide_eq_true j)))
    let u := max l (b/(2*a-b)+1)
    have new : Stage a b u v := by
      refine ⟨h.ha,h.hv,h.hl.trans (le_max_left _ _),h.lo,h.hi,h.defic,h.close,h.far,h.bad,?_⟩
      intro p pp pd
      exact max_le (h.rough p pp pd) (low.trans (Nat.minFac_le_of_dvd pp.two_le pd))
    by_cases vp : v.Prime
    · exact noLast new vp (Bool.and_eq_true_iff.mp c.1).2
    obtain ⟨p,i,w,ep,pp,ip,wp,eq,pw,gt⟩ := extractBlock hv
    have z := walk_ok hv vp ep pp ip wp eq new c.2
    refine ih (v:=w) ?_ z
    have pl := h.rough p pp (ep.symm ▸ Nat.minFac_dvd v)
    have hl := h.hl
    have pos := h.ha
    have yp := pp.pos
    have se : sigmaD v = sigmaD (p^i) * sigmaD w := by
      rw [eq]
      exact ((pp.coprime_iff_not_dvd.mpr pw).pow_left _).sum_divisors_mul
    refine ⟨by positivity,wp,by omega,?_,?_,?_,?_,?_,?_,?_⟩
    · rw [mul_assoc,← eq]; exact h.lo
    · rw [mul_assoc,← eq]; exact h.hi
    · rw [mul_assoc b,← se,← mul_assoc 2, mul_assoc (2*a), ← eq]; exact h.defic
    · rw [mul_assoc b,← se,← mul_assoc 2, mul_assoc (2*a), ← eq]; exact h.close
    · simp only [mul_assoc b,← se,← mul_assoc 2, mul_assoc (2*a),mul_assoc a,← eq]
      exact h.far
    · simp only [mul_assoc b,← se,← mul_assoc 2, mul_assoc (2*a),mul_assoc a,← eq]
      exact h.bad
    · intro r pr rd
      have t := gt r pr rd
      have e1 := pp.eq_two_or_odd
      have e2 := pr.eq_two_or_odd
      omega

lemma deficit (ok : verify = true) (A : ℕ) (lo : 6435 ≤ A) (hi : A ≤ cap)
    (od : Odd A) (th : 15 ∣ A) (nf : ¬7 ∣ A) (df : sigmaD A < 2*A) :
    sigmaD A + need A ≤ 2*A := by
  by_contra! small
  have t : A ≤ 100000000 ∨ 2*A ≤ sigmaD A + 27 := by
    by_cases h : A ≤ 100000000
    · exact Or.inl h
    right
    unfold need at small
    split_ifs at small <;> omega
  have r : 2*A ≤ sigmaD A + 179 := by unfold need at small;split_ifs at small <;> omega
  obtain ⟨e,u,hu,eu⟩ := Nat.exists_eq_pow_mul_and_not_dvd
    (show A ≠ 0 by omega) 3 (by decide)
  have ep : 1 ≤ e := by
    by_contra! n
    rw [show e = 0 by omega,pow_zero,one_mul] at eu
    omega
  have up := Nat.pos_of_mul_pos_left (by omega : 0 < 3^e*u)
  have cp := ((Nat.prime_three.coprime_iff_not_dvd.mpr hu).pow_left e)
  have p5 : Nat.Prime 5 := by decide
  have h5 : 5 ∣ u := by
    have d : 5 ∣ 3^e*u := eu ▸ (show 5 ∣ A by omega)
    exact (p5.dvd_mul.mp d).resolve_left (fun h => (by decide : ¬5 ∣ 3) (p5.dvd_of_dvd_pow h))
  obtain ⟨f,v,hv,fv⟩ := Nat.exists_eq_pow_mul_and_not_dvd up.ne' 5 (by decide)
  have fp : 1 ≤ f := by
    by_contra! n
    rw [show f = 0 by omega,pow_zero,one_mul] at fv
    omega
  have vp := Nat.pos_of_mul_pos_left (by omega : 0 < 5^f*v)
  have eq : A = 3^e*5^f*v := by rw [mul_assoc,←fv,←eu]
  have sig : sigmaD A = sigmaD (3^e) * sigmaD (5^f) * sigmaD v := by
    have sig1 : sigmaD (3^e*u) = sigmaD (3^e)*sigmaD u := cp.sum_divisors_mul
    have sig2 : sigmaD (5^f*v) = sigmaD (5^f)*sigmaD v :=
      ((p5.coprime_iff_not_dvd.mpr hv).pow_left f).sum_divisors_mul
    rw [eu,sig1,fv,sig2,mul_assoc]
  have ah : 1*3^e ≤ cap := by rw [one_mul];exact (Nat.le_mul_of_pos_right _ up).trans (eu ▸ hi)
  have go := power_ok (a:=1) (b:=1) (i:=e) (p:=3) (f:=row) (k:=25) Nat.prime_three ep ah ok
  simp only [one_mul] at go
  have bh : 3^e*5^f ≤ cap := (Nat.le_mul_of_pos_right _ vp).trans (eq ▸ hi)
  have gn := power_ok (a:=3^e) (b:=sigmaD (3^e)) (i:=f) (p:=5)
    (f:=fun c d => test 11 c d 11) (k:=18) p5 fp bh go
  refine test_ok (v:=v) ?_ gn
  refine ⟨by positivity,vp,by decide,eq ▸ lo,eq ▸ hi,?_,?_,?_,?_,?_⟩
  · rw [← sig, mul_assoc 2, ← eq]; exact df
  · rw [← sig, mul_assoc 2, ← eq];exact r
  · rw [← sig, mul_assoc 2, ← eq];exact t
  · rw [← sig, mul_assoc 2, ← eq];exact small
  · intro p pp pd
    have pa : p ∣ A := by rw [eq]; exact dvd_mul_of_dvd_right pd _
    have h2 : p ≠ 2 := by rintro rfl; obtain ⟨x,ex⟩ := od; omega
    have h3 : p ≠ 3 := by rintro rfl; apply hu;rw [fv]; exact dvd_mul_of_dvd_right pd _
    have h55 : p ≠ 5 := by rintro rfl;exact hv pd
    have h7 : p ≠ 7 := by rintro rfl;exact nf pa
    have h9 : p ≠ 9 := by rintro rfl;exact (by decide : ¬ Nat.Prime 9) pp
    have := pp.eq_two_or_odd
    have := pp.two_le
    omega
end DenseH1.Near

open Finset
namespace DenseH1.Layers
abbrev part (a : ℕ) := weight a.properDivisors
lemma nested {a b : ℕ} (h : a ∣ b) (hb : 0 < b) :
    a.properDivisors ⊆ b.properDivisors := by
  intro d hd
  obtain ⟨hda, hlt⟩ := Nat.mem_properDivisors.mp hd
  exact Nat.mem_properDivisors.mpr ⟨hda.trans h, hlt.trans_le (Nat.le_of_dvd hb h)⟩

lemma monoSum {S T : Finset ℕ} (h : S ⊆ T) : weight S ≤ weight T := sum_le_sum_of_subset h

lemma scaled {c : ℕ} {S T : Finset ℕ} (cp : 0 < c)
    (hs : ∀ d ∈ T, c*d ∈ S) (a : Finset ℕ) (ha : a ⊆ S)
    (dis : ∀ d ∈ T, c*d ∉ a) :
    weight a + c * weight T ≤ weight S := by
  have union : a ∪ (T.image (c * ·)) ⊆ S := union_subset ha (by
    intro x hx
    obtain ⟨d,hd,rfl⟩ := mem_image.mp hx
    exact hs d hd)
  have adj : Disjoint a (T.image (c * ·)) := by
    apply disjoint_left.mpr
    intro x hx hy
    obtain ⟨d,hd,rfl⟩ := mem_image.mp hy
    exact dis d hd hx
  have h := monoSum union
  unfold weight at *
  rw [sum_union adj, sum_image (fun _ _ _ _ he => Nat.eq_of_mul_eq_mul_left cp he)] at h
  rwa [mul_sum]


lemma ReachInsert {S : Finset ℕ} {L x : ℕ} (h : Reach S L) (xn : x ∉ S)
    (hbl : x + (2*L-1) ≤ weight S) : Reach (insert x S) L := by
  intro t lt top
  have eq : weight (insert x S) = x + weight S := sum_insert xn
  by_cases suff : t + L ≤ weight S
  · obtain ⟨R,rs,hr⟩ := h t lt suff
    exact ⟨R,rs.trans (subset_insert _ _),hr⟩
  obtain ⟨R,rs,hr⟩ := h (t-x) (by omega) (by omega)
  have n : x ∉ R := fun hx => xn (rs hx)
  refine ⟨insert x R,insert_subset_insert x rs,?_⟩
  have e : weight (insert x R) = x + weight R := sum_insert n
  omega

def Grows (A B L : ℕ) : Prop := A.properDivisors ⊆ B.properDivisors ∧
  ∀ S : Finset ℕ, A.properDivisors ⊆ S → ¬ B.properDivisors ⊆ S →
  ∃ x ∈ B.properDivisors, x ∉ S ∧ x + (2*L-1) ≤ weight S

lemma Grows.apply {A B L : ℕ} (h : Grows A B L) (r : Ready A L) : Ready B L := by
  classical
  refine ⟨?_, ?_⟩
  · let U := B.properDivisors.powerset.filter (fun S => A.properDivisors ⊆ S ∧ Reach S L)
    have hu : U.Nonempty :=
      ⟨A.properDivisors,mem_filter.mpr ⟨mem_powerset.mpr h.1,Subset.refl _,r.reach⟩⟩
    obtain ⟨S,hS,best⟩ := exists_max_image U card hu
    obtain ⟨ss,inc,ds⟩ := mem_filter.mp hS
    have sub := mem_powerset.mp ss
    by_cases all : B.properDivisors ⊆ S
    · exact (Subset.antisymm sub all) ▸ ds
    obtain ⟨x,hx,xn,bound⟩ := h.2 S inc all
    have ex : insert x S ∈ U :=
      mem_filter.mpr ⟨mem_powerset.mpr (insert_subset_iff.mpr ⟨hx,sub⟩),
        Subset.trans inc (subset_insert _ _),ReachInsert ds xn bound⟩
    have big := best _ ex
    rw [card_insert_of_notMem xn] at big
    omega
  intro S hn
  by_cases t : A.properDivisors ⊆ S
  · obtain ⟨x,hx,nx,l⟩ := h.2 _ t hn
    exact ⟨x,hx,nx,by omega⟩
  obtain ⟨x,hx,nx,l⟩ := r.gap _ t
  exact ⟨x,h.1 hx,nx,l⟩

def Extends (b A c L : ℕ) : Prop :=
  ∀ T : Finset ℕ, ¬ b.properDivisors ⊆ T →
    ∃ d ∈ b.properDivisors, d ∉ T ∧
      (c*d + (2*L-1) ≤ part A + c * weight T ∨
      (A + (2*L-1) ≤ part A + c * weight T ∧ c*d + (2*L-1) ≤ part A + A + c * weight T))

lemma layer {b q k L : ℕ} (hb : 1 < b) (hq : q.Prime) (hc : q.Coprime b)
    (bl : b ≤ 2 * part b) (lower : (2*L-1) ≤ part (b*q^k))
    (h : Extends b (b*q^k) (q^(k+1)) L) (g : Ready (b*q^k) L) :
    Ready (b*q^(k+1)) L := by
  apply Grows.apply (A := (b*q^k)) _ g
  let A := b*q^k
  let c := q^(k+1)
  have q0 := hq.pos
  have A0 : 0 < A := by unfold A; positivity
  have c0 : 0 < c := by unfold c; positivity
  have mul : b*q^(k+1) = A*q := by rw [pow_succ, ← mul_assoc]
  have old : A ∈ (b*q^(k+1)).properDivisors :=
    Nat.mem_properDivisors.mpr (mul.symm ▸
      ⟨dvd_mul_right _ _, by nlinarith [hq.one_lt]⟩ : A ∣ b*q^(k+1) ∧ A < b*q^(k+1))
  refine ⟨nested (Nat.mem_properDivisors.mp old).1 (by positivity), ?_⟩
  intro S hs hn
  change A.properDivisors ⊆ S at hs
  have new (d : ℕ) (hd : d ∈ b.properDivisors) : c*d ∈ (b*q^(k+1)).properDivisors := by
    obtain ⟨h1,h2⟩ := Nat.mem_properDivisors.mp hd
    rw [mul_comm b]
    exact Nat.mem_properDivisors.mpr ⟨Nat.mul_dvd_mul_left _ h1, Nat.mul_lt_mul_of_pos_left h2 c0⟩
  have notdvd (d : ℕ) : ¬ c*d ∣ A := by
    intro h
    have t : q^k*q ∣ q^k*b := by
      rw [← pow_succ,mul_comm _ b]
      exact (dvd_mul_right c d).trans h
    exact hq.coprime_iff_not_dvd.mp hc (Nat.dvd_of_mul_dvd_mul_left (by positivity) t)
  let T := b.properDivisors.filter (fun d => c*d ∈ S)
  have sel (d : ℕ) (hd : d ∈ T) : c*d ∈ S := (mem_filter.mp hd).2
  have dis (d : ℕ) (_ : d ∈ T) : c*d ∉ A.properDivisors :=
    fun hd => notdvd d (Nat.mem_properDivisors.mp hd).1
  have basic : part A + c*weight T ≤ weight S := scaled c0 sel _ hs dis
  by_cases aa : A ∉ S ∧ A+(2*L-1) ≤ weight S
  · exact ⟨A,old,aa⟩
  change (2*L-1) ≤ part A at lower
  have missing : ¬ b.properDivisors ⊆ T := by
    intro cover
    have A_in : A ∈ S := by
      by_contra no
      have h : part b ≤ weight T := monoSum cover
      have b2 : b ≤ 2 * weight T := by omega
      have m2 : A ≤ c*weight T := by
        have u := Nat.mul_le_mul_left (q^k) b2
        have w := Nat.mul_le_mul_right (q^k * weight T) hq.two_le
        unfold c A
        rw [pow_succ',mul_comm b]
        nlinarith
      exact aa ⟨no,by omega⟩
    apply hn
    intro x hx
    obtain ⟨⟨z,e⟩,lt⟩ := Nat.mem_properDivisors.mp hx
    by_cases dv : q ∣ z
    · obtain ⟨w,rfl⟩ := dv
      rw [mul,mul_comm q w,← mul_assoc] at e
      have ez := Nat.eq_of_mul_eq_mul_right hq.pos e
      have xd : x ∣ A := ⟨w,ez⟩
      rcases (Nat.le_of_dvd A0 xd).eq_or_lt with eq|le
      · rwa [eq]
      exact hs (Nat.mem_properDivisors.mpr ⟨xd,le⟩)
    have hz : z ∣ b := (hq.coprime_iff_not_dvd.mpr dv).symm.pow_right (k+1)
      |>.dvd_of_dvd_mul_right (show z ∣ b*q^(k+1) from ⟨x,e.trans (mul_comm x z)⟩)
    obtain ⟨d,ed⟩ := hz
    have zp : 0 < z := Nat.pos_of_dvd_of_pos (show z ∣ b from ⟨d,ed⟩) (by omega)
    have xd : x = c*d := by
      apply Nat.eq_of_mul_eq_mul_right zp
      rw [← e,ed]
      unfold c
      ring
    rw [xd] at lt ⊢
    rw [mul_comm b] at lt
    exact sel d (cover (Nat.mem_properDivisors.mpr
      ⟨⟨z,ed.trans (mul_comm z d)⟩,Nat.lt_of_mul_lt_mul_left lt⟩))
  obtain ⟨d,hd,dm,le⟩ := h _ missing
  refine ⟨c*d,new d hd,fun hx => dm (mem_filter.mpr ⟨hd,hx⟩),?_⟩
  rcases le with l|⟨f,l⟩
  · exact l.trans basic
  have x : A ∈ S := Classical.byContradiction fun n => aa ⟨n,f.trans basic⟩
  have add : insert A A.properDivisors ⊆ S := insert_subset_iff.mpr ⟨x,hs⟩
  have disc (d : ℕ) (h : d ∈ T) : c*d ∉ insert A A.properDivisors := by
    intro h'
    rcases mem_insert.mp h' with he|he
    · exact notdvd d (dvd_of_eq he)
    exact dis d h he
  have h := scaled c0 sel _ add disc
  have miss : A ∉ A.properDivisors := fun ha => (Nat.mem_properDivisors.mp ha).2.false
  have eq : weight (insert A A.properDivisors) = A+part A := sum_insert miss
  rw [eq] at h
  exact l.trans (by rw [add_comm (part A) A];exact h)


lemma scalePart {A : ℕ} (m : ℕ) (m0 : 0 < m) : part A * m ≤ part (A*m) := by
  have h := scaled m0 (T:=A.properDivisors) (S:=(A*m).properDivisors)
    (fun d hd => by
      obtain ⟨dv,lt⟩ := Nat.mem_properDivisors.mp hd
      rw [mul_comm _ d]
      exact Nat.mem_properDivisors.mpr ⟨Nat.mul_dvd_mul_right dv m,Nat.mul_lt_mul_of_pos_right lt m0⟩)
      ∅ (empty_subset _) (by simp)
  rw [mul_comm]
  exact le_trans (Nat.le_add_left _ _) h


/-- For fifteen near-perfect prefixes a short list of small divisors
sharpens the gap estimate in the first part of the interval. -/
private def goodCoins (a : ℕ) : List ℕ → Bool
  | [] => true
  | d :: l => decide (d ∣ a ∧ d < a ∧ d ≤ l.sum + 2) && goodCoins a l

private lemma coinsCover {a : ℕ} {l : List ℕ}
    (ok : goodCoins a l = true) (nd : l.Nodup) :
    l.toFinset ⊆ a.properDivisors ∧ weight l.toFinset = l.sum ∧
    ∀ T : Finset ℕ, ¬ l.toFinset ⊆ T →
      ∃ x ∈ a.properDivisors, x ∉ T ∧ x ≤ weight T + 2 := by
  induction l with
  | nil => simp [weight]
  | cons d l ih =>
    simp only [goodCoins, Bool.and_eq_true, decide_eq_true_eq] at ok
    rw [List.nodup_cons] at nd
    obtain ⟨inc,sum,gap⟩ := ih ok.2 nd.2
    have dm : d ∈ a.properDivisors := Nat.mem_properDivisors.mpr ⟨ok.1.1,ok.1.2.1⟩
    rw [List.toFinset_cons]
    refine ⟨insert_subset_iff.mpr ⟨dm,inc⟩,?_,?_⟩
    · have out : d ∉ l.toFinset := by simpa using nd.1
      have s : weight (insert d l.toFinset) = d + weight l.toFinset := sum_insert out
      rw [s,sum,List.sum_cons]
    intro T miss
    by_cases h : l.toFinset ⊆ T
    · have bound := monoSum h
      rw [sum] at bound
      exact ⟨d,dm,fun e => miss (insert_subset_iff.mpr ⟨e,h⟩),ok.1.2.2.trans (by omega)⟩
    exact gap T h

private lemma narrow {a : ℕ} (h : Ready a 249) (l : List ℕ)
    (ok : goodCoins a l = true) (nd : l.Nodup) (enough : 249 ≤ l.sum)
    (T : Finset ℕ) (miss : ¬ a.properDivisors ⊆ T) :
    ∃ x ∈ a.properDivisors, x ∉ T ∧ x ≤ weight T + 2 := by
  obtain ⟨inc,sum,gap⟩ := coinsCover ok nd
  by_cases full : l.toFinset ⊆ T
  · have lo := monoSum full
    by_cases small : weight T + 1 + 249 ≤ part a
    · obtain ⟨R,rs,re⟩ := h.reach (weight T + 1) (by omega) small
      have out : ¬ R ⊆ T := by
        intro rt
        have := monoSum rt
        omega
      obtain ⟨x,hx,xn⟩ := not_subset.mp out
      have m : x ≤ weight R := by simpa [weight] using monoSum (singleton_subset_iff.mpr hx)
      exact ⟨x,rs hx,xn,by omega⟩
    obtain ⟨x,hx,xn⟩ := not_subset.mp miss
    have add : insert x l.toFinset ⊆ a.properDivisors := insert_subset_iff.mpr ⟨hx,inc⟩
    have lt : weight (insert x l.toFinset) ≤ part a := monoSum add
    have eq : weight (insert x l.toFinset) = x + weight l.toFinset :=
      sum_insert (fun e => xn (full e))
    exact ⟨x,hx,xn,by omega⟩
  exact gap T full

private def margin (a : ℕ) := if a = 9405 ∨ a = 40365 ∨ a = 106425 then 2 else 12

private lemma gapFor {a : ℕ} (h : Ready a 249)
    (T : Finset ℕ) (miss : ¬ a.properDivisors ⊆ T) :
    ∃ d ∈ a.properDivisors, d ∉ T ∧ d ≤ weight T + margin a := by
  unfold margin
  split
  · rename_i exc
    rcases exc with rfl|rfl|rfl
    · exact narrow h [99,55,45,33,15,11,9,5,3,1] (by decide) (by decide) (by decide) T miss
    · exact narrow h [69,65,45,39,27,23,15,13,9,5,3,1] (by decide) (by decide) (by decide) T miss
    · exact narrow h [99,55,45,33,15,11,9,5,3,1] (by decide) (by decide) (by decide) T miss
  exact h.gap T miss

lemma fresh {b p : ℕ} (pp : p.Prime) (hc : p.Coprime b)
    (hb : 1 < b) (bl : b ≤ 2*part b) (h : Ready b 249)
    (big : margin b*p+497 ≤ part b) (j : ℕ) : Ready (b*p^j) 249 := by
  induction j with
  | zero => simpa using h
  | succ j ih =>
    have p0 := Nat.one_le_pow j p pp.pos
    have m := Nat.mul_le_mul_right (p^j) big
    have t := scalePart (A:=b) _ p0
    rw [add_mul, mul_assoc, ← pow_succ'] at m
    have z := Nat.mul_le_mul_left 497 p0
    refine layer (k:=j) hb pp hc bl (by omega) ?_ ih
    intro T miss
    obtain ⟨d,hd,dn,le⟩ := gapFor h T miss
    have bnd := Nat.mul_le_mul_left (p^(j+1)) le
    rw [mul_add,mul_comm _ (margin b)] at bnd
    exact ⟨d,hd,dn,.inl (by omega)⟩



def Reserve (A p : ℕ) : Prop := ∀ i : ℕ, i < p →
    ∃ T ⊆ A.properDivisors, (∀ x ∈ T, ¬p ∣ x) ∧ weight T % p = i ∧
      weight T + p*249+249 ≤ part A

lemma inheritReserve {A p B : ℕ} (hp : Reserve A p) (div : A ∣ B) (pos : 0 < B) :
    Reserve B p := by
  intro i hi
  obtain ⟨T,sub,dis,eq,bnd⟩ := hp i hi
  have inc := nested div pos
  exact ⟨T,sub.trans inc,dis,eq,bnd.trans (monoSum inc)⟩

lemma mulMem {A p x : ℕ} (pp : 0 < p) (h : x ∈ A.properDivisors) :
    p*x ∈ (A*p).properDivisors := by
  obtain ⟨dx,lt⟩ := Nat.mem_properDivisors.mp h
  rw [mul_comm _ x]
  exact Nat.mem_properDivisors.mpr ⟨Nat.mul_dvd_mul_right dx p,
    Nat.mul_lt_mul_of_pos_right lt pp⟩

lemma upperRep {A p : ℕ} (pp : p.Prime) (dv : p ∣ A) (a0 : 0 < A) :
    part (A*p) ≤ part A + p*part A := by
  let D := A.properDivisors
  let I := D.image (p*·)
  have sub : (A*p).properDivisors ⊆ D ∪ I := by
    intro x hx
    obtain ⟨hd,lt⟩ := Nat.mem_properDivisors.mp hx
    by_cases u : p ∣ x
    · obtain ⟨y,rfl⟩ := u
      rw [mul_comm A] at hd lt
      exact mem_union_right _ (mem_image_of_mem _ (Nat.mem_properDivisors.mpr
        ⟨Nat.dvd_of_mul_dvd_mul_left pp.pos hd, Nat.lt_of_mul_lt_mul_left lt⟩))
    have co := (pp.coprime_iff_not_dvd.mpr u).symm
    have xA := co.dvd_of_dvd_mul_right hd
    have small := Nat.le_of_dvd a0 xA
    exact mem_union_left _ (Nat.mem_properDivisors.mpr ⟨xA,lt_of_le_of_ne small
      (fun eq => u (eq.symm ▸ dv))⟩)
  have le := monoSum sub
  have id : weight I = p*weight D := by
    unfold I weight
    rw [sum_image (fun _ _ _ _ e => Nat.eq_of_mul_eq_mul_left pp.pos e),mul_sum]
  have eq : weight (D ∪ I) + weight (D ∩ I) = weight D + weight I :=
    sum_union_inter
  change part (A*p) ≤ weight D + p*weight D
  change part (A*p) ≤ weight (D ∪ I) at le
  omega

lemma lowHalf {A p : ℕ} (pp : p.Prime) (dv : p ∣ A) (a0 : 0 < A)
    (lo : 996 ≤ part A) (h : Ready A 249) (res : Reserve A p) (t : ℕ)
    (low : 249 ≤ t) (high : 2*t ≤ part (A*p)) :
    ∃ R ⊆ (A*p).properDivisors, weight R = t := by
  have p0 := pp.pos
  by_cases easy : t + 249 ≤ part A
  · obtain ⟨R,hs,eq⟩ := h.reach t low easy
    exact ⟨R,hs.trans (nested (dvd_mul_right _ _) (by positivity)),eq⟩
  obtain ⟨T,ds,dis,eq,bnd⟩ := res (t%p) (Nat.mod_lt _ p0)
  let q := t/p - weight T/p
  have mt := Nat.mod_add_div t p
  have mw := Nat.mod_add_div (weight T) p
  have decomp : weight T + p*q = t := by
    unfold q
    rw [Nat.mul_sub]
    omega
  have loq : 249 ≤ q := by
    apply le_of_mul_le_mul_left _ p0
    omega
  have hiq : q + 249 ≤ part A := by
    apply le_of_mul_le_mul_left _ p0
    have u := upperRep pp dv a0
    have m := Nat.mul_le_mul_left p lo
    have n := Nat.mul_le_mul_right (part A) pp.two_le
    rw [mul_add]
    omega
  obtain ⟨R,rs,re⟩ := h.reach q loq hiq
  have im : R.image (p*·) ⊆ (A*p).properDivisors := by
    intro x hx
    obtain ⟨y,hy,rfl⟩ := mem_image.mp hx
    exact mulMem p0 (rs hy)
  have no : Disjoint T (R.image (p*·)) := by
    apply disjoint_left.mpr
    intro x hx hy
    obtain ⟨y,_,rfl⟩ := mem_image.mp hy
    exact dis _ hx (dvd_mul_right p y)
  refine ⟨T ∪ R.image (p*·),union_subset
    (ds.trans (nested (dvd_mul_right _ _) (by positivity))) im,?_⟩
  unfold weight
  rw [sum_union no,sum_image (fun _ _ _ _ e => Nat.eq_of_mul_eq_mul_left p0 e),←mul_sum]
  exact (congrArg (fun z => weight T + p*z) re).trans decomp


lemma repeatReady {A p : ℕ} (pp : p.Prime) (dv : p ∣ A) (a0 : 0 < A)
    (lo : 996 ≤ part A) (h : Ready A 249) (res : Reserve A p) :
    Ready (A*p) 249 := by
  have p0 := pp.pos
  have inc : A.properDivisors ⊆ (A*p).properDivisors :=
    nested (dvd_mul_right _ _) (by positivity)
  have reach : Reach (A*p).properDivisors 249 := by
    intro t lt top
    change t + 249 ≤ part (A*p) at top
    by_cases small : 2*t ≤ part (A*p)
    · exact lowHalf pp dv a0 lo h res t lt small
    obtain ⟨S,ss,eq⟩ := lowHalf pp dv a0 lo h res (part (A*p)-t) (by omega) (by omega)
    refine ⟨(A*p).properDivisors \ S,sdiff_subset,?_⟩
    have x : weight ((A*p).properDivisors \ S) + weight S = part (A*p) :=
      sum_sdiff (f:=fun x => x) ss
    omega
  refine ⟨reach,?_⟩
  intro T miss
  by_cases old : A.properDivisors ⊆ T
  · have le : part A ≤ weight T := monoSum old
    by_cases small : weight T + 1 + 249 ≤ part (A*p)
    · obtain ⟨R,rs,re⟩ := reach (weight T + 1) (by omega) small
      have out : ¬ R ⊆ T := by
        intro rt
        have := monoSum rt
        omega
      obtain ⟨x,hx,xn⟩ := not_subset.mp out
      have m : x ≤ weight R := by simpa [weight] using monoSum (singleton_subset_iff.mpr hx)
      exact ⟨x,rs hx,xn,by omega⟩
    obtain ⟨x,hx,xn⟩ := not_subset.mp miss
    have add : insert x A.properDivisors ⊆ (A*p).properDivisors :=
      insert_subset_iff.mpr ⟨hx,inc⟩
    have lt : weight (insert x A.properDivisors) ≤ part (A*p) := monoSum add
    have eq : weight (insert x A.properDivisors) = x + part A :=
      sum_insert (fun h => xn (old h))
    exact ⟨x,hx,xn,by omega⟩
  obtain ⟨x,hx,xn,l⟩ := h.gap _ old
  exact ⟨x,inc hx,xn,l⟩

lemma balanced {A : ℕ} (h : A ≤ 2*part A) (m : ℕ) (m0 : 0 < m) :
    A*m ≤ 2*part (A*m) := by
  have x := Nat.mul_le_mul_right m h
  rw [mul_assoc] at x
  exact x.trans (Nat.mul_le_mul_left _ (scalePart m m0))

lemma repeatPow {A p : ℕ} (pp : p.Prime) (dv : p ∣ A) (lo : 6435 ≤ A)
    (bl : A ≤ 2*part A) (h : Ready A 249) (res : Reserve A p) (a : ℕ) :
    Ready (A*p^a) 249 := by
  have p0 := pp.pos
  induction a with
  | zero => simpa using h
  | succ a ih =>
    have v := Nat.one_le_pow a p pp.pos
    have l := Nat.le_mul_of_pos_right A v
    have d : A ∣ A*p^a := dvd_mul_right _ _
    have b := balanced bl _ v
    rw [pow_succ,←mul_assoc]
    exact repeatReady pp (dv.trans d) (by omega) (by omega) ih (inheritReserve res d (by omega))



lemma grow {n : ℕ} (cap : n < 10^21) (odd : Odd n) (fifteen : 15 ∣ n) (seven : ¬7 ∣ n)
    (ab : n.Abundant) (prim : ∀ d ∈ n.properDivisors, d.Deficient)
    (af : Afford) (v A : ℕ) (lv : 0 < v) (lo : 6435 ≤ A) (dv : 15 ∣ A)
    (hl : A ≤ 2*part A) (eq : A*v=n) (rd : Ready A 249)
    (res : ∀ p : ℕ, p.Prime → p ∣ A → p ∣ v → Reserve A p) : Ready n 249 := by
  induction v using Nat.strong_induction_on generalizing A with
  | h v ih =>
    by_cases one : v=1
    · rw [one,mul_one] at eq
      exact eq ▸ rd
    obtain ⟨p,a,m,ep,pp,a1,m0,vm,hm,gt⟩ := extractBlock (by omega : 1 < v)
    have pd : p ∣ v := ep.symm ▸ Nat.minFac_dvd _
    have p0 := pp.pos
    have pw : 1 < p^a := pp.one_lt.trans_le (Nat.le_self_pow (by omega) _)
    have inc : A ∣ A*p^a := dvd_mul_right _ _
    have la : A ≤ A*p^a := Nat.le_mul_of_pos_right _ (by omega)
    have lm : m < v := by rw [vm];nlinarith
    have next : Ready (A*p^a) 249 := by
      by_cases old : p ∣ A
      · exact repeatPow pp old lo hl rd (res p pp old pd) a
      have ok := af n A v cap odd fifteen seven ab prim lo dv hl eq (by omega)
      rw [←ep] at ok
      exact fresh pp (pp.coprime_iff_not_dvd.mpr old) (by omega) hl rd ok a
    refine ih m lm (A*p^a) m0 (by omega) (dv.trans inc) (balanced hl _ (by omega))
      (by rw [mul_assoc,←vm,eq]) next ?_
    intro q qp qa qm
    have qv : q ∣ v := vm.symm ▸ dvd_mul_of_dvd_right qm _
    have qo : q ∣ A := by
      rcases qp.dvd_mul.mp qa with hq|hq
      · exact hq
      exact False.elim ((Nat.not_le.mpr (gt _ qp qm))
        (Nat.le_of_dvd p0 (qp.dvd_of_dvd_pow hq)))
    exact inheritReserve (res _ qp qo qv) inc (by omega)

theorem finish (af : Afford)
    (getSeed : ∀ {n : ℕ}, n < 10^21 → Odd n → n.Abundant → 15 ∣ n → ¬7 ∣ n →
      ∃ A : ℕ, A ∣ n ∧ 15 ∣ A ∧ 6435 ≤ A ∧ A ≤ 2 * weight A.properDivisors ∧
        Ready A 249 ∧ Residues A)
    (n : ℕ) (cap : n < 10^21) (odd : Odd n) (ab : n.Abundant)
    (prim : ∀ d ∈ n.properDivisors, d.Deficient) (fifteen : 15 ∣ n) (seven : ¬7 ∣ n) :
    Ready n 249 := by
  obtain ⟨A,⟨v,eq⟩,dv,lo,hl,rd,res⟩ := getSeed cap odd ab fifteen seven
  have v0 := Nat.pos_of_mul_pos_left (show 0 < A*v from eq ▸ ab.pos)
  exact grow cap odd fifteen seven ab prim af v A v0 lo dv hl eq.symm rd
    (fun p pp hp _ => res p pp hp)
end DenseH1.Layers

open Finset
namespace DenseH1

lemma sigmaSub (x y : ℕ) : sigmaD (x*y) ≤ sigmaD x * sigmaD y := by
  let f : ℕ × ℕ → ℕ := fun z => z.1 * z.2
  have h : (x*y).divisors ⊆ (x.divisors ×ˢ y.divisors).image f := by
    intro z hz
    obtain ⟨hd, hn⟩ := Nat.mem_divisors.mp hz
    obtain ⟨a,b,ha,hb,he⟩ := Nat.dvd_mul.mp hd
    refine mem_image.mpr ⟨(a,b), mem_product.mpr ⟨Nat.mem_divisors.mpr ⟨ha,?_⟩,
      Nat.mem_divisors.mpr ⟨hb,?_⟩⟩, he⟩
    · exact left_ne_zero_of_mul hn
    · exact right_ne_zero_of_mul hn
  refine le_trans (sum_le_sum_of_subset (f := fun k => k) h) ?_
  have aux (s : Finset (ℕ × ℕ)) : weight (s.image f) ≤ ∑ z ∈ s, f z := by
    induction s using Finset.induction_on with
    | empty => simp [weight]
    | @insert z s hz ih =>
      rw [image_insert, sum_insert hz]
      by_cases he : f z ∈ s.image f
      · rw [insert_eq_of_mem he]
        omega
      · unfold weight
        rw [sum_insert he]
        exact Nat.add_le_add_left ih _
  refine (aux _).trans ?_
  simp only [sigmaD, weight, sum_product, f, sum_mul, mul_sum]
  exact le_of_eq sum_comm


lemma sigmaJoin (n : ℕ) : sigmaD n = weight n.properDivisors + n :=
  Nat.sum_divisors_eq_sum_properDivisors_add_self

lemma cheapLimit {A v : ℕ} (ab : (A*v).Abundant) : (2*A)*v < sigmaD A*sigmaD v := by
  have h := sigmaJoin (A*v)
  change A*v < weight (A*v).properDivisors at ab
  have := sigmaSub A v
  rw [mul_assoc]
  omega

lemma thinApprox {l b x y k : ℕ} (hl : 2 ≤ l)
    (bound : 10^21 ≤ b*l^(k+1)) (ratio : x*l+y*k ≤ y*l) :
    Thin l b x y := by
  have h (n : ℕ) : l^(n+1) ≤ (l-1)^n * l + n * l^n := by
    induction n with
    | zero => simp
    | succ n ih =>
      have L := Nat.mul_le_mul_right l ih
      have w := Nat.mul_le_mul_right l (Nat.pow_le_pow_left (Nat.sub_le l 1) n)
      have T : (l-1)^n*l*l = (l-1)^n*(l-1)*l + (l-1)^n*l := by
        have e : l - 1 + 1 = l := by omega
        conv_lhs => arg 2; rw [← e]
        ring
      rw [pow_succ l (n+1),pow_succ (l-1) n]
      rw [add_mul,T] at L
      rw [pow_succ l n]
      nlinarith only [L,w,pow_succ l n]
  apply Thin.last (k:=k) hl bound
  apply le_of_mul_le_mul_right _ (by omega : 0 < l)
  have u := Nat.mul_le_mul_right (l^k) ratio
  have w := Nat.mul_le_mul_left y (h k)
  rw [pow_succ] at w
  nlinarith only [u,w]


lemma affordProof (hD : ∀ A : ℕ, 6435 ≤ A → A ≤ 200000000000 → Odd A →
    15 ∣ A → ¬7 ∣ A → sigmaD A < 2*A →
    sigmaD A + (if A = 9405 ∨ A = 40365 ∨ A = 106425 then 40 else if A ≤ 12000 then 180
      else if A ≤ 500000 then 135 else if A ≤ 100000000 then 80 else 28) ≤ 2*A) : Afford := by
  intro n A r cap odd _ seven ab prim lo fifteen half eq hr
  subst n
  by_contra bad
  let p := r.minFac
  have ex : ¬ (if A = 9405 ∨ A = 40365 ∨ A = 106425 then 2 else 12)*p
      + 497 ≤ weight A.properDivisors := bad
  have b : weight A.properDivisors < 12*p + 497 := by
    split at ex <;> omega
  have pl : 226 ≤ p := by omega
  have top : A ≤ 200000000000 := by
    by_contra! z
    have rb : p ≤ r := Nat.le_of_dvd (by omega) (Nat.minFac_dvd _)
    have w := Nat.mul_le_mul z.le (show 5000000000 ≤ r by omega)
    omega
  have defic : sigmaD A < 2*A := by
    have h := prim A (Nat.mem_properDivisors.mpr ⟨dvd_mul_right _ _,by nlinarith⟩)
    change weight A.properDivisors < A at h
    rw [sigmaJoin]
    omega
  have d := hD A lo top (Nat.odd_mul.mp odd).1 fifteen
    (fun dv => seven (dvd_mul_of_dvd_left dv _)) defic
  have j := sigmaJoin A
  have t : Thin p A (sigmaD A) (2*A) := by
    by_cases h : 15*sigmaD A ≤ 29*A
    · apply thinApprox (k:=7) (by omega)
      · exact le_trans (by decide : 10^21 ≤ 6435*(226:ℕ)^8)
          (Nat.mul_le_mul lo (Nat.pow_le_pow_left pl _))
      have m := Nat.mul_le_mul_right p h
      have v := Nat.mul_le_mul_left A pl
      nlinarith only [m,v]
    have pp : 458 ≤ p := by omega
    by_cases e : A = 9405 ∨ A = 40365 ∨ A = 106425
    · rw [if_pos e] at ex d
      apply thinApprox (k:=6) (by omega)
      · exact le_trans (by decide : 10^21 ≤ 6435*(458:ℕ)^7)
          (Nat.mul_le_mul lo (Nat.pow_le_pow_left pp _))
      have m := Nat.mul_le_mul_right p d
      rw [add_mul, mul_assoc] at m
      rw [mul_assoc 2 A p]
      omega
    rw [if_neg e] at d
    by_cases small : A ≤ 12000
    · rw [if_pos small] at d
      apply thinApprox (k:=6) (by omega)
      · exact le_trans (by decide : 10^21 ≤ 6435*(458:ℕ)^7)
          (Nat.mul_le_mul lo (Nat.pow_le_pow_left pp _))
      have m := Nat.mul_le_mul_right p d
      rw [add_mul, mul_assoc] at m
      rw [mul_assoc 2 A p]
      omega
    rw [if_neg small] at d
    by_cases mid : A ≤ 500000
    · rw [if_pos mid] at d
      apply thinApprox (k:=5) (by omega)
      · exact le_trans (by decide : 10^21 ≤ 12000*(890:ℕ)^6)
          (Nat.mul_le_mul (by omega) (Nat.pow_le_pow_left (by omega) _))
      have m := Nat.mul_le_mul_right p d
      rw [add_mul, mul_assoc] at m
      rw [mul_assoc 2 A p]
      omega
    rw [if_neg mid] at d
    by_cases big : A ≤ 100000000
    · rw [if_pos big] at d
      apply thinApprox (k:=3) (by omega)
      · exact le_trans (by decide : 10^21 ≤ 500000*(38000:ℕ)^4)
          (Nat.mul_le_mul (by omega) (Nat.pow_le_pow_left (by omega) _))
      have m := Nat.mul_le_mul_right p d
      rw [add_mul, mul_assoc] at m
      rw [mul_assoc 2 A p]
      omega
    rw [if_neg big] at d
    apply thinApprox (k:=1) (by omega)
    · exact le_trans (by decide : 10^21 ≤ 100000000*(7500000:ℕ)^2)
        (Nat.mul_le_mul (by omega) (Nat.pow_le_pow_left (by omega) _))
    have m := Nat.mul_le_mul_right p d
    rw [add_mul, mul_assoc] at m
    rw [mul_assoc 2 A p]
    omega
  exact (cheapLimit ab).not_ge (t r (by omega) cap (Nat.le_minFac.mp (Or.inr (le_refl _))))
end DenseH1

open Finset
namespace DenseH1

lemma powerTotal {p : ℕ} (hp : p.Prime) (e : ℕ) :
    sigmaD (p^e) = (p^(e+1)-1)/(p-1) := by
  have eq : sigmaD (p^e) * (p-1) + 1 = p^(e+1) := by
    unfold sigmaD weight
    rw [Nat.sum_divisors_prime_pow hp]
    have h := geom_sum_mul_add (p-1) (e+1)
    rw [Nat.sub_add_cancel hp.one_le] at h
    exact h
  have le := hp.two_le
  rw [←eq,Nat.add_sub_cancel,Nat.mul_div_cancel _ (by omega : 0 < p-1)]

lemma baseFactors {n : ℕ} (odd : Odd n) (fifteen : 15 ∣ n) (seven : ¬7 ∣ n) :
    ∃ e f v : ℕ, 1 ≤ e ∧ 1 ≤ f ∧ 0 < v ∧ n = 3^e*5^f*v ∧
      ¬3 ∣ 5^f*v ∧ ¬5 ∣ v ∧ ∀ p : ℕ, p.Prime → p ∣ v → 11 ≤ p := by
  obtain ⟨k,hk⟩ := odd
  have np : 0 < n := by omega
  obtain ⟨e,w,ew,eqn⟩ := Nat.exists_eq_pow_mul_and_not_dvd (by omega : n ≠ 0) 3 (by decide)
  have ep : 1 ≤ e := by
    have d : 3 ∣ n := dvd_trans (by decide : 3 ∣ 15) fifteen
    by_contra! h
    rw [show e = 0 by omega,pow_zero,one_mul] at eqn
    exact ew (eqn ▸ d)
  have wp := Nat.pos_of_mul_pos_left (show 0 < 3^e*w by rw [←eqn]; exact np)
  have fw : 5 ∣ w := by
    have d : 5 ∣ n := dvd_trans (by decide : 5 ∣ 15) fifteen
    rw [eqn] at d
    have fp : Nat.Prime 5 := by decide
    exact (fp.dvd_mul.mp d).resolve_left (fun x => (by decide : ¬ 5 ∣ 3) (fp.dvd_of_dvd_pow x))
  obtain ⟨f,v,fv,eqw⟩ := Nat.exists_eq_pow_mul_and_not_dvd (by omega : w ≠ 0) 5 (by decide)
  have fl : 1 ≤ f := by
    by_contra! h
    rw [show f = 0 by omega,pow_zero,one_mul] at eqw
    exact fv (eqw ▸ fw)
  have vp := Nat.pos_of_mul_pos_left (show 0 < 5^f*v by rw [←eqw]; exact wp)
  rw [eqw] at eqn ew
  rw [←mul_assoc] at eqn
  refine ⟨e,f,v,ep,fl,vp,eqn,ew,fv,?_⟩
  intro p pr pd
  have div : p ∣ n := by rw [eqn];exact dvd_mul_of_dvd_right pd _
  have p2 : p ≠ 2 := by intro h;rw [h] at div;omega
  have p3 : p ≠ 3 := fun h => ew (dvd_mul_of_dvd_right (h ▸ pd) _)
  have p5 : p ≠ 5 := fun h => fv (h ▸ pd)
  have p7 : p ≠ 7 := fun h => seven (h ▸ div)
  have pl := pr.two_le
  by_contra! small
  interval_cases p <;> contradiction

end DenseH1

open Finset
namespace DenseH1.Seed

private def coinFlags : List ℕ → ℕ
  | [] => 1
  | d :: l => let w := coinFlags l; w ||| (w <<< d)

private def noJump : List ℕ → Bool
  | [] => true
  | d :: l => decide (d ≤ l.sum + 12) && noJump l

private lemma coinWeight {l : List ℕ} (hd : l.Nodup) :
    weight l.toFinset = l.sum := by
  rw [weight, List.sum_toFinset (fun x => x) hd]
  simp

private lemma gapCheck {l : List ℕ} (hd : l.Nodup) (h : noJump l = true) :
    Gap l.toFinset := by
  induction l with
  | nil => exact fun _ h => (h (empty_subset _)).elim
  | cons d l ih =>
    simp only [noJump, Bool.and_eq_true, decide_eq_true_eq] at h
    rw [List.nodup_cons] at hd
    rw [List.toFinset_cons]
    intro S hs
    by_cases sub : l.toFinset ⊆ S
    · have le := Finset.sum_le_sum_of_subset (f := fun x => x) sub
      change weight l.toFinset ≤ weight S at le
      rw [coinWeight hd.2] at le
      exact ⟨d,mem_insert_self _ _,fun e => hs (insert_subset e sub),by omega⟩
    · obtain ⟨x,hx,out,le⟩ := ih hd.2 h.2 S sub
      exact ⟨x,mem_insert_of_mem hx,out,le⟩

private lemma coinsHit {l : List ℕ} {E : ℕ} (hd : l.Nodup)
    (h : (coinFlags l).testBit E = true) :
    ∃ T ⊆ l.toFinset, weight T = E := by
  induction l generalizing E with
  | nil =>
    cases E with
    | zero => exact ⟨∅,empty_subset _,by simp [weight]⟩
    | succ E => simp [coinFlags, Nat.testBit_succ] at h
  | cons d l ih =>
    rw [List.nodup_cons] at hd
    simp only [coinFlags, Nat.testBit_or, Nat.testBit_shiftLeft, Bool.or_eq_true,
      Bool.and_eq_true, decide_eq_true_eq] at h
    rw [List.toFinset_cons]
    rcases h with h | ⟨he,h⟩
    · obtain ⟨s,hs,hx⟩ := ih hd.2 h
      exact ⟨s,hs.trans (subset_insert _ _),hx⟩
    · obtain ⟨s,hs,eq⟩ := ih hd.2 h
      have ne : d ∉ s := fun hds => hd.1 (List.mem_toFinset.mp (hs hds))
      refine ⟨insert d s, insert_subset_insert d hs, ?_⟩
      rw [weight, sum_insert ne]
      unfold weight at eq
      omega

def windowBits (l : List ℕ) (L : ℕ) := (2 ^ (l.sum + 1 - 2*L) - 1 : ℕ) <<< L
theorem mulCoinEq {a p : ℕ} {l : List ℕ} (h : a.properDivisors = l.toFinset)
    (ha : 0 < a) (hp : p.Prime) :
    (a*p).properDivisors = (a :: l.map (·*p) ++ l).toFinset := by
  ext x
  have ha' := hp.one_lt
  have hlt : a < a*p := by nlinarith
  have hl (d : ℕ) : d ∈ l ↔ d ∣ a ∧ d < a := by
    rw [← List.mem_toFinset,h.symm, Nat.mem_properDivisors]
  simp only [Nat.mem_properDivisors,List.mem_toFinset,List.mem_append,List.mem_cons,List.mem_map,hl]
  constructor
  · rintro ⟨dv,lt⟩
    by_cases hxp : p ∣ x
    · obtain ⟨d,rfl⟩ := hxp
      rw [Nat.mul_comm p] at dv lt ⊢
      exact Or.inl (Or.inr ⟨d, ⟨Nat.dvd_of_mul_dvd_mul_right hp.pos dv,
        (Nat.mul_lt_mul_right hp.pos).mp lt⟩, rfl⟩)
    · have dx := (hp.coprime_iff_not_dvd.mpr hxp).symm.dvd_of_dvd_mul_right dv
      rcases (Nat.le_of_dvd ha dx).eq_or_lt with rfl|lt'
      · exact Or.inl (Or.inl rfl)
      · exact Or.inr ⟨dx,lt'⟩
  · rintro ((rfl|⟨d,⟨hd,lt⟩,rfl⟩)|⟨dx,lt⟩)
    · exact ⟨dvd_mul_right _ _,hlt⟩
    · exact ⟨Nat.mul_dvd_mul hd dvd_rfl,(Nat.mul_lt_mul_right hp.pos).mpr lt⟩
    · exact ⟨dvd_mul_of_dvd_left dx _,lt.trans hlt⟩
private def windows : List ℕ → Bool
  | [] => false
  | d :: l =>
    if 800 < d then decide (d + 497 ≤ l.sum) && windows l
    else (coinFlags (d::l) &&& windowBits (d::l) 249 == windowBits (d::l) 249)

private lemma reaches {l : List ℕ} (hd : l.Nodup) (h : windows l = true) :
    Reach l.toFinset 249 := by
  induction l with
  | nil => simp [windows] at h
  | cons d l ih =>
    rw [windows] at h
    intro t lo hi
    rw [coinWeight hd,List.sum_cons] at hi
    split at h
    · simp only [Bool.and_eq_true, decide_eq_true_eq] at h
      rw [List.nodup_cons] at hd
      rw [List.toFinset_cons]
      have ih' := ih hd.2 h.2
      unfold Reach at ih'
      rw [coinWeight hd.2] at ih'
      by_cases low : t+249 ≤ l.sum
      · obtain ⟨s,hs,eq⟩ := ih' t lo low
        exact ⟨s,hs.trans (subset_insert _ _),eq⟩
      obtain ⟨s,hs,eq⟩ := ih' (t-d) (by omega) (by omega)
      have ne : d ∉ s := fun ds => hd.1 (List.mem_toFinset.mp (hs ds))
      exact ⟨insert d s,insert_subset_insert d hs,by
        rw [weight,sum_insert ne]; unfold weight at eq; omega⟩
    · have bit : (windowBits (d::l) 249).testBit t = true := by
        rw [windowBits,Nat.testBit_shiftLeft,Nat.testBit_two_pow_sub_one,Bool.and_eq_true,List.sum_cons]
        exact ⟨decide_eq_true lo,decide_eq_true (by omega)⟩
      have bits := congrArg (fun z : ℕ => z.testBit t) (beq_iff_eq.mp h)
      rw [Nat.testBit_and,bit,Bool.and_true] at bits
      exact coinsHit hd bits

private def foldResidues (z p : ℕ) : ℕ :=
  let w := z ||| (z >>> p)
  let w' := w ||| (w >>> (2*p))
  w' ||| (w' >>> (4*p))

private def small (l : List ℕ) (p : ℕ) := l.filter (fun x => decide (x ≤ 193 ∧ ¬ p ∣ x))

private def passes (l : List ℕ) (p : ℕ) : Bool :=
  decide (8*p + p*249 + 249 ≤ l.sum) &&
    (foldResidues (coinFlags (small l p)) p &&& (2^p-1) == 2^p-1)

private lemma readFold {z p i : ℕ} (hi : i < p)
    (hz : (foldResidues z p).testBit i = true) :
    ∃ t, z.testBit t = true ∧ t % p = i ∧ t < 8*p := by
  simp only [foldResidues,Nat.testBit_or,Nat.testBit_shiftRight,Bool.or_eq_true] at hz
  have get (c : ℕ) (hc : c < 8) (ht : z.testBit (i + p*c) = true) :
      ∃ t, z.testBit t = true ∧ t % p = i ∧ t < 8*p := by
    refine ⟨_,ht,by rw [Nat.add_mul_mod_self_left,Nat.mod_eq_of_lt hi],?_⟩
    have u := Nat.mul_le_mul_left p (show c ≤ 7 by omega)
    omega
  rcases hz with (((h|h)|(h|h))|((h|h)|(h|h)))
  · apply get 0 (by decide); simpa using h
  · apply get 1 (by decide); simpa [add_comm] using h
  · apply get 2 (by decide); convert h using 2; omega
  · apply get 3 (by decide); convert h using 2; omega
  · apply get 4 (by decide); convert h using 2; omega
  · apply get 5 (by decide); convert h using 2; omega
  · apply get 6 (by decide); convert h using 2; omega
  · apply get 7 (by decide); convert h using 2; omega

private theorem residueHit {l : List ℕ} {p : ℕ}
    (hd : l.Nodup) (h : passes l p = true) (i : ℕ) (hi : i < p) :
    ∃ T ⊆ l.toFinset, (∀ x ∈ T, ¬p ∣ x) ∧ weight T % p = i ∧
      weight T + p*249+249 ≤ weight l.toFinset := by
  simp only [passes,Bool.and_eq_true,decide_eq_true_eq,beq_iff_eq] at h
  have bit : ((2^p-1 : ℕ)).testBit i = true := by
    rw [Nat.testBit_two_pow_sub_one]; exact decide_eq_true hi
  have hz := congrArg (fun z : ℕ => z.testBit i) h.2
  rw [Nat.testBit_and,bit,Bool.and_true] at hz
  obtain ⟨t,hr,hm,ht⟩ := readFold hi hz
  obtain ⟨T,sub,hw⟩ := coinsHit (hd.filter _) hr
  have inside (x : ℕ) (hx : x ∈ T) : x ∈ l.toFinset ∧ ¬p ∣ x := by
    have a := List.mem_filter.mp (List.mem_toFinset.mp (sub hx))
    exact ⟨List.mem_toFinset.mpr a.1,(of_decide_eq_true a.2).2⟩
  refine ⟨T,fun {x} hx => (inside x hx).1,fun x hx => (inside x hx).2,hw ▸ hm,?_⟩
  rw [coinWeight hd]
  omega

def checked (a : ℕ) (l ps : List ℕ) : Bool :=
  let c := l.insertionSort (· ≥ ·)
  decide (6435 ≤ a ∧ a ≤ 2 * c.sum) &&
   decide c.Nodup && noJump c && windows c && ps.all (passes c)

def Goal (n : ℕ) : Prop := ∃ A : ℕ, A ∣ n ∧ 15 ∣ A ∧ 6435 ≤ A ∧
    A ≤ 2 * weight A.properDivisors ∧ Ready A 249 ∧ Residues A

theorem checked_ok {a n : ℕ} {l ps : List ℕ} (dv : a ∣ n) (three : 15 ∣ a)
    (eq : a.properDivisors = l.toFinset)
    (prime : ∀ p : ℕ, p.Prime → p ∣ a → p ∈ ps)
    (h : checked a l ps = true) : Goal n := by
  let c := l.insertionSort (· ≥ ·)
  have same : a.properDivisors = c.toFinset := by
    rw [eq]
    ext y
    rw [List.mem_toFinset,List.mem_toFinset]
    exact (List.perm_insertionSort (· ≥ ·) l).mem_iff.symm
  simp only [checked,Bool.and_eq_true,decide_eq_true_eq] at h
  have nd : c.Nodup := h.1.1.1.2
  refine ⟨a,dv,three,h.1.1.1.1.1,?_,⟨?_,?_⟩,?_⟩
  · rw [same,coinWeight nd]
    exact h.1.1.1.1.2
  · rw [same]
    exact reaches nd h.1.2
  · rw [same]
    exact gapCheck nd h.1.1.2
  · intro p hp pd i hi
    rw [same]
    exact residueHit nd (List.all_eq_true.mp h.2 p (prime p hp pd)) i hi

end DenseH1.Seed

open Finset
namespace DenseH1.Seed

def tailOK (b x y : ℕ) : List ℕ → Bool
  | [] => decide (x*641^7 ≤ y*640^7)
  | p :: ps => decide (x ≤ y) &&
    (decide (10^21 ≤ b*p) || tailOK (b*p) (x*p) (y*(p-1)) ps)

def walk (b x y k : ℕ) (l a : List ℕ) : List ℕ → Bool
  | [] => tailOK b x y [] || checked b l a
  | p :: ps =>
    tailOK b x y (p::ps) || ((k==0) && checked b l a) ||
     (walk b x y k l a ps &&
      walk (b*p) (x*p) (y*(p-1)) (k-1) (b :: l.map (·*p) ++ l) (p::a) ps)

def table : List ℕ := [11,13,17,19,23,29,31,37,41,43,47,53,59,61,67,71,73,79,83,89,97,101,103,107,109,113,127,131,137,139,149,151,157,163,167,173,179,181,191,193,197,199,211,223,227,229,233,239,241,251,257,263,269,271,277,281,283,293,307,311,313,317,331,337,347,349,353,359,367,373,379,383,389,397,401,409,419,421,431,433,439,443,449,457,461,463,467,479,487,491,499,503,509,521,523,541,547,557,563,569,571,577,587,593,599,601,607,613,617,619,631]

def coins : List ℕ → List ℕ
  | [] => []
  | p :: ps =>
      let l := coins ps
      ((ps.prod :: l.map (·*p)) ++ l).eraseDups

def base (e f : ℕ) := List.replicate e 3 ++ List.replicate f 5

def top (p r m : ℕ) := if r < m then (p^(r+1)-1)/(p-1) else p
def bot (p r m : ℕ) := if r < m then p^r else p-1
def num (e f : ℕ) := top 3 e 4 * top 5 f 3
def den (e f : ℕ) := 2 * (bot 3 e 4 * bot 5 f 3)
def depth (e f : ℕ) :=
  if e = 1 then (if f = 1 then 3 else 2)
  else if e = 2 ∧ f ≤ 2 ∨ e = 3 ∧ f = 1 then 2
  else 1

def goodRow (e f : ℕ) : Bool :=
  walk (3^e*5^f) (num e f) (den e f) (depth e f) (coins (base e f)) [3,5] table

set_option maxHeartbeats 15000000 in
set_option maxRecDepth 6000 in
private theorem row11 : goodRow 1 1 = true := by decide +kernel

set_option maxHeartbeats 15000000 in
set_option maxRecDepth 6000 in
private theorem row12 : goodRow 1 2 = true := by decide +kernel

set_option maxHeartbeats 15000000 in
set_option maxRecDepth 6000 in
private theorem row13 : goodRow 1 3 = true := by decide +kernel

set_option maxHeartbeats 15000000 in
set_option maxRecDepth 6000 in
private theorem row21 : goodRow 2 1 = true := by decide +kernel

set_option maxHeartbeats 15000000 in
set_option maxRecDepth 6000 in
private theorem row22 : goodRow 2 2 = true := by decide +kernel

set_option maxHeartbeats 15000000 in
set_option maxRecDepth 6000 in
private theorem row23 : goodRow 2 3 = true := by decide +kernel

set_option maxHeartbeats 15000000 in
set_option maxRecDepth 6000 in
private theorem row31 : goodRow 3 1 = true := by decide +kernel

set_option maxHeartbeats 15000000 in
set_option maxRecDepth 6000 in
private theorem row32 : goodRow 3 2 = true := by decide +kernel

set_option maxHeartbeats 15000000 in
set_option maxRecDepth 6000 in
private theorem row33 : goodRow 3 3 = true := by decide +kernel

set_option maxHeartbeats 15000000 in
set_option maxRecDepth 6000 in
private theorem row41 : goodRow 4 1 = true := by decide +kernel

set_option maxHeartbeats 15000000 in
set_option maxRecDepth 6000 in
private theorem row42 : goodRow 4 2 = true := by decide +kernel

set_option maxHeartbeats 15000000 in
set_option maxRecDepth 6000 in
private theorem row43 : goodRow 4 3 = true := by decide +kernel

theorem allSeeds {e f : ℕ} (le : 1 ≤ e) (ue : e ≤ 4) (lf : 1 ≤ f) (uf : f ≤ 3) :
    goodRow e f = true := by
  interval_cases e <;> interval_cases f
  · exact row11
  · exact row12
  · exact row13
  · exact row21
  · exact row22
  · exact row23
  · exact row31
  · exact row32
  · exact row33
  · exact row41
  · exact row42
  · exact row43

end DenseH1.Seed

open Finset
namespace DenseH1.Seed

def Allowed (v : ℕ) (ps : List ℕ) : Prop :=
  ∀ p : ℕ, p.Prime → p ∣ v → p ∈ ps ∨ 641 ≤ p

def Good (ps : List ℕ) : Prop := ps.Pairwise (· < ·) ∧
  ∀ p ∈ ps, Nat.Prime p ∧ p < 641

lemma tail_sound {ps : List ℕ} {b x y v : ℕ} (good : Good ps)
    (bp : 0 < b) (hv : 0 < v) (cap : b*v < 10^21) (ok : Allowed v ps)
    (h : tailOK b x y ps = true) : x*sigmaD v ≤ y*v := by
  induction ps generalizing b x y v with
  | nil =>
    rw [tailOK,decide_eq_true_eq] at h
    have co : 10^21 ≤ b * 641^(7+1) :=
      le_trans (show 10^21 ≤ 1 * 641^(7+1) by decide) (Nat.mul_le_mul_right _ bp)
    exact Thin.last (l:=641) (k:=7) (by decide) co h v hv cap
      (fun p hp pd => (ok p hp pd).resolve_left (by simp))
  | cons p ps ih =>
    obtain ⟨ord,rest⟩ := List.pairwise_cons.mp good.1
    obtain ⟨pp,pb⟩ := good.2 p List.mem_cons_self
    have g : Good ps := ⟨rest,fun r hr => good.2 r (List.mem_cons_of_mem _ hr)⟩
    rw [tailOK,Bool.and_eq_true,decide_eq_true_eq,Bool.or_eq_true,decide_eq_true_eq] at h
    by_cases u : v = 1
    · simpa [u,sigmaD,weight] using h.1
    obtain ⟨r,e,w,_,pr,he,hw,ev,rw',more⟩ := extractBlock (show 1 < v by omega)
    have rd : r ∣ v := by rw [ev];exact dvd_mul_of_dvd_left (dvd_pow_self _ (by omega)) _
    have ple : p ≤ r := by
      rcases ok r pr rd with h|h
      · rcases List.mem_cons.mp h with rfl|m
        · exact le_rfl
        exact (ord r m).le
      omega
    rw [ev] at cap ⊢
    refine thinLeft pr ple pp.two_le he hw rw' cap ?_
    intro short
    have out : b*p < 10^21 := lt_of_le_of_lt (Nat.le_mul_of_pos_right _ hw) short
    refine ih g (Nat.mul_pos bp pp.pos) hw short ?_ (h.2.resolve_left out.not_ge)
    intro t pt td
    have tv : t ∣ v := by rw [ev]; exact dvd_mul_of_dvd_right td _
    rcases ok t pt tv with m|m
    · exact .inl ((List.mem_cons.mp m).resolve_left (ne_of_gt (ple.trans_lt (more _ pt td))))
    exact .inr m


lemma walk_sound {ps : List ℕ} {n b x y v k : ℕ} {l a : List ℕ} (good : Good ps)
    (cap : n < 10^21) (np : 0 < n) (bp : 0 < b) (three : 15 ∣ b)
    (hv : 0 < v) (div : b*v ∣ n) (ok : Allowed v ps)
    (big : y*v < x*sigmaD v)
    (eq : b.properDivisors = l.toFinset)
    (prime : ∀ p : ℕ, p.Prime → p ∣ b → p ∈ a)
    (h : walk b x y k l a ps = true) : Goal n := by
  induction ps generalizing b x y v k l a with
  | nil =>
    rw [walk,Bool.or_eq_true] at h
    rcases h with ht|hc
    · exact False.elim (big.not_ge (tail_sound good bp hv ((Nat.le_of_dvd np div).trans_lt cap) ok ht))
    exact checked_ok ((dvd_mul_right b v).trans div) three eq prime hc
  | cons p ps ih =>
    rw [walk,Bool.or_eq_true,Bool.or_eq_true] at h
    rcases h with (ht|hc)|hw
    · exact False.elim (big.not_ge (tail_sound good bp hv ((Nat.le_of_dvd np div).trans_lt cap) ok ht))
    · exact checked_ok ((dvd_mul_right b v).trans div) three eq prime (Bool.and_eq_true _ _ |>.mp hc).2
    rw [Bool.and_eq_true] at hw
    have g : Good ps := ⟨(List.pairwise_cons.mp good.1).2,fun r hr => good.2 r (List.mem_cons_of_mem _ hr)⟩
    have pp := (good.2 p List.mem_cons_self).1
    by_cases d : p ∣ v
    · obtain ⟨e,w,ew,ev⟩ := Nat.exists_eq_pow_mul_and_not_dvd (by omega : v ≠ 0) p pp.ne_one
      have he : 1 ≤ e := by
        by_contra! h
        rw [show e = 0 by omega,pow_zero,one_mul] at ev
        exact ew (ev ▸ d)
      have sp : 0 < w := Nat.pos_of_mul_pos_left (by simpa [←ev] using hv : 0 < p^e*w)
      have cl : b*p*w ∣ n := by
        apply dvd_trans _ div
        rw [ev,mul_assoc]
        exact Nat.mul_dvd_mul_left _ (Nat.mul_dvd_mul_right (dvd_pow_self _ (by omega)) _)
      have big' : y*(p-1)*w < x*p*sigmaD w := by
        apply lt_of_not_ge
        intro low
        apply big.not_ge
        rw [ev]
        exact thinLeft pp le_rfl pp.two_le he sp ew
          (by rw [←ev];exact (Nat.le_of_dvd np div).trans_lt cap) (fun _ => low)
      refine ih g (Nat.mul_pos bp pp.pos) (dvd_mul_of_dvd_left three p) sp cl ?_ big'
        (mulCoinEq eq bp pp) ?_ hw.2
      · intro r pr rd
        have rv : r ∣ v := by rw [ev]; exact dvd_mul_of_dvd_right rd _
        rcases ok r pr rv with m|m
        · exact .inl ((List.mem_cons.mp m).resolve_left (fun e => ew (e ▸ rd)))
        exact .inr m
      · intro r pr rd
        rcases pr.dvd_mul.mp rd with d|d
        · exact List.mem_cons_of_mem _ (prime _ pr d)
        exact List.mem_cons.mpr (.inl ((Nat.prime_dvd_prime_iff_eq pr pp).mp d))
    · refine ih g bp three hv div ?_ big eq prime hw.1
      intro r pr rd
      rcases ok r pr rd with m|m
      · exact .inl ((List.mem_cons.mp m).resolve_left (fun e => d (e ▸ rd)))
      exact .inr m

set_option maxRecDepth 5000 in
lemma tableGood : Good table := by
  unfold Good
  decide +kernel

set_option maxRecDepth 5000 in
lemma tableAllows {v : ℕ} (h : ∀ p : ℕ, p.Prime → p ∣ v → 11 ≤ p) : Allowed v table := by
  have entry : ∀ p : Fin 641, Nat.Prime p.val → 11 ≤ p.val → p.val ∈ table := by decide +kernel
  intro p pp pd
  rcases lt_or_ge p 641 with l|l
  · exact .inl (entry ⟨p,l⟩ pp (h p pp pd))
  exact .inr l



lemma coinEq (xs : List ℕ) (h : ∀ p ∈ xs, Nat.Prime p) :
    0 < xs.prod ∧ xs.prod.properDivisors = (coins xs).toFinset := by
  induction xs with
  | nil => simp [coins]
  | cons p ps ih =>
    have pp := h _ List.mem_cons_self
    obtain ⟨pos,eq⟩ := ih (fun q hq => h q (List.mem_cons_of_mem _ hq))
    rw [List.prod_cons,mul_comm]
    refine ⟨Nat.mul_pos pos pp.pos,?_⟩
    rw [mulCoinEq eq pos pp]
    ext x
    simp [coins]

lemma baseEq (e f : ℕ) :
    (3^e*5^f : ℕ).properDivisors = (coins (base e f)).toFinset := by
  have h : ∀ p ∈ base e f, Nat.Prime p := by
    intro p hp
    simp only [base,List.mem_append,List.mem_replicate] at hp
    rcases hp with ⟨_,rfl⟩|⟨_,rfl⟩ <;> decide
  have eq : (base e f).prod = 3^e*5^f := by simp [base]
  rw [←eq]
  exact (coinEq _ h).2

lemma onlyPrimes {e f : ℕ} (p : ℕ) (hp : p.Prime) (d : p ∣ 3^e*5^f) :
    p ∈ [3,5] := by
  simp only [List.mem_cons,List.not_mem_nil,or_false]
  rcases hp.dvd_mul.mp d with a|a
  · exact .inl ((Nat.prime_dvd_prime_iff_eq hp Nat.prime_three).mp (hp.dvd_of_dvd_pow a))
  · exact .inr ((Nat.prime_dvd_prime_iff_eq hp (by decide : Nat.Prime 5)).mp (hp.dvd_of_dvd_pow a))

lemma layerTop {p w : ℕ} (pp : p.Prime) (nd : ¬p ∣ w) (e m : ℕ) :
    bot p (min e m) m * sigmaD (p^e*w) ≤ top p (min e m) m * p^e * sigmaD w := by
  rcases lt_or_ge e m with h|h
  · rw [min_eq_left h.le,bot,top,if_pos h,if_pos h,
        show sigmaD (p^e*w) = sigmaD (p^e) * sigmaD w from
          ((pp.coprime_iff_not_dvd.mpr nd).pow_left _).sum_divisors_mul,
        powerTotal pp,←mul_assoc,mul_comm (p^e)]
  rw [min_eq_right h,bot,top,if_neg (lt_irrefl _),if_neg (lt_irrefl _)]
  exact eulerLayer pp nd pp.two_le le_rfl

lemma ratio {n e f v : ℕ} (eqn : n = 3^e*5^f*v) (ab : n.Abundant)
    (ev : ¬3 ∣ 5^f*v) (fv : ¬5 ∣ v) :
    den (min e 4) (min f 3) * v < num (min e 4) (min f 3) * sigmaD v := by
  have h3 := layerTop Nat.prime_three ev e 4
  have h5 := layerTop (by decide : Nat.Prime 5) fv f 3
  have h : 2*n < sigmaD n := by
    have big : n < weight n.properDivisors := ab
    have u : sigmaD n = weight n.properDivisors + n :=
      Nat.sum_divisors_eq_sum_properDivisors_add_self
    omega
  have p3 : 0 < bot 3 (min e 4) 4 := by unfold bot;split <;> positivity
  have p5 : 0 < bot 5 (min f 3) 3 := by unfold bot;split <;> positivity
  rw [eqn,mul_assoc] at h
  apply lt_of_mul_lt_mul_left _ (Nat.zero_le (3^e*5^f))
  unfold den num
  calc
    _ = bot 5 (min f 3) 3 * (bot 3 (min e 4) 4 * (2*(3^e*(5^f*v)))) := by ring
    _ < bot 5 (min f 3) 3 * (bot 3 (min e 4) 4 * sigmaD (3^e*(5^f*v))) :=
      Nat.mul_lt_mul_of_pos_left (Nat.mul_lt_mul_of_pos_left h p3) p5
    _ ≤ bot 5 (min f 3) 3 * (top 3 (min e 4) 4 * 3^e * sigmaD (5^f*v)) := Nat.mul_le_mul_left _ h3
    _ = (top 3 (min e 4) 4 * 3^e) * (bot 5 (min f 3) 3 * sigmaD (5^f*v)) := by ring
    _ ≤ (top 3 (min e 4) 4 * 3^e) * (top 5 (min f 3) 3 * 5^f * sigmaD v) := Nat.mul_le_mul_left _ h5
    _ = _ := by ring

end DenseH1.Seed

namespace DenseH1
open Seed in
theorem getSeed {n : ℕ} (cap : n < 10^21) (odd : Odd n) (ab : n.Abundant)
    (dv : 15 ∣ n) (seven : ¬7 ∣ n) :
    ∃ A : ℕ, A ∣ n ∧ 15 ∣ A ∧ 6435 ≤ A ∧ A ≤ 2 * weight A.properDivisors ∧
      Ready A 249 ∧ Residues A := by
  obtain ⟨e,f,v,he,hf,hv,eqn,ev,fv,rough⟩ := baseFactors odd dv seven
  have baseDv : 15 ∣ 3^(min e 4)*5^(min f 3) :=
    Nat.mul_dvd_mul (dvd_pow_self _ (by omega)) (dvd_pow_self _ (by omega))
  have div : 3^(min e 4)*5^(min f 3)*v ∣ n := by
    rw [eqn]
    exact Nat.mul_dvd_mul_right
      (Nat.mul_dvd_mul (pow_dvd_pow 3 (min_le_left e 4)) (pow_dvd_pow 5 (min_le_left f 3))) _
  exact walk_sound tableGood cap ab.pos (by positivity) baseDv hv div (tableAllows rough)
    (ratio eqn ab ev fv) (baseEq _ _) onlyPrimes
    (allSeeds (e:=min e 4) (f:=min f 3) (by omega) (by omega) (by omega) (by omega))

end DenseH1

namespace DenseH1.Near

lemma advance {y t k : ℕ} (s : row y t = true)
    (w : power 1 1 3 row k (y*3) (t*3+1) = true) :
    power 1 1 3 row (k+1) y t = true := by
  have e : row (1*y) (1*t) = true := by simpa using s
  exact Bool.or_eq_true_iff.mpr (Or.inr (Bool.and_eq_true_iff.mpr ⟨e,w⟩))

set_option maxRecDepth 20000 in
set_option maxHeartbeats 50000000 in
private theorem drow1 : row 3 4 = true := by decide +kernel
set_option maxRecDepth 20000 in
set_option maxHeartbeats 50000000 in
private theorem drow2 : row 9 13 = true := by decide +kernel
set_option maxRecDepth 20000 in
set_option maxHeartbeats 50000000 in
private theorem drow3 : row 27 40 = true := by decide +kernel
set_option maxRecDepth 20000 in
set_option maxHeartbeats 50000000 in
private theorem drow4 : row 81 121 = true := by decide +kernel
set_option maxRecDepth 20000 in
set_option maxHeartbeats 50000000 in
private theorem drow5 : row 243 364 = true := by decide +kernel
set_option maxRecDepth 20000 in
set_option maxHeartbeats 50000000 in
private theorem drow6 : row 729 1093 = true := by decide +kernel
set_option maxRecDepth 20000 in
set_option maxHeartbeats 50000000 in
private theorem drow7 : row 2187 3280 = true := by decide +kernel
set_option maxRecDepth 20000 in
set_option maxHeartbeats 50000000 in
private theorem drow8 : row 6561 9841 = true := by decide +kernel
set_option maxRecDepth 20000 in
set_option maxHeartbeats 50000000 in
private theorem drow9 : row 19683 29524 = true := by decide +kernel
set_option maxRecDepth 20000 in
set_option maxHeartbeats 50000000 in
private theorem drow10 : row 59049 88573 = true := by decide +kernel
set_option maxRecDepth 20000 in
set_option maxHeartbeats 50000000 in
private theorem drow11 : row 177147 265720 = true := by decide +kernel
set_option maxRecDepth 20000 in
set_option maxHeartbeats 50000000 in
private theorem drow12 : row 531441 797161 = true := by decide +kernel
set_option maxRecDepth 20000 in
set_option maxHeartbeats 50000000 in
private theorem rest : power 1 1 3 row 13 1594323 2391484 = true := by decide +kernel

lemma computed : verify = true := by
  exact advance (y:=3) (t:=4) (k:=24) drow1 (
    advance (y:=9) (t:=13) (k:=23) drow2 (
    advance (y:=27) (t:=40) (k:=22) drow3 (
    advance (y:=81) (t:=121) (k:=21) drow4 (
    advance (y:=243) (t:=364) (k:=20) drow5 (
    advance (y:=729) (t:=1093) (k:=19) drow6 (
    advance (y:=2187) (t:=3280) (k:=18) drow7 (
    advance (y:=6561) (t:=9841) (k:=17) drow8 (
    advance (y:=19683) (t:=29524) (k:=16) drow9 (
    advance (y:=59049) (t:=88573) (k:=15) drow10 (
    advance (y:=177147) (t:=265720) (k:=14) drow11 (
    advance (y:=531441) (t:=797161) (k:=13) drow12 (
    rest))))))))))))
end DenseH1.Near

open DenseH1
theorem OMA.solution : OMA.R_Erdos470_erdos_470_variants_odd_weird_10_pow_21_R1_H1_R3_H2_R1.H1 := by
  intro n cap odd ab prim three five
  obtain ⟨A,⟨v,eq⟩,dv,lo,hl,rd,res⟩ := getSeed cap odd ab three five
  have v0 := Nat.pos_of_mul_pos_left (show 0 < A*v from eq ▸ ab.pos)
  have af := affordProof (Near.deficit Near.computed)
  have good := Layers.grow cap odd three five ab prim af v A v0 lo dv hl eq.symm rd
    (fun p pp hp _ => res p pp hp)
  have np := Nat.le_of_dvd ab.pos (show A ∣ n from ⟨v,eq⟩)
  exact ⟨lo.trans np,good.reach⟩
