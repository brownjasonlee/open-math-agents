import OMAReductions.R_Erdos470_erdos_470_variants_odd_weird_10_pow_21_R1_H1_R3_H1_R1

/-!
Tiny excess certificate for odd primitive abundant multiples of 3 with
no factor 5 below 10^21. This file handles 3-adic exponent exactly one.
The proof explores prime powers with rigorous abundance bounds, subset
sum masks and integer remainder tests. Subtrees are certified separately
to bound memory. The coverage of their keys and all numerical tests are
verified by Lean.
-/

open Finset
namespace DenseH1
abbrev weight (S : Finset ℕ) := ∑ x ∈ S, x
def Reach (S : Finset ℕ) (L : ℕ) : Prop :=
  ∀ t : ℕ, L ≤ t → t + L ≤ weight S → ∃ T ⊆ S, weight T = t
def Gap (D : Finset ℕ) : Prop := ∀ S : Finset ℕ, ¬ D ⊆ S →
  ∃ x ∈ D, x ∉ S ∧ x ≤ weight S + 10
structure Ready (A : ℕ) (L : ℕ) : Prop where
  reach : Reach A.properDivisors L
  gap : Gap A.properDivisors
def Residues (A : ℕ) := ∀ p : ℕ, p.Prime → p ∣ A → ∀ i : ℕ, i < p →
    ∃ T ⊆ A.properDivisors, (∀ x ∈ T, ¬p ∣ x) ∧ weight T % p = i ∧
      weight T + p*249+249 ≤ weight A.properDivisors

def Afford : Prop := ∀ n A r : ℕ, n < 10^21 → Odd n → 3 ∣ n → ¬5 ∣ n →
    n.Abundant → (∀ d ∈ n.properDivisors, d.Deficient) →
    9009 ≤ A → 3 ∣ A → A ≤ 2 * weight A.properDivisors → A*r = n → 1 < r →
    10*r.minFac + 497 ≤ weight A.properDivisors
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
namespace DenseH1

def slots (A B p : ℕ) : ℕ := min 15 ((A-B)*p/A)

private lemma slotRatio {l x y k : ℕ} (hl : 2 ≤ l)
    (ratio : x*l+y*k ≤ y*l) : x*l^k ≤ y*(l-1)^k := by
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
  apply le_of_mul_le_mul_right _ (by omega : 0 < l)
  have u := Nat.mul_le_mul_right (l^k) ratio
  have w := Nat.mul_le_mul_left y (h k)
  rw [pow_succ] at w
  nlinarith only [u,w]

lemma slots_ok {A B p a w : ℕ} (lt : B < A) (pr : p.Prime) (hw : 0 < w)
    (pw : ¬ p ∣ w) (gt : ∀ r : ℕ, r.Prime → r ∣ w → p < r)
    (ab : A*(p^a*w) < B*sigmaD (p^a*w)) : p^(slots A B p) ≤ w := by
  by_contra! no
  have ratio : B*p+A*(slots A B p) ≤ A*p := by
    have h : A * slots A B p ≤ A * ((A-B)*p/A) :=
      Nat.mul_le_mul_left A (min_le_right _ _)
    have sub : A*p-B*p = (A-B)*p := (Nat.sub_mul A B p).symm
    have x := h.trans (Nat.mul_div_le ((A-B)*p) A)
    have := Nat.mul_le_mul_right p lt.le
    omega
  have approx := slotRatio pr.two_le ratio
  cases e : slots A B p with
  | zero =>
    rw [e,pow_zero] at no
    omega
  | succ k =>
    rw [e] at no approx
    have s := tailRatio k p w pr.two_le hw (fun q h d => (gt q h d).le) no
    have bound := eulerLayer (a:=a) pr pw pr.two_le (le_refl p)
    have le : (p-1)^(k+1)*sigmaD (p^a*w) ≤ p^(k+1)*(p^a*w) := by
      calc
        _ = (p-1)^k*((p-1)*sigmaD (p^a*w)) := by ring
        _ ≤ (p-1)^k*(p*p^a*sigmaD w) := Nat.mul_le_mul_left _ bound
        _ = p*p^a*((p-1)^k*sigmaD w) := by ring
        _ ≤ p*p^a*(p^k*w) := Nat.mul_le_mul_left _ s
        _ = _ := by ring
    apply ab.not_ge
    apply le_of_mul_le_mul_left _ (pow_pos (by have := pr.two_le; omega : 0 < p-1) (k+1))
    calc
      _ = B*((p-1)^(k+1)*sigmaD (p^a*w)) := by ring
      _ ≤ B*(p^(k+1)*(p^a*w)) := Nat.mul_le_mul_left _ le
      _ = B*p^(k+1)*(p^a*w) := by ring
      _ ≤ A*(p-1)^(k+1)*(p^a*w) := Nat.mul_le_mul_right _ approx
      _ = _ := by ring

end DenseH1
namespace DenseH1

/-- Candidate chunks of width 192. Only coverage is used. -/
def roughChunk (j : ℕ) : List ℕ :=
  if j ≤ 31 then
    if j ≤ 15 then
      if j ≤ 7 then
        if j ≤ 3 then
          if j ≤ 1 then
            if j ≤ 0 then
              [7,11,13,17,19,23,29,31,37,41,43,47,53,59,61,67,71,73,79,83,89,97,101,103,107,109,113,127,131,137,139,149,151,157,163,167,173,179,181,191]
            else
              [193,197,199,211,223,227,229,233,239,241,251,257,263,269,271,277,281,283,293,307,311,313,317,331,337,347,349,353,359,367,373,379,383]
          else
            if j ≤ 2 then
              [389,397,401,409,419,421,431,433,439,443,449,457,461,463,467,479,487,491,499,503,509,521,523,541,547,557,563,569,571]
            else
              [577,587,593,599,601,607,613,617,619,631,641,643,647,653,659,661,673,677,683,691,701,709,719,727,733,739,743,751,757,761]
        else
          if j ≤ 5 then
            if j ≤ 4 then
              [769,773,787,797,809,811,821,823,827,829,839,853,857,859,863,877,881,883,887,907,911,919,929,937,941,947,953]
            else
              [967,971,977,983,991,997,1009,1013,1019,1021,1031,1033,1039,1049,1051,1061,1063,1069,1087,1091,1093,1097,1103,1109,1117,1123,1129,1151]
          else
            if j ≤ 6 then
              [1153,1163,1171,1181,1187,1193,1201,1213,1217,1223,1229,1231,1237,1249,1259,1277,1279,1283,1289,1291,1297,1301,1303,1307,1319,1321,1327]
            else
              [1361,1367,1373,1381,1399,1409,1423,1427,1429,1433,1439,1447,1451,1453,1459,1471,1481,1483,1487,1489,1493,1499,1511,1523,1531]
      else
        if j ≤ 11 then
          if j ≤ 9 then
            if j ≤ 8 then
              [1543,1549,1553,1559,1567,1571,1579,1583,1597,1601,1607,1609,1613,1619,1621,1627,1637,1657,1663,1667,1669,1693,1697,1699,1709,1721,1723]
            else
              [1733,1741,1747,1753,1759,1777,1783,1787,1789,1801,1811,1823,1831,1847,1861,1867,1871,1873,1877,1879,1889,1901,1907,1913]
          else
            if j ≤ 10 then
              [1931,1933,1949,1951,1973,1979,1987,1993,1997,1999,2003,2011,2017,2027,2029,2039,2053,2063,2069,2081,2083,2087,2089,2099,2111]
            else
              [2113,2129,2131,2137,2141,2143,2153,2161,2179,2203,2207,2213,2221,2237,2239,2243,2251,2267,2269,2273,2281,2287,2293,2297]
        else
          if j ≤ 13 then
            if j ≤ 12 then
              [2309,2311,2333,2339,2341,2347,2351,2357,2371,2377,2381,2383,2389,2393,2399,2411,2417,2423,2437,2441,2447,2459,2467,2473,2477]
            else
              [2503,2521,2531,2539,2543,2549,2551,2557,2579,2591,2593,2609,2617,2621,2633,2647,2657,2659,2663,2671,2677,2683,2687]
          else
            if j ≤ 14 then
              [2689,2693,2699,2707,2711,2713,2719,2729,2731,2741,2749,2753,2767,2777,2789,2791,2797,2801,2803,2819,2833,2837,2843,2851,2857,2861,2879]
            else
              [2887,2897,2903,2909,2917,2927,2939,2953,2957,2963,2969,2971,2999,3001,3011,3019,3023,3037,3041,3049,3061,3067]
    else
      if j ≤ 23 then
        if j ≤ 19 then
          if j ≤ 17 then
            if j ≤ 16 then
              [3079,3083,3089,3109,3119,3121,3137,3163,3167,3169,3181,3187,3191,3203,3209,3217,3221,3229,3251,3253,3257,3259]
            else
              [3271,3299,3301,3307,3313,3319,3323,3329,3331,3343,3347,3359,3361,3371,3373,3389,3391,3407,3413,3433,3449]
          else
            if j ≤ 18 then
              [3457,3461,3463,3467,3469,3491,3499,3511,3517,3527,3529,3533,3539,3541,3547,3557,3559,3571,3581,3583,3593,3607,3613,3617,3623,3631,3637,3643]
            else
              [3659,3671,3673,3677,3691,3697,3701,3709,3719,3727,3733,3739,3761,3767,3769,3779,3793,3797,3803,3821,3823,3833]
        else
          if j ≤ 21 then
            if j ≤ 20 then
              [3847,3851,3853,3863,3877,3881,3889,3907,3911,3917,3919,3923,3929,3931,3943,3947,3967,3989,4001,4003,4007,4013,4019,4021,4027]
            else
              [4049,4051,4057,4073,4079,4091,4093,4099,4111,4127,4129,4133,4139,4153,4157,4159,4177,4201,4211,4217,4219]
          else
            if j ≤ 22 then
              [4229,4231,4241,4243,4253,4259,4261,4271,4273,4283,4289,4297,4327,4337,4339,4349,4357,4363,4373,4391,4397,4409]
            else
              [4421,4423,4441,4447,4451,4457,4463,4481,4483,4493,4507,4513,4517,4519,4523,4547,4549,4561,4567,4583,4591,4597,4603]
      else
        if j ≤ 27 then
          if j ≤ 25 then
            if j ≤ 24 then
              [4621,4637,4639,4643,4649,4651,4657,4663,4673,4679,4691,4703,4721,4723,4729,4733,4751,4759,4783,4787,4789,4793,4799]
            else
              [4801,4813,4817,4831,4861,4871,4877,4889,4903,4909,4919,4931,4933,4937,4943,4951,4957,4967,4969,4973,4987]
          else
            if j ≤ 26 then
              [4993,4999,5003,5009,5011,5021,5023,5039,5051,5059,5077,5081,5087,5099,5101,5107,5113,5119,5147,5153,5167,5171,5179]
            else
              [5189,5197,5209,5227,5231,5233,5237,5261,5273,5279,5281,5297,5303,5309,5323,5333,5347,5351]
        else
          if j ≤ 29 then
            if j ≤ 28 then
              [5381,5387,5393,5399,5407,5413,5417,5419,5431,5437,5441,5443,5449,5471,5477,5479,5483,5501,5503,5507,5519,5521,5527,5531,5557,5563]
            else
              [5569,5573,5581,5591,5623,5639,5641,5647,5651,5653,5657,5659,5669,5683,5689,5693,5701,5711,5717,5737,5741,5743,5749]
          else
            if j ≤ 30 then
              [5779,5783,5791,5801,5807,5813,5821,5827,5839,5843,5849,5851,5857,5861,5867,5869,5879,5881,5897,5903,5923,5927,5939]
            else
              [5953,5981,5987,6007,6011,6029,6037,6043,6047,6053,6067,6073,6079,6089,6091,6101,6113,6121,6131,6133,6143]
  else
    if j ≤ 47 then
      if j ≤ 39 then
        if j ≤ 35 then
          if j ≤ 33 then
            if j ≤ 32 then
              [6151,6163,6173,6197,6199,6203,6211,6217,6221,6229,6247,6257,6263,6269,6271,6277,6287,6299,6301,6311,6317,6323,6329]
            else
              [6337,6343,6353,6359,6361,6367,6373,6379,6389,6397,6421,6427,6449,6451,6469,6473,6481,6491,6521]
          else
            if j ≤ 34 then
              [6529,6547,6551,6553,6563,6569,6571,6577,6581,6599,6607,6619,6637,6653,6659,6661,6673,6679,6689,6691,6701,6703,6709,6719]
            else
              [6733,6737,6761,6763,6779,6781,6791,6793,6803,6823,6827,6829,6833,6841,6857,6863,6869,6871,6883,6899,6907,6911]
        else
          if j ≤ 37 then
            if j ≤ 36 then
              [6917,6947,6949,6959,6961,6967,6971,6977,6983,6991,6997,7001,7013,7019,7027,7039,7043,7057,7069,7079,7103]
            else
              [7109,7121,7127,7129,7151,7159,7177,7187,7193,7207,7211,7213,7219,7229,7237,7243,7247,7253,7283]
          else
            if j ≤ 38 then
              [7297,7307,7309,7321,7331,7333,7349,7351,7369,7393,7411,7417,7433,7451,7457,7459,7477,7481,7487]
            else
              [7489,7499,7507,7517,7523,7529,7537,7541,7547,7549,7559,7561,7573,7577,7583,7589,7591,7603,7607,7621,7639,7643,7649,7669,7673]
      else
        if j ≤ 43 then
          if j ≤ 41 then
            if j ≤ 40 then
              [7681,7687,7691,7699,7703,7717,7723,7727,7741,7753,7757,7759,7789,7793,7817,7823,7829,7841,7853,7867]
            else
              [7873,7877,7879,7883,7901,7907,7919,7927,7933,7937,7949,7951,7963,7993,8009,8011,8017,8039,8053,8059]
          else
            if j ≤ 42 then
              [8069,8081,8087,8089,8093,8101,8111,8117,8123,8147,8161,8167,8171,8179,8191,8209,8219,8221,8231,8233,8237,8243]
            else
              [8263,8269,8273,8287,8291,8293,8297,8311,8317,8329,8353,8363,8369,8377,8387,8389,8419,8423,8429,8431,8443,8447]
        else
          if j ≤ 45 then
            if j ≤ 44 then
              [8461,8467,8501,8513,8521,8527,8537,8539,8543,8563,8573,8581,8597,8599,8609,8623,8627,8629]
            else
              [8641,8647,8663,8669,8677,8681,8689,8693,8699,8707,8713,8719,8731,8737,8741,8747,8753,8761,8779,8783,8803,8807,8819,8821,8831]
          else
            if j ≤ 46 then
              [8837,8839,8849,8861,8863,8867,8887,8893,8923,8929,8933,8941,8951,8963,8969,8971,8999,9001,9007,9011,9013]
            else
              [9029,9041,9043,9049,9059,9067,9091,9103,9109,9127,9133,9137,9151,9157,9161,9173,9181,9187,9199,9203,9209]
    else
      if j ≤ 55 then
        if j ≤ 51 then
          if j ≤ 49 then
            if j ≤ 48 then
              [9221,9227,9239,9241,9257,9277,9281,9283,9293,9311,9319,9323,9337,9341,9343,9349,9371,9377,9391,9397,9403]
            else
              [9413,9419,9421,9431,9433,9437,9439,9461,9463,9467,9473,9479,9491,9497,9511,9521,9533,9539,9547,9551,9587]
          else
            if j ≤ 50 then
              [9601,9613,9619,9623,9629,9631,9643,9649,9661,9677,9679,9689,9697,9719,9721,9733,9739,9743,9749,9767,9769,9781,9787,9791]
            else
              [9803,9811,9817,9829,9833,9839,9851,9857,9859,9871,9883,9887,9901,9907,9923,9929,9931,9941,9949,9967,9973]
        else
          if j ≤ 53 then
            if j ≤ 52 then
              [10007,10009,10037,10039,10061,10067,10069,10079,10091,10093,10099,10103,10111,10133,10139,10141,10151,10159,10163,10169]
            else
              [10177,10181,10193,10211,10223,10243,10247,10253,10259,10267,10271,10273,10289,10301,10303,10313,10321,10331,10333,10337,10343,10357]
          else
            if j ≤ 54 then
              [10369,10391,10399,10427,10429,10433,10453,10457,10459,10463,10477,10487,10499,10501,10513,10529,10531,10559]
            else
              [10567,10589,10597,10601,10607,10613,10627,10631,10639,10651,10657,10663,10667,10687,10691,10709,10711,10723,10729,10733,10739]
      else
        if j ≤ 59 then
          if j ≤ 57 then
            if j ≤ 56 then
              [10753,10771,10781,10789,10799,10831,10837,10847,10853,10859,10861,10867,10883,10889,10891,10903,10909,10937,10939]
            else
              [10949,10957,10973,10979,10987,10993,11003,11027,11047,11057,11059,11069,11071,11083,11087,11093,11113,11117,11119,11131]
          else
            if j ≤ 58 then
              [11149,11159,11161,11171,11173,11177,11197,11213,11239,11243,11251,11257,11261,11273,11279,11287,11299,11311,11317,11321]
            else
              [11329,11351,11353,11369,11383,11393,11399,11411,11423,11437,11443,11447,11467,11471,11483,11489,11491,11497,11503,11519]
        else
          if j ≤ 61 then
            if j ≤ 60 then
              [11527,11549,11551,11579,11587,11593,11597,11617,11621,11633,11657,11677,11681,11689,11699,11701]
            else
              [11717,11719,11731,11743,11777,11779,11783,11789,11801,11807,11813,11821,11827,11831,11833,11839,11863,11867,11887,11897,11903]
          else
            [11909,11923,11927,11933,11939,11941,11953,11959,11969,11971,11981,11987]

def roughSmall (lo hi : ℕ) (f : ℕ → Bool) : Bool :=
  (List.range' (lo/192) (hi/192+1-lo/192)).all fun j =>
    (roughChunk j).all fun p => decide (p < lo ∨ hi ≤ p) || f p

private def checkRough (j x : ℕ) : Bool :=
  decide (x ≤ 5 ∨ 12000 ≤ x) ||
    [2,3,5,7,11,13,17,19,23,29,31,37,41,43,47,53,59,61,67,71,73,79,83,89,97,101,103,107,109].any
      (fun d => decide (1 < d ∧ d < x ∧ x % d = 0)) || (roughChunk j).contains x

set_option maxHeartbeats 6000000 in
set_option maxRecDepth 4000 in
private lemma roughCoverage :
    (List.range 63).all (fun j => (List.range' (192*j) 192).all (checkRough j)) = true := by
  decide +kernel

private lemma roughMem {r : ℕ} (pr : r.Prime) (lb : 5 < r) (ub : r < 12000) :
    r ∈ roughChunk (r/192) := by
  have covered := List.all_eq_true.mp roughCoverage (r/192) (List.mem_range.mpr (by omega))
  have ok := List.all_eq_true.mp covered r
    (List.mem_range'.mpr ⟨r%192,by omega,by omega⟩)
  simp only [checkRough,Bool.or_eq_true,decide_eq_true_eq,List.any_eq_true,
    List.contains_iff_mem] at ok
  rcases ok with ((h|⟨d,_,hd,le,mod⟩)|hit)
  · omega
  · have := pr.eq_one_or_self_of_dvd d (Nat.dvd_of_mod_eq_zero mod)
    omega
  · exact hit

lemma roughSmall_ok {lo hi r : ℕ} {f : ℕ → Bool} (h : roughSmall lo hi f = true)
    (pr : r.Prime) (lb : 5 < r) (ub : r < 12000) (rl : lo ≤ r) (rh : r < hi) :
    f r = true := by
  have step := List.all_eq_true.mp h (r/192)
    (List.mem_range'.mpr ⟨r/192-lo/192,by omega,by omega⟩)
  have ok := List.all_eq_true.mp step r (roughMem pr lb ub)
  simp only [Bool.or_eq_true,decide_eq_true_eq] at ok
  exact ok.resolve_left (by omega)

/-- At higher primes direct coverage by the residues coprime to 630. -/
private def wheel : List ℕ :=
  [1,11,13,17,19,23,29,31,37,41,43,47,53,59,61,67,71,73,79,83,89,97,101,103,107,109,113,121,127,131,137,139,143,149,151,157,163,167,169,173,179,181,187,191,193,197,199,209,211,221,223,227,229,233,239,241,247,251,253,257,263,269,271,277,281,283,289,293,299,307,311,313,317,319,323,331,337,341,347,349,353,359,361,367,373,377,379,383,389,391,397,401,403,407,409,419,421,431,433,437,439,443,449,451,457,461,463,467,473,479,481,487,491,493,499,503,509,517,521,523,527,529,533,541,547,551,557,559,563,569,571,577,583,587,589,593,599,601,607,611,613,617,619,629]
private def roughWide (lo hi : ℕ) (f : ℕ → Bool) : Bool :=
  (List.range' (lo/630) (hi/630+1-lo/630)).all fun j =>
    wheel.all fun i =>
      let p := j*630+i
      decide (p < lo ∨ hi ≤ p) || f p

def roughAll (lo hi : ℕ) (f : ℕ → Bool) : Bool :=
  if hi ≤ 12000 then roughSmall lo hi f
  else roughSmall lo 12000 f && roughWide (max lo 12000) hi f

set_option maxRecDepth 4000 in
private lemma wheelCoverage :
    (List.range 630).all (fun i => decide (i%2=0 ∨ i%3=0 ∨ i%5=0 ∨ i%7=0) ||
      wheel.contains i) = true := by decide +kernel

private lemma wheelMem {r : ℕ} (pr : r.Prime) (lb : 12000 ≤ r) :
    r%630 ∈ wheel := by
  have h := List.all_eq_true.mp wheelCoverage (r%630)
    (List.mem_range.mpr (Nat.mod_lt _ (by decide)))
  simp only [Bool.or_eq_true,decide_eq_true_eq,List.contains_iff_mem] at h
  refine h.resolve_left ?_
  have nodiv (d : ℕ) (hd : 1 < d) (hs : d ≤ 7) (dv : d ∣ 630) :
      r%630%d ≠ 0 := by
    rw [Nat.mod_mod_of_dvd r dv]
    exact fun u => by
      have := pr.eq_one_or_self_of_dvd d (Nat.dvd_of_mod_eq_zero u)
      omega
  exact not_or.mpr ⟨nodiv 2 (by decide) (by decide) (by decide), not_or.mpr
    ⟨nodiv 3 (by decide) (by decide) (by decide), not_or.mpr
      ⟨nodiv 5 (by decide) (by decide) (by decide), nodiv 7 (by decide) (by decide) (by decide)⟩⟩⟩

lemma roughAll_ok {lo hi r : ℕ} {f : ℕ → Bool} (h : roughAll lo hi f = true)
    (pr : r.Prime) (lb : 5 < r) (_ub : r < 405000) (rl : lo ≤ r) (rh : r < hi) :
    f r = true := by
  unfold roughAll at h
  split at h
  · exact roughSmall_ok h pr lb (by omega) rl rh
  rw [Bool.and_eq_true] at h
  rcases h with ⟨small,wide⟩
  by_cases low : r < 12000
  · exact roughSmall_ok small pr lb low rl low
  have step := List.all_eq_true.mp wide (r/630)
    (List.mem_range'.mpr ⟨r/630-(max lo 12000)/630,by omega,by omega⟩)
  have ok := List.all_eq_true.mp step _ (wheelMem pr (by omega))
  have eq : r/630*630+r%630 = r := by omega
  simp only [eq,Bool.or_eq_true,decide_eq_true_eq] at ok
  exact ok.resolve_left (by omega)

end DenseH1
open Finset
namespace DenseH1

def pushH (x w : ℕ) : ℕ :=
  if x < 249 then (w ||| (w <<< x)) &&& (2^249-1) else w

def powersH (e : ℕ) : List ℕ :=
  (([0,1,2,3,4,5] : List ℕ).filter (fun i => decide (i ≤ e))).map (3^·)

def initialH (e : ℕ) : ℕ := (powersH e).foldr pushH 1

def addH (e p w : ℕ) : ℕ :=
  if 249 ≤ p then w
  else
    let t := pushH (3*p) (pushH p w)
    if 2 ≤ e then pushH (9*p) t else t

private def coinsH (e p : ℕ) : List ℕ :=
  if 2 ≤ e then [9*p,3*p,p] else [3*p,p]

private lemma foldH (e p w : ℕ) :
    addH e p w = (coinsH e p).foldr pushH w := by
  by_cases low : 249 ≤ p
  · have p3 : ¬ 3*p < 249 := by omega
    have p9 : ¬ 9*p < 249 := by omega
    simp only [addH,if_pos low,coinsH]
    split <;> simp [pushH,p3,p9,not_lt.mpr low]
  simp only [addH,if_neg low,coinsH]
  split <;> simp_all


private lemma flatH (e : ℕ) (xs : List ℕ) :
    xs.foldr (addH e) (initialH e) =
      (xs.flatMap (coinsH e) ++ powersH e).foldr pushH 1 := by
  induction xs with
  | nil => simp [initialH]
  | cons p l ih =>
    rw [List.flatMap_cons,List.append_assoc,List.foldr_append,List.foldr_cons,foldH,ih]

private lemma packed_hit {l : List ℕ} {n E : ℕ} (ln : 248 < n) (nd : l.Nodup)
    (dv : ∀ d ∈ l, d ∣ n) (hit : (l.foldr pushH 1).testBit E = true) :
    ∃ T ⊆ n.properDivisors, T ⊆ l.toFinset ∧ weight T = E := by
  induction l generalizing E with
  | nil =>
    cases E with
    | zero => exact ⟨∅,empty_subset _,empty_subset _,by simp [weight]⟩
    | succ E => simp [Nat.testBit_succ] at hit
  | cons x l ih =>
    obtain ⟨xn,hd⟩ := List.nodup_cons.mp nd
    have tail := fun {E : ℕ} => @ih E hd (fun d h => dv d (List.mem_cons_of_mem _ h))
    have old (h : (l.foldr pushH 1).testBit E = true) :
        ∃ T ⊆ n.properDivisors, T ⊆ (x::l).toFinset ∧ weight T = E := by
      obtain ⟨t,ht,sub,w⟩ := tail h
      exact ⟨t,ht,by rw [List.toFinset_cons];exact sub.trans (subset_insert _ _),w⟩
    rw [List.foldr_cons,pushH] at hit
    split at hit
    · rename_i lt
      rw [Nat.testBit_and,Bool.and_eq_true,Nat.testBit_or,Bool.or_eq_true,
          Nat.testBit_shiftLeft,Bool.and_eq_true,decide_eq_true_eq] at hit
      rcases hit.1 with h|⟨le,h⟩
      · exact old h
      obtain ⟨t,ht,sub,w⟩ := tail h
      have out : x ∉ t := fun hx => xn (List.mem_toFinset.mp (sub hx))
      refine ⟨insert x t,insert_subset (Nat.mem_properDivisors.mpr
        ⟨dv _ List.mem_cons_self,by omega⟩) ht,?_,?_⟩
      · rw [List.toFinset_cons]; exact insert_subset_insert _ sub
      · rw [weight,sum_insert out]
        unfold weight at w
        omega
    exact old hit

private lemma hasPowerH {e d : ℕ} (h : d ∈ powersH e) : ∃ a ≤ e, d = 3^a := by
  simp only [powersH, List.mem_map,List.mem_filter,decide_eq_true_eq] at h
  obtain ⟨a,⟨_,ha⟩,rfl⟩ := h
  exact ⟨a,ha,rfl⟩

private lemma hasCoinH {e p d : ℕ} (he : 1 ≤ e) (h : d ∈ coinsH e p) :
    ∃ a ≤ e, d = 3^a * p := by
  rw [coinsH] at h
  split at h
  · simp only [List.mem_cons,List.not_mem_nil,or_false] at h
    rcases h with rfl|rfl|rfl
    · exact ⟨2,by omega,rfl⟩
    · exact ⟨1,he,rfl⟩
    · exact ⟨0,Nat.zero_le _,by simp⟩
  · simp only [List.mem_cons,List.not_mem_nil,or_false] at h
    rcases h with rfl|rfl
    · exact ⟨1,he,rfl⟩
    · exact ⟨0,Nat.zero_le _,by simp⟩


private lemma primeNo3H {p : ℕ} (pr : p.Prime) (lo : 7 ≤ p) (a : ℕ) :
    ¬ p ∣ 3^a := fun d => Nat.not_dvd_of_pos_of_lt (by decide) (by omega : 3 < p)
      (pr.dvd_of_dvd_pow d)

private lemma uniqueH {xs : List ℕ} {e : ℕ} (he : 1 ≤ e) (nd : xs.Nodup)
    (val : ∀ p ∈ xs, p.Prime ∧ 7 ≤ p) :
    (xs.flatMap (coinsH e) ++ powersH e).Nodup := by
  induction xs with
  | nil =>
    simp only [List.flatMap_nil,List.nil_append,powersH]
    apply List.Nodup.map
    · exact (pow_right_strictMono₀ (by decide : (1 : ℕ) < 3)).injective
    exact (show ([0,1,2,3,4,5] : List ℕ).Nodup by decide).filter _
  | cons p l ih =>
    obtain ⟨pp,pl⟩ := val p List.mem_cons_self
    obtain ⟨pm,nl⟩ := List.nodup_cons.mp nd
    have later : ∀ q ∈ l, q.Prime ∧ 7 ≤ q := fun q h => val q (List.mem_cons_of_mem _ h)
    have unique : (coinsH e p).Nodup := by rw [coinsH];split <;> simp <;> omega
    rw [List.flatMap_cons,List.append_assoc]
    refine unique.append (ih nl later) (List.disjoint_left.mpr ?_)
    intro d hp h
    obtain ⟨a,_,rfl⟩ := hasCoinH he hp
    have pd := dvd_mul_left p (3^a)
    rcases List.mem_append.mp h with h|h
    · obtain ⟨q,hq,h⟩ := List.mem_flatMap.mp h
      obtain ⟨b,_,eq⟩ := hasCoinH he h
      rw [eq] at pd
      have pq := (pp.dvd_mul.mp pd).resolve_left (primeNo3H pp pl _)
      exact pm (((Nat.prime_dvd_prime_iff_eq pp (later q hq).1).mp pq).symm ▸ hq)
    · obtain ⟨b,_,eq⟩ := hasPowerH h
      exact primeNo3H pp pl b (eq ▸ pd)

lemma missH {n E e : ℕ} (ln : 248 < n) (he : 1 ≤ e) (de : 3^e ∣ n)
    (xs : List ℕ) (nd : xs.Nodup) (val : ∀ p ∈ xs, p.Prime ∧ 7 ≤ p ∧ p ∣ n)
    (ne : ¬ ∃ T ⊆ n.properDivisors, weight T = E) :
    (xs.foldr (addH e) (initialH e)).testBit E = false := by
  rw [flatH]
  apply Bool.eq_false_iff.mpr
  intro hit
  have nd' := uniqueH he nd (fun p m => ⟨(val p m).1,(val p m).2.1⟩)
  have dv : ∀ d ∈ xs.flatMap (coinsH e) ++ powersH e, d ∣ n := by
    intro d h
    rcases List.mem_append.mp h with h|h
    · obtain ⟨p,hp,h⟩ := List.mem_flatMap.mp h
      obtain ⟨a,ha,rfl⟩ := hasCoinH he h
      obtain ⟨pp,pl,pd⟩ := val p hp
      exact (pp.coprime_iff_not_dvd.mpr (primeNo3H pp pl a)).symm.mul_dvd_of_dvd_of_dvd
        ((pow_dvd_pow 3 ha).trans de) pd
    obtain ⟨a,ha,rfl⟩ := hasPowerH h
    exact (pow_dvd_pow 3 ha).trans de
  obtain ⟨s,sub,_,w⟩ := packed_hit ln nd' dv hit
  exact ne ⟨s,sub,w⟩

end DenseH1

open Finset
namespace DenseH1

structure TinyStage (A B l v d : ℕ) : Prop where
  ha : 0 < A
  hb : 0 < B
  hv : 0 < v
  hl : 5 ≤ l
  hd : 0 < d ∧ d ≤ 248
  cap : A*v < 2*10^21
  eq : A*v + d = B * sigmaD v
  rough : ∀ p : ℕ, p.Prime → p ∣ v → l < p
  prim : ∀ t : ℕ, 0 < t → t ∣ v → t < v → B * sigmaD t < A*t

lemma TinyStage.next {A B l v d} (st : TinyStage A B l v d)
    {a p w : ℕ} (pp : p.Prime) (pl : l < p) (hw : 0 < w)
    (ve : v = p^a*w) (pw : ∀ r : ℕ, r.Prime → r ∣ w → p < r) :
    TinyStage (A*p^a) (B*sigmaD (p^a)) p w d := by
  have pos := st.ha
  have posb := st.hb
  have pp' := pp.pos
  have hs : 0 < sigmaD (p^a) := by
    unfold sigmaD weight
    rw [Nat.sum_divisors_prime_pow pp]
    exact sum_pos (fun x _ => by positivity) (nonempty_range_iff.mpr (by omega))
  have h := st.hl
  have cp : (p^a).Coprime w :=
    (pp.coprime_iff_not_dvd.mpr (fun e => (pw p pp e).false)).pow_left a
  refine ⟨by positivity,by positivity,hw,by omega,st.hd,?_,?_,pw,?_⟩
  · rw [mul_assoc,← ve]; exact st.cap
  · rw [mul_assoc,← ve,st.eq,ve,show sigmaD (p^a*w) = sigmaD (p^a)*sigmaD w from cp.sum_divisors_mul,mul_assoc]
  · intro t ht tv tw
    have access : p^a*t ∣ v := by rw [ve]; exact Nat.mul_dvd_mul_left _ tv
    have small : p^a*t < v := by rw [ve]; exact Nat.mul_lt_mul_of_pos_left tw (by positivity)
    have e := st.prim (p^a*t) (by positivity) access small
    have g : sigmaD (p^a*t) = sigmaD (p^a)*sigmaD t :=
      (cp.of_dvd_right tv).sum_divisors_mul
    rw [g, ← mul_assoc, ← mul_assoc] at e
    exact e

lemma TinyStage.prime_lower {A B l v d} (st : TinyStage A B l v d)
    (hv : 1 < v) (np : ¬v.Prime) : B/(A-B)+1 ≤ v.minFac := by
  let p := v.minFac
  have pp : p.Prime := Nat.minFac_prime (by omega)
  have pv := Nat.minFac_dvd v
  have pl : p < v := by
    refine lt_of_le_of_ne (Nat.le_of_dvd st.hv pv) ?_
    exact fun e => np (e ▸ pp)
  have e := st.prim p pp.pos pv pl
  have f : sigmaD p = p+1 := pp.sum_divisors
  rw [f,mul_add,mul_one] at e
  have s : B < A := by
    by_contra! hh
    have := Nat.mul_le_mul_right p hh
    omega
  exact (Nat.div_lt_iff_lt_mul (by omega : 0 < A-B)).mpr (by
    rw [mul_comm,Nat.sub_mul]
    change B < A*p-B*p
    omega)

lemma TinyStage.cap' {A B l v d} (st : TinyStage A B l v d) :
    v ≤ (2*10^21-1)/A := by
  refine (Nat.le_div_iff_mul_le st.ha).mpr ?_
  rw [mul_comm]
  have h := st.cap
  omega

lemma TinyStage.dvd {A B l v d} (st : TinyStage A B l v d) : Nat.gcd A B ∣ d := by
  have hd : Nat.gcd A B ∣ d := by
    apply (Nat.dvd_add_iff_right (dvd_mul_of_dvd_left (Nat.gcd_dvd_left A B) v)).mpr
    rw [st.eq]
    exact dvd_mul_of_dvd_left (Nat.gcd_dvd_right _ _) _
  exact hd
lemma TinyStage.cut {A B l v d L k : ℕ} (h : TinyStage A B l v d) (_hv : 1 < v) (hn : ¬v.Prime)
    (hl : 2 ≤ L) (hc : A*L^2 ≥ 2*10^21 ∨
      (A*L^(k+1) ≥ 2*10^21 ∧ A*(L-1)^k ≥ B*L^k)) : v.minFac < L := by
  by_contra! t
  have c := h.cap
  rcases hc with hx | ⟨hx,hy⟩
  · exact c.not_ge (hx.trans (Nat.mul_le_mul_left _ ((Nat.pow_le_pow_left t 2).trans
      (Nat.minFac_sq_le_self h.hv hn))))
  have vs : v < L^(k+1) := by
    by_contra! bad
    exact c.not_ge (hx.trans (Nat.mul_le_mul_left _ bad))
  have b := tailRatio k L v hl h.hv (Nat.le_minFac.mp (Or.inr t)) vs
  have e : A*v < B*sigmaD v := by
    have a := h.eq
    have f := h.hd
    omega
  have pos : 0 < (L-1)^k := pow_pos (by omega) _
  apply (Nat.mul_lt_mul_of_pos_right e pos).not_ge
  calc
    _ = B*((L-1)^k*sigmaD v) := by ring
    _ ≤ B*(L^k*v) := Nat.mul_le_mul_left _ b
    _ = B*L^k*v := by ring
    _ ≤ A*(L-1)^k*v := Nat.mul_le_mul_right _ hy
    _ = _ := by ring

def headroom (A B p : ℕ) : ℕ := if p ≤ B/(A-B)+1 then 1 else p+1

lemma TinyStage.headroom {A B l v d p a w : ℕ} (st : TinyStage A B l v d)
    (lt : B < A) (pr : p.Prime) (hw : 0 < w)
    (eq : v = p^a*w) (gt : ∀ r : ℕ, r.Prime → r ∣ w → p < r) :
    headroom A B p ≤ w := by
  unfold DenseH1.headroom
  split
  · exact hw
  rename_i notlow
  by_cases one : w=1
  · have e := st.eq
    rw [eq, one, mul_one] at e
    have g : (p-1)*sigmaD (p^a)+1 = p*p^a := by
      unfold sigmaD weight
      rw [Nat.sum_divisors_prime_pow pr,mul_comm,mul_comm p,←pow_succ]
      have f := geom_sum_mul_add (p-1) (a+1)
      rw [Nat.sub_add_cancel pr.one_le] at f
      exact f
    have gt : B < (p-1)*(A-B) :=
      (Nat.div_lt_iff_lt_mul (by omega : 0 < A-B)).mp (by omega)
    have le : B*p ≤ (p-1)*A := by
      rw [Nat.mul_sub] at gt
      have u : (p-1)*B + B = B*p := by
        rw [mul_comm,Nat.mul_sub,mul_one,Nat.sub_add_cancel (Nat.le_mul_of_pos_right _ pr.pos)]
      omega
    have bd := Nat.mul_le_mul_right (p^a) le
    have lhs : B*p*p^a = (p-1)*(B*sigmaD (p^a))+B := by
      rw [mul_assoc,←g,mul_add,mul_one]
      ring
    have rhs : (p-1)*A*p^a ≤ (p-1)*(B*sigmaD (p^a)) := by
      rw [mul_assoc,←e]
      exact Nat.mul_le_mul_left _ (by omega)
    have := st.hb
    omega
  exact gt w.minFac (Nat.minFac_prime one) (Nat.minFac_dvd _)
    |>.trans_le (Nat.le_of_dvd hw (Nat.minFac_dvd _))
end DenseH1
namespace DenseH1

def multiplesBits (g : ℕ) : ℕ :=
  if 248 < g then 0 else (2^(g*(248/g+1))-1)/(2^g-1)-1

def possibleBits (A B bits : ℕ) : ℕ :=
  let m := multiplesBits (Nat.gcd A B)
  m ^^^ (m &&& bits)

set_option maxRecDepth 5000 in
set_option maxHeartbeats 2000000 in
private lemma multiples_check :
    (List.range' 1 248).all (fun g => (List.range' 1 (248/g)).all (fun i =>
       (multiplesBits g).testBit (g*i))) = true := by decide +kernel

lemma TinyStage.bit {A B l v d bits : ℕ} (h : TinyStage A B l v d)
    (miss : bits.testBit d = false) : (possibleBits A B bits).testBit d = true := by
  have h₁ := h.hd
  have hp : 0 < Nat.gcd A B := Nat.gcd_pos_of_pos_left _ h.ha
  have hg : Nat.gcd A B ≤ d := Nat.le_of_dvd h₁.1 h.dvd
  have good : (multiplesBits (Nat.gcd A B)).testBit d = true := by
    have cert := List.all_eq_true.mp multiples_check (Nat.gcd A B)
      (List.mem_range'.mpr ⟨Nat.gcd A B-1,by omega,by omega⟩)
    obtain ⟨i,e⟩ := h.dvd
    have hi : 0 < i := Nat.pos_of_mul_pos_left (by omega : 0 < Nat.gcd A B * i)
    have hu : i ≤ 248 / Nat.gcd A B :=
      (Nat.le_div_iff_mul_le hp).mpr (by rw [mul_comm,← e];exact h₁.2)
    rw [e]
    exact List.all_eq_true.mp cert i (List.mem_range'.mpr ⟨i-1,by omega,by omega⟩)
  simp only [possibleBits,Nat.testBit_xor,Nat.testBit_and,good,miss]
  rfl

lemma capBit {d w : ℕ} (h : w.testBit d = true) : d ≤ w.log2 := by
  by_contra! he
  have lo : w < 2^d := lt_of_lt_of_le Nat.lt_log2_self
    (Nat.pow_le_pow_right (by decide : 0 < 2) he)
  exact Bool.false_ne_true ((Nat.testBit_lt_two_pow lo).symm.trans h)
end DenseH1
namespace DenseH1

def guardP (A B p : ℕ) : ℕ := max (headroom A B p) (p^(slots A B p))

def powChain (A B p G : ℕ) (f : ℕ → ℕ → Bool) : ℕ → ℕ → ℕ → Bool
  | 0,_,_ => false
  | k+1,y,t =>
      decide (2*10^21 ≤ A*y*G) ||
      (f (A*y) (B*t) && powChain A B p G f k (y*p) (t*p+1))

def powRun (A B p : ℕ) (f : ℕ → ℕ → Bool) : Bool :=
  powChain A B p (guardP A B p) f 32 p (p+1)

def tryLow (A B l : ℕ) : ℕ := max (l+1) (B/(A-B)+1)

def tryCut (A B l k : ℕ) : ℕ := max (l+1) ((k*A+(A-B)-1)/(A-B))

def tryK (A B l : ℕ) : ℕ :=
  ([2,3,4,5,6,7,8,9,10,11,12,13,14,15,16,17].find? (fun k =>
    decide (2*10^21 ≤ A*(tryCut A B l k)^(k+1)))).getD 17

def cutGood (A B L k : ℕ) : Bool :=
  decide (2 ≤ L ∧ L ≤ 405000 ∧ (A*L^2 ≥ 2*10^21 ∨
    (A*L^(k+1) ≥ 2*10^21 ∧ A*(L-1)^k ≥ B*L^k)))

noncomputable def zFast (B V E num : ℕ) : ℕ → ℕ → ℕ → ℕ → ℕ :=
  Nat.rec (motive := fun _ => ℕ → ℕ → ℕ → ℕ → ℕ)
    (fun _ _ _ _ => 0)
    (fun _ f x y z w =>
      let r := y%x
      let j := w+y/x*z
      bif (x*V+E*z).blt B then z else
        bif r.beq 0 then 0 else f (x%r) r (z+x/r*j) j) num

noncomputable def tryClear (A B E : ℕ) : Bool :=
  let V := (2*10^21-1)/A
  let z := zFast B V E 14 (A%B) B 1 0
  decide (0 < z ∧ (A*z % B)*V+E*z < B)

def primeGone (A B l bits : ℕ) : Bool :=
  decide (248 < B % (A-B)) || (List.range' 1 248).all (fun d =>
    ! bits.testBit d || decide (B % (A-B) ≠ d % (A-B) ∨
      (B-d)/(A-B) ≤ l ∨ (2*10^21-1)/A < (B-d)/(A-B)))

def capStep (j b w : ℕ) : ℕ :=
  bif (2^(j+b) : ℕ).ble w then j+b else j

def candidateCap (w : ℕ) : ℕ :=
  bif ((64 : ℕ).ble w && w.ble 127) then 6 else
  bif ((262144 : ℕ).ble w && w.ble 524287) then 18 else
  let a := capStep 0 128 w
  let b := capStep a 64 w
  let c := capStep b 32 w
  let d := capStep c 16 w
  let e := capStep d 8 w
  let f := capStep e 4 w
  let g := capStep f 2 w
  capStep g 1 w

noncomputable def screenH (A B l bits : ℕ) : Bool :=
  let ps := possibleBits A B bits
  if A ≤ B then !ps.testBit (B-A) else
    primeGone A B l ps && (decide (2*10^21 ≤ A*(tryLow A B l)^2) ||
      (ps == 0 || (decide (ps < 2^(candidateCap ps+1)) && tryClear A B (candidateCap ps))))
end DenseH1
namespace DenseH1
abbrev TinyKey := ℕ × ℕ × ℕ × ℕ × ℕ

structure TinyPlan where
  rows : ℕ → List TinyKey
  flags : ℕ → ℕ

def delegated (pl : TinyPlan) (k e A B l w : ℕ) : Bool :=
  (pl.flags k).testBit (A%509) && (pl.rows k).contains (e,A,B,l,w)

def descend (A B l w : ℕ) (f : ℕ → ℕ → ℕ → Bool) : Bool :=
  let low := tryLow A B l
  let k := tryK A B l
  let high := tryCut A B l k
  decide (B < A) && primeGone A B l (possibleBits A B w) && cutGood A B high k &&
    (decide (high ≤ low) || roughAll low high (fun p =>
       decide (2*10^21 ≤ A*p*p) || powRun A B p (fun a b => f a b p)))

noncomputable def walkH (pl : TinyPlan) (e : ℕ) : ℕ → ℕ → ℕ → ℕ → ℕ → Bool
  | 0,A,B,l,w => screenH A B l w
  | n+1,A,B,l,w =>
    screenH A B l w ||
      (delegated pl n e A B l w || descend A B l w
        (fun a b p => walkH pl e n a b p (addH e p w)))

noncomputable def leafH (pl : TinyPlan) (n : ℕ) (t : TinyKey) : Bool :=
  let e := t.1
  let w := t.2.2.2.2
  descend t.2.1 t.2.2.1 t.2.2.2.1 w
    (fun a b p => walkH pl e n a b p (addH e p w))

def completeH (pl : TinyPlan) : Prop :=
  ∀ k : ℕ, k ≤ 8 → (pl.rows k).all (leafH pl k) = true

noncomputable def trunkH (pl : TinyPlan) (e : ℕ) : Bool :=
  walkH pl e 9 (2*3^e) ((3^(e+1)-1)/2) 5 (initialH e)

end DenseH1
open Finset
namespace DenseH1

private lemma powChain_ok {A B p a G : ℕ} {f : ℕ → ℕ → Bool}
    (hp : p.Prime) (cap : A*p^a*G < 2*10^21) (k i : ℕ) (hi : i ≤ a)
    (ok : powChain A B p G f k (p^i) (sigmaD (p^i)) = true) :
    f (A*p^a) (B*sigmaD (p^a)) = true := by
  induction k generalizing i with
  | zero => simp [powChain] at ok
  | succ k ih =>
    rw [powChain] at ok
    have ll : A*p^i*G < 2*10^21 :=
      lt_of_le_of_lt (Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ (Nat.pow_le_pow_right hp.pos hi))) cap
    have w := Bool.and_eq_true_iff.mp ((Bool.or_eq_true_iff.mp ok).resolve_left
      (fun e => ll.not_ge (of_decide_eq_true e)))
    rcases hi.eq_or_lt with e|e
    · subst i; exact w.1
    refine ih (i+1) e ?_
    have g : sigmaD (p^(i+1)) = sigmaD (p^i)*p+1 := by
      unfold sigmaD weight
      rw [Nat.sum_divisors_prime_pow hp, Nat.sum_divisors_prime_pow hp, geom_sum_succ]
      ring
    rw [g, pow_succ]
    exact w.2

lemma powRun_ok {A B p a : ℕ} {f : ℕ → ℕ → Bool}
    (hp : p.Prime) (ha : 1 ≤ a) (cap : A*p^a*guardP A B p < 2*10^21)
    (ok : powRun A B p f = true) : f (A*p^a) (B*sigmaD (p^a)) = true := by
  refine powChain_ok hp cap 32 1 ha ?_
  rw [pow_one,show sigmaD p = p+1 from hp.sum_divisors]
  exact ok

private lemma TinyStage.clearBad {A B l v d E : ℕ} (h : TinyStage A B l v d)
    (ed : d ≤ E) (ok : tryClear A B E = true) : False := by
  let V := (2*10^21-1)/A
  let z := zFast B V E 14 (A%B) B 1 0
  have a : 0 < z ∧ (A*z % B)*V + E*z < B := of_decide_eq_true ok
  have b : B ∣ (A*z % B)*v + d*z := by
    apply (((Nat.mod_modEq (A*z) B).mul_right v).add_right
      (d*z)).dvd_iff (dvd_refl _) |>.mpr
    rw [mul_right_comm A z v, ← add_mul, h.eq, mul_assoc B]
    exact dvd_mul_right _ _
  have hd := h.hd
  have low := Nat.le_of_dvd (Nat.add_pos_right _ (Nat.mul_pos (by omega : 0 < d) a.1)) b
  exact a.2.not_ge (low.trans (Nat.add_le_add (Nat.mul_le_mul_left _ h.cap')
    (Nat.mul_le_mul_right _ (by omega))))

lemma TinyStage.composite {A B l v d bits : ℕ} (h : TinyStage A B l v d)
    (lt : B < A) (miss : bits.testBit d = false)
    (pg : primeGone A B l (possibleBits A B bits) = true) :
    1 < v ∧ ¬v.Prime := by
  constructor
  · have hv := h.hv
    by_contra! hh
    have he := h.eq
    rw [show v = 1 by omega,show sigmaD 1 = 1 by simp [sigmaD,weight],mul_one,mul_one] at he
    omega
  intro vp
  have e := h.eq
  rw [show sigmaD v = v+1 from vp.sum_divisors,mul_add,mul_one] at e
  have f : B-d = (A-B)*v := by rw [Nat.sub_mul]; omega
  have r : B%(A-B) = d%(A-B) := by
    have eq : (A-B)*v + d = B := by rw [Nat.sub_mul]; have := Nat.mul_le_mul_right v lt.le; omega
    conv_lhs => lhs; rw [← eq]
    simp
  have g := h.hd
  rcases Bool.or_eq_true_iff.mp pg with a|a
  · have u := of_decide_eq_true a
    have q := Nat.mod_le d (A-B)
    omega
  have ok := List.all_eq_true.mp a d (List.mem_range'.mpr ⟨d-1,by omega,by omega⟩)
  have dv : (B-d)/(A-B) = v := by rw [f, Nat.mul_div_cancel_left _ (by omega : 0 < A-B)]
  simp only [h.bit miss,r,dv,Bool.not_true,Bool.false_or,decide_eq_true_eq] at ok
  have cap := h.cap'
  have lo := h.rough v vp (dvd_refl _)
  omega

lemma TinyStage.lo_bound {A B l v d : ℕ} (h : TinyStage A B l v d)
    (hv : 1 < v) (np : ¬v.Prime) : tryLow A B l ≤ v.minFac :=
  max_le (h.rough _ (Nat.minFac_prime (by omega)) (Nat.minFac_dvd v))
    (h.prime_lower hv np)

lemma TinyStage.screen_bad {A B l v d bits : ℕ} (h : TinyStage A B l v d)
    (miss : bits.testBit d = false) (ok : screenH A B l bits = true) : False := by
  unfold screenH at ok
  dsimp only at ok
  split at ok
  · have eqv : v = 1 := by
      have hv := h.hv
      by_contra! hh
      have q := h.prim 1 (by decide) (one_dvd _) (by omega)
      rw [show sigmaD 1 = 1 by simp [sigmaD,weight],mul_one,mul_one] at q
      omega
    have q := h.eq
    rw [eqv,show sigmaD 1 = 1 by simp [sigmaD,weight],mul_one,mul_one] at q
    rw [show B-A = d by omega,h.bit miss] at ok
    contradiction
  obtain ⟨pg,b⟩ := Bool.and_eq_true_iff.mp ok
  obtain ⟨hv,np⟩ := h.composite (by omega) miss pg
  rcases Bool.or_eq_true_iff.mp b with b|b
  · have cap := Nat.mul_le_mul_left A ((Nat.pow_le_pow_left (h.lo_bound hv np) 2).trans
      (Nat.minFac_sq_le_self h.hv np))
    exact h.cap.not_ge ((of_decide_eq_true b).trans cap)
  rcases Bool.or_eq_true_iff.mp b with b|b
  · have live := h.bit miss
    rw [eq_of_beq b] at live
    simp at live
  obtain ⟨mlo,clear⟩ := Bool.and_eq_true_iff.mp b
  refine h.clearBad ?_ clear
  by_contra! high
  have bad := Nat.testBit_lt_two_pow ((of_decide_eq_true mlo).trans_le
    (Nat.pow_le_pow_right (by decide : 0 < 2) high))
  exact Bool.false_ne_true (bad.symm.trans (h.bit miss))
end DenseH1
namespace DenseH1

private structure SupportH1 (n l : ℕ) (xs : List ℕ) : Prop where
  uniq : xs.Nodup
  valid : ∀ p ∈ xs, p.Prime ∧ 7 ≤ p ∧ p ∣ n ∧ p ≤ l

private lemma SupportH1.push {n l : ℕ} {xs : List ℕ} (c : SupportH1 n l xs)
    {r : ℕ} (pr : r.Prime) (dv : r ∣ n) (ll : 5 ≤ l) (lt : l < r) :
    SupportH1 n r (r::xs) := by
  have lo : 7 ≤ r := by
    have g : r ≠ 6 := by intro e;exact (by decide : ¬ Nat.Prime 6) (e ▸ pr)
    omega
  refine ⟨List.nodup_cons.mpr ⟨?_,c.uniq⟩,?_⟩
  · intro hr
    exact lt.not_ge (c.valid r hr).2.2.2
  · intro p hp
    rcases List.mem_cons.mp hp with h|h
    · subst p; exact ⟨pr,lo,dv,le_rfl⟩
    · obtain ⟨pa,pb,pc,pd⟩ := c.valid p h
      exact ⟨pa,pb,pc,pd.trans lt.le⟩

private lemma walk_bad {pl : TinyPlan} (cert : completeH pl) (k : ℕ) (bk : k ≤ 9)
    {n E e : ℕ} (ln : 248 < n) (he : 1 ≤ e) (de : 3^e ∣ n)
    (nohit : ¬ ∃ T ⊆ n.properDivisors, weight T = E)
    {A B l v : ℕ} (h : TinyStage A B l v E) (dv : v ∣ n)
    {xs : List ℕ} (c : SupportH1 n l xs)
    (ok : walkH pl e k A B l (xs.foldr (addH e) (initialH e)) = true) : False := by
  induction k generalizing A B l v xs with
  | zero =>
    rw [walkH] at ok
    apply h.screen_bad _ ok
    exact missH ln he de xs c.uniq (fun p hp => by obtain ⟨a,b,d,_⟩ := c.valid p hp;exact ⟨a,b,d⟩) nohit
  | succ k ih =>
    rw [walkH] at ok
    let w := xs.foldr (addH e) (initialH e)
    have miss : w.testBit E = false :=
      missH ln he de xs c.uniq (fun p hp => by obtain ⟨a,b,d,_⟩ := c.valid p hp;exact ⟨a,b,d⟩) nohit
    have rem := (Bool.or_eq_true_iff.mp ok).resolve_left (h.screen_bad miss)
    have nx : descend A B l w (fun a b p => walkH pl e k a b p (addH e p w)) = true := by
      rcases Bool.or_eq_true_iff.mp rem with listed|direct
      · exact List.all_eq_true.mp (cert k (by omega)) (e,A,B,l,w)
          (List.contains_iff_mem.mp (Bool.and_eq_true_iff.mp listed).2)
      · exact direct
    unfold descend at nx
    obtain ⟨both,rg⟩ := Bool.and_eq_true_iff.mp nx
    obtain ⟨conds,cast⟩ := Bool.and_eq_true_iff.mp both
    obtain ⟨lt,pg⟩ := Bool.and_eq_true_iff.mp conds
    have lt' : B < A := of_decide_eq_true lt
    obtain ⟨hv,np⟩ := h.composite lt' miss pg
    have low := h.lo_bound hv np
    unfold cutGood at cast
    obtain ⟨lo,hi,rat⟩ := of_decide_eq_true cast
    have high := h.cut hv np lo rat
    obtain ⟨p,a,t,pe,pp,ha,ht,eq,pw,rough⟩ := extractBlock hv
    have pd : p ∣ v := pe.symm ▸ Nat.minFac_dvd v
    have lp := h.rough p pp pd
    have sup := c.push pp (dvd_trans pd dv) h.hl lp
    have visit := (Bool.or_eq_true_iff.mp rg).resolve_left
      (fun ge => high.not_ge ((of_decide_eq_true ge).trans low))
    have use := roughAll_ok visit pp (lt_of_le_of_lt h.hl lp)
      (lt_of_lt_of_le (pe.symm ▸ high) hi) (pe.symm ▸ low) (pe.symm ▸ high)
    have lower : A*p*p < 2*10^21 := by
      rw [mul_assoc,← sq,pe]
      exact lt_of_le_of_lt (Nat.mul_le_mul_left _ (Nat.minFac_sq_le_self h.hv np)) h.cap
    have trial := (Bool.or_eq_true_iff.mp use).resolve_left
      (fun bad => lower.not_ge (of_decide_eq_true bad))
    have step := h.next pp lp ht eq rough
    have ab : A*(p^a*t) < B*sigmaD (p^a*t) := by
      rw [←eq,←h.eq]
      exact Nat.lt_add_of_pos_right h.hd.1
    have guard : guardP A B p ≤ t :=
      max_le (h.headroom lt' pp ht eq rough) (slots_ok lt' pp ht pw rough ab)
    have cap : A*p^a*guardP A B p < 2*10^21 :=
      lt_of_le_of_lt (Nat.mul_le_mul_left _ guard) step.cap
    have tv : t ∣ v := eq.symm ▸ dvd_mul_left _ _
    have recurse := powRun_ok pp ha cap trial
    exact ih (by omega) step (dvd_trans tv dv) sup recurse

lemma noTiny {pl : TinyPlan} (cert : completeH pl)
    {n E e v : ℕ} (ln : 248 < n) (he : 1 ≤ e) (de : 3^e ∣ n)
    (eq : n = 3^e*v)
    (st : TinyStage (2*3^e) ((3^(e+1)-1)/2) 5 v E)
    (trunk : trunkH pl e = true) : ∃ T ⊆ n.properDivisors, weight T = E := by
  by_contra nohit
  exact walk_bad cert 9 le_rfl ln he de nohit st (eq.symm ▸ dvd_mul_left _ _)
    (xs:=[]) ⟨by simp,by simp⟩ trunk
end DenseH1
open Finset
namespace DenseH1

lemma tiny_pp {n E : ℕ} (eq : E = weight n.properDivisors - n) (ab : n.Abundant)
    (hit : ∃ T ⊆ n.properDivisors, weight T = E) : n.Pseudoperfect := by
  obtain ⟨T,sub,hw⟩ := hit
  refine ⟨ab.pos,n.properDivisors \ T,sdiff_subset,?_⟩
  have h := Finset.sum_sdiff (f := fun x => x) sub
  change n < weight n.properDivisors at ab
  unfold weight at hw eq ab
  omega

private lemma minOddH {n : ℕ} (odd : Odd n) (three : 3 ∣ n) (five : ¬5 ∣ n)
    (ab : n.Abundant) : 248 < n := by
  have np := ab.pos
  obtain ⟨e,v,ev,eqn⟩ := Nat.exists_eq_pow_mul_and_not_dvd (by omega : n ≠ 0) 3 (by decide)
  have ep : 1 ≤ e := by
    by_contra! h
    rw [show e = 0 by omega,pow_zero,one_mul] at eqn
    exact ev (eqn ▸ three)
  have vp : 0 < v := Nat.pos_of_mul_pos_left (show 0 < 3^e*v by rw [←eqn];exact np)
  have large : 2*n < sigmaD n := by
    change n < weight n.properDivisors at ab
    have w : sigmaD n = weight n.properDivisors + n :=
      Nat.sum_divisors_eq_sum_properDivisors_add_self
    omega
  have thin : Thin 7 (10^19) 3 4 := by
    refine Thin.step (l':=11) (by decide) ?_ (by decide) ?_
    · intro r hr pr
      by_contra! z
      interval_cases r <;> exact absurd pr (by decide)
    exact Thin.last (k:=1) (by decide) (by decide) (by decide)
  by_contra! h
  have bound : 3*v ≤ n := by rw [eqn];exact Nat.mul_le_mul_right _ (Nat.le_self_pow (by omega) _)
  have vsmall : 10^19*v < 10^21 := by omega
  apply large.not_ge
  rw [eqn]
  rw [← one_mul (sigmaD (3^e*v))]
  exact thinLeft (x:=1) (y:=2) (l:=3) Nat.prime_three le_rfl (by decide) ep vp ev
    (show 1*(3^e*v) < 10^21 by rw [←eqn];omega) (fun _ => by
      have q := thin v vp vsmall
      change 3 * sigmaD v ≤ 4 * v
      apply q
      intro p pr pd
      have pn : p ∣ n := by rw [eqn];exact dvd_mul_of_dvd_right pd _
      have tw : p ≠ 2 := by
        intro pe;rw [pe] at pn
        obtain ⟨k,h⟩ := odd
        omega
      have th : p ≠ 3 := fun h => ev (h ▸ pd)
      have fi : p ≠ 5 := fun h => five (h ▸ pn)
      have fo : p ≠ 4 := by intro h; exact (by decide : ¬Nat.Prime 4) (h ▸ pr)
      have si : p ≠ 6 := by intro h; exact (by decide : ¬Nat.Prime 6) (h ▸ pr)
      have := pr.two_le
      omega)

private lemma threeTotal (e : ℕ) : sigmaD (3^e) = (3^(e+1)-1)/2 := by
  have eq : 2*sigmaD (3^e) + 1 = 3^(e+1) := by
    unfold sigmaD weight
    rw [Nat.sum_divisors_prime_pow Nat.prime_three,mul_comm]
    exact geom_sum_mul_add 2 (e+1)
  omega

private lemma partsH (d : ℕ) : sigmaD d = weight d.properDivisors + d :=
  Nat.sum_divisors_eq_sum_properDivisors_add_self

lemma tiny_start {n E : ℕ} (cap : n < 10^21) (odd : Odd n) (three : 3 ∣ n) (five : ¬5 ∣ n)
    (ab : n.Abundant) (prim : ∀ d ∈ n.properDivisors, d.Deficient)
    (eq : E = weight n.properDivisors - n) (small : E < 249) :
    248 < n ∧ ∃ e v : ℕ, 1 ≤ e ∧ e ≤ 44 ∧ 3^e ∣ n ∧ ¬3^(e+1) ∣ n ∧ n = 3^e*v ∧
      TinyStage (2*3^e) ((3^(e+1)-1)/2) 5 v E := by
  have lo := minOddH odd three five ab
  obtain ⟨e,v,ev,eqn⟩ := Nat.exists_eq_pow_mul_and_not_dvd (by omega : n ≠ 0) 3 (by decide)
  have ep : 1 ≤ e := by
    by_contra! h
    rw [show e = 0 by omega,pow_zero,one_mul] at eqn
    exact ev (eqn ▸ three)
  have vp : 0 < v := Nat.pos_of_mul_pos_left (show 0 < 3^e*v by rw [←eqn]; exact ab.pos)
  have dv : 3^e ∣ n := ⟨v,eqn⟩
  have mx : e ≤ 44 := by
    by_contra! h
    have u := (Nat.pow_le_pow_right (by decide : 0 < 3) (show 45 ≤ e by omega)).trans
      (Nat.le_of_dvd ab.pos dv)
    omega
  have pow3 : 0 < 3^e := by positivity
  have next : ¬3^(e+1) ∣ n := by
    rw [eqn,pow_succ]
    exact fun h => ev (Nat.dvd_of_mul_dvd_mul_left pow3 h)
  have cp := (Nat.prime_three.coprime_iff_not_dvd.mpr ev).pow_left e
  have big : n < weight n.properDivisors := ab
  have sig : sigmaD n = sigmaD (3^e) * sigmaD v := by
    rw [eqn]; exact cp.sum_divisors_mul
  have s : 0 < sigmaD (3^e) := by rw [partsH];omega
  refine ⟨lo,e,v,ep,mx,dv,next,eqn,by positivity,by rw [←threeTotal];exact s,vp,
    le_rfl,⟨by omega,by omega⟩,?_,?_,?_,?_⟩
  · rw [mul_assoc,←eqn]; omega
  · rw [mul_assoc,←eqn,←threeTotal,←sig,partsH]
    omega
  · intro p pr pd
    have pn : p ∣ n := by rw [eqn];exact dvd_mul_of_dvd_right pd _
    have tw : p ≠ 2 := by
      intro pe; rw [pe] at pn
      obtain ⟨k,h⟩ := odd
      omega
    have th : p ≠ 3 := fun h => ev (h ▸ pd)
    have fi : p ≠ 5 := fun h => five (h ▸ pn)
    have fo : p ≠ 4 := by intro h; exact (by decide : ¬Nat.Prime 4) (h ▸ pr)
    have := pr.two_le
    omega
  · intro t _ tv lt
    have defic := prim (3^e*t) (Nat.mem_properDivisors.mpr
      ⟨by rw [eqn]; exact Nat.mul_dvd_mul_left _ tv,
       by rw [eqn];exact Nat.mul_lt_mul_of_pos_left lt pow3⟩)
    change weight (3^e*t).properDivisors < 3^e*t at defic
    have eqt : sigmaD (3^e*t) = sigmaD (3^e) * sigmaD t := (cp.of_dvd_right tv).sum_divisors_mul
    rw [←threeTotal,←eqt,partsH,mul_assoc]
    omega

end DenseH1

namespace DenseH1
def Tiny (s : ℕ → Prop) : Prop := ∀ n : ℕ, n < 10^21 → Odd n → 3 ∣ n → ¬5 ∣ n →
  n.Abundant → (∀ d ∈ n.properDivisors, d.Deficient) →
  weight n.properDivisors - n < 249 →
  (∀ e : ℕ, 3^e ∣ n → ¬3^(e+1) ∣ n → s e) → n.Pseudoperfect
end DenseH1
namespace DenseH1
theorem tiny_of_group {pl : TinyPlan} {s : ℕ → Prop} {es : List ℕ}
    (covered : ∀ e : ℕ, 1 ≤ e → e ≤ 44 → s e → e ∈ es)
    (cert : completeH pl) (top : es.all (trunkH pl) = true) : Tiny s := by
  intro n cap odd three five ab prim small se
  obtain ⟨ln,e,v,he,te,de,notde,eq,st⟩ := tiny_start cap odd three five ab prim rfl small
  have row := List.all_eq_true.mp top e (covered e he te (se e de notde))
  exact tiny_pp rfl ab (noTiny cert ln he de eq st row)
end DenseH1

namespace DenseH1
private def keyH26 : TinyKey := (1, 5464601142, 5464350720, 179, 904625697166532776746648320380374280103671755200316906558262375061821324699)
private def keyH27 : TinyKey := (1, 5830943118, 5828640768, 191, 904625697166532776746648320380374280103671755200316906558262375061821324699)
private def keyH25 : TinyKey := (1, 30528498, 30357504, 23, 904625697166532776746648320380374280103671755200316906558262375061821324699)
private def keyH83 : TinyKey := (1, 38492454, 37946880, 29, 904625697166532776746648320380374280103671755200316906558262375061754215835)
private def keyH115 : TinyKey := (1, 41147106, 40476672, 31, 904625697166532776746648320380374280103671755200316906558262375061754215835)
private def keyH158 : TinyKey := (1, 49111062, 48066048, 37, 904625697166532776746648320380374280103671755200316906558262375061754215835)
private def keyH325 : TinyKey := (1, 518984466, 517764096, 23, 904625697166532776746648320380374280103671755200316906558262375061821324699)
private def keyH352 : TinyKey := (1, 699500802, 690352128, 31, 904625697166532776746648320380374280103671755200316906558262375061754215835)
private def keyH503 : TinyKey := (1, 43020978, 42163200, 29, 904625697166532776746648320380374280103671755200316906558262375061821324699)
private def keyH468 : TinyKey := (1, 34120086, 33730560, 23, 904625697166532776746648320380374280103671755200316906558262375061821324699)
private def keyH536 : TinyKey := (1, 45987942, 44974080, 31, 904625697166532776746648320380374280103671755200316906558262375061821324699)
private def keyH843 : TinyKey := (1, 55669614, 53968896, 31, 904625697166532776746648320380374280103671755200316906558262375061821324699)
private def keyH813 : TinyKey := (1, 1795794, 1686528, 23, 2866468938853540925433956316014904579679925877933696121953276919195)
private def keyH24 : TinyKey := (1, 1327326, 1264896, 17, 170854861363478540413810805122360401561812175126330448280987)
private def keyH467 : TinyKey := (1, 1483482, 1405440, 19, 43738844892174391562407780700911019587401212737025392485858715)
private def keyH700 : TinyKey := (1, 28186158, 26773632, 19, 43738844892174391562407780700911019587401212737025392485858715)
private def keyH324 : TinyKey := (1, 22564542, 21573504, 17, 170854861363478540413810805122360401561812175126330448280987)
private def keyH1020 : TinyKey := (1, 2264262, 2108160, 29, 48091368123187481796616632056674202617997598042502871914176023774122474907)
private def keyH1622 : TinyKey := (1, 49687930446, 49686773760, 467, 904625697166532776746648320380374280103671755200316906558262375061821250971)
private def keyH1623 : TinyKey := (1, 50964708102, 50960793600, 479, 904625697166532776746648320380374280103671755200316906558262375061821250971)
private def keyH1624 : TinyKey := (1, 51815893206, 51810140160, 487, 904625697166532776746648320380374280103671755200316906558262375061821250971)
private def keyH1625 : TinyKey := (1, 52241485758, 52234813440, 491, 904625697166532776746648320380374280103671755200316906558262375061821250971)
private def keyH1626 : TinyKey := (1, 53092670862, 53084160000, 499, 904625697166532776746648320380374280103671755200316906558262375061821250971)
private def keyH1627 : TinyKey := (1, 55433429898, 55419863040, 521, 904625697166532776746648320380374280103671755200316906558262375061821250971)
private def keyH1628 : TinyKey := (1, 55646226174, 55632199680, 523, 904625697166532776746648320380374280103671755200316906558262375061821250971)
private def keyH1629 : TinyKey := (1, 57561392658, 57543229440, 541, 904625697166532776746648320380374280103671755200316906558262375061821250971)
private def keyH1640 : TinyKey := (1, 71605946874, 71557447680, 673, 904625697166532776746648320380374280103671755200316906558262375061821250971)
private def keyH1641 : TinyKey := (1, 72031539426, 71982120960, 677, 904625697166532776746648320380374280103671755200316906558262375061821250971)
private def keyH1642 : TinyKey := (1, 73521113358, 73468477440, 691, 904625697166532776746648320380374280103671755200316906558262375061821250971)
private def keyH1643 : TinyKey := (1, 74585094738, 74530160640, 701, 904625697166532776746648320380374280103671755200316906558262375061821250971)
private def keyH1631 : TinyKey := (1, 59902151694, 59878932480, 563, 904625697166532776746648320380374280103671755200316906558262375061821250971)
private def keyH1630 : TinyKey := (1, 58199781486, 58180239360, 547, 904625697166532776746648320380374280103671755200316906558262375061821250971)
private def keyH1645 : TinyKey := (1, 76500261222, 76441190400, 719, 904625697166532776746648320380374280103671755200316906558262375061821250971)
private def keyH1647 : TinyKey := (1, 78628223982, 78564556800, 739, 904625697166532776746648320380374280103671755200316906558262375061821250971)
private def keyH1646 : TinyKey := (1, 77989835154, 77927546880, 733, 904625697166532776746648320380374280103671755200316906558262375061821250971)
private def keyH1649 : TinyKey := (1, 80543390466, 80475586560, 757, 904625697166532776746648320380374280103671755200316906558262375061821250971)
private def keyH1644 : TinyKey := (1, 75436279842, 75379507200, 709, 904625697166532776746648320380374280103671755200316906558262375061821250971)
private def keyH1648 : TinyKey := (1, 79905001638, 79838576640, 751, 904625697166532776746648320380374280103671755200316906558262375061821250971)
private def keyH1650 : TinyKey := (1, 80968983018, 80900259840, 761, 904625697166532776746648320380374280103671755200316906558262375061821250971)
private def keyH1651 : TinyKey := (1, 82245760674, 82174279680, 773, 904625697166532776746648320380374280103671755200316906558262375061821250971)
private def keyH1632 : TinyKey := (1, 63732484662, 63700992000, 599, 904625697166532776746648320380374280103671755200316906558262375061821250971)
private def keyH1634 : TinyKey := (1, 65647651146, 65612021760, 617, 904625697166532776746648320380374280103671755200316906558262375061821250971)
private def keyH1633 : TinyKey := (1, 65222058594, 65187348480, 613, 904625697166532776746648320380374280103671755200316906558262375061821250971)
private def keyH1653 : TinyKey := (1, 86076093642, 85996339200, 809, 904625697166532776746648320380374280103671755200316906558262375061821250971)
private def keyH1652 : TinyKey := (1, 83735334606, 83660636160, 787, 904625697166532776746648320380374280103671755200316906558262375061821250971)
private def keyH1654 : TinyKey := (1, 87352871298, 87270359040, 821, 904625697166532776746648320380374280103671755200316906558262375061821250971)
private def keyH1656 : TinyKey := (1, 88204056402, 88119705600, 829, 904625697166532776746648320380374280103671755200316906558262375061821250971)
private def keyH1655 : TinyKey := (1, 87565667574, 87482695680, 823, 904625697166532776746648320380374280103671755200316906558262375061821250971)
private def keyH1636 : TinyKey := (1, 68201206458, 68160061440, 641, 904625697166532776746648320380374280103671755200316906558262375061821250971)
private def keyH1639 : TinyKey := (1, 70329169218, 70283427840, 661, 904625697166532776746648320380374280103671755200316906558262375061821250971)
private def keyH1657 : TinyKey := (1, 91396000542, 91304755200, 859, 904625697166532776746648320380374280103671755200316906558262375061821250971)
private def keyH1635 : TinyKey := (1, 67137225078, 67098378240, 631, 904625697166532776746648320380374280103671755200316906558262375061821250971)
private def keyH1658 : TinyKey := (1, 91821593094, 91729428480, 863, 904625697166532776746648320380374280103671755200316906558262375061821250971)
private def keyH1660 : TinyKey := (1, 94375148406, 94277468160, 887, 904625697166532776746648320380374280103671755200316906558262375061821250971)
private def keyH1637 : TinyKey := (1, 68839595286, 68797071360, 647, 904625697166532776746648320380374280103671755200316906558262375061821250971)
private def keyH1638 : TinyKey := (1, 69477984114, 69434081280, 653, 904625697166532776746648320380374280103671755200316906558262375061821250971)
private def keyH1659 : TinyKey := (1, 93311167026, 93215784960, 877, 904625697166532776746648320380374280103671755200316906558262375061821250971)
private def keyH1661 : TinyKey := (1, 96503111166, 96400834560, 907, 904625697166532776746648320380374280103671755200316906558262375061821250971)
private def keyH1662 : TinyKey := (1, 100120647858, 100010557440, 941, 904625697166532776746648320380374280103671755200316906558262375061821250971)
private def keyH1663 : TinyKey := (1, 100759036686, 100647567360, 947, 904625697166532776746648320380374280103671755200316906558262375061821250971)
private def keyH1664 : TinyKey := (1, 101397425514, 101284577280, 953, 904625697166532776746648320380374280103671755200316906558262375061821250971)
private def keyH1665 : TinyKey := (1, 103312591998, 103195607040, 971, 904625697166532776746648320380374280103671755200316906558262375061821250971)
private def keyH1666 : TinyKey := (1, 103950980826, 103832616960, 977, 904625697166532776746648320380374280103671755200316906558262375061821250971)
private def keyH1620 : TinyKey := (1, 99533742, 99532800, 29, 904625697166532776746648320380374280103671755200316906558262375061821250971)
private def keyH1621 : TinyKey := (1, 106398138, 106168320, 31, 904625697166532776746648320380374280103671755200316906558262375061821250971)
private def keyH1722 : TinyKey := (1, 161313306, 159252480, 47, 904625697166532776746648320380374280103671755200316906558262375061821250971)
private def keyH1754 : TinyKey := (1, 181906494, 179159040, 53, 904625697166532776746648320380374280103671755200316906558262375061821250971)
private def keyH1780 : TinyKey := (1, 202499682, 199065600, 59, 904625697166532776746648320380374280103671755200316906558262375061821250971)
private def keyH1957 : TinyKey := (1, 134154174, 132710400, 31, 904625697166532776746648320380374280103671755200316906558262375061821250971)
private def keyH1619 : TinyKey := (1, 3432198, 3317760, 23, 904625697166532776746648320380374280103671755200316906558262375061821250971)
private def keyH1956 : TinyKey := (1, 4327554, 4147200, 29, 904625697166532776746648320380374280103671755200316906558262375061821250971)
private def keyH2151 : TinyKey := (1, 4626006, 4423680, 31, 904625697166532776746648320380374280103671755200316906558262375061821250971)
private def keyH2742 : TinyKey := (1, 5238618, 4976640, 29, 904625697166532776746648320380374280103671755200316906558262375061821250971)
private def keyH2910 : TinyKey := (1, 5599902, 5308416, 31, 904625697166532776746648320380374280103671755200316906558262375061821250971)
private def keyH1618 : TinyKey := (1, 149226, 138240, 19, 2866237539775167630834278273473607452265162680702591399784993447323)
private def keyH2741 : TinyKey := (1, 180642, 165888, 23, 187841743406705385854355260930366337991649701442525029976309335435697563)
private def keyH3367 : TinyKey := (1, 227766, 207360, 29, 649951256969960972990305829062352040908225834127229642672765231203551731099)
private def keyH2543 : TinyKey := (1, 2835294, 2633472, 19, 2866237539775167630834278273473607452265162680702591399784993447323)
private def keyH3746 : TinyKey := (1, 243474, 221184, 31, 840577491068316344799253785978443483904925463938575719326354150263814544795)
private def keyH2681 : TinyKey := (1, 53870586, 50042880, 19, 2866237539775167630834278273473607452265162680702591399784993447323)
private def keyH4180 : TinyKey := (1, 2536842, 2357760, 19, 2866237539775167630834278273473607452265162680702591399784993447323)
private def keyH4392 : TinyKey := (1, 3070914, 2829312, 23, 187841743406705385854355260930366337991649701442525029976309335435697563)
private def keyH4982 : TinyKey := (1, 5854926, 5529600, 29, 904625697166532776746648320380374280103671755200316906558262375061821119899)
private def keyH4981 : TinyKey := (1, 201894, 184320, 23, 48087270632543241573596589462053086368816934472131027349355341042675408283)
private def keyH5500 : TinyKey := (1, 254562, 230400, 29, 904625690426546109958988371713620508348764086791030800923119184417174379931)
private def keyH6474 : TinyKey := (1, 308154, 276480, 29, 904128771429557428401775981997188166422725910703905714211036450310968892827)
private def keyH23 : TinyKey := (1, 78078, 70272, 13, 578878786776815811679633018389960588699)
private def keyH4179 : TinyKey := (1, 133518, 117888, 17, 37934334970447121018082250012793798024682907)
private def keyH1617 : TinyKey := (1, 7854, 6912, 17, 37934334970447121018082250012793798024682907)
private def keyH4980 : TinyKey := (1, 8778, 7680, 19, 9711146967243643384952445948175546294235618715)
private def keyH6105 : TinyKey := (1, 166782, 146304, 19, 9711146967243643384952445948175546294235618715)
private def keyH6473 : TinyKey := (1, 10626, 9216, 23, 636429370833355862540899336373636745982483276553627)
private def keyH4738 : TinyKey := (1, 2269806, 2004480, 17, 37934334970447121018082250012793798024682907)
private def keyH1473 : TinyKey := (1, 13195182, 11881344, 13, 578878786776815811679633018389960588699)
private def keyH7103 : TinyKey := (1, 13398, 11520, 29, 10677512134599486024483406245897725131550799697794783042971)
private def keyH6356 : TinyKey := (1, 3168858, 2780160, 19, 9711146967243643384952445948175546294235618715)
private def keyH4917 : TinyKey := (1, 38586702, 34076544, 17, 37934334970447121018082250012793798024682907)
private def keyH7792 : TinyKey := (1, 950334, 843264, 17, 37934334970447121018082250012793798024682907)
private def keyH7628 : TinyKey := (1, 9447438, 8573184, 13, 578878786776815811679633018389960588699)
private def keyH8212 : TinyKey := (1, 1062138, 936960, 19, 9711146967243643384952445948175546294235618715)
private def keyH8433 : TinyKey := (1, 1285746, 1124352, 23, 636429370833355862540899336373636745982483276553627)
private def keyH9233 : TinyKey := (1, 52731042, 50595840, 23, 904625697166532776746648320380374280103671755200316906558262375061821287835)
private def keyH9488 : TinyKey := (1, 2775318, 2529792, 23, 48083550159903174785304925413971077659783972546200716750352948744460660123)
private def keyH9232 : TinyKey := (1, 2292654, 2108160, 19, 733697572018379350076057659118671443161702267768700589469877791583643)
private def keyH9231 : TinyKey := (1, 120666, 105408, 17, 9710395538623904743697162141659738163356593563)
private def keyH9842 : TinyKey := (1, 2051322, 1797792, 17, 9710395538623904743697162141659738163356593563)
private def keyH10157 : TinyKey := (1, 134862, 117120, 19, 2485858492093908928931201131922544694981260176795)
private def keyH10568 : TinyKey := (1, 163254, 140544, 23, 162913039450161749203570421611586789773569360865226139)
private def keyH10407 : TinyKey := (1, 2562378, 2231136, 19, 2485858492093908928931201131922544694981260176795)
private def keyH11298 : TinyKey := (1, 312018, 276480, 23, 904611893667257177389788626700029849322537450962441622322545672931581496731)
private def keyH11938 : TinyKey := (1, 16422, 13824, 23, 10675447745701968573635646985697738500504921107094111128987)
private def keyH11297 : TinyKey := (1, 13566, 11520, 19, 162894587972477282530779175155268701643353612745575835)
private def keyH11716 : TinyKey := (1, 257754, 219456, 19, 162894587972477282530779175155268701643353612745575835)
private def keyH12241 : TinyKey := (1, 20706, 17280, 29, 179104278599026909948540732791082671078589326870964372318994173339)
private def keyH12542 : TinyKey := (1, 230622, 196480, 19, 162894587972477282530779175155268701643353612745575835)
private def keyH12814 : TinyKey := (1, 279174, 235776, 23, 10675447745701968573635646985697738500504921107094111128987)
private def keyH8663 : TinyKey := (1, 614922, 515360, 11, 128525877127026330885531)
private def keyH3 : TinyKey := (1, 462, 384, 11, 128525877127026330885531)
private def keyH7612 : TinyKey := (1, 55902, 46848, 11, 128525877127026330885531)
private def keyH9230 : TinyKey := (1, 7098, 5856, 13, 32900025856984701128109467)
private def keyH13394 : TinyKey := (1, 798, 640, 19, 551904617939348754360663528705435)
private def keyH11296 : TinyKey := (1, 714, 576, 17, 2155889331903875420499534548379)
private def keyH10999 : TinyKey := (1, 1199562, 990112, 13, 32900025856984701128109467)
private def keyH12541 : TinyKey := (1, 12138, 9824, 17, 2155889331903875420499534548379)
private def keyH7516 : TinyKey := (1, 5082, 4256, 11, 128525877127026330885531)
private def keyH14015 : TinyKey := (1, 966, 768, 23, 36169560197727328873097234091834609051)
private def keyH13740 : TinyKey := (1, 15162, 12192, 19, 551904617939348754360663528705435)
private def keyH13125 : TinyKey := (1, 206346, 167040, 17, 2155889331903875420499534548379)
private def keyH9164 : TinyKey := (1, 546, 448, 13, 32900025856984701128109467)
private def keyH13263 : TinyKey := (1, 3507882, 2839712, 17, 2155889331903875420499534548379)
private def keyH9075 : TinyKey := (1, 74405562, 62358944, 11, 128525877127026330885531)
private def keyH13901 : TinyKey := (1, 288078, 231680, 19, 551904617939348754360663528705435)
private def keyH10958 : TinyKey := (1, 92274, 76160, 13, 32900025856984701128109467)
private def keyH9046 : TinyKey := (1, 6764142, 5668992, 11, 128525877127026330885531)
private def keyH14338 : TinyKey := (1, 1218, 960, 29, 606824473539569124300685885353431339586555291)
private def keyH14220 : TinyKey := (1, 22218, 17696, 23, 36169560197727328873097234091834609051)
private def keyH14531 : TinyKey := (1, 92476129746, 92467059840, 269, 904625697166532776746648320380374280103671755200316906558262375061754215835)
private def keyH14530 : TinyKey := (1, 343777434, 342470592, 37, 904625697166532776746648320380374280103671755200316906558262375061754215835)
private def keyH14608 : TinyKey := (1, 548185638, 540743040, 59, 904625697166532776746648320380374280103671755200316906558262375061754215835)
private def keyH14559 : TinyKey := (1, 436690254, 432594432, 47, 904625697166532776746648320380374280103671755200316906558262375061754215835)
private def keyH14585 : TinyKey := (1, 492437946, 486668736, 53, 904625697166532776746648320380374280103671755200316906558262375061754215835)
private def keyH14810 : TinyKey := (1, 389687298, 384528384, 31, 904625697166532776746648320380374280103671755200316906558262375061821324699)
private def keyH14783 : TinyKey := (1, 364546182, 360495360, 29, 904625697166532776746648320380374280103671755200316906558262375061821324699)
private def keyH14782 : TinyKey := (1, 12570558, 12016512, 23, 2866468938853540925433956316014904579679925877933696121953276919195)
private def keyH14529 : TinyKey := (1, 9291282, 9012384, 17, 170854861363478540413810805122360401561812175126330448280987)
private def keyH14983 : TinyKey := (1, 15849834, 15020640, 29, 48091368123187481796616632056674202617997598042502871914176023774122474907)
private def keyH15108 : TinyKey := (1, 16942926, 16022016, 31, 551256169631082575439769692896976457104744612867329319136508090111812959643)
private def keyH15521 : TinyKey := (1, 36670326, 35458560, 29, 904625697166532776746648320380374280103671755200316906558262375061821250971)
private def keyH15601 : TinyKey := (1, 39199314, 37822464, 31, 904625697166532776746648320380374280103671755200316906558262375061821250971)
private def keyH15520 : TinyKey := (1, 1264494, 1181952, 23, 187841743406705385854355260930366337991649701442525029976309335435697563)
private def keyH15813 : TinyKey := (1, 1594362, 1477440, 29, 649951256969960972990305829062352040908225834127229642672765231203551731099)
private def keyH16006 : TinyKey := (1, 1704318, 1575936, 31, 840577491068316344799253785978443483904925463938575719326354150263814544795)
private def keyH16338 : TinyKey := (1, 934626, 839952, 17, 37934334970447121018082250012793798024682907)
private def keyH14528 : TinyKey := (1, 546546, 500688, 13, 578878786776815811679633018389960588699)
private def keyH16783 : TinyKey := (1, 74382, 65664, 23, 636429370833355862540899336373636745982483276553627)
private def keyH15515 : TinyKey := (1, 54978, 49248, 17, 37934334970447121018082250012793798024682907)
private def keyH15419 : TinyKey := (1, 92366274, 84654576, 13, 578878786776815811679633018389960588699)
private def keyH17149 : TinyKey := (1, 93786, 82080, 29, 10677512134599486024483406245897725131550799697794783042971)
private def keyH17584 : TinyKey := (1, 66132066, 61083936, 13, 578878786776815811679633018389960588699)
private def keyH18245 : TinyKey := (1, 844662, 751032, 17, 9710395538623904743697162141659738163356593563)
private def keyH18628 : TinyKey := (1, 1142778, 1001376, 23, 162913039450161749203570421611586789773569360865226139)
private def keyH19133 : TinyKey := (1, 114954, 98496, 23, 10675447745701968573635646985697738500504921107094111128987)
private def keyH14514 : TinyKey := (1, 3234, 2736, 11, 128525877127026330885531)
private def keyH17572 : TinyKey := (1, 391314, 333792, 11, 128525877127026330885531)
private def keyH18244 : TinyKey := (1, 49686, 41724, 13, 32900025856984701128109467)
private def keyH17968 : TinyKey := (1, 4304454, 3671940, 11, 128525877127026330885531)
private def keyH19127 : TinyKey := (1, 4998, 4104, 17, 2155889331903875420499534548379)
private def keyH19665 : TinyKey := (1, 84966, 69996, 17, 2155889331903875420499534548379)
private def keyH20072 : TinyKey := (1, 6762, 5472, 23, 36169560197727328873097234091834609051)
private def keyH18989 : TinyKey := (1, 8396934, 7054548, 13, 32900025856984701128109467)
private def keyH17517 : TinyKey := (1, 35574, 30324, 11, 128525877127026330885531)
private def keyH19909 : TinyKey := (1, 1444422, 1190160, 17, 2155889331903875420499534548379)
private def keyH18208 : TinyKey := (1, 3822, 3192, 13, 32900025856984701128109467)
private def keyH18166 : TinyKey := (1, 520838934, 444307476, 11, 128525877127026330885531)
private def keyH20330 : TinyKey := (1, 8526, 6840, 29, 606824473539569124300685885353431339586555291)
private def keyH20528 : TinyKey := (1, 72690618, 70272000, 19, 43738844892174391562407780700911019587401212737025392485858715)
private def keyH20484 : TinyKey := (1, 65038974, 63244800, 17, 170854861363478540413810805122360401561812175126330448280987)
private def keyH20761 : TinyKey := (1, 168177702, 165888000, 23, 904625697166532776746648320380374280103671755200316906558262375061821250971)
private def keyH20760 : TinyKey := (1, 7312074, 6912000, 19, 2866237539775167630834278273473607452265162680702591399784993447323)
private def keyH20943 : TinyKey := (1, 8851458, 8294400, 23, 187841743406705385854355260930366337991649701442525029976309335435697563)
private def keyH20759 : TinyKey := (1, 384846, 345600, 17, 37934334970447121018082250012793798024682907)
private def keyH21538 : TinyKey := (1, 430122, 384000, 19, 9711146967243643384952445948175546294235618715)
private def keyH20483 : TinyKey := (1, 3825822, 3513600, 13, 578878786776815811679633018389960588699)
private def keyH21355 : TinyKey := (1, 6542382, 5894400, 17, 37934334970447121018082250012793798024682907)
private def keyH21974 : TinyKey := (1, 520674, 460800, 23, 636429370833355862540899336373636745982483276553627)
private def keyH22202 : TinyKey := (1, 656502, 576000, 29, 10677512134599486024483406245897725131550799697794783042971)
private def keyH22935 : TinyKey := (1, 5912634, 5270400, 17, 9710395538623904743697162141659738163356593563)
private def keyH23519 : TinyKey := (1, 664734, 576000, 19, 162894587972477282530779175155268701643353612745575835)
private def keyH20466 : TinyKey := (1, 22638, 19200, 11, 128525877127026330885531)
private def keyH22480 : TinyKey := (1, 2739198, 2342400, 11, 128525877127026330885531)
private def keyH22934 : TinyKey := (1, 347802, 292800, 13, 32900025856984701128109467)
private def keyH23518 : TinyKey := (1, 34986, 28800, 17, 2155889331903875420499534548379)
private def keyH24025 : TinyKey := (1, 594762, 491200, 17, 2155889331903875420499534548379)
private def keyH24311 : TinyKey := (1, 39102, 32000, 19, 551904617939348754360663528705435)
private def keyH22756 : TinyKey := (1, 30131178, 25768000, 11, 128525877127026330885531)
private def keyH24590 : TinyKey := (1, 47334, 38400, 23, 36169560197727328873097234091834609051)
private def keyH22419 : TinyKey := (1, 249018, 212800, 11, 128525877127026330885531)
private def keyH23443 : TinyKey := (1, 58778538, 49505600, 13, 32900025856984701128109467)
private def keyH22888 : TinyKey := (1, 26754, 22400, 13, 32900025856984701128109467)
private def keyH24484 : TinyKey := (1, 742938, 609600, 19, 551904617939348754360663528705435)
private def keyH25050 : TinyKey := (1, 51184518, 48401280, 19, 2866237539775167630834278273473607452265162680702591399784993447323)
private def keyH25049 : TinyKey := (1, 2693922, 2420064, 17, 37934334970447121018082250012793798024682907)
private def keyH24900 : TinyKey := (1, 26780754, 24603984, 13, 578878786776815811679633018389960588699)
private def keyH25376 : TinyKey := (1, 3010854, 2688960, 19, 9711146967243643384952445948175546294235618715)
private def keyH24883 : TinyKey := (1, 158466, 134448, 11, 128525877127026330885531)
private def keyH25803 : TinyKey := (1, 19174386, 16402656, 11, 128525877127026330885531)
private def keyH26011 : TinyKey := (1, 2434614, 2050332, 13, 32900025856984701128109467)
private def keyH26294 : TinyKey := (1, 244902, 201672, 17, 2155889331903875420499534548379)
private def keyH26574 : TinyKey := (1, 4163334, 3439628, 17, 2155889331903875420499534548379)
private def keyH26731 : TinyKey := (1, 273714, 224080, 19, 551904617939348754360663528705435)
private def keyH25908 : TinyKey := (1, 210918246, 180440420, 11, 128525877127026330885531)
private def keyH25761 : TinyKey := (1, 1743126, 1490132, 11, 128525877127026330885531)
private def keyH27041 : TinyKey := (1, 1109262, 941184, 11, 128525877127026330885531)
private def keyH27292 : TinyKey := (1, 134220702, 114824448, 11, 128525877127026330885531)
private def keyH28519 : TinyKey := (1, 277134, 241920, 19, 47732477313051528444837449374201111720560305969388590821705473498147715099)
private def keyH28858 : TinyKey := (1, 335478, 290304, 23, 900650291270781412005085901003702713443059916432346763902488761108908210203)
private def keyH28518 : TinyKey := (1, 14586, 12096, 17, 631733229720528777388053820515707920578596264474651)
private def keyH29238 : TinyKey := (1, 247962, 206304, 17, 631733229720528777388053820515707920578596264474651)
private def keyH29615 : TinyKey := (1, 16302, 13440, 19, 161723512527107234419403099849260000677747661857355803)
private def keyH30037 : TinyKey := (1, 19734, 16128, 23, 10598692744795132856875136886645042425000849960237105674267)
private def keyH29869 : TinyKey := (1, 309738, 256032, 19, 161723512527107234419403099849260000677747661857355803)
private def keyH30383 : TinyKey := (1, 189618, 158112, 17, 631733229720528777388053820515707920578596264474651)
private def keyH30674 : TinyKey := (1, 3223506, 2696688, 17, 631733229720528777388053820515707920578596264474651)
private def keyH30827 : TinyKey := (1, 211926, 175680, 19, 161723512527107234419403099849260000677747661857355803)
private def keyH31587 : TinyKey := (1, 21318, 17280, 19, 10597876430155344964173542518797179278735601872988176046107)
private def keyH28517 : TinyKey := (1, 858, 672, 13, 2140388784274826883492414224411)
private def keyH31586 : TinyKey := (1, 1122, 864, 17, 140261538431631179897835378359851035)
private def keyH30382 : TinyKey := (1, 11154, 8784, 13, 2140388784274826883492414224411)
private def keyH32169 : TinyKey := (1, 19074, 14736, 17, 140261538431631179897835378359851035)
private def keyH31202 : TinyKey := (1, 145002, 114240, 13, 2140388784274826883492414224411)
private def keyH32543 : TinyKey := (1, 1254, 960, 19, 35906748375113352795832313916528580635)
private def keyH31387 : TinyKey := (1, 1885026, 1485168, 13, 2140388784274826883492414224411)
private def keyH32403 : TinyKey := (1, 324258, 250560, 17, 140261538431631179897835378359851035)
private def keyH32823 : TinyKey := (1, 1518, 1152, 23, 2353180453849496869095223714366570247542811)
private def keyH32688 : TinyKey := (1, 23826, 18288, 19, 35906748375113352795832313916528580635)
private def keyH33011 : TinyKey := (1, 160446, 134064, 17, 631733229720528777388053820515707920578596264474651)
private def keyH33010 : TinyKey := (1, 9438, 7448, 13, 2140388784274826883492414224411)
private def keyH33546 : TinyKey := (1, 122694, 97356, 13, 2140388784274826883492414224411)
private def keyH33937 : TinyKey := (1, 12342, 9576, 17, 140261538431631179897835378359851035)
private def keyH34092 : TinyKey := (1, 209814, 163324, 17, 140261538431631179897835378359851035)
private def keyH34421 : TinyKey := (1, 1764906, 1475712, 17, 631733229720528777388053820515707920578596264474651)
private def keyH34420 : TinyKey := (1, 103818, 81984, 13, 2140388784274826883492414224411)
private def keyH35054 : TinyKey := (1, 135762, 105408, 17, 140261538431631179897835378359851035)
private def keyH34825 : TinyKey := (1, 1349634, 1071648, 13, 2140388784274826883492414224411)
private def keyH35489 : TinyKey := (1, 1141998, 901880, 13, 2140388784274826883492414224411)
private def keyH36246 : TinyKey := (1, 25194, 20160, 19, 2712051040112659057821027936697941392125695577749513283002395)
private def keyH36245 : TinyKey := (1, 1326, 1008, 17, 35893648473409619267613739157122670619)
private def keyH36767 : TinyKey := (1, 22542, 17192, 17, 35893648473409619267613739157122670619)
private def keyH37098 : TinyKey := (1, 1482, 1120, 19, 9188762969144554284186406600908537028635)
private def keyH37462 : TinyKey := (1, 17238, 13176, 17, 35893648473409619267613739157122670619)
private def keyH27676 : TinyKey := (1, 705894, 549028, 7, 7304383899)
private def keyH27040 : TinyKey := (1, 100842, 78432, 7, 7304383899)
private def keyH24882 : TinyKey := (1, 14406, 11204, 7, 7304383899)
private def keyH20465 : TinyKey := (1, 2058, 1600, 7, 7304383899)
private def keyH14513 : TinyKey := (1, 294, 228, 7, 7304383899)
private def keyH2 : TinyKey := (1, 42, 32, 7, 7304383899)
private def keyH33009 : TinyKey := (1, 726, 532, 11, 475220951488539)
private def keyH28070 : TinyKey := (1, 4941258, 3843200, 7, 7304383899)
private def keyH34419 : TinyKey := (1, 7986, 5856, 11, 475220951488539)
private def keyH37461 : TinyKey := (1, 1014, 732, 13, 121612033346199579)
private def keyH36244 : TinyKey := (1, 78, 56, 13, 121612033346199579)
private def keyH28516 : TinyKey := (1, 66, 48, 11, 475220951488539)
private def keyH35488 : TinyKey := (1, 87846, 64420, 11, 475220951488539)
private def keyH38485 : TinyKey := (1, 102, 72, 17, 7969054238437499338779)
private def keyH35930 : TinyKey := (1, 966306, 708624, 11, 475220951488539)
private def keyH38058 : TinyKey := (1, 13182, 9520, 13, 121612033346199579)
private def keyH28324 : TinyKey := (1, 34588806, 26902404, 7, 7304383899)
private def keyH38214 : TinyKey := (1, 171366, 123764, 13, 121612033346199579)
private def keyH38759 : TinyKey := (1, 1734, 1228, 17, 7969054238437499338779)
private def keyH36082 : TinyKey := (1, 10629366, 7794868, 11, 475220951488539)
private def keyH38354 : TinyKey := (1, 2227758, 1608936, 13, 121612033346199579)
private def keyH28422 : TinyKey := (1, 242121642, 188316832, 7, 7304383899)
private def keyH39020 : TinyKey := (1, 114, 80, 19, 2040066211709764794581019)
private def keyH36176 : TinyKey := (1, 116923026, 85743552, 11, 475220951488539)
private def keyH38903 : TinyKey := (1, 29478, 20880, 17, 7969054238437499338779)
private def keyH1 : TinyKey := (1, 6, 4, 5, 27)
private def rows1 : ℕ → List TinyKey
  | 1 => [keyH1622, keyH1623, keyH1624, keyH1625, keyH1626, keyH1627, keyH1628, keyH1629, keyH1640, keyH1641, keyH1642, keyH1643, keyH1631, keyH1630, keyH1645, keyH1647, keyH1646, keyH1649, keyH1644, keyH1648, keyH1650, keyH1651, keyH1632, keyH1634, keyH1633, keyH1653, keyH1652, keyH1654, keyH1656, keyH1655, keyH1636, keyH1639, keyH1657, keyH1635, keyH1658, keyH1660, keyH1637, keyH1638, keyH1659, keyH1661, keyH1662, keyH1663, keyH1664, keyH1665, keyH1666]
  | 2 => [keyH26, keyH27, keyH1620, keyH1621, keyH1722, keyH1754, keyH1780, keyH1957, keyH14531]
  | 3 => [keyH25, keyH83, keyH115, keyH158, keyH325, keyH352, keyH503, keyH468, keyH536, keyH843, keyH1619, keyH1956, keyH2151, keyH2742, keyH2910, keyH4982, keyH9233, keyH14530, keyH14608, keyH14559, keyH14585, keyH14810, keyH14783, keyH15521, keyH15601, keyH20761]
  | 4 => [keyH813, keyH24, keyH467, keyH700, keyH324, keyH1020, keyH1618, keyH2741, keyH3367, keyH2543, keyH3746, keyH2681, keyH4180, keyH4392, keyH4981, keyH5500, keyH6474, keyH9488, keyH9232, keyH11298, keyH14782, keyH14529, keyH14983, keyH15108, keyH15520, keyH15813, keyH16006, keyH20528, keyH20484, keyH20760, keyH20943, keyH25050, keyH28519, keyH28858]
  | 5 => [keyH23, keyH4179, keyH1617, keyH4980, keyH6105, keyH6473, keyH4738, keyH1473, keyH7103, keyH6356, keyH4917, keyH7792, keyH7628, keyH8212, keyH8433, keyH9231, keyH9842, keyH10157, keyH10568, keyH10407, keyH11938, keyH11297, keyH11716, keyH12241, keyH12542, keyH12814, keyH16338, keyH14528, keyH16783, keyH15515, keyH15419, keyH17149, keyH17584, keyH18245, keyH18628, keyH19133, keyH20759, keyH21538, keyH20483, keyH21355, keyH21974, keyH22202, keyH22935, keyH23519, keyH25049, keyH24900, keyH25376, keyH28518, keyH29238, keyH29615, keyH30037, keyH29869, keyH30383, keyH30674, keyH30827, keyH31587, keyH33011, keyH34421, keyH36246]
  | 6 => [keyH8663, keyH3, keyH7612, keyH9230, keyH13394, keyH11296, keyH10999, keyH12541, keyH7516, keyH14015, keyH13740, keyH13125, keyH9164, keyH13263, keyH9075, keyH13901, keyH10958, keyH9046, keyH14338, keyH14220, keyH14514, keyH17572, keyH18244, keyH17968, keyH19127, keyH19665, keyH20072, keyH18989, keyH17517, keyH19909, keyH18208, keyH18166, keyH20330, keyH20466, keyH22480, keyH22934, keyH23518, keyH24025, keyH24311, keyH22756, keyH24590, keyH22419, keyH23443, keyH22888, keyH24484, keyH24883, keyH25803, keyH26011, keyH26294, keyH26574, keyH26731, keyH25908, keyH25761, keyH27041, keyH27292, keyH28517, keyH31586, keyH30382, keyH32169, keyH31202, keyH32543, keyH31387, keyH32403, keyH32823, keyH32688, keyH33010, keyH33546, keyH33937, keyH34092, keyH34420, keyH35054, keyH34825, keyH35489, keyH36245, keyH36767, keyH37098, keyH37462]
  | 7 => [keyH27676, keyH27040, keyH24882, keyH20465, keyH14513, keyH2, keyH33009, keyH28070, keyH34419, keyH37461, keyH36244, keyH28516, keyH35488, keyH38485, keyH35930, keyH38058, keyH28324, keyH38214, keyH38759, keyH36082, keyH38354, keyH28422, keyH39020, keyH36176, keyH38903]
  | 8 => [keyH1]
  | _ => []
private def flags1 : ℕ → ℕ
  | 1 => 29460517056329701130138424826402101077173001895533267124055388770486107562114861018937826585239784562555832834836569101007440414534023880771755358291968
  | 2 => 6097165137335922326918473214378821395214538197530872411340525715423366530779789404771564741605017541338096760085088423054400724545733402820864
  | 3 => 1636695303954025199261349975356237177962495497098756067974445594793404411125541630925419789185491556503100806550591126634444134154608482013079828170752
  | 4 => 105055386065664461984860528621847161758469943947387938902676207097311347779412663165630773935538250613934171168076262172891500787740101413056039790575618
  | 5 => 1798322274268041666078931016694094251893918895063426731995932989235975992324050161092285476432525226012512947289197586295479204018438227312500691520
  | 6 => 219349143693092152833305387007270915230716925371110214418574854434538839180757858503590566575001745284518331748580010623748846935039501855054792893661184
  | 7 => 104748499452772180187120479310678074158790005314783149723454763210505208541895101226074823594603348222115375337235756035387824407769251754790984177688576
  | 8 => 64
  | _ => 0
private def pl1 : TinyPlan := ⟨rows1,flags1⟩

section
set_option maxHeartbeats 30000000 in
set_option maxRecDepth 12000 in
private theorem bH26 : leafH pl1 2 keyH26 = true := by decide +kernel
set_option maxHeartbeats 30000000 in
set_option maxRecDepth 12000 in
private theorem bH27 : leafH pl1 2 keyH27 = true := by decide +kernel
set_option maxHeartbeats 30000000 in
set_option maxRecDepth 12000 in
private theorem bH25 : leafH pl1 3 keyH25 = true := by decide +kernel
set_option maxHeartbeats 30000000 in
set_option maxRecDepth 12000 in
private theorem bH83 : leafH pl1 3 keyH83 = true := by decide +kernel
set_option maxHeartbeats 30000000 in
set_option maxRecDepth 12000 in
private theorem bH115 : leafH pl1 3 keyH115 = true := by decide +kernel
set_option maxHeartbeats 30000000 in
set_option maxRecDepth 12000 in
private theorem bH158 : leafH pl1 3 keyH158 = true := by decide +kernel
set_option maxHeartbeats 30000000 in
set_option maxRecDepth 12000 in
private theorem bH325 : leafH pl1 3 keyH325 = true := by decide +kernel
set_option maxHeartbeats 30000000 in
set_option maxRecDepth 12000 in
private theorem bH352 : leafH pl1 3 keyH352 = true := by decide +kernel
set_option maxHeartbeats 30000000 in
set_option maxRecDepth 12000 in
private theorem bH503 : leafH pl1 3 keyH503 = true := by decide +kernel
set_option maxHeartbeats 30000000 in
set_option maxRecDepth 12000 in
private theorem bH468 : leafH pl1 3 keyH468 = true := by decide +kernel
set_option maxHeartbeats 30000000 in
set_option maxRecDepth 12000 in
private theorem bH536 : leafH pl1 3 keyH536 = true := by decide +kernel
set_option maxHeartbeats 30000000 in
set_option maxRecDepth 12000 in
private theorem bH843 : leafH pl1 3 keyH843 = true := by decide +kernel
set_option maxHeartbeats 30000000 in
set_option maxRecDepth 12000 in
private theorem bH813 : leafH pl1 4 keyH813 = true := by decide +kernel
set_option maxHeartbeats 30000000 in
set_option maxRecDepth 12000 in
private theorem bH24 : leafH pl1 4 keyH24 = true := by decide +kernel
set_option maxHeartbeats 30000000 in
set_option maxRecDepth 12000 in
private theorem bH467 : leafH pl1 4 keyH467 = true := by decide +kernel
set_option maxHeartbeats 30000000 in
set_option maxRecDepth 12000 in
private theorem bH700 : leafH pl1 4 keyH700 = true := by decide +kernel
set_option maxHeartbeats 30000000 in
set_option maxRecDepth 12000 in
private theorem bH324 : leafH pl1 4 keyH324 = true := by decide +kernel
set_option maxHeartbeats 30000000 in
set_option maxRecDepth 12000 in
private theorem bH1020 : leafH pl1 4 keyH1020 = true := by decide +kernel
set_option maxHeartbeats 30000000 in
set_option maxRecDepth 12000 in
private theorem bH1622 : leafH pl1 1 keyH1622 = true := by decide +kernel
set_option maxHeartbeats 30000000 in
set_option maxRecDepth 12000 in
private theorem bH1623 : leafH pl1 1 keyH1623 = true := by decide +kernel
set_option maxHeartbeats 30000000 in
set_option maxRecDepth 12000 in
private theorem bH1624 : leafH pl1 1 keyH1624 = true := by decide +kernel
set_option maxHeartbeats 30000000 in
set_option maxRecDepth 12000 in
private theorem bH1625 : leafH pl1 1 keyH1625 = true := by decide +kernel
set_option maxHeartbeats 30000000 in
set_option maxRecDepth 12000 in
private theorem bH1626 : leafH pl1 1 keyH1626 = true := by decide +kernel
set_option maxHeartbeats 30000000 in
set_option maxRecDepth 12000 in
private theorem bH1627 : leafH pl1 1 keyH1627 = true := by decide +kernel
set_option maxHeartbeats 30000000 in
set_option maxRecDepth 12000 in
private theorem bH1628 : leafH pl1 1 keyH1628 = true := by decide +kernel
set_option maxHeartbeats 30000000 in
set_option maxRecDepth 12000 in
private theorem bH1629 : leafH pl1 1 keyH1629 = true := by decide +kernel
set_option maxHeartbeats 30000000 in
set_option maxRecDepth 12000 in
private theorem bH1640 : leafH pl1 1 keyH1640 = true := by decide +kernel
set_option maxHeartbeats 30000000 in
set_option maxRecDepth 12000 in
private theorem bH1641 : leafH pl1 1 keyH1641 = true := by decide +kernel
set_option maxHeartbeats 30000000 in
set_option maxRecDepth 12000 in
private theorem bH1642 : leafH pl1 1 keyH1642 = true := by decide +kernel
set_option maxHeartbeats 30000000 in
set_option maxRecDepth 12000 in
private theorem bH1643 : leafH pl1 1 keyH1643 = true := by decide +kernel
set_option maxHeartbeats 30000000 in
set_option maxRecDepth 12000 in
private theorem bH1631 : leafH pl1 1 keyH1631 = true := by decide +kernel
set_option maxHeartbeats 30000000 in
set_option maxRecDepth 12000 in
private theorem bH1630 : leafH pl1 1 keyH1630 = true := by decide +kernel
set_option maxHeartbeats 30000000 in
set_option maxRecDepth 12000 in
private theorem bH1645 : leafH pl1 1 keyH1645 = true := by decide +kernel
set_option maxHeartbeats 30000000 in
set_option maxRecDepth 12000 in
private theorem bH1647 : leafH pl1 1 keyH1647 = true := by decide +kernel
set_option maxHeartbeats 30000000 in
set_option maxRecDepth 12000 in
private theorem bH1646 : leafH pl1 1 keyH1646 = true := by decide +kernel
set_option maxHeartbeats 30000000 in
set_option maxRecDepth 12000 in
private theorem bH1649 : leafH pl1 1 keyH1649 = true := by decide +kernel
set_option maxHeartbeats 30000000 in
set_option maxRecDepth 12000 in
private theorem bH1644 : leafH pl1 1 keyH1644 = true := by decide +kernel
set_option maxHeartbeats 30000000 in
set_option maxRecDepth 12000 in
private theorem bH1648 : leafH pl1 1 keyH1648 = true := by decide +kernel
set_option maxHeartbeats 30000000 in
set_option maxRecDepth 12000 in
private theorem bH1650 : leafH pl1 1 keyH1650 = true := by decide +kernel
set_option maxHeartbeats 30000000 in
set_option maxRecDepth 12000 in
private theorem bH1651 : leafH pl1 1 keyH1651 = true := by decide +kernel
set_option maxHeartbeats 30000000 in
set_option maxRecDepth 12000 in
private theorem bH1632 : leafH pl1 1 keyH1632 = true := by decide +kernel
set_option maxHeartbeats 30000000 in
set_option maxRecDepth 12000 in
private theorem bH1634 : leafH pl1 1 keyH1634 = true := by decide +kernel
set_option maxHeartbeats 30000000 in
set_option maxRecDepth 12000 in
private theorem bH1633 : leafH pl1 1 keyH1633 = true := by decide +kernel
set_option maxHeartbeats 30000000 in
set_option maxRecDepth 12000 in
private theorem bH1653 : leafH pl1 1 keyH1653 = true := by decide +kernel
set_option maxHeartbeats 30000000 in
set_option maxRecDepth 12000 in
private theorem bH1652 : leafH pl1 1 keyH1652 = true := by decide +kernel
set_option maxHeartbeats 30000000 in
set_option maxRecDepth 12000 in
private theorem bH1654 : leafH pl1 1 keyH1654 = true := by decide +kernel
set_option maxHeartbeats 30000000 in
set_option maxRecDepth 12000 in
private theorem bH1656 : leafH pl1 1 keyH1656 = true := by decide +kernel
set_option maxHeartbeats 30000000 in
set_option maxRecDepth 12000 in
private theorem bH1655 : leafH pl1 1 keyH1655 = true := by decide +kernel
set_option maxHeartbeats 30000000 in
set_option maxRecDepth 12000 in
private theorem bH1636 : leafH pl1 1 keyH1636 = true := by decide +kernel
set_option maxHeartbeats 30000000 in
set_option maxRecDepth 12000 in
private theorem bH1639 : leafH pl1 1 keyH1639 = true := by decide +kernel
set_option maxHeartbeats 30000000 in
set_option maxRecDepth 12000 in
private theorem bH1657 : leafH pl1 1 keyH1657 = true := by decide +kernel
set_option maxHeartbeats 30000000 in
set_option maxRecDepth 12000 in
private theorem bH1635 : leafH pl1 1 keyH1635 = true := by decide +kernel
set_option maxHeartbeats 30000000 in
set_option maxRecDepth 12000 in
private theorem bH1658 : leafH pl1 1 keyH1658 = true := by decide +kernel
set_option maxHeartbeats 30000000 in
set_option maxRecDepth 12000 in
private theorem bH1660 : leafH pl1 1 keyH1660 = true := by decide +kernel
set_option maxHeartbeats 30000000 in
set_option maxRecDepth 12000 in
private theorem bH1637 : leafH pl1 1 keyH1637 = true := by decide +kernel
set_option maxHeartbeats 30000000 in
set_option maxRecDepth 12000 in
private theorem bH1638 : leafH pl1 1 keyH1638 = true := by decide +kernel
set_option maxHeartbeats 30000000 in
set_option maxRecDepth 12000 in
private theorem bH1659 : leafH pl1 1 keyH1659 = true := by decide +kernel
set_option maxHeartbeats 30000000 in
set_option maxRecDepth 12000 in
private theorem bH1661 : leafH pl1 1 keyH1661 = true := by decide +kernel
set_option maxHeartbeats 30000000 in
set_option maxRecDepth 12000 in
private theorem bH1662 : leafH pl1 1 keyH1662 = true := by decide +kernel
set_option maxHeartbeats 30000000 in
set_option maxRecDepth 12000 in
private theorem bH1663 : leafH pl1 1 keyH1663 = true := by decide +kernel
set_option maxHeartbeats 30000000 in
set_option maxRecDepth 12000 in
private theorem bH1664 : leafH pl1 1 keyH1664 = true := by decide +kernel
set_option maxHeartbeats 30000000 in
set_option maxRecDepth 12000 in
private theorem bH1665 : leafH pl1 1 keyH1665 = true := by decide +kernel
set_option maxHeartbeats 30000000 in
set_option maxRecDepth 12000 in
private theorem bH1666 : leafH pl1 1 keyH1666 = true := by decide +kernel
set_option maxHeartbeats 30000000 in
set_option maxRecDepth 12000 in
private theorem bH1620 : leafH pl1 2 keyH1620 = true := by decide +kernel
set_option maxHeartbeats 30000000 in
set_option maxRecDepth 12000 in
private theorem bH1621 : leafH pl1 2 keyH1621 = true := by decide +kernel
set_option maxHeartbeats 30000000 in
set_option maxRecDepth 12000 in
private theorem bH1722 : leafH pl1 2 keyH1722 = true := by decide +kernel
set_option maxHeartbeats 30000000 in
set_option maxRecDepth 12000 in
private theorem bH1754 : leafH pl1 2 keyH1754 = true := by decide +kernel
set_option maxHeartbeats 30000000 in
set_option maxRecDepth 12000 in
private theorem bH1780 : leafH pl1 2 keyH1780 = true := by decide +kernel
set_option maxHeartbeats 30000000 in
set_option maxRecDepth 12000 in
private theorem bH1957 : leafH pl1 2 keyH1957 = true := by decide +kernel
set_option maxHeartbeats 30000000 in
set_option maxRecDepth 12000 in
private theorem bH1619 : leafH pl1 3 keyH1619 = true := by decide +kernel
set_option maxHeartbeats 30000000 in
set_option maxRecDepth 12000 in
private theorem bH1956 : leafH pl1 3 keyH1956 = true := by decide +kernel
set_option maxHeartbeats 30000000 in
set_option maxRecDepth 12000 in
private theorem bH2151 : leafH pl1 3 keyH2151 = true := by decide +kernel
set_option maxHeartbeats 30000000 in
set_option maxRecDepth 12000 in
private theorem bH2742 : leafH pl1 3 keyH2742 = true := by decide +kernel
set_option maxHeartbeats 30000000 in
set_option maxRecDepth 12000 in
private theorem bH2910 : leafH pl1 3 keyH2910 = true := by decide +kernel
set_option maxHeartbeats 30000000 in
set_option maxRecDepth 12000 in
private theorem bH1618 : leafH pl1 4 keyH1618 = true := by decide +kernel
set_option maxHeartbeats 30000000 in
set_option maxRecDepth 12000 in
private theorem bH2741 : leafH pl1 4 keyH2741 = true := by decide +kernel
set_option maxHeartbeats 30000000 in
set_option maxRecDepth 12000 in
private theorem bH3367 : leafH pl1 4 keyH3367 = true := by decide +kernel
set_option maxHeartbeats 30000000 in
set_option maxRecDepth 12000 in
private theorem bH2543 : leafH pl1 4 keyH2543 = true := by decide +kernel
set_option maxHeartbeats 30000000 in
set_option maxRecDepth 12000 in
private theorem bH3746 : leafH pl1 4 keyH3746 = true := by decide +kernel
set_option maxHeartbeats 30000000 in
set_option maxRecDepth 12000 in
private theorem bH2681 : leafH pl1 4 keyH2681 = true := by decide +kernel
set_option maxHeartbeats 30000000 in
set_option maxRecDepth 12000 in
private theorem bH4180 : leafH pl1 4 keyH4180 = true := by decide +kernel
set_option maxHeartbeats 30000000 in
set_option maxRecDepth 12000 in
private theorem bH4392 : leafH pl1 4 keyH4392 = true := by decide +kernel
set_option maxHeartbeats 30000000 in
set_option maxRecDepth 12000 in
private theorem bH4982 : leafH pl1 3 keyH4982 = true := by decide +kernel
set_option maxHeartbeats 30000000 in
set_option maxRecDepth 12000 in
private theorem bH4981 : leafH pl1 4 keyH4981 = true := by decide +kernel
set_option maxHeartbeats 30000000 in
set_option maxRecDepth 12000 in
private theorem bH5500 : leafH pl1 4 keyH5500 = true := by decide +kernel
set_option maxHeartbeats 30000000 in
set_option maxRecDepth 12000 in
private theorem bH6474 : leafH pl1 4 keyH6474 = true := by decide +kernel
set_option maxHeartbeats 30000000 in
set_option maxRecDepth 12000 in
private theorem bH23 : leafH pl1 5 keyH23 = true := by decide +kernel
set_option maxHeartbeats 30000000 in
set_option maxRecDepth 12000 in
private theorem bH4179 : leafH pl1 5 keyH4179 = true := by decide +kernel
set_option maxHeartbeats 30000000 in
set_option maxRecDepth 12000 in
private theorem bH1617 : leafH pl1 5 keyH1617 = true := by decide +kernel
set_option maxHeartbeats 30000000 in
set_option maxRecDepth 12000 in
private theorem bH4980 : leafH pl1 5 keyH4980 = true := by decide +kernel
set_option maxHeartbeats 30000000 in
set_option maxRecDepth 12000 in
private theorem bH6105 : leafH pl1 5 keyH6105 = true := by decide +kernel
set_option maxHeartbeats 30000000 in
set_option maxRecDepth 12000 in
private theorem bH6473 : leafH pl1 5 keyH6473 = true := by decide +kernel
set_option maxHeartbeats 30000000 in
set_option maxRecDepth 12000 in
private theorem bH4738 : leafH pl1 5 keyH4738 = true := by decide +kernel
set_option maxHeartbeats 30000000 in
set_option maxRecDepth 12000 in
private theorem bH1473 : leafH pl1 5 keyH1473 = true := by decide +kernel
set_option maxHeartbeats 30000000 in
set_option maxRecDepth 12000 in
private theorem bH7103 : leafH pl1 5 keyH7103 = true := by decide +kernel
set_option maxHeartbeats 30000000 in
set_option maxRecDepth 12000 in
private theorem bH6356 : leafH pl1 5 keyH6356 = true := by decide +kernel
set_option maxHeartbeats 30000000 in
set_option maxRecDepth 12000 in
private theorem bH4917 : leafH pl1 5 keyH4917 = true := by decide +kernel
set_option maxHeartbeats 30000000 in
set_option maxRecDepth 12000 in
private theorem bH7792 : leafH pl1 5 keyH7792 = true := by decide +kernel
set_option maxHeartbeats 30000000 in
set_option maxRecDepth 12000 in
private theorem bH7628 : leafH pl1 5 keyH7628 = true := by decide +kernel
set_option maxHeartbeats 30000000 in
set_option maxRecDepth 12000 in
private theorem bH8212 : leafH pl1 5 keyH8212 = true := by decide +kernel
set_option maxHeartbeats 30000000 in
set_option maxRecDepth 12000 in
private theorem bH8433 : leafH pl1 5 keyH8433 = true := by decide +kernel
set_option maxHeartbeats 30000000 in
set_option maxRecDepth 12000 in
private theorem bH9233 : leafH pl1 3 keyH9233 = true := by decide +kernel
set_option maxHeartbeats 30000000 in
set_option maxRecDepth 12000 in
private theorem bH9488 : leafH pl1 4 keyH9488 = true := by decide +kernel
set_option maxHeartbeats 30000000 in
set_option maxRecDepth 12000 in
private theorem bH9232 : leafH pl1 4 keyH9232 = true := by decide +kernel
set_option maxHeartbeats 30000000 in
set_option maxRecDepth 12000 in
private theorem bH9231 : leafH pl1 5 keyH9231 = true := by decide +kernel
set_option maxHeartbeats 30000000 in
set_option maxRecDepth 12000 in
private theorem bH9842 : leafH pl1 5 keyH9842 = true := by decide +kernel
set_option maxHeartbeats 30000000 in
set_option maxRecDepth 12000 in
private theorem bH10157 : leafH pl1 5 keyH10157 = true := by decide +kernel
set_option maxHeartbeats 30000000 in
set_option maxRecDepth 12000 in
private theorem bH10568 : leafH pl1 5 keyH10568 = true := by decide +kernel
set_option maxHeartbeats 30000000 in
set_option maxRecDepth 12000 in
private theorem bH10407 : leafH pl1 5 keyH10407 = true := by decide +kernel
set_option maxHeartbeats 30000000 in
set_option maxRecDepth 12000 in
private theorem bH11298 : leafH pl1 4 keyH11298 = true := by decide +kernel
set_option maxHeartbeats 30000000 in
set_option maxRecDepth 12000 in
private theorem bH11938 : leafH pl1 5 keyH11938 = true := by decide +kernel
set_option maxHeartbeats 30000000 in
set_option maxRecDepth 12000 in
private theorem bH11297 : leafH pl1 5 keyH11297 = true := by decide +kernel
set_option maxHeartbeats 30000000 in
set_option maxRecDepth 12000 in
private theorem bH11716 : leafH pl1 5 keyH11716 = true := by decide +kernel
set_option maxHeartbeats 30000000 in
set_option maxRecDepth 12000 in
private theorem bH12241 : leafH pl1 5 keyH12241 = true := by decide +kernel
set_option maxHeartbeats 30000000 in
set_option maxRecDepth 12000 in
private theorem bH12542 : leafH pl1 5 keyH12542 = true := by decide +kernel
set_option maxHeartbeats 30000000 in
set_option maxRecDepth 12000 in
private theorem bH12814 : leafH pl1 5 keyH12814 = true := by decide +kernel
set_option maxHeartbeats 30000000 in
set_option maxRecDepth 12000 in
private theorem bH8663 : leafH pl1 6 keyH8663 = true := by decide +kernel
set_option maxHeartbeats 30000000 in
set_option maxRecDepth 12000 in
private theorem bH3 : leafH pl1 6 keyH3 = true := by decide +kernel
set_option maxHeartbeats 30000000 in
set_option maxRecDepth 12000 in
private theorem bH7612 : leafH pl1 6 keyH7612 = true := by decide +kernel
set_option maxHeartbeats 30000000 in
set_option maxRecDepth 12000 in
private theorem bH9230 : leafH pl1 6 keyH9230 = true := by decide +kernel
set_option maxHeartbeats 30000000 in
set_option maxRecDepth 12000 in
private theorem bH13394 : leafH pl1 6 keyH13394 = true := by decide +kernel
set_option maxHeartbeats 30000000 in
set_option maxRecDepth 12000 in
private theorem bH11296 : leafH pl1 6 keyH11296 = true := by decide +kernel
set_option maxHeartbeats 30000000 in
set_option maxRecDepth 12000 in
private theorem bH10999 : leafH pl1 6 keyH10999 = true := by decide +kernel
set_option maxHeartbeats 30000000 in
set_option maxRecDepth 12000 in
private theorem bH12541 : leafH pl1 6 keyH12541 = true := by decide +kernel
set_option maxHeartbeats 30000000 in
set_option maxRecDepth 12000 in
private theorem bH7516 : leafH pl1 6 keyH7516 = true := by decide +kernel
set_option maxHeartbeats 30000000 in
set_option maxRecDepth 12000 in
private theorem bH14015 : leafH pl1 6 keyH14015 = true := by decide +kernel
set_option maxHeartbeats 30000000 in
set_option maxRecDepth 12000 in
private theorem bH13740 : leafH pl1 6 keyH13740 = true := by decide +kernel
set_option maxHeartbeats 30000000 in
set_option maxRecDepth 12000 in
private theorem bH13125 : leafH pl1 6 keyH13125 = true := by decide +kernel
set_option maxHeartbeats 30000000 in
set_option maxRecDepth 12000 in
private theorem bH9164 : leafH pl1 6 keyH9164 = true := by decide +kernel
set_option maxHeartbeats 30000000 in
set_option maxRecDepth 12000 in
private theorem bH13263 : leafH pl1 6 keyH13263 = true := by decide +kernel
set_option maxHeartbeats 30000000 in
set_option maxRecDepth 12000 in
private theorem bH9075 : leafH pl1 6 keyH9075 = true := by decide +kernel
set_option maxHeartbeats 30000000 in
set_option maxRecDepth 12000 in
private theorem bH13901 : leafH pl1 6 keyH13901 = true := by decide +kernel
set_option maxHeartbeats 30000000 in
set_option maxRecDepth 12000 in
private theorem bH10958 : leafH pl1 6 keyH10958 = true := by decide +kernel
set_option maxHeartbeats 30000000 in
set_option maxRecDepth 12000 in
private theorem bH9046 : leafH pl1 6 keyH9046 = true := by decide +kernel
set_option maxHeartbeats 30000000 in
set_option maxRecDepth 12000 in
private theorem bH14338 : leafH pl1 6 keyH14338 = true := by decide +kernel
set_option maxHeartbeats 30000000 in
set_option maxRecDepth 12000 in
private theorem bH14220 : leafH pl1 6 keyH14220 = true := by decide +kernel
set_option maxHeartbeats 30000000 in
set_option maxRecDepth 12000 in
private theorem bH14531 : leafH pl1 2 keyH14531 = true := by decide +kernel
set_option maxHeartbeats 30000000 in
set_option maxRecDepth 12000 in
private theorem bH14530 : leafH pl1 3 keyH14530 = true := by decide +kernel
set_option maxHeartbeats 30000000 in
set_option maxRecDepth 12000 in
private theorem bH14608 : leafH pl1 3 keyH14608 = true := by decide +kernel
set_option maxHeartbeats 30000000 in
set_option maxRecDepth 12000 in
private theorem bH14559 : leafH pl1 3 keyH14559 = true := by decide +kernel
set_option maxHeartbeats 30000000 in
set_option maxRecDepth 12000 in
private theorem bH14585 : leafH pl1 3 keyH14585 = true := by decide +kernel
set_option maxHeartbeats 30000000 in
set_option maxRecDepth 12000 in
private theorem bH14810 : leafH pl1 3 keyH14810 = true := by decide +kernel
set_option maxHeartbeats 30000000 in
set_option maxRecDepth 12000 in
private theorem bH14783 : leafH pl1 3 keyH14783 = true := by decide +kernel
set_option maxHeartbeats 30000000 in
set_option maxRecDepth 12000 in
private theorem bH14782 : leafH pl1 4 keyH14782 = true := by decide +kernel
set_option maxHeartbeats 30000000 in
set_option maxRecDepth 12000 in
private theorem bH14529 : leafH pl1 4 keyH14529 = true := by decide +kernel
set_option maxHeartbeats 30000000 in
set_option maxRecDepth 12000 in
private theorem bH14983 : leafH pl1 4 keyH14983 = true := by decide +kernel
set_option maxHeartbeats 30000000 in
set_option maxRecDepth 12000 in
private theorem bH15108 : leafH pl1 4 keyH15108 = true := by decide +kernel
set_option maxHeartbeats 30000000 in
set_option maxRecDepth 12000 in
private theorem bH15521 : leafH pl1 3 keyH15521 = true := by decide +kernel
set_option maxHeartbeats 30000000 in
set_option maxRecDepth 12000 in
private theorem bH15601 : leafH pl1 3 keyH15601 = true := by decide +kernel
set_option maxHeartbeats 30000000 in
set_option maxRecDepth 12000 in
private theorem bH15520 : leafH pl1 4 keyH15520 = true := by decide +kernel
set_option maxHeartbeats 30000000 in
set_option maxRecDepth 12000 in
private theorem bH15813 : leafH pl1 4 keyH15813 = true := by decide +kernel
set_option maxHeartbeats 30000000 in
set_option maxRecDepth 12000 in
private theorem bH16006 : leafH pl1 4 keyH16006 = true := by decide +kernel
set_option maxHeartbeats 30000000 in
set_option maxRecDepth 12000 in
private theorem bH16338 : leafH pl1 5 keyH16338 = true := by decide +kernel
set_option maxHeartbeats 30000000 in
set_option maxRecDepth 12000 in
private theorem bH14528 : leafH pl1 5 keyH14528 = true := by decide +kernel
set_option maxHeartbeats 30000000 in
set_option maxRecDepth 12000 in
private theorem bH16783 : leafH pl1 5 keyH16783 = true := by decide +kernel
set_option maxHeartbeats 30000000 in
set_option maxRecDepth 12000 in
private theorem bH15515 : leafH pl1 5 keyH15515 = true := by decide +kernel
set_option maxHeartbeats 30000000 in
set_option maxRecDepth 12000 in
private theorem bH15419 : leafH pl1 5 keyH15419 = true := by decide +kernel
set_option maxHeartbeats 30000000 in
set_option maxRecDepth 12000 in
private theorem bH17149 : leafH pl1 5 keyH17149 = true := by decide +kernel
set_option maxHeartbeats 30000000 in
set_option maxRecDepth 12000 in
private theorem bH17584 : leafH pl1 5 keyH17584 = true := by decide +kernel
set_option maxHeartbeats 30000000 in
set_option maxRecDepth 12000 in
private theorem bH18245 : leafH pl1 5 keyH18245 = true := by decide +kernel
set_option maxHeartbeats 30000000 in
set_option maxRecDepth 12000 in
private theorem bH18628 : leafH pl1 5 keyH18628 = true := by decide +kernel
set_option maxHeartbeats 30000000 in
set_option maxRecDepth 12000 in
private theorem bH19133 : leafH pl1 5 keyH19133 = true := by decide +kernel
set_option maxHeartbeats 30000000 in
set_option maxRecDepth 12000 in
private theorem bH14514 : leafH pl1 6 keyH14514 = true := by decide +kernel
set_option maxHeartbeats 30000000 in
set_option maxRecDepth 12000 in
private theorem bH17572 : leafH pl1 6 keyH17572 = true := by decide +kernel
set_option maxHeartbeats 30000000 in
set_option maxRecDepth 12000 in
private theorem bH18244 : leafH pl1 6 keyH18244 = true := by decide +kernel
set_option maxHeartbeats 30000000 in
set_option maxRecDepth 12000 in
private theorem bH17968 : leafH pl1 6 keyH17968 = true := by decide +kernel
set_option maxHeartbeats 30000000 in
set_option maxRecDepth 12000 in
private theorem bH19127 : leafH pl1 6 keyH19127 = true := by decide +kernel
set_option maxHeartbeats 30000000 in
set_option maxRecDepth 12000 in
private theorem bH19665 : leafH pl1 6 keyH19665 = true := by decide +kernel
set_option maxHeartbeats 30000000 in
set_option maxRecDepth 12000 in
private theorem bH20072 : leafH pl1 6 keyH20072 = true := by decide +kernel
set_option maxHeartbeats 30000000 in
set_option maxRecDepth 12000 in
private theorem bH18989 : leafH pl1 6 keyH18989 = true := by decide +kernel
set_option maxHeartbeats 30000000 in
set_option maxRecDepth 12000 in
private theorem bH17517 : leafH pl1 6 keyH17517 = true := by decide +kernel
set_option maxHeartbeats 30000000 in
set_option maxRecDepth 12000 in
private theorem bH19909 : leafH pl1 6 keyH19909 = true := by decide +kernel
set_option maxHeartbeats 30000000 in
set_option maxRecDepth 12000 in
private theorem bH18208 : leafH pl1 6 keyH18208 = true := by decide +kernel
set_option maxHeartbeats 30000000 in
set_option maxRecDepth 12000 in
private theorem bH18166 : leafH pl1 6 keyH18166 = true := by decide +kernel
set_option maxHeartbeats 30000000 in
set_option maxRecDepth 12000 in
private theorem bH20330 : leafH pl1 6 keyH20330 = true := by decide +kernel
set_option maxHeartbeats 30000000 in
set_option maxRecDepth 12000 in
private theorem bH20528 : leafH pl1 4 keyH20528 = true := by decide +kernel
set_option maxHeartbeats 30000000 in
set_option maxRecDepth 12000 in
private theorem bH20484 : leafH pl1 4 keyH20484 = true := by decide +kernel
set_option maxHeartbeats 30000000 in
set_option maxRecDepth 12000 in
private theorem bH20761 : leafH pl1 3 keyH20761 = true := by decide +kernel
set_option maxHeartbeats 30000000 in
set_option maxRecDepth 12000 in
private theorem bH20760 : leafH pl1 4 keyH20760 = true := by decide +kernel
set_option maxHeartbeats 30000000 in
set_option maxRecDepth 12000 in
private theorem bH20943 : leafH pl1 4 keyH20943 = true := by decide +kernel
set_option maxHeartbeats 30000000 in
set_option maxRecDepth 12000 in
private theorem bH20759 : leafH pl1 5 keyH20759 = true := by decide +kernel
set_option maxHeartbeats 30000000 in
set_option maxRecDepth 12000 in
private theorem bH21538 : leafH pl1 5 keyH21538 = true := by decide +kernel
set_option maxHeartbeats 30000000 in
set_option maxRecDepth 12000 in
private theorem bH20483 : leafH pl1 5 keyH20483 = true := by decide +kernel
set_option maxHeartbeats 30000000 in
set_option maxRecDepth 12000 in
private theorem bH21355 : leafH pl1 5 keyH21355 = true := by decide +kernel
set_option maxHeartbeats 30000000 in
set_option maxRecDepth 12000 in
private theorem bH21974 : leafH pl1 5 keyH21974 = true := by decide +kernel
set_option maxHeartbeats 30000000 in
set_option maxRecDepth 12000 in
private theorem bH22202 : leafH pl1 5 keyH22202 = true := by decide +kernel
set_option maxHeartbeats 30000000 in
set_option maxRecDepth 12000 in
private theorem bH22935 : leafH pl1 5 keyH22935 = true := by decide +kernel
set_option maxHeartbeats 30000000 in
set_option maxRecDepth 12000 in
private theorem bH23519 : leafH pl1 5 keyH23519 = true := by decide +kernel
set_option maxHeartbeats 30000000 in
set_option maxRecDepth 12000 in
private theorem bH20466 : leafH pl1 6 keyH20466 = true := by decide +kernel
set_option maxHeartbeats 30000000 in
set_option maxRecDepth 12000 in
private theorem bH22480 : leafH pl1 6 keyH22480 = true := by decide +kernel
set_option maxHeartbeats 30000000 in
set_option maxRecDepth 12000 in
private theorem bH22934 : leafH pl1 6 keyH22934 = true := by decide +kernel
set_option maxHeartbeats 30000000 in
set_option maxRecDepth 12000 in
private theorem bH23518 : leafH pl1 6 keyH23518 = true := by decide +kernel
set_option maxHeartbeats 30000000 in
set_option maxRecDepth 12000 in
private theorem bH24025 : leafH pl1 6 keyH24025 = true := by decide +kernel
set_option maxHeartbeats 30000000 in
set_option maxRecDepth 12000 in
private theorem bH24311 : leafH pl1 6 keyH24311 = true := by decide +kernel
set_option maxHeartbeats 30000000 in
set_option maxRecDepth 12000 in
private theorem bH22756 : leafH pl1 6 keyH22756 = true := by decide +kernel
set_option maxHeartbeats 30000000 in
set_option maxRecDepth 12000 in
private theorem bH24590 : leafH pl1 6 keyH24590 = true := by decide +kernel
set_option maxHeartbeats 30000000 in
set_option maxRecDepth 12000 in
private theorem bH22419 : leafH pl1 6 keyH22419 = true := by decide +kernel
set_option maxHeartbeats 30000000 in
set_option maxRecDepth 12000 in
private theorem bH23443 : leafH pl1 6 keyH23443 = true := by decide +kernel
set_option maxHeartbeats 30000000 in
set_option maxRecDepth 12000 in
private theorem bH22888 : leafH pl1 6 keyH22888 = true := by decide +kernel
set_option maxHeartbeats 30000000 in
set_option maxRecDepth 12000 in
private theorem bH24484 : leafH pl1 6 keyH24484 = true := by decide +kernel
set_option maxHeartbeats 30000000 in
set_option maxRecDepth 12000 in
private theorem bH25050 : leafH pl1 4 keyH25050 = true := by decide +kernel
set_option maxHeartbeats 30000000 in
set_option maxRecDepth 12000 in
private theorem bH25049 : leafH pl1 5 keyH25049 = true := by decide +kernel
set_option maxHeartbeats 30000000 in
set_option maxRecDepth 12000 in
private theorem bH24900 : leafH pl1 5 keyH24900 = true := by decide +kernel
set_option maxHeartbeats 30000000 in
set_option maxRecDepth 12000 in
private theorem bH25376 : leafH pl1 5 keyH25376 = true := by decide +kernel
set_option maxHeartbeats 30000000 in
set_option maxRecDepth 12000 in
private theorem bH24883 : leafH pl1 6 keyH24883 = true := by decide +kernel
set_option maxHeartbeats 30000000 in
set_option maxRecDepth 12000 in
private theorem bH25803 : leafH pl1 6 keyH25803 = true := by decide +kernel
set_option maxHeartbeats 30000000 in
set_option maxRecDepth 12000 in
private theorem bH26011 : leafH pl1 6 keyH26011 = true := by decide +kernel
set_option maxHeartbeats 30000000 in
set_option maxRecDepth 12000 in
private theorem bH26294 : leafH pl1 6 keyH26294 = true := by decide +kernel
set_option maxHeartbeats 30000000 in
set_option maxRecDepth 12000 in
private theorem bH26574 : leafH pl1 6 keyH26574 = true := by decide +kernel
set_option maxHeartbeats 30000000 in
set_option maxRecDepth 12000 in
private theorem bH26731 : leafH pl1 6 keyH26731 = true := by decide +kernel
set_option maxHeartbeats 30000000 in
set_option maxRecDepth 12000 in
private theorem bH25908 : leafH pl1 6 keyH25908 = true := by decide +kernel
set_option maxHeartbeats 30000000 in
set_option maxRecDepth 12000 in
private theorem bH25761 : leafH pl1 6 keyH25761 = true := by decide +kernel
set_option maxHeartbeats 30000000 in
set_option maxRecDepth 12000 in
private theorem bH27041 : leafH pl1 6 keyH27041 = true := by decide +kernel
set_option maxHeartbeats 30000000 in
set_option maxRecDepth 12000 in
private theorem bH27292 : leafH pl1 6 keyH27292 = true := by decide +kernel
set_option maxHeartbeats 30000000 in
set_option maxRecDepth 12000 in
private theorem bH28519 : leafH pl1 4 keyH28519 = true := by decide +kernel
set_option maxHeartbeats 30000000 in
set_option maxRecDepth 12000 in
private theorem bH28858 : leafH pl1 4 keyH28858 = true := by decide +kernel
set_option maxHeartbeats 30000000 in
set_option maxRecDepth 12000 in
private theorem bH28518 : leafH pl1 5 keyH28518 = true := by decide +kernel
set_option maxHeartbeats 30000000 in
set_option maxRecDepth 12000 in
private theorem bH29238 : leafH pl1 5 keyH29238 = true := by decide +kernel
set_option maxHeartbeats 30000000 in
set_option maxRecDepth 12000 in
private theorem bH29615 : leafH pl1 5 keyH29615 = true := by decide +kernel
set_option maxHeartbeats 30000000 in
set_option maxRecDepth 12000 in
private theorem bH30037 : leafH pl1 5 keyH30037 = true := by decide +kernel
set_option maxHeartbeats 30000000 in
set_option maxRecDepth 12000 in
private theorem bH29869 : leafH pl1 5 keyH29869 = true := by decide +kernel
set_option maxHeartbeats 30000000 in
set_option maxRecDepth 12000 in
private theorem bH30383 : leafH pl1 5 keyH30383 = true := by decide +kernel
set_option maxHeartbeats 30000000 in
set_option maxRecDepth 12000 in
private theorem bH30674 : leafH pl1 5 keyH30674 = true := by decide +kernel
set_option maxHeartbeats 30000000 in
set_option maxRecDepth 12000 in
private theorem bH30827 : leafH pl1 5 keyH30827 = true := by decide +kernel
set_option maxHeartbeats 30000000 in
set_option maxRecDepth 12000 in
private theorem bH31587 : leafH pl1 5 keyH31587 = true := by decide +kernel
set_option maxHeartbeats 30000000 in
set_option maxRecDepth 12000 in
private theorem bH28517 : leafH pl1 6 keyH28517 = true := by decide +kernel
set_option maxHeartbeats 30000000 in
set_option maxRecDepth 12000 in
private theorem bH31586 : leafH pl1 6 keyH31586 = true := by decide +kernel
set_option maxHeartbeats 30000000 in
set_option maxRecDepth 12000 in
private theorem bH30382 : leafH pl1 6 keyH30382 = true := by decide +kernel
set_option maxHeartbeats 30000000 in
set_option maxRecDepth 12000 in
private theorem bH32169 : leafH pl1 6 keyH32169 = true := by decide +kernel
set_option maxHeartbeats 30000000 in
set_option maxRecDepth 12000 in
private theorem bH31202 : leafH pl1 6 keyH31202 = true := by decide +kernel
set_option maxHeartbeats 30000000 in
set_option maxRecDepth 12000 in
private theorem bH32543 : leafH pl1 6 keyH32543 = true := by decide +kernel
set_option maxHeartbeats 30000000 in
set_option maxRecDepth 12000 in
private theorem bH31387 : leafH pl1 6 keyH31387 = true := by decide +kernel
set_option maxHeartbeats 30000000 in
set_option maxRecDepth 12000 in
private theorem bH32403 : leafH pl1 6 keyH32403 = true := by decide +kernel
set_option maxHeartbeats 30000000 in
set_option maxRecDepth 12000 in
private theorem bH32823 : leafH pl1 6 keyH32823 = true := by decide +kernel
set_option maxHeartbeats 30000000 in
set_option maxRecDepth 12000 in
private theorem bH32688 : leafH pl1 6 keyH32688 = true := by decide +kernel
set_option maxHeartbeats 30000000 in
set_option maxRecDepth 12000 in
private theorem bH33011 : leafH pl1 5 keyH33011 = true := by decide +kernel
set_option maxHeartbeats 30000000 in
set_option maxRecDepth 12000 in
private theorem bH33010 : leafH pl1 6 keyH33010 = true := by decide +kernel
set_option maxHeartbeats 30000000 in
set_option maxRecDepth 12000 in
private theorem bH33546 : leafH pl1 6 keyH33546 = true := by decide +kernel
set_option maxHeartbeats 30000000 in
set_option maxRecDepth 12000 in
private theorem bH33937 : leafH pl1 6 keyH33937 = true := by decide +kernel
set_option maxHeartbeats 30000000 in
set_option maxRecDepth 12000 in
private theorem bH34092 : leafH pl1 6 keyH34092 = true := by decide +kernel
set_option maxHeartbeats 30000000 in
set_option maxRecDepth 12000 in
private theorem bH34421 : leafH pl1 5 keyH34421 = true := by decide +kernel
set_option maxHeartbeats 30000000 in
set_option maxRecDepth 12000 in
private theorem bH34420 : leafH pl1 6 keyH34420 = true := by decide +kernel
set_option maxHeartbeats 30000000 in
set_option maxRecDepth 12000 in
private theorem bH35054 : leafH pl1 6 keyH35054 = true := by decide +kernel
set_option maxHeartbeats 30000000 in
set_option maxRecDepth 12000 in
private theorem bH34825 : leafH pl1 6 keyH34825 = true := by decide +kernel
set_option maxHeartbeats 30000000 in
set_option maxRecDepth 12000 in
private theorem bH35489 : leafH pl1 6 keyH35489 = true := by decide +kernel
set_option maxHeartbeats 30000000 in
set_option maxRecDepth 12000 in
private theorem bH36246 : leafH pl1 5 keyH36246 = true := by decide +kernel
set_option maxHeartbeats 30000000 in
set_option maxRecDepth 12000 in
private theorem bH36245 : leafH pl1 6 keyH36245 = true := by decide +kernel
set_option maxHeartbeats 30000000 in
set_option maxRecDepth 12000 in
private theorem bH36767 : leafH pl1 6 keyH36767 = true := by decide +kernel
set_option maxHeartbeats 30000000 in
set_option maxRecDepth 12000 in
private theorem bH37098 : leafH pl1 6 keyH37098 = true := by decide +kernel
set_option maxHeartbeats 30000000 in
set_option maxRecDepth 12000 in
private theorem bH37462 : leafH pl1 6 keyH37462 = true := by decide +kernel
set_option maxHeartbeats 30000000 in
set_option maxRecDepth 12000 in
private theorem bH27676 : leafH pl1 7 keyH27676 = true := by decide +kernel
set_option maxHeartbeats 30000000 in
set_option maxRecDepth 12000 in
private theorem bH27040 : leafH pl1 7 keyH27040 = true := by decide +kernel
set_option maxHeartbeats 30000000 in
set_option maxRecDepth 12000 in
private theorem bH24882 : leafH pl1 7 keyH24882 = true := by decide +kernel
set_option maxHeartbeats 30000000 in
set_option maxRecDepth 12000 in
private theorem bH20465 : leafH pl1 7 keyH20465 = true := by decide +kernel
set_option maxHeartbeats 30000000 in
set_option maxRecDepth 12000 in
private theorem bH14513 : leafH pl1 7 keyH14513 = true := by decide +kernel
set_option maxHeartbeats 30000000 in
set_option maxRecDepth 12000 in
private theorem bH2 : leafH pl1 7 keyH2 = true := by decide +kernel
set_option maxHeartbeats 30000000 in
set_option maxRecDepth 12000 in
private theorem bH33009 : leafH pl1 7 keyH33009 = true := by decide +kernel
set_option maxHeartbeats 30000000 in
set_option maxRecDepth 12000 in
private theorem bH28070 : leafH pl1 7 keyH28070 = true := by decide +kernel
set_option maxHeartbeats 30000000 in
set_option maxRecDepth 12000 in
private theorem bH34419 : leafH pl1 7 keyH34419 = true := by decide +kernel
set_option maxHeartbeats 30000000 in
set_option maxRecDepth 12000 in
private theorem bH37461 : leafH pl1 7 keyH37461 = true := by decide +kernel
set_option maxHeartbeats 30000000 in
set_option maxRecDepth 12000 in
private theorem bH36244 : leafH pl1 7 keyH36244 = true := by decide +kernel
set_option maxHeartbeats 30000000 in
set_option maxRecDepth 12000 in
private theorem bH28516 : leafH pl1 7 keyH28516 = true := by decide +kernel
set_option maxHeartbeats 30000000 in
set_option maxRecDepth 12000 in
private theorem bH35488 : leafH pl1 7 keyH35488 = true := by decide +kernel
set_option maxHeartbeats 30000000 in
set_option maxRecDepth 12000 in
private theorem bH38485 : leafH pl1 7 keyH38485 = true := by decide +kernel
set_option maxHeartbeats 30000000 in
set_option maxRecDepth 12000 in
private theorem bH35930 : leafH pl1 7 keyH35930 = true := by decide +kernel
set_option maxHeartbeats 30000000 in
set_option maxRecDepth 12000 in
private theorem bH38058 : leafH pl1 7 keyH38058 = true := by decide +kernel
set_option maxHeartbeats 30000000 in
set_option maxRecDepth 12000 in
private theorem bH28324 : leafH pl1 7 keyH28324 = true := by decide +kernel
set_option maxHeartbeats 30000000 in
set_option maxRecDepth 12000 in
private theorem bH38214 : leafH pl1 7 keyH38214 = true := by decide +kernel
set_option maxHeartbeats 30000000 in
set_option maxRecDepth 12000 in
private theorem bH38759 : leafH pl1 7 keyH38759 = true := by decide +kernel
set_option maxHeartbeats 30000000 in
set_option maxRecDepth 12000 in
private theorem bH36082 : leafH pl1 7 keyH36082 = true := by decide +kernel
set_option maxHeartbeats 30000000 in
set_option maxRecDepth 12000 in
private theorem bH38354 : leafH pl1 7 keyH38354 = true := by decide +kernel
set_option maxHeartbeats 30000000 in
set_option maxRecDepth 12000 in
private theorem bH28422 : leafH pl1 7 keyH28422 = true := by decide +kernel
set_option maxHeartbeats 30000000 in
set_option maxRecDepth 12000 in
private theorem bH39020 : leafH pl1 7 keyH39020 = true := by decide +kernel
set_option maxHeartbeats 30000000 in
set_option maxRecDepth 12000 in
private theorem bH36176 : leafH pl1 7 keyH36176 = true := by decide +kernel
set_option maxHeartbeats 30000000 in
set_option maxRecDepth 12000 in
private theorem bH38903 : leafH pl1 7 keyH38903 = true := by decide +kernel
set_option maxHeartbeats 30000000 in
set_option maxRecDepth 12000 in
private theorem bH1 : leafH pl1 8 keyH1 = true := by decide +kernel
set_option maxHeartbeats 30000000 in
set_option maxRecDepth 12000 in
private theorem layer10 : (rows1 0).all (leafH pl1 0) = true := rfl
set_option maxHeartbeats 30000000 in
set_option maxRecDepth 12000 in
private theorem layer11 : (rows1 1).all (leafH pl1 1) = true := by
  simp only [rows1,List.all_cons,List.all_nil,Bool.true_and, bH1622, bH1623, bH1624, bH1625, bH1626, bH1627, bH1628, bH1629, bH1640, bH1641, bH1642, bH1643, bH1631, bH1630, bH1645, bH1647, bH1646, bH1649, bH1644, bH1648, bH1650, bH1651, bH1632, bH1634, bH1633, bH1653, bH1652, bH1654, bH1656, bH1655, bH1636, bH1639, bH1657, bH1635, bH1658, bH1660, bH1637, bH1638, bH1659, bH1661, bH1662, bH1663, bH1664, bH1665, bH1666]
set_option maxHeartbeats 30000000 in
set_option maxRecDepth 12000 in
private theorem layer12 : (rows1 2).all (leafH pl1 2) = true := by
  simp only [rows1,List.all_cons,List.all_nil,Bool.true_and, bH26, bH27, bH1620, bH1621, bH1722, bH1754, bH1780, bH1957, bH14531]
set_option maxHeartbeats 30000000 in
set_option maxRecDepth 12000 in
private theorem layer13 : (rows1 3).all (leafH pl1 3) = true := by
  simp only [rows1,List.all_cons,List.all_nil,Bool.true_and, bH25, bH83, bH115, bH158, bH325, bH352, bH503, bH468, bH536, bH843, bH1619, bH1956, bH2151, bH2742, bH2910, bH4982, bH9233, bH14530, bH14608, bH14559, bH14585, bH14810, bH14783, bH15521, bH15601, bH20761]
set_option maxHeartbeats 30000000 in
set_option maxRecDepth 12000 in
private theorem layer14 : (rows1 4).all (leafH pl1 4) = true := by
  simp only [rows1,List.all_cons,List.all_nil,Bool.true_and, bH813, bH24, bH467, bH700, bH324, bH1020, bH1618, bH2741, bH3367, bH2543, bH3746, bH2681, bH4180, bH4392, bH4981, bH5500, bH6474, bH9488, bH9232, bH11298, bH14782, bH14529, bH14983, bH15108, bH15520, bH15813, bH16006, bH20528, bH20484, bH20760, bH20943, bH25050, bH28519, bH28858]
set_option maxHeartbeats 30000000 in
set_option maxRecDepth 12000 in
private theorem layer15 : (rows1 5).all (leafH pl1 5) = true := by
  simp only [rows1,List.all_cons,List.all_nil,Bool.true_and, bH23, bH4179, bH1617, bH4980, bH6105, bH6473, bH4738, bH1473, bH7103, bH6356, bH4917, bH7792, bH7628, bH8212, bH8433, bH9231, bH9842, bH10157, bH10568, bH10407, bH11938, bH11297, bH11716, bH12241, bH12542, bH12814, bH16338, bH14528, bH16783, bH15515, bH15419, bH17149, bH17584, bH18245, bH18628, bH19133, bH20759, bH21538, bH20483, bH21355, bH21974, bH22202, bH22935, bH23519, bH25049, bH24900, bH25376, bH28518, bH29238, bH29615, bH30037, bH29869, bH30383, bH30674, bH30827, bH31587, bH33011, bH34421, bH36246]
set_option maxHeartbeats 30000000 in
set_option maxRecDepth 12000 in
private theorem layer16 : (rows1 6).all (leafH pl1 6) = true := by
  simp only [rows1,List.all_cons,List.all_nil,Bool.true_and, bH8663, bH3, bH7612, bH9230, bH13394, bH11296, bH10999, bH12541, bH7516, bH14015, bH13740, bH13125, bH9164, bH13263, bH9075, bH13901, bH10958, bH9046, bH14338, bH14220, bH14514, bH17572, bH18244, bH17968, bH19127, bH19665, bH20072, bH18989, bH17517, bH19909, bH18208, bH18166, bH20330, bH20466, bH22480, bH22934, bH23518, bH24025, bH24311, bH22756, bH24590, bH22419, bH23443, bH22888, bH24484, bH24883, bH25803, bH26011, bH26294, bH26574, bH26731, bH25908, bH25761, bH27041, bH27292, bH28517, bH31586, bH30382, bH32169, bH31202, bH32543, bH31387, bH32403, bH32823, bH32688, bH33010, bH33546, bH33937, bH34092, bH34420, bH35054, bH34825, bH35489, bH36245, bH36767, bH37098, bH37462]
set_option maxHeartbeats 30000000 in
set_option maxRecDepth 12000 in
private theorem layer17 : (rows1 7).all (leafH pl1 7) = true := by
  simp only [rows1,List.all_cons,List.all_nil,Bool.true_and, bH27676, bH27040, bH24882, bH20465, bH14513, bH2, bH33009, bH28070, bH34419, bH37461, bH36244, bH28516, bH35488, bH38485, bH35930, bH38058, bH28324, bH38214, bH38759, bH36082, bH38354, bH28422, bH39020, bH36176, bH38903]
set_option maxHeartbeats 30000000 in
set_option maxRecDepth 12000 in
private theorem layer18 : (rows1 8).all (leafH pl1 8) = true := by
  simp only [rows1,List.all_cons,List.all_nil,Bool.true_and, bH1]
set_option maxHeartbeats 30000000 in
set_option maxRecDepth 12000 in
private theorem cert1 : completeH pl1 := by
  intro k hk
  interval_cases k
  · exact layer10
  · exact layer11
  · exact layer12
  · exact layer13
  · exact layer14
  · exact layer15
  · exact layer16
  · exact layer17
  · exact layer18
set_option maxHeartbeats 30000000 in
set_option maxRecDepth 12000 in
private theorem top1 : ([1] : List ℕ).all (trunkH pl1) = true := by decide +kernel
set_option maxHeartbeats 30000000 in
set_option maxRecDepth 12000 in
theorem tiny_one : Tiny (fun e => e = 1) := by
  refine tiny_of_group ?_ cert1 top1
  intro e _ _ se
  simp only [List.mem_singleton]; exact se
end
end DenseH1

open Finset
namespace DenseH1
theorem tiny_repackage {n : ℕ} (ab : n.Abundant)
    (small : weight n.properDivisors - n < 249) (pp : n.Pseudoperfect) :
    ∃ s ⊆ n.properDivisors.filter (· ≤ 248),
      (∑ d ∈ s, d) = weight n.properDivisors - n := by
  obtain ⟨_,T,sub,he⟩ := pp
  have eq := sum_sdiff (f := fun i => i) sub
  change n < weight n.properDivisors at ab
  let s := n.properDivisors \ T
  have hx : weight s = weight n.properDivisors - n := by
    unfold s weight
    unfold weight at ab
    omega
  refine ⟨s, ?_, hx⟩
  intro d hd
  have le : d ≤ weight s := by
    simpa using sum_le_sum_of_subset (f:=fun i => i) (singleton_subset_iff.mpr hd)
  exact mem_filter.mpr ⟨sdiff_subset hd,by omega⟩

theorem tinyFirst (h : Tiny (fun e => e = 1)) : OMA.R_Erdos470_erdos_470_variants_odd_weird_10_pow_21_R1_H1_R3_H1_R1.H2 := by
  intro n cap odd ab prim three five nine _E small
  refine tiny_repackage ab small (h n cap odd three five ab prim small ?_)
  intro e dv nd
  by_cases lo : e=0
  · subst e; exact (nd three).elim
  by_contra ne
  exact nine ((pow_dvd_pow 3 (show 2 ≤ e by omega)).trans dv)

end DenseH1

theorem OMA.solution : OMA.R_Erdos470_erdos_470_variants_odd_weird_10_pow_21_R1_H1_R3_H1_R1.H2 :=
  DenseH1.tinyFirst DenseH1.tiny_one
