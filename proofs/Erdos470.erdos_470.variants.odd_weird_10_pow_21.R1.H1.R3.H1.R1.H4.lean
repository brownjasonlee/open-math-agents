import OMAReductions.R_Erdos470_erdos_470_variants_odd_weird_10_pow_21_R1_H1_R3_H1_R1

/-!
Tiny excess certificate for odd primitive abundant multiples of 3 with
no factor 5 below 10^21. This file handles 3-adic exponent four or more.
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
private def keyH76129 : TinyKey := (4, 35855625078, 35853945600, 229, 904625697166532776746648320380374280103671755200316906558262375061821030299)
private def keyH76130 : TinyKey := (4, 37421372898, 37412812800, 239, 904625697166532776746648320380374280103671755200316906558262375061821030299)
private def keyH76132 : TinyKey := (4, 41179167666, 41154094080, 263, 904625697166532776746648320380374280103671755200316906558262375061821030299)
private def keyH76133 : TinyKey := (4, 42431765922, 42401187840, 271, 904625697166532776746648320380374280103671755200316906558262375061821030299)
private def keyH76131 : TinyKey := (4, 37734522462, 37724586240, 241, 904625697166532776746648320380374280103671755200316906558262375061821030299)
private def keyH76134 : TinyKey := (4, 43371214614, 43336508160, 277, 904625697166532776746648320380374280103671755200316906558262375061821030299)
private def keyH76128 : TinyKey := (4, 156574782, 155886720, 43, 904625697166532776746648320380374280103671755200316906558262375061821030299)
private def keyH76190 : TinyKey := (4, 171139878, 170058240, 47, 904625697166532776746648320380374280103671755200316906558262375061821030299)
private def keyH76238 : TinyKey := (4, 243965358, 240915840, 67, 904625697166532776746648320380374280103671755200316906558262375061821030299)
private def keyH76269 : TinyKey := (4, 265813002, 262173120, 73, 904625697166532776746648320380374280103671755200316906558262375061821030299)
private def keyH76468 : TinyKey := (4, 136643598, 136046592, 31, 904625697166532776746648320380374280103671755200316906558262375061821030299)
private def keyH76125 : TinyKey := (4, 3641274, 3542880, 19, 904625697166532776746648320380374280103671755200316906558262375061821030299)
private def keyH76467 : TinyKey := (4, 4407858, 4251456, 23, 904625697166532776746648320380374280103671755200316906558262375061821030299)
private def keyH76697 : TinyKey := (4, 5941026, 5668608, 31, 904625697166532776746648320380374280103671755200316906558262375061821030299)
private def keyH76608 : TinyKey := (4, 5557734, 5314320, 29, 904625697166532776746648320380374280103671755200316906558262375061821030299)
private def keyH76435 : TinyKey := (4, 69184206, 67491864, 19, 904625697166532776746648320380374280103671755200316906558262375061821030299)
private def keyH76827 : TinyKey := (4, 7090902, 6731472, 37, 904625697166532776746648320380374280103671755200316906558262375061821030299)
private def keyH77150 : TinyKey := (4, 143216262, 142644480, 23, 904625697166532776746648320380374280103671755200316906558262375061821276059)
private def keyH77189 : TinyKey := (4, 180577026, 178305600, 29, 904625697166532776746648320380374280103671755200316906558262375061821276059)
private def keyH77149 : TinyKey := (4, 6226794, 5943520, 19, 904625697166532776746648320380374280103671755200316906558262375061821276059)
private def keyH77372 : TinyKey := (4, 7537698, 7132224, 23, 904625697166532776746648320380374280103671755200316906558262375061821276059)
private def keyH77852 : TinyKey := (4, 68039617842, 68038164480, 103, 904625697166532776746648320380374280103671755200316906558262375061821013915)
private def keyH77851 : TinyKey := (4, 660578814, 654213120, 43, 904625697166532776746648320380374280103671755200316906558262375061821013915)
private def keyH77849 : TinyKey := (4, 15362298, 14868480, 31, 904625697166532776746648320380374280103671755200316906558262375061821013915)
private def keyH77746 : TinyKey := (4, 14371182, 13939200, 29, 904625697166532776746648320380374280103671755200316906558262375061821013915)
private def keyH78010 : TinyKey := (4, 21308994, 20444160, 43, 904625697166532776746648320380374280103671755200316906558262375061821013915)
private def keyH78324 : TinyKey := (4, 19369854, 18585600, 31, 904625697166532776746648320380374280103671755200316906558262375061821013915)
private def keyH77745 : TinyKey := (4, 495558, 464640, 23, 904625697166532776746648320380374280103671755200316906558262375061821013915)
private def keyH78323 : TinyKey := (4, 624834, 580800, 29, 904625697166532776746648320380374280103671755200316906558262375061821013915)
private def keyH78700 : TinyKey := (4, 667926, 619520, 31, 904625697166532776746648320380374280103671755200316906558262339877448925083)
private def keyH78980 : TinyKey := (4, 926478, 851840, 43, 904625697166532776746648320380374280103671755200316906558262335479402413979)
private def keyH78613 : TinyKey := (4, 18120186, 16862560, 29, 904625697166532776746648320380374280103671755200316906558262375061821013915)
private def keyH79664 : TinyKey := (4, 756378, 696960, 29, 904625697166532776746648320380374280103671755200316906558262375061821013915)
private def keyH79866 : TinyKey := (4, 808542, 743424, 31, 904625697166532776746648320380374280103671755200316906558262375061821013915)
private def keyH77148 : TinyKey := (4, 327726, 297176, 17, 904625697166532776746648320380374280103671755200316906558262375061812887451)
private def keyH77744 : TinyKey := (4, 21546, 19360, 19, 904625697166532776746648320380374280103671755200316906558262335479402413979)
private def keyH76106 : TinyKey := (4, 191646, 177144, 13, 904625697166532776746648320380374280103671755200316906558262375061821030299)
private def keyH79663 : TinyKey := (4, 26082, 23232, 23, 904625697166532776746648320380374280103671755200316906558262375061821013915)
private def keyH79299 : TinyKey := (4, 409374, 368808, 19, 904625697166532776746648320380374280103671755200316906558262335479402413979)
private def keyH80378 : TinyKey := (4, 32886, 29040, 29, 904625697166532776746648320380374280103671755200316906558262375061745516443)
private def keyH77021 : TinyKey := (4, 32388174, 29950888, 13, 904625697166532776746648320380374280103671755200316906558262375061821030299)
private def keyH80805 : TinyKey := (4, 35154, 30976, 31, 904625697166532776746648320380374280103671755200316906558244325478863945627)
private def keyH79543 : TinyKey := (4, 7778106, 7008320, 19, 904625697166532776746648320380374280103671755200316906558262335479402413979)
private def keyH80672 : TinyKey := (4, 953694, 843128, 29, 904625697166532776746648320380374280103671755200316906558262375061745516443)
private def keyH77696 : TinyKey := (4, 94712814, 85901288, 17, 904625697166532776746648320380374280103671755200316906558262375061812887451)
private def keyH81020 : TinyKey := (4, 41958, 36784, 37, 904625697166532776746648320380374280103671755200316906558262370663699005339)
private def keyH81240 : TinyKey := (4, 1341522, 1262151, 13, 904625697166532776746648320380374280103671755200316906558262375061821030299)
private def keyH81413 : TinyKey := (4, 182574, 165528, 23, 904625697166532776746648320380374280103671755200316906558262375061821013915)
private def keyH81337 : TinyKey := (4, 226717218, 213400077, 13, 904625697166532776746648320380374280103671755200316906558262375061821030299)
private def keyH81569 : TinyKey := (4, 230202, 206910, 29, 904625697166532776746648320380374280103671755200316906558262375061745516443)
private def keyH81950 : TinyKey := (4, 178422426, 177144000, 19, 904625697166532776746648320380374280103671755200316906558262375061821030299)
private def keyH82025 : TinyKey := (4, 291110274, 283430400, 31, 904625697166532776746648320380374280103671755200316906558262375061821030299)
private def keyH82280 : TinyKey := (4, 1044140706, 1022208000, 43, 904625697166532776746648320380374280103671755200316906558262375061821013915)
private def keyH82240 : TinyKey := (4, 24282342, 23232000, 23, 904625697166532776746648320380374280103671755200316906558262375061821013915)
private def keyH82381 : TinyKey := (4, 30616866, 29040000, 29, 904625697166532776746648320380374280103671755200316906558262375061821013915)
private def keyH82239 : TinyKey := (4, 1055754, 968000, 19, 904625697166532776746648320380374280103671755200316906558262335479402413979)
private def keyH82805 : TinyKey := (4, 1278018, 1161600, 23, 904625697166532776746648320380374280103671755200316906558262375061821013915)
private def keyH81949 : TinyKey := (4, 9390654, 8857200, 13, 904625697166532776746648320380374280103671755200316906558262375061821030299)
private def keyH82132 : TinyKey := (4, 16058574, 14858800, 17, 904625697166532776746648320380374280103671755200316906558262375061812887451)
private def keyH83053 : TinyKey := (4, 1611414, 1452000, 29, 904625697166532776746648320380374280103671755200316906558262375061745516443)
private def keyH82719 : TinyKey := (4, 20059326, 18440400, 19, 904625697166532776746648320380374280103671755200316906558262335479402413979)
private def keyH83475 : TinyKey := (4, 65734578, 62022543, 13, 904625697166532776746648320380374280103671755200316906558262375061821030299)
private def keyH83599 : TinyKey := (4, 7390278, 6778420, 19, 904625697166532776746648320380374280103671755200316906558262335479402413979)
private def keyH84431 : TinyKey := (4, 40014, 33880, 19, 904625697166532776746648320380374280103671755200316906558244360371234895387)
private def keyH84238 : TinyKey := (4, 608634, 520058, 17, 904625697166532776746648320380374280103671755200316906558262304379527198235)
private def keyH84888 : TinyKey := (4, 48438, 40656, 23, 904625697166532776746648320380374280103671755200316755146954531459507123739)
private def keyH85006 : TinyKey := (4, 1114074, 936782, 23, 904625697166532776746648320380374280103671755200316755146954531459507123739)
private def keyH83474 : TinyKey := (4, 388962, 338921, 7, 11209371203858055361894915556280844054418463667380121752892555163)
private def keyH81239 : TinyKey := (4, 7938, 6897, 7, 11209371203858055361894915556280844054418463667380121752892555163)
private def keyH81948 : TinyKey := (4, 55566, 48400, 7, 11209371203858055361894915556280844054418463667380121752892555163)
private def keyH76105 : TinyKey := (4, 1134, 968, 7, 11209371203858055361894915556280844054418463667380121752892555163)
private def keyH84237 : TinyKey := (4, 2106, 1694, 13, 805545728036147127618289504318834658044652449853222511192096511724984956443)
private def keyH85316 : TinyKey := (4, 27378, 22143, 13, 805545728036147127618289504318834658044652449853222511192096511724984956443)
private def keyH86172 : TinyKey := (4, 3078, 2420, 19, 684446083063876523805463780742058623958930414761917428688873224751925442075)
private def keyH85579 : TinyKey := (4, 355914, 287980, 13, 805545728036147127618289504318834658044652449853222511192096511724984956443)
private def keyH85924 : TinyKey := (4, 46818, 37147, 17, 840023717272506131365201021005506740717075877235491984982627723373800994331)
private def keyH83996 : TinyKey := (4, 2722734, 2372568, 7, 11209371203858055361894915556280844054418463667380121752892555163)
private def keyH84088 : TinyKey := (4, 19059138, 16608097, 7, 11209371203858055361894915556280844054418463667380121752892555163)
private def keyH85777 : TinyKey := (4, 4626882, 3743861, 13, 805545728036147127618289504318834658044652449853222511192096511724984956443)
private def keyH86537 : TinyKey := (4, 3726, 2904, 23, 392120996125916833888757964595906240985890980192860330467231918787938760219)
private def keyH84154 : TinyKey := (4, 133413966, 116256800, 7, 11209371203858055361894915556280844054418463667380121752892555163)
private def keyH86406 : TinyKey := (4, 58482, 46101, 19, 684446083063876523805463780742058623958930414761917428688873224751925442075)
private def keyH76104 : TinyKey := (4, 162, 121, 5, 4494906520212531647637953297761973787)
private def keyH86779 : TinyKey := (5, 983178, 893984, 17, 904625697166532776746648320380374280103671755200316906558262375061812887451)
private def keyH86976 : TinyKey := (5, 64638, 58240, 19, 904625697166532776746648320380374280103671755200316906558262335479402413979)
private def keyH88056 : TinyKey := (5, 101574, 87360, 19, 904625697166532776746648320380374280103671755200316906558262375027360464411)
private def keyH86778 : TinyKey := (5, 3402, 2912, 7, 381638966003340386393850315522365314975017365779552158621647061232098426779)
private def keyH87611 : TinyKey := (5, 166698, 145600, 7, 381638966003340386393850315522365314975017365779552158621647061232098426779)
private def keyH88011 : TinyKey := (5, 5346, 4368, 11, 387318240457023182979194724463905883905812500268104598115018014893873888795)
private def keyH88422 : TinyKey := (5, 58806, 48412, 11, 387318240457023182979194724463905883905812500268104598115018014893873888795)
private def keyH87835 : TinyKey := (5, 1166886, 1019564, 7, 381638966003340386393850315522365314975017365779552158621647061232098426779)
private def keyH88893 : TinyKey := (5, 140454, 111748, 17, 840023717272506131365201021005506740717075877235491984982627723373800994331)
private def keyH89088 : TinyKey := (5, 9234, 7280, 19, 839928624764374344808793960807435453351748997686971897003574570465675982363)
private def keyH88675 : TinyKey := (5, 646866, 532896, 11, 387318240457023182979194724463905883905812500268104598115018014893873888795)
private def keyH88779 : TinyKey := (5, 7115526, 5862220, 11, 387318240457023182979194724463905883905812500268104598115018014893873888795)
private def keyH89256 : TinyKey := (5, 175446, 138684, 19, 839928624764374344808793960807435453351748997686971897003574570465675982363)
private def keyH86777 : TinyKey := (5, 486, 364, 5, 381638965992131015189992260160470399423231428245346226601904892776967845403)
private def keyH89586 : TinyKey := (6, 98754001038, 98749839360, 691, 904625697166532776746648320380374280103671755200316906558262375061821325211)
private def keyH89587 : TinyKey := (6, 101326464162, 101318476800, 709, 904625697166532776746648320380374280103671755200316906558262375061821325211)
private def keyH89588 : TinyKey := (6, 104756414994, 104743326720, 733, 904625697166532776746648320380374280103671755200316906558262375061821325211)
private def keyH89589 : TinyKey := (6, 105613902702, 105599539200, 739, 904625697166532776746648320380374280103671755200316906558262375061821325211)
private def keyH89590 : TinyKey := (6, 107328878118, 107311964160, 751, 904625697166532776746648320380374280103671755200316906558262375061821325211)
private def keyH89616 : TinyKey := (6, 61818037974, 61806789120, 397, 904625697166532776746648320380374280103671755200316906558262375061821325211)
private def keyH89617 : TinyKey := (6, 63686593278, 63670310400, 409, 904625697166532776746648320380374280103671755200316906558262375061821325211)
private def keyH89622 : TinyKey := (6, 77700758058, 77646720000, 499, 904625697166532776746648320380374280103671755200316906558262375061821325211)
private def keyH89623 : TinyKey := (6, 81437868666, 81373762560, 523, 904625697166532776746648320380374280103671755200316906558262375061821325211)
private def keyH89618 : TinyKey := (6, 65555148582, 65533831680, 421, 904625697166532776746648320380374280103671755200316906558262375061821325211)
private def keyH89624 : TinyKey := (6, 84240701622, 84169044480, 541, 904625697166532776746648320380374280103671755200316906558262375061821325211)
private def keyH89625 : TinyKey := (6, 85174979274, 85100805120, 547, 904625697166532776746648320380374280103671755200316906558262375061821325211)
private def keyH89653 : TinyKey := (6, 45666553086, 45664665600, 271, 904625697166532776746648320380374280103671755200316906558262375061821325211)
private def keyH89654 : TinyKey := (6, 46677620682, 46671974400, 277, 904625697166532776746648320380374280103671755200316906558262375061821325211)
private def keyH89615 : TinyKey := (6, 155712942, 155293440, 73, 904625697166532776746648320380374280103671755200316906558262375061821325211)
private def keyH89585 : TinyKey := (6, 142914618, 142702080, 67, 904625697166532776746648320380374280103671755200316906558262375061821325211)
private def keyH89652 : TinyKey := (6, 168511266, 167884800, 79, 904625697166532776746648320380374280103671755200316906558262375061821325211)
private def keyH89584 : TinyKey := (6, 130116294, 130110720, 61, 904625697166532776746648320380374280103671755200316906558262375061821325211)
private def keyH89689 : TinyKey := (6, 219704562, 218250240, 103, 904625697166532776746648320380374280103671755200316906558262375061821325211)
private def keyH89583 : TinyKey := (6, 2133054, 2098560, 19, 904625697166532776746648320380374280103671755200316906558262375061821325211)
private def keyH89819 : TinyKey := (6, 3480246, 3357696, 31, 904625697166532776746648320380374280103671755200316906558262375061754216347)
private def keyH89557 : TinyKey := (6, 32444874, 32212896, 17, 904625697166532776746648320380374280103671755200316906558262375061821325211)
private def keyH90117 : TinyKey := (6, 32771466, 32003040, 19, 904625697166532776746648320380374280103671755200316906558262375061821030299)
private def keyH90176 : TinyKey := (6, 39670722, 38403648, 23, 904625697166532776746648320380374280103671755200316906558262375061821030299)
private def keyH90250 : TinyKey := (6, 53469234, 51204864, 31, 904625697166532776746648320380374280103671755200316906558262375061821030299)
private def keyH90211 : TinyKey := (6, 50019606, 48004560, 29, 904625697166532776746648320380374280103671755200316906558262375061821030299)
private def keyH90426 : TinyKey := (6, 56041146, 53688160, 19, 904625697166532776746648320380374280103671755200316906558262375061821276059)
private def keyH90612 : TinyKey := (6, 4460022, 4197120, 23, 904625697166532776746648320380374280103671755200316906558262375061821013915)
private def keyH90611 : TinyKey := (6, 193914, 174880, 19, 904625697166532776746648320380374280103671755200316906558262335479402413979)
private def keyH89556 : TinyKey := (6, 112266, 104928, 11, 904625697166532776746648320380374280103671755200316906558262375061754216347)
private def keyH90099 : TinyKey := (6, 1724814, 1600152, 13, 904625697166532776746648320380374280103671755200316906558262375061821030299)
private def keyH91289 : TinyKey := (6, 234738, 209856, 23, 904625697166532776746648320380374280103671755200316906558262375061821013915)
private def keyH90425 : TinyKey := (6, 2949534, 2684408, 17, 904625697166532776746648320380374280103671755200316906558262375061812887451)
private def keyH90016 : TinyKey := (6, 13584186, 12801216, 11, 904625697166532776746648320380374280103671755200316906558262375061754216347)
private def keyH91105 : TinyKey := (6, 3684366, 3331464, 19, 904625697166532776746648320380374280103671755200316906558262335479402413979)
private def keyH91565 : TinyKey := (6, 295974, 262320, 29, 904625697166532776746648320380374280103671755200316906558262375061745516443)
private def keyH90399 : TinyKey := (6, 291493566, 270548104, 13, 904625697166532776746648320380374280103671755200316906558262375061821030299)
private def keyH92005 : TinyKey := (6, 1643166, 1495224, 23, 904625697166532776746648320380374280103671755200316906558262375061821013915)
private def keyH92427 : TinyKey := (6, 2619992466, 2560243200, 31, 904625697166532776746648320380374280103671755200316906558262375061821030299)
private def keyH92500 : TinyKey := (6, 9501786, 8744000, 19, 904625697166532776746648320380374280103671755200316906558262335479402413979)
private def keyH92336 : TinyKey := (6, 5501034, 5246400, 11, 904625697166532776746648320380374280103671755200316906558262375061754216347)
private def keyH92413 : TinyKey := (6, 84515886, 80007600, 13, 904625697166532776746648320380374280103671755200316906558262375061821030299)
private def keyH92940 : TinyKey := (6, 66512502, 61229860, 19, 904625697166532776746648320380374280103671755200316906558262335479402413979)
private def keyH93284 : TinyKey := (6, 3961386, 3672480, 19, 904625697166532776746648320380374280103671755200316906558262375061821062683)
private def keyH93260 : TinyKey := (6, 208494, 183624, 13, 904625697166532776746648320380374280103671755200316906263114469843276135963)
private def keyH93788 : TinyKey := (6, 304722, 262320, 19, 904625697166532776746648320380374280103671755200316906558262375027360464411)
private def keyH94042 : TinyKey := (6, 2293434, 2035166, 13, 904625697166532776746648320380374280103671755200316906263114469843276135963)
private def keyH94895 : TinyKey := (6, 360126, 306040, 19, 904625697166532776746648320380374280103671755200316906558244360371234895387)
private def keyH94790 : TinyKey := (6, 5477706, 4697714, 17, 904625697166532776746648320380374280103671755200316906558262304379527198235)
private def keyH89555 : TinyKey := (6, 10206, 8744, 7, 381638966003340386393850315522365314975017365779552158621647061232098426779)
private def keyH91906 : TinyKey := (6, 71442, 62301, 7, 381638966003340386393850315522365314975017365779552158621647061232098426779)
private def keyH92335 : TinyKey := (6, 500094, 437200, 7, 381638966003340386393850315522365314975017365779552158621647061232098426779)
private def keyH92876 : TinyKey := (6, 3500658, 3061493, 7, 381638966003340386393850315522365314975017365779552158621647061232098426779)
private def keyH93259 : TinyKey := (6, 16038, 13116, 11, 387318240457023182979194724463905883905812500268104598115018014893873888795)
private def keyH94789 : TinyKey := (6, 18954, 15302, 13, 847950057590828351528288644336664702424512063378237366187015060556007831067)
private def keyH94041 : TinyKey := (6, 176418, 145369, 11, 387318240457023182979194724463905883905812500268104598115018014893873888795)
private def keyH94533 : TinyKey := (6, 1940598, 1600152, 11, 387318240457023182979194724463905883905812500268104598115018014893873888795)
private def keyH95343 : TinyKey := (6, 246402, 200019, 13, 847950057590828351528288644336664702424512063378237366187015060556007831067)
private def keyH94687 : TinyKey := (6, 21346578, 17602765, 11, 387318240457023182979194724463905883905812500268104598115018014893873888795)
private def keyH95501 : TinyKey := (6, 3203226, 2601340, 13, 847950057590828351528288644336664702424512063378237366187015060556007831067)
private def keyH95805 : TinyKey := (6, 27702, 21860, 19, 839928624764374344808793960807435453351748997686971897003574570465675982363)
private def keyH95671 : TinyKey := (6, 421362, 335551, 17, 840023717272506131365201021005506740717075877235491984982627723373800994331)
private def keyH93206 : TinyKey := (6, 171532242, 150021901, 7, 381638966003340386393850315522365314975017365779552158621647061232098426779)
private def keyH89554 : TinyKey := (6, 1458, 1093, 5, 381638965992131015189992260160470399423231428245346226601904892776967845403)
private def keyH96193 : TinyKey := (7, 659113686, 654950400, 103, 904625697166532776746648320380374280103671755200316906558262375061821325211)
private def keyH96181 : TinyKey := (7, 6399162, 6297600, 19, 904625697166532776746648320380374280103671755200316906558262375061821325211)
private def keyH96243 : TinyKey := (7, 10440738, 10076160, 31, 904625697166532776746648320380374280103671755200316906558262375061754216347)
private def keyH96155 : TinyKey := (7, 97334622, 96668160, 17, 904625697166532776746648320380374280103671755200316906558262375061821325211)
private def keyH96432 : TinyKey := (7, 98314398, 96038400, 19, 904625697166532776746648320380374280103671755200316906558262375061821030299)
private def keyH96577 : TinyKey := (7, 3866839074, 3866726400, 23, 904625697166532776746648320380374280103671755200316906558262375061821276059)
private def keyH96679 : TinyKey := (7, 13380066, 12595200, 23, 904625697166532776746648320380374280103671755200316906558262375061821013915)
private def keyH96678 : TinyKey := (7, 581742, 524800, 19, 904625697166532776746648320380374280103671755200316906558262335479402413979)
private def keyH96426 : TinyKey := (7, 5174442, 4801920, 13, 904625697166532776746648320380374280103671755200316906558262375061821030299)
private def keyH97177 : TinyKey := (7, 704214, 629760, 23, 904625697166532776746648320380374280103671755200316906558262375061821013915)
private def keyH96154 : TinyKey := (7, 336798, 314880, 11, 904625697166532776746648320380374280103671755200316906558262375061754216347)
private def keyH96575 : TinyKey := (7, 8848602, 8055680, 17, 904625697166532776746648320380374280103671755200316906558262375061812887451)
private def keyH96378 : TinyKey := (7, 40752558, 38415360, 11, 904625697166532776746648320380374280103671755200316906558262375061754216347)
private def keyH97396 : TinyKey := (7, 887922, 787200, 29, 904625697166532776746648320380374280103671755200316906558262375061745516443)
private def keyH97915 : TinyKey := (7, 16503102, 15744000, 11, 904625697166532776746648320380374280103671755200316906558262375061754216347)
private def keyH98532 : TinyKey := (7, 625482, 551040, 13, 904625697166532776746648320380374280103671755200316906263114469843276135963)
private def keyH97914 : TinyKey := (7, 1500282, 1312000, 7, 381638966003340386393850315522365314975017365779552158621647061232098426779)
private def keyH96153 : TinyKey := (7, 30618, 26240, 7, 381638966003340386393850315522365314975017365779552158621647061232098426779)
private def keyH97676 : TinyKey := (7, 214326, 186960, 7, 381638966003340386393850315522365314975017365779552158621647061232098426779)
private def keyH99371 : TinyKey := (7, 56862, 45920, 13, 847950057590828351528288644336664702424512063378237366187015060556007831067)
private def keyH98531 : TinyKey := (7, 48114, 39360, 11, 387318240457023182979194724463905883905812500268104598115018014893873888795)
private def keyH98992 : TinyKey := (7, 529254, 436240, 11, 387318240457023182979194724463905883905812500268104598115018014893873888795)
private def keyH98331 : TinyKey := (7, 10501974, 9187280, 7, 381638966003340386393850315522365314975017365779552158621647061232098426779)
private def keyH99212 : TinyKey := (7, 5821794, 4801920, 11, 387318240457023182979194724463905883905812500268104598115018014893873888795)
private def keyH99676 : TinyKey := (7, 739206, 600240, 13, 847950057590828351528288644336664702424512063378237366187015060556007831067)
private def keyH99942 : TinyKey := (7, 83106, 65600, 19, 839928624764374344808793960807435453351748997686971897003574570465675982363)
private def keyH99859 : TinyKey := (7, 1264086, 1006960, 17, 840023717272506131365201021005506740717075877235491984982627723373800994331)
private def keyH96152 : TinyKey := (7, 4374, 3280, 5, 381638965992131015189992260160470399423231428245346226601904892776967845403)
private def keyH100168 : TinyKey := (8, 292003866, 290033952, 17, 904625697166532776746648320380374280103671755200316906558262375061821325211)
private def keyH100387 : TinyKey := (8, 1745226, 1574560, 19, 904625697166532776746648320380374280103671755200316906558262335479402413979)
private def keyH100167 : TinyKey := (8, 1010394, 944736, 11, 904625697166532776746648320380374280103671755200316906558262375061754216347)
private def keyH100728 : TinyKey := (8, 2112642, 1889472, 23, 904625697166532776746648320380374280103671755200316906558262375061821013915)
private def keyH100312 : TinyKey := (8, 26545806, 24169496, 17, 904625697166532776746648320380374280103671755200316906558262375061812887451)
private def keyH100166 : TinyKey := (8, 91854, 78728, 7, 381638966003340386393850315522365314975017365779552158621647061232098426779)
private def keyH101262 : TinyKey := (8, 4500846, 3936400, 7, 381638966003340386393850315522365314975017365779552158621647061232098426779)
private def keyH101114 : TinyKey := (8, 642978, 560937, 7, 381638966003340386393850315522365314975017365779552158621647061232098426779)
private def keyH101604 : TinyKey := (8, 144342, 118092, 11, 387318240457023182979194724463905883905812500268104598115018014893873888795)
private def keyH101501 : TinyKey := (8, 31505922, 27564641, 7, 381638966003340386393850315522365314975017365779552158621647061232098426779)
private def keyH101776 : TinyKey := (8, 1587762, 1308853, 11, 387318240457023182979194724463905883905812500268104598115018014893873888795)
private def keyH100165 : TinyKey := (8, 13122, 9841, 5, 381638965992131015189992260160470399423231428245346226601904892776967845403)
private def keyH102223 : TinyKey := (9, 46569978, 43223136, 13, 904625697166532776746648320380374280103671755200316906558262375061821030299)
private def keyH102222 : TinyKey := (9, 275562, 236192, 7, 381638966003340386393850315522365314975017365779552158621647061232098426779)
private def keyH102952 : TinyKey := (9, 511758, 413336, 13, 847950057590828351528288644336664702424512063378237366187015060556007831067)
private def keyH102782 : TinyKey := (9, 13502538, 11809600, 7, 381638966003340386393850315522365314975017365779552158621647061232098426779)
private def keyH102664 : TinyKey := (9, 1928934, 1682868, 7, 381638966003340386393850315522365314975017365779552158621647061232098426779)
private def keyH102221 : TinyKey := (9, 39366, 29524, 5, 381638965992131015189992260160470399423231428245346226601904892776967845403)
private def keyH103433 : TinyKey := (10, 826686, 708584, 7, 381638966003340386393850315522365314975017365779552158621647061232098426779)
private def keyH103872 : TinyKey := (10, 1299078, 1062876, 11, 387318240457023182979194724463905883905812500268104598115018014893873888795)
private def keyH103775 : TinyKey := (10, 40507614, 35429200, 7, 381638966003340386393850315522365314975017365779552158621647061232098426779)
private def keyH103699 : TinyKey := (10, 5786802, 5048661, 7, 381638966003340386393850315522365314975017365779552158621647061232098426779)
private def keyH103432 : TinyKey := (10, 118098, 88573, 5, 381638965992131015189992260160470399423231428245346226601904892776967845403)
private def keyH104302 : TinyKey := (11, 354294, 265720, 5, 381638965992131015189992260160470399423231428245346226601904892776967845403)
private def keyH104646 : TinyKey := (12, 7440174, 6377288, 7, 381638966003340386393850315522365314975017365779552158621647061232098426779)
private def keyH104645 : TinyKey := (12, 1062882, 797161, 5, 381638965992131015189992260160470399423231428245346226601904892776967845403)
private def keyH105174 : TinyKey := (13, 3188646, 2391484, 5, 381638965992131015189992260160470399423231428245346226601904892776967845403)
private def keyH105475 : TinyKey := (14, 9565938, 7174453, 5, 381638965992131015189992260160470399423231428245346226601904892776967845403)
private def keyH105591 : TinyKey := (15, 28697814, 21523360, 5, 381638965992131015189992260160470399423231428245346226601904892776967845403)
private def keyH105718 : TinyKey := (16, 86093442, 64570081, 5, 381638965992131015189992260160470399423231428245346226601904892776967845403)
private def keyH105795 : TinyKey := (17, 258280326, 193710244, 5, 381638965992131015189992260160470399423231428245346226601904892776967845403)
private def keyH105821 : TinyKey := (18, 774840978, 581130733, 5, 381638965992131015189992260160470399423231428245346226601904892776967845403)
private def keyH105854 : TinyKey := (19, 2324522934, 1743392200, 5, 381638965992131015189992260160470399423231428245346226601904892776967845403)
private def keyH105868 : TinyKey := (20, 6973568802, 5230176601, 5, 381638965992131015189992260160470399423231428245346226601904892776967845403)
private def keyH105875 : TinyKey := (21, 20920706406, 15690529804, 5, 381638965992131015189992260160470399423231428245346226601904892776967845403)
private def rows3 : ℕ → List TinyKey
  | 2 => [keyH77852]
  | 3 => [keyH76129, keyH76130, keyH76132, keyH76133, keyH76131, keyH76134, keyH77851, keyH89586, keyH89587, keyH89588, keyH89589, keyH89590, keyH89616, keyH89617, keyH89622, keyH89623, keyH89618, keyH89624, keyH89625, keyH89653, keyH89654]
  | 4 => [keyH76128, keyH76190, keyH76238, keyH76269, keyH76468, keyH77150, keyH77189, keyH77849, keyH77746, keyH78010, keyH78324, keyH82280, keyH89615, keyH89585, keyH89652, keyH89584, keyH89689, keyH96193, keyH96577]
  | 5 => [keyH76125, keyH76467, keyH76697, keyH76608, keyH76435, keyH76827, keyH77149, keyH77372, keyH77745, keyH78323, keyH78700, keyH78980, keyH78613, keyH79664, keyH79866, keyH81950, keyH82025, keyH82240, keyH82381, keyH89583, keyH89819, keyH89557, keyH90117, keyH90176, keyH90250, keyH90211, keyH90426, keyH90612, keyH92427, keyH93284, keyH96181, keyH96243, keyH96155, keyH96432, keyH96679, keyH100168]
  | 6 => [keyH77148, keyH77744, keyH76106, keyH79663, keyH79299, keyH80378, keyH77021, keyH80805, keyH79543, keyH80672, keyH77696, keyH81020, keyH81240, keyH81413, keyH81337, keyH81569, keyH82239, keyH82805, keyH81949, keyH82132, keyH83053, keyH82719, keyH83475, keyH83599, keyH84431, keyH84238, keyH84888, keyH85006, keyH86779, keyH86976, keyH88056, keyH90611, keyH89556, keyH90099, keyH91289, keyH90425, keyH90016, keyH91105, keyH91565, keyH90399, keyH92005, keyH92500, keyH92336, keyH92413, keyH92940, keyH93260, keyH93788, keyH94042, keyH94895, keyH94790, keyH96678, keyH96426, keyH97177, keyH96154, keyH96575, keyH96378, keyH97396, keyH97915, keyH98532, keyH100387, keyH100167, keyH100728, keyH100312, keyH102223]
  | 7 => [keyH83474, keyH81239, keyH81948, keyH76105, keyH84237, keyH85316, keyH86172, keyH85579, keyH85924, keyH83996, keyH84088, keyH85777, keyH86537, keyH84154, keyH86406, keyH86778, keyH87611, keyH88011, keyH88422, keyH87835, keyH88893, keyH89088, keyH88675, keyH88779, keyH89256, keyH89555, keyH91906, keyH92335, keyH92876, keyH93259, keyH94789, keyH94041, keyH94533, keyH95343, keyH94687, keyH95501, keyH95805, keyH95671, keyH93206, keyH97914, keyH96153, keyH97676, keyH99371, keyH98531, keyH98992, keyH98331, keyH99212, keyH99676, keyH99942, keyH99859, keyH100166, keyH101262, keyH101114, keyH101604, keyH101501, keyH101776, keyH102222, keyH102952, keyH102782, keyH102664, keyH103433, keyH103872, keyH103775, keyH103699, keyH104646]
  | 8 => [keyH76104, keyH86777, keyH89554, keyH96152, keyH100165, keyH102221, keyH103432, keyH104302, keyH104645, keyH105174, keyH105475, keyH105591, keyH105718, keyH105795, keyH105821, keyH105854, keyH105868, keyH105875]
  | _ => []
private def flags3 : ℕ → ℕ
  | 2 => 3794275180128377091639574036764685364535950857523710002444946112771297432041422848
  | 3 => 26187174859923262568346046886727710254158005615564769098765285970216749875415433738350791571104474444636027595846661922400286497786174429583204232986624
  | 4 => 13093562821804624835259188435885865985903693175656270577577817764589835749908469302412514831091746633931760534926997370418562540582656535356152263737352
  | 5 => 422360884495021792284875883278175408949524909522147905883398984718551311595831591900747053536767922438121092145908537794159964693611967033847830299792
  | 6 => 916606910329024521835064212987002263013689721149603116692616281620274770316201002185645498986113549684060228171661817601183042290518602631065239208067072
  | 7 => 1639993431291665851689921395543235415582119569468453617549632256185403000236714947648541517044037649223432748009223685466683544985983551412653732659200
  | 8 => 12986473970058813375439912711939624508593727783513908057981360683830783636810785559428206353180935161318541433297112832170707286219968268197439734784
  | _ => 0
private def pl3 : TinyPlan := ⟨rows3,flags3⟩

section
set_option maxHeartbeats 30000000 in
set_option maxRecDepth 12000 in
private theorem bH76129 : leafH pl3 3 keyH76129 = true := by decide +kernel
set_option maxHeartbeats 30000000 in
set_option maxRecDepth 12000 in
private theorem bH76130 : leafH pl3 3 keyH76130 = true := by decide +kernel
set_option maxHeartbeats 30000000 in
set_option maxRecDepth 12000 in
private theorem bH76132 : leafH pl3 3 keyH76132 = true := by decide +kernel
set_option maxHeartbeats 30000000 in
set_option maxRecDepth 12000 in
private theorem bH76133 : leafH pl3 3 keyH76133 = true := by decide +kernel
set_option maxHeartbeats 30000000 in
set_option maxRecDepth 12000 in
private theorem bH76131 : leafH pl3 3 keyH76131 = true := by decide +kernel
set_option maxHeartbeats 30000000 in
set_option maxRecDepth 12000 in
private theorem bH76134 : leafH pl3 3 keyH76134 = true := by decide +kernel
set_option maxHeartbeats 30000000 in
set_option maxRecDepth 12000 in
private theorem bH76128 : leafH pl3 4 keyH76128 = true := by decide +kernel
set_option maxHeartbeats 30000000 in
set_option maxRecDepth 12000 in
private theorem bH76190 : leafH pl3 4 keyH76190 = true := by decide +kernel
set_option maxHeartbeats 30000000 in
set_option maxRecDepth 12000 in
private theorem bH76238 : leafH pl3 4 keyH76238 = true := by decide +kernel
set_option maxHeartbeats 30000000 in
set_option maxRecDepth 12000 in
private theorem bH76269 : leafH pl3 4 keyH76269 = true := by decide +kernel
set_option maxHeartbeats 30000000 in
set_option maxRecDepth 12000 in
private theorem bH76468 : leafH pl3 4 keyH76468 = true := by decide +kernel
set_option maxHeartbeats 30000000 in
set_option maxRecDepth 12000 in
private theorem bH76125 : leafH pl3 5 keyH76125 = true := by decide +kernel
set_option maxHeartbeats 30000000 in
set_option maxRecDepth 12000 in
private theorem bH76467 : leafH pl3 5 keyH76467 = true := by decide +kernel
set_option maxHeartbeats 30000000 in
set_option maxRecDepth 12000 in
private theorem bH76697 : leafH pl3 5 keyH76697 = true := by decide +kernel
set_option maxHeartbeats 30000000 in
set_option maxRecDepth 12000 in
private theorem bH76608 : leafH pl3 5 keyH76608 = true := by decide +kernel
set_option maxHeartbeats 30000000 in
set_option maxRecDepth 12000 in
private theorem bH76435 : leafH pl3 5 keyH76435 = true := by decide +kernel
set_option maxHeartbeats 30000000 in
set_option maxRecDepth 12000 in
private theorem bH76827 : leafH pl3 5 keyH76827 = true := by decide +kernel
set_option maxHeartbeats 30000000 in
set_option maxRecDepth 12000 in
private theorem bH77150 : leafH pl3 4 keyH77150 = true := by decide +kernel
set_option maxHeartbeats 30000000 in
set_option maxRecDepth 12000 in
private theorem bH77189 : leafH pl3 4 keyH77189 = true := by decide +kernel
set_option maxHeartbeats 30000000 in
set_option maxRecDepth 12000 in
private theorem bH77149 : leafH pl3 5 keyH77149 = true := by decide +kernel
set_option maxHeartbeats 30000000 in
set_option maxRecDepth 12000 in
private theorem bH77372 : leafH pl3 5 keyH77372 = true := by decide +kernel
set_option maxHeartbeats 30000000 in
set_option maxRecDepth 12000 in
private theorem bH77852 : leafH pl3 2 keyH77852 = true := by decide +kernel
set_option maxHeartbeats 30000000 in
set_option maxRecDepth 12000 in
private theorem bH77851 : leafH pl3 3 keyH77851 = true := by decide +kernel
set_option maxHeartbeats 30000000 in
set_option maxRecDepth 12000 in
private theorem bH77849 : leafH pl3 4 keyH77849 = true := by decide +kernel
set_option maxHeartbeats 30000000 in
set_option maxRecDepth 12000 in
private theorem bH77746 : leafH pl3 4 keyH77746 = true := by decide +kernel
set_option maxHeartbeats 30000000 in
set_option maxRecDepth 12000 in
private theorem bH78010 : leafH pl3 4 keyH78010 = true := by decide +kernel
set_option maxHeartbeats 30000000 in
set_option maxRecDepth 12000 in
private theorem bH78324 : leafH pl3 4 keyH78324 = true := by decide +kernel
set_option maxHeartbeats 30000000 in
set_option maxRecDepth 12000 in
private theorem bH77745 : leafH pl3 5 keyH77745 = true := by decide +kernel
set_option maxHeartbeats 30000000 in
set_option maxRecDepth 12000 in
private theorem bH78323 : leafH pl3 5 keyH78323 = true := by decide +kernel
set_option maxHeartbeats 30000000 in
set_option maxRecDepth 12000 in
private theorem bH78700 : leafH pl3 5 keyH78700 = true := by decide +kernel
set_option maxHeartbeats 30000000 in
set_option maxRecDepth 12000 in
private theorem bH78980 : leafH pl3 5 keyH78980 = true := by decide +kernel
set_option maxHeartbeats 30000000 in
set_option maxRecDepth 12000 in
private theorem bH78613 : leafH pl3 5 keyH78613 = true := by decide +kernel
set_option maxHeartbeats 30000000 in
set_option maxRecDepth 12000 in
private theorem bH79664 : leafH pl3 5 keyH79664 = true := by decide +kernel
set_option maxHeartbeats 30000000 in
set_option maxRecDepth 12000 in
private theorem bH79866 : leafH pl3 5 keyH79866 = true := by decide +kernel
set_option maxHeartbeats 30000000 in
set_option maxRecDepth 12000 in
private theorem bH77148 : leafH pl3 6 keyH77148 = true := by decide +kernel
set_option maxHeartbeats 30000000 in
set_option maxRecDepth 12000 in
private theorem bH77744 : leafH pl3 6 keyH77744 = true := by decide +kernel
set_option maxHeartbeats 30000000 in
set_option maxRecDepth 12000 in
private theorem bH76106 : leafH pl3 6 keyH76106 = true := by decide +kernel
set_option maxHeartbeats 30000000 in
set_option maxRecDepth 12000 in
private theorem bH79663 : leafH pl3 6 keyH79663 = true := by decide +kernel
set_option maxHeartbeats 30000000 in
set_option maxRecDepth 12000 in
private theorem bH79299 : leafH pl3 6 keyH79299 = true := by decide +kernel
set_option maxHeartbeats 30000000 in
set_option maxRecDepth 12000 in
private theorem bH80378 : leafH pl3 6 keyH80378 = true := by decide +kernel
set_option maxHeartbeats 30000000 in
set_option maxRecDepth 12000 in
private theorem bH77021 : leafH pl3 6 keyH77021 = true := by decide +kernel
set_option maxHeartbeats 30000000 in
set_option maxRecDepth 12000 in
private theorem bH80805 : leafH pl3 6 keyH80805 = true := by decide +kernel
set_option maxHeartbeats 30000000 in
set_option maxRecDepth 12000 in
private theorem bH79543 : leafH pl3 6 keyH79543 = true := by decide +kernel
set_option maxHeartbeats 30000000 in
set_option maxRecDepth 12000 in
private theorem bH80672 : leafH pl3 6 keyH80672 = true := by decide +kernel
set_option maxHeartbeats 30000000 in
set_option maxRecDepth 12000 in
private theorem bH77696 : leafH pl3 6 keyH77696 = true := by decide +kernel
set_option maxHeartbeats 30000000 in
set_option maxRecDepth 12000 in
private theorem bH81020 : leafH pl3 6 keyH81020 = true := by decide +kernel
set_option maxHeartbeats 30000000 in
set_option maxRecDepth 12000 in
private theorem bH81240 : leafH pl3 6 keyH81240 = true := by decide +kernel
set_option maxHeartbeats 30000000 in
set_option maxRecDepth 12000 in
private theorem bH81413 : leafH pl3 6 keyH81413 = true := by decide +kernel
set_option maxHeartbeats 30000000 in
set_option maxRecDepth 12000 in
private theorem bH81337 : leafH pl3 6 keyH81337 = true := by decide +kernel
set_option maxHeartbeats 30000000 in
set_option maxRecDepth 12000 in
private theorem bH81569 : leafH pl3 6 keyH81569 = true := by decide +kernel
set_option maxHeartbeats 30000000 in
set_option maxRecDepth 12000 in
private theorem bH81950 : leafH pl3 5 keyH81950 = true := by decide +kernel
set_option maxHeartbeats 30000000 in
set_option maxRecDepth 12000 in
private theorem bH82025 : leafH pl3 5 keyH82025 = true := by decide +kernel
set_option maxHeartbeats 30000000 in
set_option maxRecDepth 12000 in
private theorem bH82280 : leafH pl3 4 keyH82280 = true := by decide +kernel
set_option maxHeartbeats 30000000 in
set_option maxRecDepth 12000 in
private theorem bH82240 : leafH pl3 5 keyH82240 = true := by decide +kernel
set_option maxHeartbeats 30000000 in
set_option maxRecDepth 12000 in
private theorem bH82381 : leafH pl3 5 keyH82381 = true := by decide +kernel
set_option maxHeartbeats 30000000 in
set_option maxRecDepth 12000 in
private theorem bH82239 : leafH pl3 6 keyH82239 = true := by decide +kernel
set_option maxHeartbeats 30000000 in
set_option maxRecDepth 12000 in
private theorem bH82805 : leafH pl3 6 keyH82805 = true := by decide +kernel
set_option maxHeartbeats 30000000 in
set_option maxRecDepth 12000 in
private theorem bH81949 : leafH pl3 6 keyH81949 = true := by decide +kernel
set_option maxHeartbeats 30000000 in
set_option maxRecDepth 12000 in
private theorem bH82132 : leafH pl3 6 keyH82132 = true := by decide +kernel
set_option maxHeartbeats 30000000 in
set_option maxRecDepth 12000 in
private theorem bH83053 : leafH pl3 6 keyH83053 = true := by decide +kernel
set_option maxHeartbeats 30000000 in
set_option maxRecDepth 12000 in
private theorem bH82719 : leafH pl3 6 keyH82719 = true := by decide +kernel
set_option maxHeartbeats 30000000 in
set_option maxRecDepth 12000 in
private theorem bH83475 : leafH pl3 6 keyH83475 = true := by decide +kernel
set_option maxHeartbeats 30000000 in
set_option maxRecDepth 12000 in
private theorem bH83599 : leafH pl3 6 keyH83599 = true := by decide +kernel
set_option maxHeartbeats 30000000 in
set_option maxRecDepth 12000 in
private theorem bH84431 : leafH pl3 6 keyH84431 = true := by decide +kernel
set_option maxHeartbeats 30000000 in
set_option maxRecDepth 12000 in
private theorem bH84238 : leafH pl3 6 keyH84238 = true := by decide +kernel
set_option maxHeartbeats 30000000 in
set_option maxRecDepth 12000 in
private theorem bH84888 : leafH pl3 6 keyH84888 = true := by decide +kernel
set_option maxHeartbeats 30000000 in
set_option maxRecDepth 12000 in
private theorem bH85006 : leafH pl3 6 keyH85006 = true := by decide +kernel
set_option maxHeartbeats 30000000 in
set_option maxRecDepth 12000 in
private theorem bH83474 : leafH pl3 7 keyH83474 = true := by decide +kernel
set_option maxHeartbeats 30000000 in
set_option maxRecDepth 12000 in
private theorem bH81239 : leafH pl3 7 keyH81239 = true := by decide +kernel
set_option maxHeartbeats 30000000 in
set_option maxRecDepth 12000 in
private theorem bH81948 : leafH pl3 7 keyH81948 = true := by decide +kernel
set_option maxHeartbeats 30000000 in
set_option maxRecDepth 12000 in
private theorem bH76105 : leafH pl3 7 keyH76105 = true := by decide +kernel
set_option maxHeartbeats 30000000 in
set_option maxRecDepth 12000 in
private theorem bH84237 : leafH pl3 7 keyH84237 = true := by decide +kernel
set_option maxHeartbeats 30000000 in
set_option maxRecDepth 12000 in
private theorem bH85316 : leafH pl3 7 keyH85316 = true := by decide +kernel
set_option maxHeartbeats 30000000 in
set_option maxRecDepth 12000 in
private theorem bH86172 : leafH pl3 7 keyH86172 = true := by decide +kernel
set_option maxHeartbeats 30000000 in
set_option maxRecDepth 12000 in
private theorem bH85579 : leafH pl3 7 keyH85579 = true := by decide +kernel
set_option maxHeartbeats 30000000 in
set_option maxRecDepth 12000 in
private theorem bH85924 : leafH pl3 7 keyH85924 = true := by decide +kernel
set_option maxHeartbeats 30000000 in
set_option maxRecDepth 12000 in
private theorem bH83996 : leafH pl3 7 keyH83996 = true := by decide +kernel
set_option maxHeartbeats 30000000 in
set_option maxRecDepth 12000 in
private theorem bH84088 : leafH pl3 7 keyH84088 = true := by decide +kernel
set_option maxHeartbeats 30000000 in
set_option maxRecDepth 12000 in
private theorem bH85777 : leafH pl3 7 keyH85777 = true := by decide +kernel
set_option maxHeartbeats 30000000 in
set_option maxRecDepth 12000 in
private theorem bH86537 : leafH pl3 7 keyH86537 = true := by decide +kernel
set_option maxHeartbeats 30000000 in
set_option maxRecDepth 12000 in
private theorem bH84154 : leafH pl3 7 keyH84154 = true := by decide +kernel
set_option maxHeartbeats 30000000 in
set_option maxRecDepth 12000 in
private theorem bH86406 : leafH pl3 7 keyH86406 = true := by decide +kernel
set_option maxHeartbeats 30000000 in
set_option maxRecDepth 12000 in
private theorem bH76104 : leafH pl3 8 keyH76104 = true := by decide +kernel
set_option maxHeartbeats 30000000 in
set_option maxRecDepth 12000 in
private theorem bH86779 : leafH pl3 6 keyH86779 = true := by decide +kernel
set_option maxHeartbeats 30000000 in
set_option maxRecDepth 12000 in
private theorem bH86976 : leafH pl3 6 keyH86976 = true := by decide +kernel
set_option maxHeartbeats 30000000 in
set_option maxRecDepth 12000 in
private theorem bH88056 : leafH pl3 6 keyH88056 = true := by decide +kernel
set_option maxHeartbeats 30000000 in
set_option maxRecDepth 12000 in
private theorem bH86778 : leafH pl3 7 keyH86778 = true := by decide +kernel
set_option maxHeartbeats 30000000 in
set_option maxRecDepth 12000 in
private theorem bH87611 : leafH pl3 7 keyH87611 = true := by decide +kernel
set_option maxHeartbeats 30000000 in
set_option maxRecDepth 12000 in
private theorem bH88011 : leafH pl3 7 keyH88011 = true := by decide +kernel
set_option maxHeartbeats 30000000 in
set_option maxRecDepth 12000 in
private theorem bH88422 : leafH pl3 7 keyH88422 = true := by decide +kernel
set_option maxHeartbeats 30000000 in
set_option maxRecDepth 12000 in
private theorem bH87835 : leafH pl3 7 keyH87835 = true := by decide +kernel
set_option maxHeartbeats 30000000 in
set_option maxRecDepth 12000 in
private theorem bH88893 : leafH pl3 7 keyH88893 = true := by decide +kernel
set_option maxHeartbeats 30000000 in
set_option maxRecDepth 12000 in
private theorem bH89088 : leafH pl3 7 keyH89088 = true := by decide +kernel
set_option maxHeartbeats 30000000 in
set_option maxRecDepth 12000 in
private theorem bH88675 : leafH pl3 7 keyH88675 = true := by decide +kernel
set_option maxHeartbeats 30000000 in
set_option maxRecDepth 12000 in
private theorem bH88779 : leafH pl3 7 keyH88779 = true := by decide +kernel
set_option maxHeartbeats 30000000 in
set_option maxRecDepth 12000 in
private theorem bH89256 : leafH pl3 7 keyH89256 = true := by decide +kernel
set_option maxHeartbeats 30000000 in
set_option maxRecDepth 12000 in
private theorem bH86777 : leafH pl3 8 keyH86777 = true := by decide +kernel
set_option maxHeartbeats 30000000 in
set_option maxRecDepth 12000 in
private theorem bH89586 : leafH pl3 3 keyH89586 = true := by decide +kernel
set_option maxHeartbeats 30000000 in
set_option maxRecDepth 12000 in
private theorem bH89587 : leafH pl3 3 keyH89587 = true := by decide +kernel
set_option maxHeartbeats 30000000 in
set_option maxRecDepth 12000 in
private theorem bH89588 : leafH pl3 3 keyH89588 = true := by decide +kernel
set_option maxHeartbeats 30000000 in
set_option maxRecDepth 12000 in
private theorem bH89589 : leafH pl3 3 keyH89589 = true := by decide +kernel
set_option maxHeartbeats 30000000 in
set_option maxRecDepth 12000 in
private theorem bH89590 : leafH pl3 3 keyH89590 = true := by decide +kernel
set_option maxHeartbeats 30000000 in
set_option maxRecDepth 12000 in
private theorem bH89616 : leafH pl3 3 keyH89616 = true := by decide +kernel
set_option maxHeartbeats 30000000 in
set_option maxRecDepth 12000 in
private theorem bH89617 : leafH pl3 3 keyH89617 = true := by decide +kernel
set_option maxHeartbeats 30000000 in
set_option maxRecDepth 12000 in
private theorem bH89622 : leafH pl3 3 keyH89622 = true := by decide +kernel
set_option maxHeartbeats 30000000 in
set_option maxRecDepth 12000 in
private theorem bH89623 : leafH pl3 3 keyH89623 = true := by decide +kernel
set_option maxHeartbeats 30000000 in
set_option maxRecDepth 12000 in
private theorem bH89618 : leafH pl3 3 keyH89618 = true := by decide +kernel
set_option maxHeartbeats 30000000 in
set_option maxRecDepth 12000 in
private theorem bH89624 : leafH pl3 3 keyH89624 = true := by decide +kernel
set_option maxHeartbeats 30000000 in
set_option maxRecDepth 12000 in
private theorem bH89625 : leafH pl3 3 keyH89625 = true := by decide +kernel
set_option maxHeartbeats 30000000 in
set_option maxRecDepth 12000 in
private theorem bH89653 : leafH pl3 3 keyH89653 = true := by decide +kernel
set_option maxHeartbeats 30000000 in
set_option maxRecDepth 12000 in
private theorem bH89654 : leafH pl3 3 keyH89654 = true := by decide +kernel
set_option maxHeartbeats 30000000 in
set_option maxRecDepth 12000 in
private theorem bH89615 : leafH pl3 4 keyH89615 = true := by decide +kernel
set_option maxHeartbeats 30000000 in
set_option maxRecDepth 12000 in
private theorem bH89585 : leafH pl3 4 keyH89585 = true := by decide +kernel
set_option maxHeartbeats 30000000 in
set_option maxRecDepth 12000 in
private theorem bH89652 : leafH pl3 4 keyH89652 = true := by decide +kernel
set_option maxHeartbeats 30000000 in
set_option maxRecDepth 12000 in
private theorem bH89584 : leafH pl3 4 keyH89584 = true := by decide +kernel
set_option maxHeartbeats 30000000 in
set_option maxRecDepth 12000 in
private theorem bH89689 : leafH pl3 4 keyH89689 = true := by decide +kernel
set_option maxHeartbeats 30000000 in
set_option maxRecDepth 12000 in
private theorem bH89583 : leafH pl3 5 keyH89583 = true := by decide +kernel
set_option maxHeartbeats 30000000 in
set_option maxRecDepth 12000 in
private theorem bH89819 : leafH pl3 5 keyH89819 = true := by decide +kernel
set_option maxHeartbeats 30000000 in
set_option maxRecDepth 12000 in
private theorem bH89557 : leafH pl3 5 keyH89557 = true := by decide +kernel
set_option maxHeartbeats 30000000 in
set_option maxRecDepth 12000 in
private theorem bH90117 : leafH pl3 5 keyH90117 = true := by decide +kernel
set_option maxHeartbeats 30000000 in
set_option maxRecDepth 12000 in
private theorem bH90176 : leafH pl3 5 keyH90176 = true := by decide +kernel
set_option maxHeartbeats 30000000 in
set_option maxRecDepth 12000 in
private theorem bH90250 : leafH pl3 5 keyH90250 = true := by decide +kernel
set_option maxHeartbeats 30000000 in
set_option maxRecDepth 12000 in
private theorem bH90211 : leafH pl3 5 keyH90211 = true := by decide +kernel
set_option maxHeartbeats 30000000 in
set_option maxRecDepth 12000 in
private theorem bH90426 : leafH pl3 5 keyH90426 = true := by decide +kernel
set_option maxHeartbeats 30000000 in
set_option maxRecDepth 12000 in
private theorem bH90612 : leafH pl3 5 keyH90612 = true := by decide +kernel
set_option maxHeartbeats 30000000 in
set_option maxRecDepth 12000 in
private theorem bH90611 : leafH pl3 6 keyH90611 = true := by decide +kernel
set_option maxHeartbeats 30000000 in
set_option maxRecDepth 12000 in
private theorem bH89556 : leafH pl3 6 keyH89556 = true := by decide +kernel
set_option maxHeartbeats 30000000 in
set_option maxRecDepth 12000 in
private theorem bH90099 : leafH pl3 6 keyH90099 = true := by decide +kernel
set_option maxHeartbeats 30000000 in
set_option maxRecDepth 12000 in
private theorem bH91289 : leafH pl3 6 keyH91289 = true := by decide +kernel
set_option maxHeartbeats 30000000 in
set_option maxRecDepth 12000 in
private theorem bH90425 : leafH pl3 6 keyH90425 = true := by decide +kernel
set_option maxHeartbeats 30000000 in
set_option maxRecDepth 12000 in
private theorem bH90016 : leafH pl3 6 keyH90016 = true := by decide +kernel
set_option maxHeartbeats 30000000 in
set_option maxRecDepth 12000 in
private theorem bH91105 : leafH pl3 6 keyH91105 = true := by decide +kernel
set_option maxHeartbeats 30000000 in
set_option maxRecDepth 12000 in
private theorem bH91565 : leafH pl3 6 keyH91565 = true := by decide +kernel
set_option maxHeartbeats 30000000 in
set_option maxRecDepth 12000 in
private theorem bH90399 : leafH pl3 6 keyH90399 = true := by decide +kernel
set_option maxHeartbeats 30000000 in
set_option maxRecDepth 12000 in
private theorem bH92005 : leafH pl3 6 keyH92005 = true := by decide +kernel
set_option maxHeartbeats 30000000 in
set_option maxRecDepth 12000 in
private theorem bH92427 : leafH pl3 5 keyH92427 = true := by decide +kernel
set_option maxHeartbeats 30000000 in
set_option maxRecDepth 12000 in
private theorem bH92500 : leafH pl3 6 keyH92500 = true := by decide +kernel
set_option maxHeartbeats 30000000 in
set_option maxRecDepth 12000 in
private theorem bH92336 : leafH pl3 6 keyH92336 = true := by decide +kernel
set_option maxHeartbeats 30000000 in
set_option maxRecDepth 12000 in
private theorem bH92413 : leafH pl3 6 keyH92413 = true := by decide +kernel
set_option maxHeartbeats 30000000 in
set_option maxRecDepth 12000 in
private theorem bH92940 : leafH pl3 6 keyH92940 = true := by decide +kernel
set_option maxHeartbeats 30000000 in
set_option maxRecDepth 12000 in
private theorem bH93284 : leafH pl3 5 keyH93284 = true := by decide +kernel
set_option maxHeartbeats 30000000 in
set_option maxRecDepth 12000 in
private theorem bH93260 : leafH pl3 6 keyH93260 = true := by decide +kernel
set_option maxHeartbeats 30000000 in
set_option maxRecDepth 12000 in
private theorem bH93788 : leafH pl3 6 keyH93788 = true := by decide +kernel
set_option maxHeartbeats 30000000 in
set_option maxRecDepth 12000 in
private theorem bH94042 : leafH pl3 6 keyH94042 = true := by decide +kernel
set_option maxHeartbeats 30000000 in
set_option maxRecDepth 12000 in
private theorem bH94895 : leafH pl3 6 keyH94895 = true := by decide +kernel
set_option maxHeartbeats 30000000 in
set_option maxRecDepth 12000 in
private theorem bH94790 : leafH pl3 6 keyH94790 = true := by decide +kernel
set_option maxHeartbeats 30000000 in
set_option maxRecDepth 12000 in
private theorem bH89555 : leafH pl3 7 keyH89555 = true := by decide +kernel
set_option maxHeartbeats 30000000 in
set_option maxRecDepth 12000 in
private theorem bH91906 : leafH pl3 7 keyH91906 = true := by decide +kernel
set_option maxHeartbeats 30000000 in
set_option maxRecDepth 12000 in
private theorem bH92335 : leafH pl3 7 keyH92335 = true := by decide +kernel
set_option maxHeartbeats 30000000 in
set_option maxRecDepth 12000 in
private theorem bH92876 : leafH pl3 7 keyH92876 = true := by decide +kernel
set_option maxHeartbeats 30000000 in
set_option maxRecDepth 12000 in
private theorem bH93259 : leafH pl3 7 keyH93259 = true := by decide +kernel
set_option maxHeartbeats 30000000 in
set_option maxRecDepth 12000 in
private theorem bH94789 : leafH pl3 7 keyH94789 = true := by decide +kernel
set_option maxHeartbeats 30000000 in
set_option maxRecDepth 12000 in
private theorem bH94041 : leafH pl3 7 keyH94041 = true := by decide +kernel
set_option maxHeartbeats 30000000 in
set_option maxRecDepth 12000 in
private theorem bH94533 : leafH pl3 7 keyH94533 = true := by decide +kernel
set_option maxHeartbeats 30000000 in
set_option maxRecDepth 12000 in
private theorem bH95343 : leafH pl3 7 keyH95343 = true := by decide +kernel
set_option maxHeartbeats 30000000 in
set_option maxRecDepth 12000 in
private theorem bH94687 : leafH pl3 7 keyH94687 = true := by decide +kernel
set_option maxHeartbeats 30000000 in
set_option maxRecDepth 12000 in
private theorem bH95501 : leafH pl3 7 keyH95501 = true := by decide +kernel
set_option maxHeartbeats 30000000 in
set_option maxRecDepth 12000 in
private theorem bH95805 : leafH pl3 7 keyH95805 = true := by decide +kernel
set_option maxHeartbeats 30000000 in
set_option maxRecDepth 12000 in
private theorem bH95671 : leafH pl3 7 keyH95671 = true := by decide +kernel
set_option maxHeartbeats 30000000 in
set_option maxRecDepth 12000 in
private theorem bH93206 : leafH pl3 7 keyH93206 = true := by decide +kernel
set_option maxHeartbeats 30000000 in
set_option maxRecDepth 12000 in
private theorem bH89554 : leafH pl3 8 keyH89554 = true := by decide +kernel
set_option maxHeartbeats 30000000 in
set_option maxRecDepth 12000 in
private theorem bH96193 : leafH pl3 4 keyH96193 = true := by decide +kernel
set_option maxHeartbeats 30000000 in
set_option maxRecDepth 12000 in
private theorem bH96181 : leafH pl3 5 keyH96181 = true := by decide +kernel
set_option maxHeartbeats 30000000 in
set_option maxRecDepth 12000 in
private theorem bH96243 : leafH pl3 5 keyH96243 = true := by decide +kernel
set_option maxHeartbeats 30000000 in
set_option maxRecDepth 12000 in
private theorem bH96155 : leafH pl3 5 keyH96155 = true := by decide +kernel
set_option maxHeartbeats 30000000 in
set_option maxRecDepth 12000 in
private theorem bH96432 : leafH pl3 5 keyH96432 = true := by decide +kernel
set_option maxHeartbeats 30000000 in
set_option maxRecDepth 12000 in
private theorem bH96577 : leafH pl3 4 keyH96577 = true := by decide +kernel
set_option maxHeartbeats 30000000 in
set_option maxRecDepth 12000 in
private theorem bH96679 : leafH pl3 5 keyH96679 = true := by decide +kernel
set_option maxHeartbeats 30000000 in
set_option maxRecDepth 12000 in
private theorem bH96678 : leafH pl3 6 keyH96678 = true := by decide +kernel
set_option maxHeartbeats 30000000 in
set_option maxRecDepth 12000 in
private theorem bH96426 : leafH pl3 6 keyH96426 = true := by decide +kernel
set_option maxHeartbeats 30000000 in
set_option maxRecDepth 12000 in
private theorem bH97177 : leafH pl3 6 keyH97177 = true := by decide +kernel
set_option maxHeartbeats 30000000 in
set_option maxRecDepth 12000 in
private theorem bH96154 : leafH pl3 6 keyH96154 = true := by decide +kernel
set_option maxHeartbeats 30000000 in
set_option maxRecDepth 12000 in
private theorem bH96575 : leafH pl3 6 keyH96575 = true := by decide +kernel
set_option maxHeartbeats 30000000 in
set_option maxRecDepth 12000 in
private theorem bH96378 : leafH pl3 6 keyH96378 = true := by decide +kernel
set_option maxHeartbeats 30000000 in
set_option maxRecDepth 12000 in
private theorem bH97396 : leafH pl3 6 keyH97396 = true := by decide +kernel
set_option maxHeartbeats 30000000 in
set_option maxRecDepth 12000 in
private theorem bH97915 : leafH pl3 6 keyH97915 = true := by decide +kernel
set_option maxHeartbeats 30000000 in
set_option maxRecDepth 12000 in
private theorem bH98532 : leafH pl3 6 keyH98532 = true := by decide +kernel
set_option maxHeartbeats 30000000 in
set_option maxRecDepth 12000 in
private theorem bH97914 : leafH pl3 7 keyH97914 = true := by decide +kernel
set_option maxHeartbeats 30000000 in
set_option maxRecDepth 12000 in
private theorem bH96153 : leafH pl3 7 keyH96153 = true := by decide +kernel
set_option maxHeartbeats 30000000 in
set_option maxRecDepth 12000 in
private theorem bH97676 : leafH pl3 7 keyH97676 = true := by decide +kernel
set_option maxHeartbeats 30000000 in
set_option maxRecDepth 12000 in
private theorem bH99371 : leafH pl3 7 keyH99371 = true := by decide +kernel
set_option maxHeartbeats 30000000 in
set_option maxRecDepth 12000 in
private theorem bH98531 : leafH pl3 7 keyH98531 = true := by decide +kernel
set_option maxHeartbeats 30000000 in
set_option maxRecDepth 12000 in
private theorem bH98992 : leafH pl3 7 keyH98992 = true := by decide +kernel
set_option maxHeartbeats 30000000 in
set_option maxRecDepth 12000 in
private theorem bH98331 : leafH pl3 7 keyH98331 = true := by decide +kernel
set_option maxHeartbeats 30000000 in
set_option maxRecDepth 12000 in
private theorem bH99212 : leafH pl3 7 keyH99212 = true := by decide +kernel
set_option maxHeartbeats 30000000 in
set_option maxRecDepth 12000 in
private theorem bH99676 : leafH pl3 7 keyH99676 = true := by decide +kernel
set_option maxHeartbeats 30000000 in
set_option maxRecDepth 12000 in
private theorem bH99942 : leafH pl3 7 keyH99942 = true := by decide +kernel
set_option maxHeartbeats 30000000 in
set_option maxRecDepth 12000 in
private theorem bH99859 : leafH pl3 7 keyH99859 = true := by decide +kernel
set_option maxHeartbeats 30000000 in
set_option maxRecDepth 12000 in
private theorem bH96152 : leafH pl3 8 keyH96152 = true := by decide +kernel
set_option maxHeartbeats 30000000 in
set_option maxRecDepth 12000 in
private theorem bH100168 : leafH pl3 5 keyH100168 = true := by decide +kernel
set_option maxHeartbeats 30000000 in
set_option maxRecDepth 12000 in
private theorem bH100387 : leafH pl3 6 keyH100387 = true := by decide +kernel
set_option maxHeartbeats 30000000 in
set_option maxRecDepth 12000 in
private theorem bH100167 : leafH pl3 6 keyH100167 = true := by decide +kernel
set_option maxHeartbeats 30000000 in
set_option maxRecDepth 12000 in
private theorem bH100728 : leafH pl3 6 keyH100728 = true := by decide +kernel
set_option maxHeartbeats 30000000 in
set_option maxRecDepth 12000 in
private theorem bH100312 : leafH pl3 6 keyH100312 = true := by decide +kernel
set_option maxHeartbeats 30000000 in
set_option maxRecDepth 12000 in
private theorem bH100166 : leafH pl3 7 keyH100166 = true := by decide +kernel
set_option maxHeartbeats 30000000 in
set_option maxRecDepth 12000 in
private theorem bH101262 : leafH pl3 7 keyH101262 = true := by decide +kernel
set_option maxHeartbeats 30000000 in
set_option maxRecDepth 12000 in
private theorem bH101114 : leafH pl3 7 keyH101114 = true := by decide +kernel
set_option maxHeartbeats 30000000 in
set_option maxRecDepth 12000 in
private theorem bH101604 : leafH pl3 7 keyH101604 = true := by decide +kernel
set_option maxHeartbeats 30000000 in
set_option maxRecDepth 12000 in
private theorem bH101501 : leafH pl3 7 keyH101501 = true := by decide +kernel
set_option maxHeartbeats 30000000 in
set_option maxRecDepth 12000 in
private theorem bH101776 : leafH pl3 7 keyH101776 = true := by decide +kernel
set_option maxHeartbeats 30000000 in
set_option maxRecDepth 12000 in
private theorem bH100165 : leafH pl3 8 keyH100165 = true := by decide +kernel
set_option maxHeartbeats 30000000 in
set_option maxRecDepth 12000 in
private theorem bH102223 : leafH pl3 6 keyH102223 = true := by decide +kernel
set_option maxHeartbeats 30000000 in
set_option maxRecDepth 12000 in
private theorem bH102222 : leafH pl3 7 keyH102222 = true := by decide +kernel
set_option maxHeartbeats 30000000 in
set_option maxRecDepth 12000 in
private theorem bH102952 : leafH pl3 7 keyH102952 = true := by decide +kernel
set_option maxHeartbeats 30000000 in
set_option maxRecDepth 12000 in
private theorem bH102782 : leafH pl3 7 keyH102782 = true := by decide +kernel
set_option maxHeartbeats 30000000 in
set_option maxRecDepth 12000 in
private theorem bH102664 : leafH pl3 7 keyH102664 = true := by decide +kernel
set_option maxHeartbeats 30000000 in
set_option maxRecDepth 12000 in
private theorem bH102221 : leafH pl3 8 keyH102221 = true := by decide +kernel
set_option maxHeartbeats 30000000 in
set_option maxRecDepth 12000 in
private theorem bH103433 : leafH pl3 7 keyH103433 = true := by decide +kernel
set_option maxHeartbeats 30000000 in
set_option maxRecDepth 12000 in
private theorem bH103872 : leafH pl3 7 keyH103872 = true := by decide +kernel
set_option maxHeartbeats 30000000 in
set_option maxRecDepth 12000 in
private theorem bH103775 : leafH pl3 7 keyH103775 = true := by decide +kernel
set_option maxHeartbeats 30000000 in
set_option maxRecDepth 12000 in
private theorem bH103699 : leafH pl3 7 keyH103699 = true := by decide +kernel
set_option maxHeartbeats 30000000 in
set_option maxRecDepth 12000 in
private theorem bH103432 : leafH pl3 8 keyH103432 = true := by decide +kernel
set_option maxHeartbeats 30000000 in
set_option maxRecDepth 12000 in
private theorem bH104302 : leafH pl3 8 keyH104302 = true := by decide +kernel
set_option maxHeartbeats 30000000 in
set_option maxRecDepth 12000 in
private theorem bH104646 : leafH pl3 7 keyH104646 = true := by decide +kernel
set_option maxHeartbeats 30000000 in
set_option maxRecDepth 12000 in
private theorem bH104645 : leafH pl3 8 keyH104645 = true := by decide +kernel
set_option maxHeartbeats 30000000 in
set_option maxRecDepth 12000 in
private theorem bH105174 : leafH pl3 8 keyH105174 = true := by decide +kernel
set_option maxHeartbeats 30000000 in
set_option maxRecDepth 12000 in
private theorem bH105475 : leafH pl3 8 keyH105475 = true := by decide +kernel
set_option maxHeartbeats 30000000 in
set_option maxRecDepth 12000 in
private theorem bH105591 : leafH pl3 8 keyH105591 = true := by decide +kernel
set_option maxHeartbeats 30000000 in
set_option maxRecDepth 12000 in
private theorem bH105718 : leafH pl3 8 keyH105718 = true := by decide +kernel
set_option maxHeartbeats 30000000 in
set_option maxRecDepth 12000 in
private theorem bH105795 : leafH pl3 8 keyH105795 = true := by decide +kernel
set_option maxHeartbeats 30000000 in
set_option maxRecDepth 12000 in
private theorem bH105821 : leafH pl3 8 keyH105821 = true := by decide +kernel
set_option maxHeartbeats 30000000 in
set_option maxRecDepth 12000 in
private theorem bH105854 : leafH pl3 8 keyH105854 = true := by decide +kernel
set_option maxHeartbeats 30000000 in
set_option maxRecDepth 12000 in
private theorem bH105868 : leafH pl3 8 keyH105868 = true := by decide +kernel
set_option maxHeartbeats 30000000 in
set_option maxRecDepth 12000 in
private theorem bH105875 : leafH pl3 8 keyH105875 = true := by decide +kernel
set_option maxHeartbeats 30000000 in
set_option maxRecDepth 12000 in
private theorem layer30 : (rows3 0).all (leafH pl3 0) = true := rfl
set_option maxHeartbeats 30000000 in
set_option maxRecDepth 12000 in
private theorem layer31 : (rows3 1).all (leafH pl3 1) = true := rfl
set_option maxHeartbeats 30000000 in
set_option maxRecDepth 12000 in
private theorem layer32 : (rows3 2).all (leafH pl3 2) = true := by
  simp only [rows3,List.all_cons,List.all_nil,Bool.true_and, bH77852]
set_option maxHeartbeats 30000000 in
set_option maxRecDepth 12000 in
private theorem layer33 : (rows3 3).all (leafH pl3 3) = true := by
  simp only [rows3,List.all_cons,List.all_nil,Bool.true_and, bH76129, bH76130, bH76132, bH76133, bH76131, bH76134, bH77851, bH89586, bH89587, bH89588, bH89589, bH89590, bH89616, bH89617, bH89622, bH89623, bH89618, bH89624, bH89625, bH89653, bH89654]
set_option maxHeartbeats 30000000 in
set_option maxRecDepth 12000 in
private theorem layer34 : (rows3 4).all (leafH pl3 4) = true := by
  simp only [rows3,List.all_cons,List.all_nil,Bool.true_and, bH76128, bH76190, bH76238, bH76269, bH76468, bH77150, bH77189, bH77849, bH77746, bH78010, bH78324, bH82280, bH89615, bH89585, bH89652, bH89584, bH89689, bH96193, bH96577]
set_option maxHeartbeats 30000000 in
set_option maxRecDepth 12000 in
private theorem layer35 : (rows3 5).all (leafH pl3 5) = true := by
  simp only [rows3,List.all_cons,List.all_nil,Bool.true_and, bH76125, bH76467, bH76697, bH76608, bH76435, bH76827, bH77149, bH77372, bH77745, bH78323, bH78700, bH78980, bH78613, bH79664, bH79866, bH81950, bH82025, bH82240, bH82381, bH89583, bH89819, bH89557, bH90117, bH90176, bH90250, bH90211, bH90426, bH90612, bH92427, bH93284, bH96181, bH96243, bH96155, bH96432, bH96679, bH100168]
set_option maxHeartbeats 30000000 in
set_option maxRecDepth 12000 in
private theorem layer36 : (rows3 6).all (leafH pl3 6) = true := by
  simp only [rows3,List.all_cons,List.all_nil,Bool.true_and, bH77148, bH77744, bH76106, bH79663, bH79299, bH80378, bH77021, bH80805, bH79543, bH80672, bH77696, bH81020, bH81240, bH81413, bH81337, bH81569, bH82239, bH82805, bH81949, bH82132, bH83053, bH82719, bH83475, bH83599, bH84431, bH84238, bH84888, bH85006, bH86779, bH86976, bH88056, bH90611, bH89556, bH90099, bH91289, bH90425, bH90016, bH91105, bH91565, bH90399, bH92005, bH92500, bH92336, bH92413, bH92940, bH93260, bH93788, bH94042, bH94895, bH94790, bH96678, bH96426, bH97177, bH96154, bH96575, bH96378, bH97396, bH97915, bH98532, bH100387, bH100167, bH100728, bH100312, bH102223]
set_option maxHeartbeats 30000000 in
set_option maxRecDepth 12000 in
private theorem layer37 : (rows3 7).all (leafH pl3 7) = true := by
  simp only [rows3,List.all_cons,List.all_nil,Bool.true_and, bH83474, bH81239, bH81948, bH76105, bH84237, bH85316, bH86172, bH85579, bH85924, bH83996, bH84088, bH85777, bH86537, bH84154, bH86406, bH86778, bH87611, bH88011, bH88422, bH87835, bH88893, bH89088, bH88675, bH88779, bH89256, bH89555, bH91906, bH92335, bH92876, bH93259, bH94789, bH94041, bH94533, bH95343, bH94687, bH95501, bH95805, bH95671, bH93206, bH97914, bH96153, bH97676, bH99371, bH98531, bH98992, bH98331, bH99212, bH99676, bH99942, bH99859, bH100166, bH101262, bH101114, bH101604, bH101501, bH101776, bH102222, bH102952, bH102782, bH102664, bH103433, bH103872, bH103775, bH103699, bH104646]
set_option maxHeartbeats 30000000 in
set_option maxRecDepth 12000 in
private theorem layer38 : (rows3 8).all (leafH pl3 8) = true := by
  simp only [rows3,List.all_cons,List.all_nil,Bool.true_and, bH76104, bH86777, bH89554, bH96152, bH100165, bH102221, bH103432, bH104302, bH104645, bH105174, bH105475, bH105591, bH105718, bH105795, bH105821, bH105854, bH105868, bH105875]
set_option maxHeartbeats 30000000 in
set_option maxRecDepth 12000 in
private theorem cert3 : completeH pl3 := by
  intro k hk
  interval_cases k
  · exact layer30
  · exact layer31
  · exact layer32
  · exact layer33
  · exact layer34
  · exact layer35
  · exact layer36
  · exact layer37
  · exact layer38
set_option maxHeartbeats 30000000 in
set_option maxRecDepth 12000 in
private theorem top3 : ((List.range' 4 41) : List ℕ).all (trunkH pl3) = true := by decide +kernel
set_option maxHeartbeats 30000000 in
set_option maxRecDepth 12000 in
theorem tiny_four : Tiny (fun e => 4 ≤ e) := by
  refine tiny_of_group ?_ cert3 top3
  intro e _ _ se
  exact List.mem_range'.mpr ⟨e-4,by omega,by omega⟩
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

theorem tinyThird (h : Tiny (fun e => 4 ≤ e)) : OMA.R_Erdos470_erdos_470_variants_odd_weird_10_pow_21_R1_H1_R3_H1_R1.H4 := by
  intro n cap odd ab prim three five high _E small
  refine tiny_repackage ab small (h n cap odd three five ab prim small ?_)
  intro e _ nd
  by_contra! lo
  exact nd ((pow_dvd_pow 3 (show e+1 ≤ 4 by omega)).trans high)

end DenseH1

theorem OMA.solution : OMA.R_Erdos470_erdos_470_variants_odd_weird_10_pow_21_R1_H1_R3_H1_R1.H4 :=
  DenseH1.tinyThird DenseH1.tiny_four
