import OMAReductions.R_Erdos470_erdos_470_variants_odd_weird_10_pow_21_R1_H1_R3_H1_R1

/-!
Tiny excess certificate for odd primitive abundant multiples of 3 with
no factor 5 below 10^21. This file handles 3-adic exponent two or three.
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
private def keyH39312 : TinyKey := (2, 1170819342, 1164733440, 79, 904625697166532776746648320380374280103671755200316906558262375061821325211)
private def keyH39278 : TinyKey := (2, 12417174, 12260352, 31, 904625697166532776746648320380374280103671755200316906558262375061821325211)
private def keyH39307 : TinyKey := (2, 14820498, 14559168, 37, 904625697166532776746648320380374280103671755200316906558262375061821325211)
private def keyH39454 : TinyKey := (2, 54695718, 54312960, 67, 904625697166532776746648320380374280103671755200316906558262375061821325211)
private def keyH39479 : TinyKey := (2, 59593842, 59105280, 73, 904625697166532776746648320380374280103671755200316906558262375061821325211)
private def keyH39449 : TinyKey := (2, 816354, 798720, 31, 904625697166532776746648320380374280103671755200316906558262375061821325211)
private def keyH39614 : TinyKey := (2, 44267454, 43006080, 41, 904625697166532776746648320380374280103671755200316906558262375061821325211)
private def keyH39423 : TinyKey := (2, 26334, 24960, 19, 904625697166532776746648320380374280103671755200316906558262375061821325211)
private def keyH39258 : TinyKey := (2, 400554, 383136, 17, 904625697166532776746648320380374280103671755200316906558262375061821325211)
private def keyH39818 : TinyKey := (2, 1165626, 1087008, 29, 904625697166532776746648320380374280103671755200316906558262375061754216347)
private def keyH40238 : TinyKey := (2, 35050554, 33498400, 19, 904625697166532776746648320380374280103671755200316906558262375061821325211)
private def keyH40454 : TinyKey := (2, 15912918, 15325440, 23, 904625697166532776746648320380374280103671755200316906558262375061821276059)
private def keyH40453 : TinyKey := (2, 691866, 638560, 19, 904625697166532776746648320380374280103671755200316906558262375061821276059)
private def keyH40770 : TinyKey := (2, 837522, 766272, 23, 904625697166532776746648320380374280103671755200316906558262375061821276059)
private def keyH41231 : TinyKey := (2, 2623539114, 2587852800, 53, 904625697166532776746648320380374280103671755200316906558262375061821013915)
private def keyH41210 : TinyKey := (2, 49500738, 47923200, 31, 904625697166532776746648320380374280103671755200316906558262375061821013915)
private def keyH41319 : TinyKey := (2, 68662314, 65894400, 43, 904625697166532776746648320380374280103671755200316906558262375061821013915)
private def keyH41209 : TinyKey := (2, 1596798, 1497600, 29, 904625697166532776746648320380374280103671755200316906558262375061821013915)
private def keyH41627 : TinyKey := (2, 1706922, 1597440, 31, 904625697166532776746648320380374280103671755200316906558262375061821013915)
private def keyH41539 : TinyKey := (2, 46307142, 43480320, 29, 904625697166532776746648320380374280103671755200316906558262375061821013915)
private def keyH41208 : TinyKey := (2, 55062, 49920, 23, 904625697166532776746648320380374280103671755200316906558262375061821013915)
private def keyH42303 : TinyKey := (2, 69426, 62400, 29, 904625697166532776746648320380374280103671755200316906558262375061821013915)
private def keyH42834 : TinyKey := (2, 74214, 66560, 31, 904625697166532776746648320380374280103671755200316906558262269508704747419)
private def keyH42677 : TinyKey := (2, 2013354, 1811680, 29, 904625697166532776746648320380374280103671755200316906558262375061821013915)
private def keyH42182 : TinyKey := (2, 1266426, 1150240, 23, 904625697166532776746648320380374280103671755200316906558262375061821013915)
private def keyH43132 : TinyKey := (2, 102942, 91520, 43, 904625697166532776746648320380374280103671755200316906558262335479402413979)
private def keyH43337 : TinyKey := (2, 1046178, 950976, 23, 904625697166532776746648320380374280103671755200316906558262375061821013915)
private def keyH43720 : TinyKey := (2, 1319094, 1188720, 29, 904625697166532776746648320380374280103671755200316906558262375061821013915)
private def keyH44479 : TinyKey := (2, 84042, 74880, 29, 904625697166532776746648320380374280103671755200316906558262375061821013915)
private def keyH45023 : TinyKey := (2, 89838, 79872, 31, 904625697166532776746648320380374280103671755200316906558261741743123414939)
private def keyH44860 : TinyKey := (2, 2437218, 2174016, 29, 904625697166532776746648320380374280103671755200316906558262375061821013915)
private def keyH40452 : TinyKey := (2, 36414, 31928, 17, 903742273211968519900836621007671423253792167856181070141904973040875159451)
private def keyH39257 : TinyKey := (2, 1386, 1248, 11, 385172656751694450063010022001536393500475086812222550847251470661034442651)
private def keyH41207 : TinyKey := (2, 2394, 2080, 19, 904611731585058280319236039438940794540049526831617877911325933093858787227)
private def keyH40084 : TinyKey := (2, 167706, 152256, 11, 385172656751694450063010022001536393500475086812222550847251470661034442651)
private def keyH44478 : TinyKey := (2, 2898, 2496, 23, 904625633115885118269142773918950567513367765527167841616363365915497807771)
private def keyH40223 : TinyKey := (2, 1844766, 1674920, 11, 385172656751694450063010022001536393500475086812222550847251470661034442651)
private def keyH45684 : TinyKey := (2, 3654, 3120, 29, 2869599015584551876605913107536252104945665147534779989684649672603)
private def keyH43336 : TinyKey := (2, 45486, 39624, 19, 904611731585058280319236039438940794540049526831617877911325933093858787227)
private def keyH44218 : TinyKey := (2, 864234, 752960, 19, 904611731585058280319236039438940794540049526831617877911325933093858787227)
private def keyH46019 : TinyKey := (2, 105966, 90584, 29, 2869599015584551876605913107536252104945665147534779989684649672603)
private def keyH46210 : TinyKey := (2, 3906, 3328, 31, 734617347995979936047363989242293716572470540424053934367476773765019)
private def keyH41139 : TinyKey := (2, 10523646, 9229064, 17, 903742273211968519900836621007671423253792167856181070141904973040875159451)
private def keyH45567 : TinyKey := (2, 1533042, 1322880, 23, 904625633115885118269142773918950567513367765527167841616363365915497807771)
private def keyH45495 : TinyKey := (2, 66654, 57512, 23, 904625633115885118269142773918950567513367765527167841616363365915497807771)
private def keyH46654 : TinyKey := (2, 18237114, 17072640, 31, 904625697166532776746648320380374280103671755200316906558262375061821013915)
private def keyH46653 : TinyKey := (2, 588294, 533520, 29, 904625697166532776746648320380374280103671755200316906558262375061821013915)
private def keyH47166 : TinyKey := (2, 628866, 569088, 31, 904625697166532776746648320380374280103671755200316906558261741743123414939)
private def keyH47455 : TinyKey := (2, 750582, 675792, 37, 904625697166532776746648320380374280103671755200316906558262375061821013915)
private def keyH47909 : TinyKey := (2, 792918, 711360, 31, 904625697166532776746648320380374280103671755200239233074352135137136426907)
private def keyH46652 : TinyKey := (2, 20286, 17784, 23, 904625633115885118269142773918950567513367765527167841616363365915497807771)
private def keyH47908 : TinyKey := (2, 25578, 22230, 29, 2869599015584551876605913107536252104945665147534779989684649672603)
private def keyH48492 : TinyKey := (2, 27342, 23712, 31, 734617347995979936047363989242293716572470540424053934367476773765019)
private def keyH46579 : TinyKey := (2, 254898, 227487, 17, 903742273211968519900836621007671423253792167856181070141904973040875159451)
private def keyH48374 : TinyKey := (2, 741762, 645411, 29, 2869599015584551876605913107536252104945665147534779989684649672603)
private def keyH48917 : TinyKey := (2, 24520825098, 24520704000, 613, 904625697166532776746648320380374280103671755200316906558262375061821325211)
private def keyH48918 : TinyKey := (2, 25240849326, 25239552000, 631, 904625697166532776746648320380374280103671755200316906558262375061821325211)
private def keyH48919 : TinyKey := (2, 26440889706, 26437632000, 661, 904625697166532776746648320380374280103671755200316906558262375061821325211)
private def keyH48920 : TinyKey := (2, 26920905858, 26916864000, 673, 904625697166532776746648320380374280103671755200316906558262375061821325211)
private def keyH48921 : TinyKey := (2, 27640930086, 27635712000, 691, 904625697166532776746648320380374280103671755200316906558262375061821325211)
private def keyH48922 : TinyKey := (2, 28360954314, 28354560000, 709, 904625697166532776746648320380374280103671755200316906558262375061821325211)
private def keyH48933 : TinyKey := (2, 36281220822, 36261888000, 907, 904625697166532776746648320380374280103671755200316906558262375061821325211)
private def keyH48934 : TinyKey := (2, 36761236974, 36741120000, 919, 904625697166532776746648320380374280103671755200316906558262375061821325211)
private def keyH48924 : TinyKey := (2, 29560994694, 29552640000, 739, 904625697166532776746648320380374280103671755200316906558262375061821325211)
private def keyH48925 : TinyKey := (2, 30041010846, 30031872000, 751, 904625697166532776746648320380374280103671755200316906558262375061821325211)
private def keyH48926 : TinyKey := (2, 30281018922, 30271488000, 757, 904625697166532776746648320380374280103671755200316906558262375061821325211)
private def keyH48923 : TinyKey := (2, 29320986618, 29313024000, 733, 904625697166532776746648320380374280103671755200316906558262375061821325211)
private def keyH48936 : TinyKey := (2, 40361358114, 40335360000, 1009, 904625697166532776746648320380374280103671755200316906558262375061821325211)
private def keyH48937 : TinyKey := (2, 41561398494, 41533440000, 1039, 904625697166532776746648320380374280103671755200316906558262375061821325211)
private def keyH48935 : TinyKey := (2, 39881341962, 39856128000, 997, 904625697166532776746648320380374280103671755200316906558262375061821325211)
private def keyH48939 : TinyKey := (2, 42761438874, 42731520000, 1069, 904625697166532776746648320380374280103671755200316906558262375061821325211)
private def keyH48927 : TinyKey := (2, 31481059302, 31469568000, 787, 904625697166532776746648320380374280103671755200316906558262375061821325211)
private def keyH48929 : TinyKey := (2, 33161115834, 33146880000, 829, 904625697166532776746648320380374280103671755200316906558262375061821325211)
private def keyH48938 : TinyKey := (2, 42041414646, 42012672000, 1051, 904625697166532776746648320380374280103671755200316906558262375061821325211)
private def keyH48940 : TinyKey := (2, 43481463102, 43450368000, 1087, 904625697166532776746648320380374280103671755200316906558262375061821325211)
private def keyH48928 : TinyKey := (2, 32921107758, 32907264000, 823, 904625697166532776746648320380374280103671755200316906558262375061821325211)
private def keyH48941 : TinyKey := (2, 43721471178, 43689984000, 1093, 904625697166532776746648320380374280103671755200316906558262375061821325211)
private def keyH48930 : TinyKey := (2, 34361156214, 34344960000, 859, 904625697166532776746648320380374280103671755200316906558262375061821325211)
private def keyH48932 : TinyKey := (2, 35321188518, 35303424000, 883, 904625697166532776746648320380374280103671755200316906558262375061821325211)
private def keyH48942 : TinyKey := (2, 44681503482, 44648448000, 1117, 904625697166532776746648320380374280103671755200316906558262375061821325211)
private def keyH48931 : TinyKey := (2, 35081180442, 35063808000, 877, 904625697166532776746648320380374280103671755200316906558262375061821325211)
private def keyH48943 : TinyKey := (2, 44921511558, 44888064000, 1123, 904625697166532776746648320380374280103671755200316906558262375061821325211)
private def keyH48946 : TinyKey := (2, 46841576166, 46804992000, 1171, 904625697166532776746648320380374280103671755200316906558262375061821325211)
private def keyH48944 : TinyKey := (2, 45161519634, 45127680000, 1129, 904625697166532776746648320380374280103671755200316906558262375061821325211)
private def keyH48945 : TinyKey := (2, 46121551938, 46086144000, 1153, 904625697166532776746648320380374280103671755200316906558262375061821325211)
private def keyH48947 : TinyKey := (2, 48041616546, 48003072000, 1201, 904625697166532776746648320380374280103671755200316906558262375061821325211)
private def keyH48948 : TinyKey := (2, 48521632698, 48482304000, 1213, 904625697166532776746648320380374280103671755200316906558262375061821325211)
private def keyH48949 : TinyKey := (2, 49481665002, 49440768000, 1237, 904625697166532776746648320380374280103671755200316906558262375061821325211)
private def keyH48950 : TinyKey := (2, 49961681154, 49920000000, 1249, 904625697166532776746648320380374280103671755200316906558262375061821325211)
private def keyH48951 : TinyKey := (2, 51161721534, 51118080000, 1279, 904625697166532776746648320380374280103671755200316906558262375061821325211)
private def keyH48952 : TinyKey := (2, 52121753838, 52076544000, 1303, 904625697166532776746648320380374280103671755200316906558262375061821325211)
private def keyH48953 : TinyKey := (2, 52841778066, 52795392000, 1321, 904625697166532776746648320380374280103671755200316906558262375061821325211)
private def keyH48916 : TinyKey := (2, 40001346, 39936000, 31, 904625697166532776746648320380374280103671755200316906558262375061821325211)
private def keyH48915 : TinyKey := (2, 1290366, 1248000, 19, 904625697166532776746648320380374280103671755200316906558262375061821325211)
private def keyH49534 : TinyKey := (2, 78243102, 74880000, 29, 904625697166532776746648320380374280103671755200316906558262375061821013915)
private def keyH49533 : TinyKey := (2, 2698038, 2496000, 23, 904625697166532776746648320380374280103671755200316906558262375061821013915)
private def keyH49796 : TinyKey := (2, 3401874, 3120000, 29, 904625697166532776746648320380374280103671755200316906558262375061821013915)
private def keyH49309 : TinyKey := (2, 1784286, 1596400, 17, 903742273211968519900836621007671423253792167856181070141904973040875159451)
private def keyH48887 : TinyKey := (2, 67914, 62400, 11, 385172656751694450063010022001536393500475086812222550847251470661034442651)
private def keyH50483 : TinyKey := (2, 142002, 124800, 23, 904625633115885118269142773918950567513367765527167841616363365915497807771)
private def keyH50168 : TinyKey := (2, 2228814, 1981200, 19, 904611731585058280319236039438940794540049526831617877911325933093858787227)
private def keyH49532 : TinyKey := (2, 117306, 104000, 19, 904611731585058280319236039438940794540049526831617877911325933093858787227)
private def keyH50888 : TinyKey := (2, 179046, 156000, 29, 2869599015584551876605913107536252104945665147534779989684649672603)
private def keyH49254 : TinyKey := (2, 90393534, 83746000, 11, 385172656751694450063010022001536393500475086812222550847251470661034442651)
private def keyH49216 : TinyKey := (2, 8217594, 7612800, 11, 385172656751694450063010022001536393500475086812222550847251470661034442651)
private def keyH50419 : TinyKey := (2, 42347466, 37648000, 19, 904611731585058280319236039438940794540049526831617877911325933093858787227)
private def keyH51302 : TinyKey := (2, 280009422, 279651840, 31, 904625697166532776746648320380374280103671755200316906558262375061821325211)
private def keyH51568 : TinyKey := (2, 821142, 728260, 19, 904611731585058280319236039438940794540049526831617877911325933093858787227)
private def keyH51287 : TinyKey := (2, 475398, 436956, 11, 385172656751694450063010022001536393500475086812222550847251470661034442651)
private def keyH52019 : TinyKey := (2, 994014, 873912, 23, 904625633115885118269142773918950567513367765527167841616363365915497807771)
private def keyH51498 : TinyKey := (2, 12490002, 11178791, 17, 903742273211968519900836621007671423253792167856181070141904973040875159451)
private def keyH52262 : TinyKey := (2, 1253322, 1092390, 29, 2869599015584551876605913107536252104945665147534779989684649672603)
private def keyH53101 : TinyKey := (2, 86526, 74880, 23, 904625697166532776746648320380374280103671755200316887668794752534322937371)
private def keyH53100 : TinyKey := (2, 3762, 3120, 19, 848084865656934735656935860926928492542875542147885721482150692150853565979)
private def keyH54186 : TinyKey := (2, 4554, 3744, 23, 791539599235491764816786469982039675414504301214959426544159858964412038683)
private def keyH53815 : TinyKey := (2, 71478, 59436, 19, 848084865656934735656935860926928492542875542147885721482150692150853565979)
private def keyH54485 : TinyKey := (2, 104742, 86268, 23, 791539599235491764816786469982039675414504301214959426544159858964412038683)
private def keyH54068 : TinyKey := (2, 1358082, 1129440, 19, 848084865656934735656935860926928492542875542147885721482150692150853565979)
private def keyH54675 : TinyKey := (2, 5742, 4680, 29, 476827847976575577588010120805980736737261439845109535082469901284100079131)
private def keyH55075 : TinyKey := (2, 50094, 41496, 23, 791539599235491764816786469982039675414504301214959426544159858964412038683)
private def keyH54964 : TinyKey := (2, 629442, 530803, 17, 889606634397616733372491935832465279065039434612031237925636014208072482331)
private def keyH55563 : TinyKey := (2, 455202, 380640, 19, 848084865656934735656935860926928492542875542147885721482150692150853565979)
private def keyH39256 : TinyKey := (2, 126, 104, 7, 34541541702777485627384011636635)
private def keyH46537 : TinyKey := (2, 882, 741, 7, 34541541702777485627384011636635)
private def keyH51286 : TinyKey := (2, 43218, 36413, 7, 34541541702777485627384011636635)
private def keyH48886 : TinyKey := (2, 6174, 5200, 7, 34541541702777485627384011636635)
private def keyH52992 : TinyKey := (2, 198, 156, 11, 154496922162238659554777067965797707489744059931)
private def keyH54914 : TinyKey := (2, 2178, 1729, 11, 154496922162238659554777067965797707489744059931)
private def keyH55519 : TinyKey := (2, 23958, 19032, 11, 154496922162238659554777067965797707489744059931)
private def keyH52669 : TinyKey := (2, 2117682, 1784341, 7, 34541541702777485627384011636635)
private def keyH55952 : TinyKey := (2, 263538, 209365, 11, 154496922162238659554777067965797707489744059931)
private def keyH56645 : TinyKey := (2, 5202, 3991, 17, 46678133784019576204136057174517423059340482825019510108703860320515611)
private def keyH57003 : TinyKey := (2, 342, 260, 19, 684444028415508574824213570527537473712388158836080571371152316905339500059)
private def keyH52510 : TinyKey := (2, 302526, 254904, 7, 34541541702777485627384011636635)
private def keyH52845 : TinyKey := (2, 14823774, 12490400, 7, 34541541702777485627384011636635)
private def keyH56494 : TinyKey := (2, 306, 234, 17, 46678133784019576204136057174517423059340482825019510108703860320515611)
private def keyH57242 : TinyKey := (2, 6498, 4953, 19, 684444028415508574824213570527537473712388158836080571371152316905339500059)
private def keyH56323 : TinyKey := (2, 234, 182, 13, 10365065614358419614105513531155918690703865702623966747)
private def keyH57469 : TinyKey := (2, 414, 312, 23, 23899025011334477686942812098159538335707876744705428159706395720409953819)
private def keyH57366 : TinyKey := (2, 123462, 94120, 19, 684444028415508574824213570527537473712388158836080571371152316905339500059)
private def keyH56198 : TinyKey := (2, 2898918, 2303028, 11, 154496922162238659554777067965797707489744059931)
private def keyH56241 : TinyKey := (2, 31888098, 25333321, 11, 154496922162238659554777067965797707489744059931)
private def keyH56933 : TinyKey := (2, 1503378, 1153633, 17, 46678133784019576204136057174517423059340482825019510108703860320515611)
private def keyH39255 : TinyKey := (2, 18, 13, 5, 13851)
private def keyH57665 : TinyKey := (3, 26901607194, 26897326080, 367, 904625697166532776746648320380374280103671755200316906558262375061821325211)
private def keyH57669 : TinyKey := (3, 30859881822, 30844216320, 421, 904625697166532776746648320380374280103671755200316906558262375061821325211)
private def keyH57670 : TinyKey := (3, 33498731574, 33475476480, 457, 904625697166532776746648320380374280103671755200316906558262375061821325211)
private def keyH57666 : TinyKey := (3, 27781223778, 27774412800, 379, 904625697166532776746648320380374280103671755200316906558262375061821325211)
private def keyH57671 : TinyKey := (3, 33938539866, 33914019840, 463, 904625697166532776746648320380374280103671755200316906558262375061821325211)
private def keyH57667 : TinyKey := (3, 29100648654, 29090042880, 397, 904625697166532776746648320380374280103671755200316906558262375061821325211)
private def keyH57668 : TinyKey := (3, 29980265238, 29967129600, 409, 904625697166532776746648320380374280103671755200316906558262375061821325211)
private def keyH57664 : TinyKey := (3, 73301382, 73090560, 61, 904625697166532776746648320380374280103671755200316906558262375061821325211)
private def keyH57717 : TinyKey := (3, 87721326, 87237120, 73, 904625697166532776746648320380374280103671755200316906558262375061821325211)
private def keyH57747 : TinyKey := (3, 94931298, 94310400, 79, 904625697166532776746648320380374280103671755200316906558262375061821325211)
private def keyH57911 : TinyKey := (3, 37583068446, 37580697600, 283, 904625697166532776746648320380374280103671755200316906558262375061821325211)
private def keyH58041 : TinyKey := (3, 418157586, 417792000, 79, 904625697166532776746648320380374280103671755200316906558262375061821325211)
private def keyH58046 : TinyKey := (3, 545192802, 543129600, 103, 904625697166532776746648320380374280103671755200316906558262375061821325211)
private def keyH57990 : TinyKey := (3, 4819122, 4761600, 61, 904625697166532776746648320380374280103671755200316906558262375061821325211)
private def keyH57910 : TinyKey := (3, 132802362, 132326400, 41, 904625697166532776746648320380374280103671755200316906558262375061821325211)
private def keyH58040 : TinyKey := (3, 5293134, 5222400, 67, 904625697166532776746648320380374280103671755200316906558262375061821325211)
private def keyH58108 : TinyKey := (3, 5767146, 5683200, 73, 904625697166532776746648320380374280103671755200316906558262375061821325211)
private def keyH57949 : TinyKey := (3, 174515418, 173337600, 47, 904625697166532776746648320380374280103671755200316906558262375061821325211)
private def keyH58146 : TinyKey := (3, 6241158, 6144000, 79, 904625697166532776746648320380374280103671755200316906558262375061821325211)
private def keyH58369 : TinyKey := (3, 319538142, 317521920, 67, 904625697166532776746648320380374280103671755200316906558262375061754216347)
private def keyH58367 : TinyKey := (3, 4769226, 4669440, 37, 904625697166532776746648320380374280103671755200316906558262375061754216347)
private def keyH57662 : TinyKey := (3, 1201662, 1178880, 17, 904625697166532776746648320380374280103671755200316906558262375061821325211)
private def keyH57909 : TinyKey := (3, 79002, 76800, 19, 904625697166532776746648320380374280103671755200316906558262375061821325211)
private def keyH58366 : TinyKey := (3, 128898, 122880, 31, 904625697166532776746648320380374280103671755200316906558262375061754216347)
private def keyH58294 : TinyKey := (3, 3496878, 3344640, 29, 904625697166532776746648320380374280103671755200316906558262375061754216347)
private def keyH58592 : TinyKey := (3, 153846, 145920, 37, 904625697166532776746648320380374280103671755200316906558262375061754216347)
private def keyH58850 : TinyKey := (3, 640469214, 637132800, 67, 904625697166532776746648320380374280103671755200316906558262375061821325211)
private def keyH58848 : TinyKey := (3, 9559242, 9369600, 19, 904625697166532776746648320380374280103671755200316906558262375061821325211)
private def keyH59168 : TinyKey := (3, 20309812614, 20308608000, 577, 904625697166532776746648320380374280103671755200316906558262375061821030299)
private def keyH59169 : TinyKey := (3, 21576975966, 21573504000, 613, 904625697166532776746648320380374280103671755200316906558262375061821030299)
private def keyH59170 : TinyKey := (3, 21788169858, 21784320000, 619, 904625697166532776746648320380374280103671755200316906558262375061821030299)
private def keyH59171 : TinyKey := (3, 22210557642, 22205952000, 631, 904625697166532776746648320380374280103671755200316906558262375061821030299)
private def keyH59180 : TinyKey := (3, 27701598834, 27687168000, 787, 904625697166532776746648320380374280103671755200316906558262375061821030299)
private def keyH59172 : TinyKey := (3, 23266527102, 23260032000, 661, 904625697166532776746648320380374280103671755200316906558262375061821030299)
private def keyH59181 : TinyKey := (3, 28968762186, 28952064000, 823, 904625697166532776746648320380374280103671755200316906558262375061821030299)
private def keyH59182 : TinyKey := (3, 29179956078, 29162880000, 829, 904625697166532776746648320380374280103671755200316906558262375061821030299)
private def keyH59173 : TinyKey := (3, 23688914886, 23681664000, 673, 904625697166532776746648320380374280103671755200316906558262375061821030299)
private def keyH59175 : TinyKey := (3, 24956078238, 24946560000, 709, 904625697166532776746648320380374280103671755200316906558262375061821030299)
private def keyH59183 : TinyKey := (3, 30235925538, 30216960000, 859, 904625697166532776746648320380374280103671755200316906558262375061821030299)
private def keyH59186 : TinyKey := (3, 32347864458, 32325120000, 919, 904625697166532776746648320380374280103671755200316906558262375061821030299)
private def keyH59184 : TinyKey := (3, 30869507214, 30849408000, 877, 904625697166532776746648320380374280103671755200316906558262375061821030299)
private def keyH59185 : TinyKey := (3, 31925476674, 31903488000, 907, 904625697166532776746648320380374280103671755200316906558262375061821030299)
private def keyH59174 : TinyKey := (3, 24322496562, 24314112000, 691, 904625697166532776746648320380374280103671755200316906558262375061821030299)
private def keyH59176 : TinyKey := (3, 25800853806, 25789824000, 733, 904625697166532776746648320380374280103671755200316906558262375061821030299)
private def keyH59177 : TinyKey := (3, 26012047698, 26000640000, 739, 904625697166532776746648320380374280103671755200316906558262375061821030299)
private def keyH59178 : TinyKey := (3, 26434435482, 26422272000, 751, 904625697166532776746648320380374280103671755200316906558262375061821030299)
private def keyH59179 : TinyKey := (3, 26645629374, 26633088000, 757, 904625697166532776746648320380374280103671755200316906558262375061821030299)
private def keyH59188 : TinyKey := (3, 34882191162, 34854912000, 991, 904625697166532776746648320380374280103671755200316906558262375061821030299)
private def keyH59187 : TinyKey := (3, 34037415594, 34011648000, 967, 904625697166532776746648320380374280103671755200316906558262375061821030299)
private def keyH59189 : TinyKey := (3, 35093385054, 35065728000, 997, 904625697166532776746648320380374280103671755200316906558262375061821030299)
private def keyH59190 : TinyKey := (3, 35515772838, 35487360000, 1009, 904625697166532776746648320380374280103671755200316906558262375061821030299)
private def keyH59191 : TinyKey := (3, 36360548406, 36330624000, 1033, 904625697166532776746648320380374280103671755200316906558262375061821030299)
private def keyH59192 : TinyKey := (3, 36994130082, 36963072000, 1051, 904625697166532776746648320380374280103671755200316906558262375061821030299)
private def keyH59193 : TinyKey := (3, 37627711758, 37595520000, 1069, 904625697166532776746648320380374280103671755200316906558262375061821030299)
private def keyH59194 : TinyKey := (3, 38261293434, 38227968000, 1087, 904625697166532776746648320380374280103671755200316906558262375061821030299)
private def keyH59195 : TinyKey := (3, 38472487326, 38438784000, 1093, 904625697166532776746648320380374280103671755200316906558262375061821030299)
private def keyH59196 : TinyKey := (3, 39528456786, 39492864000, 1123, 904625697166532776746648320380374280103671755200316906558262375061821030299)
private def keyH59197 : TinyKey := (3, 39739650678, 39703680000, 1129, 904625697166532776746648320380374280103671755200316906558262375061821030299)
private def keyH59198 : TinyKey := (3, 40584426246, 40546944000, 1153, 904625697166532776746648320380374280103671755200316906558262375061821030299)
private def keyH59199 : TinyKey := (3, 41218007922, 41179392000, 1171, 904625697166532776746648320380374280103671755200316906558262375061821030299)
private def keyH59250 : TinyKey := (3, 9670009986, 9669427200, 257, 904625697166532776746648320380374280103671755200316906558262375061821030299)
private def keyH59251 : TinyKey := (3, 9895768974, 9894297600, 263, 904625697166532776746648320380374280103671755200316906558262375061821030299)
private def keyH59254 : TinyKey := (3, 10573045938, 10568908800, 281, 904625697166532776746648320380374280103671755200316906558262375061821030299)
private def keyH59255 : TinyKey := (3, 10648298934, 10643865600, 283, 904625697166532776746648320380374280103671755200316906558262375061821030299)
private def keyH59252 : TinyKey := (3, 10196780958, 10194124800, 271, 904625697166532776746648320380374280103671755200316906558262375061821030299)
private def keyH59253 : TinyKey := (3, 10422539946, 10418995200, 277, 904625697166532776746648320380374280103671755200316906558262375061821030299)
private def keyH59256 : TinyKey := (3, 11777093874, 11768217600, 313, 904625697166532776746648320380374280103671755200316906558262375061821030299)
private def keyH59257 : TinyKey := (3, 11927599866, 11918131200, 317, 904625697166532776746648320380374280103671755200316906558262375061821030299)
private def keyH59258 : TinyKey := (3, 12454370838, 12442828800, 331, 904625697166532776746648320380374280103671755200316906558262375061821030299)
private def keyH59259 : TinyKey := (3, 13056394806, 13042483200, 347, 904625697166532776746648320380374280103671755200316906558262375061821030299)
private def keyH59260 : TinyKey := (3, 13282153794, 13267353600, 353, 904625697166532776746648320380374280103671755200316906558262375061821030299)
private def keyH59249 : TinyKey := (3, 37626498, 37478400, 31, 904625697166532776746648320380374280103671755200316906558262375061821030299)
private def keyH59167 : TinyKey := (3, 35198982, 35136000, 29, 904625697166532776746648320380374280103671755200316906558262375061821030299)
private def keyH59327 : TinyKey := (3, 52191594, 51532800, 43, 904625697166532776746648320380374280103671755200316906558262375061821030299)
private def keyH59363 : TinyKey := (3, 57046626, 56217600, 47, 904625697166532776746648320380374280103671755200316906558262375061821030299)
private def keyH59387 : TinyKey := (3, 71611722, 70272000, 59, 904625697166532776746648320380374280103671755200316906558262375061821030299)
private def keyH59559 : TinyKey := (3, 45547866, 44974080, 31, 904625697166532776746648320380374280103671755200316906558262375061821030299)
private def keyH59166 : TinyKey := (3, 1213758, 1171200, 19, 904625697166532776746648320380374280103671755200316906558262375061821030299)
private def keyH59750 : TinyKey := (3, 1980342, 1873920, 31, 904625697166532776746648320380374280103671755200316906558262375061821030299)
private def keyH59663 : TinyKey := (3, 1852578, 1756800, 29, 904625697166532776746648320380374280103671755200316906558262375061821030299)
private def keyH59558 : TinyKey := (3, 1469286, 1405440, 23, 904625697166532776746648320380374280103671755200316906558262375061821030299)
private def keyH59499 : TinyKey := (3, 23061402, 22311360, 19, 904625697166532776746648320380374280103671755200316906558262375061821030299)
private def keyH59135 : TinyKey := (3, 18461898, 17977920, 17, 904625697166532776746648320380374280103671755200316906558262375061821292443)
private def keyH60302 : TinyKey := (3, 64343538, 62873600, 31, 904625697166532776746648320380374280103671755200316906558262375061821276059)
private def keyH60262 : TinyKey := (3, 1097991342, 1086534400, 23, 904625697166532776746648320380374280103671755200316906558262375061821276059)
private def keyH60244 : TinyKey := (3, 2075598, 1964800, 19, 904625697166532776746648320380374280103671755200316906558262375061821276059)
private def keyH60472 : TinyKey := (3, 2512566, 2357760, 23, 904625697166532776746648320380374280103671755200316906558262375061821276059)
private def keyH60881 : TinyKey := (3, 4790394, 4608000, 29, 904625697166532776746648320380374280103671755200316906558262375061821013915)
private def keyH61012 : TinyKey := (3, 5120766, 4915200, 31, 904625697166532776746648320380374280103671755200316906558262375061821013915)
private def keyH61160 : TinyKey := (3, 7102998, 6758400, 43, 904625697166532776746648320380374280103671755200316906558262375061821013915)
private def keyH61500 : TinyKey := (3, 208278, 192000, 29, 904625697166532776746648320380374280103671755200316906558262375061821013915)
private def keyH60880 : TinyKey := (3, 165186, 153600, 23, 904625697166532776746648320380374280103671755200316906558262375061821013915)
private def keyH61877 : TinyKey := (3, 222642, 204800, 31, 904625697166532776746648320380374280103671755200316906558262339877448925083)
private def keyH62210 : TinyKey := (3, 308826, 281600, 43, 904625697166532776746648320380374280103671755200316906558262335479402413979)
private def keyH61785 : TinyKey := (3, 6040062, 5574400, 29, 904625697166532776746648320380374280103671755200316906558262375061821013915)
private def keyH61406 : TinyKey := (3, 3799278, 3539200, 23, 904625697166532776746648320380374280103671755200316906558262375061821013915)
private def keyH63068 : TinyKey := (3, 252126, 230400, 29, 904625697166532776746648320380374280103671755200316906558262375061821013915)
private def keyH63274 : TinyKey := (3, 269514, 245760, 31, 904625697166532776746648320380374280103671755200316906558262375061821013915)
private def keyH60243 : TinyKey := (3, 109242, 98240, 17, 904625697166532776746552539409070162050024358511120012234286203866676412315)
private def keyH59134 : TinyKey := (3, 63882, 58560, 13, 904625697166532776746648320380374280103671755200316906558262375061821030299)
private def keyH57661 : TinyKey := (3, 4158, 3840, 11, 452312848583266388373324160190187140051835877600158453279131187530843553691)
private def keyH60879 : TinyKey := (3, 7182, 6400, 19, 904625697048056447834883715807822459567563785607947644433661447146726703003)
private def keyH58982 : TinyKey := (3, 5534298, 5153600, 11, 452312848583266388373324160190187140051835877600158453279131187530843553691)
private def keyH62575 : TinyKey := (3, 136458, 121920, 19, 904625697048056447834883715807822459567563785607947644433661447146726703003)
private def keyH63067 : TinyKey := (3, 8694, 7680, 23, 904625639875771934755461866003072392808722981265612930230928013414245285787)
private def keyH58826 : TinyKey := (3, 503118, 468480, 11, 452312848583266388373324160190187140051835877600158453279131187530843553691)
private def keyH60091 : TinyKey := (3, 10796058, 9901120, 13, 904625697166532776746648320380374280103671755200316906558262375061821030299)
private def keyH63863 : TinyKey := (3, 10962, 9600, 29, 385151061834414062792853352549494647848768071961559425054381227751954399131)
private def keyH62827 : TinyKey := (3, 2592702, 2316800, 19, 904625697048056447834883715807822459567563785607947644433661447146726703003)
private def keyH64282 : TinyKey := (3, 11718, 10240, 31, 899096535622811467899005982324497109506334409018811539752077360705851572123)
private def keyH60812 : TinyKey := (3, 31570938, 28397120, 17, 904625697166532776746552539409070162050024358511120012234286203866676412315)
private def keyH64153 : TinyKey := (3, 317898, 278720, 29, 385151061834414062792853352549494647848768071961559425054381227751954399131)
private def keyH63761 : TinyKey := (3, 4599126, 4070400, 23, 904625639875771934755461866003072392808722981265612930230928013414245285787)
private def keyH63697 : TinyKey := (3, 199962, 176960, 23, 904625639875771934755461866003072392808722981265612930230928013414245285787)
private def keyH64678 : TinyKey := (3, 447174, 417240, 13, 904625697166532776746648320380374280103671755200316906558262375061821030299)
private def keyH65007 : TinyKey := (3, 60858, 54720, 23, 904625639875771934755461866003072392808722981265612930230928013414245285787)
private def keyH64856 : TinyKey := (3, 75572406, 70545480, 13, 904625697166532776746648320380374280103671755200316906558262375061821030299)
private def keyH64918 : TinyKey := (3, 764694, 699960, 17, 904625697166532776746552539409070162050024358511120012234286203866676412315)
private def keyH65192 : TinyKey := (3, 76734, 68400, 29, 385151061834414062792853352549494647848768071961559425054381227751954399131)
private def keyH65384 : TinyKey := (3, 82026, 72960, 31, 899096535622811467899005982324497109506334409018811539752077360705851572123)
private def keyH65655 : TinyKey := (3, 491629446, 491520000, 127, 904625697166532776746648320380374280103671755200316906558262375061821325211)
private def keyH65662 : TinyKey := (3, 630988974, 629760000, 163, 904625697166532776746648320380374280103671755200316906558262375061821325211)
private def keyH65677 : TinyKey := (3, 886481442, 883200000, 229, 904625697166532776746648320380374280103671755200316906558262375061821325211)
private def keyH65729 : TinyKey := (3, 233692074, 233472000, 37, 904625697166532776746648320380374280103671755200316906558262375061754216347)
private def keyH65654 : TinyKey := (3, 3871098, 3840000, 19, 904625697166532776746648320380374280103671755200316906558262375061821325211)
private def keyH65728 : TinyKey := (3, 6316002, 6144000, 31, 904625697166532776746648320380374280103671755200316906558262375061754216347)
private def keyH66018 : TinyKey := (3, 59474142, 58560000, 19, 904625697166532776746648320380374280103671755200316906558262375061821030299)
private def keyH66075 : TinyKey := (3, 90776322, 87840000, 29, 904625697166532776746648320380374280103671755200316906558262375061821030299)
private def keyH66219 : TinyKey := (3, 101704302, 98240000, 19, 904625697166532776746648320380374280103671755200316906558262375061821276059)
private def keyH66353 : TinyKey := (3, 8094114, 7680000, 23, 904625697166532776746648320380374280103671755200316906558262375061821013915)
private def keyH66491 : TinyKey := (3, 10205622, 9600000, 29, 904625697166532776746648320380374280103671755200316906558262375061821013915)
private def keyH66352 : TinyKey := (3, 351918, 320000, 19, 904625697048056447834883715807822459567563785607947644433661447146726703003)
private def keyH66011 : TinyKey := (3, 3130218, 2928000, 13, 904625697166532776746648320380374280103671755200316906558262375061821030299)
private def keyH65653 : TinyKey := (3, 203742, 192000, 11, 452312848583266388373324160190187140051835877600158453279131187530843553691)
private def keyH67010 : TinyKey := (3, 426006, 384000, 23, 904625639875771934755461866003072392808722981265612930230928013414245285787)
private def keyH66218 : TinyKey := (3, 5352858, 4912000, 17, 904625697166532776746552539409070162050024358511120012234286203866676412315)
private def keyH67304 : TinyKey := (3, 537138, 480000, 29, 385151061834414062792853352549494647848768071961559425054381227751954399131)
private def keyH66874 : TinyKey := (3, 6686442, 6096000, 19, 904625697048056447834883715807822459567563785607947644433661447146726703003)
private def keyH65955 : TinyKey := (3, 24652782, 23424000, 11, 452312848583266388373324160190187140051835877600158453279131187530843553691)
private def keyH67485 : TinyKey := (3, 574182, 512000, 31, 899096535622811467899005982324497109506334409018811539752077360705851572123)
private def keyH68055 : TinyKey := (3, 2463426, 2240800, 19, 904625697048056447834883715807822459567563785607947644433661447146726703003)
private def keyH67844 : TinyKey := (3, 21911526, 20503320, 13, 904625697166532776746648320380374280103671755200316906558262375061821030299)
private def keyH67727 : TinyKey := (3, 1426194, 1344480, 11, 452312848583266388373324160190187140051835877600158453279131187530843553691)
private def keyH67976 : TinyKey := (3, 37470006, 34396280, 17, 904625697166532776746552539409070162050024358511120012234286203866676412315)
private def keyH68364 : TinyKey := (3, 2982042, 2688960, 23, 904625639875771934755461866003072392808722981265612930230928013414245285787)
private def keyH69086 : TinyKey := (3, 3374514, 3225600, 23, 904625697166532776746648320380374280103671755200316906558262375061821062683)
private def keyH69147 : TinyKey := (3, 77613822, 74323200, 23, 904625697166532776746648320380374280103671755200316906558262375061821062683)
private def keyH69085 : TinyKey := (3, 146718, 134400, 19, 904625697166532776746648320380374280103671755200316906558262375061821062683)
private def keyH69027 : TinyKey := (3, 2231658, 2063040, 17, 904625697166532776746648320380374280103671755200316906558262375027461062171)
private def keyH69671 : TinyKey := (3, 4084938, 3716160, 23, 904625697166532776746648320380374280103671755200316906558262375061283667483)
private def keyH69588 : TinyKey := (3, 177606, 161280, 23, 904625697166532776746648320380374280103671755200316906558262375061283667483)
private def keyH69519 : TinyKey := (3, 52965198, 48652800, 19, 904625697166532776746648320380374280103671755200316906558262375061821062683)
private def keyH69026 : TinyKey := (3, 7722, 6720, 13, 395773742510358089826658640166413747545356207823151013002599265352333655579)
private def keyH70130 : TinyKey := (3, 1305018, 1142400, 13, 395773742510358089826658640166413747545356207823151013002599265352333655579)
private def keyH70480 : TinyKey := (3, 11286, 9600, 19, 904625697166532776746648320380374258283064976395137936969365673465223904795)
private def keyH70046 : TinyKey := (3, 100386, 87840, 13, 395773742510358089826658640166413747545356207823151013002599265352333655579)
private def keyH70335 : TinyKey := (3, 16965234, 14851680, 13, 395773742510358089826658640166413747545356207823151013002599265352333655579)
private def keyH70411 : TinyKey := (3, 171666, 147360, 17, 904624834448233000173949964589137268600297135816686773728115474078708989467)
private def keyH71052 : TinyKey := (3, 1953666, 1787520, 23, 904625697166532776746648320380374280103671755200316906558262375061283667483)
private def keyH70974 : TinyKey := (3, 24548238, 22865360, 17, 904625697166532776746648320380374280103671755200316906558262375027461062171)
private def keyH70973 : TinyKey := (3, 84942, 74480, 13, 395773742510358089826658640166413747545356207823151013002599265352333655579)
private def keyH71588 : TinyKey := (3, 1104246, 973560, 13, 395773742510358089826658640166413747545356207823151013002599265352333655579)
private def keyH71810 : TinyKey := (3, 1888326, 1633240, 17, 904624834448233000173949964589137268600297135816686773728115474078708989467)
private def keyH71907 : TinyKey := (3, 150282, 127680, 23, 904625575846772772778814452439070038793455842561197361723929047147689868827)
private def keyH72252 : TinyKey := (3, 934362, 819840, 13, 395773742510358089826658640166413747545356207823151013002599265352333655579)
private def keyH73356 : TinyKey := (3, 13338, 11200, 19, 904625697166532776746648320380374280103650986012882767247730238385918015003)
private def keyH73082 : TinyKey := (3, 202878, 171920, 17, 904625697166532776746648320328276864226313127496920555886246364736529069595)
private def keyH73870 : TinyKey := (3, 16146, 13440, 23, 904625697166532751589201498096155280626560325025945899802511464803699226139)
private def keyH73691 : TinyKey := (3, 253422, 213360, 19, 904625697166532776746648320380374280103650986012882767247730238385918015003)
private def keyH73988 : TinyKey := (3, 371358, 309680, 23, 904625697166532751589201498096155280626560325025945899802511464803699226139)
private def keyH74120 : TinyKey := (3, 20358, 16800, 29, 903742259311659062153725208790946720164523490397868075817924638067443070491)
private def keyH67726 : TinyKey := (3, 129654, 112040, 7, 4636087269370787744511129575784638529435)
private def keyH65652 : TinyKey := (3, 18522, 16000, 7, 4636087269370787744511129575784638529435)
private def keyH64644 : TinyKey := (3, 2646, 2280, 7, 4636087269370787744511129575784638529435)
private def keyH72693 : TinyKey := (3, 790614, 644200, 11, 20736226029834915237485247717686927452774196516255497755)
private def keyH57660 : TinyKey := (3, 378, 320, 7, 4636087269370787744511129575784638529435)
private def keyH70972 : TinyKey := (3, 6534, 5320, 11, 20736226029834915237485247717686927452774196516255497755)
private def keyH69025 : TinyKey := (3, 594, 480, 11, 20736226029834915237485247717686927452774196516255497755)
private def keyH74344 : TinyKey := (3, 9126, 7320, 13, 1391175567692836734481374617414176888966841362695558630069204507)
private def keyH73081 : TinyKey := (3, 702, 560, 13, 1391175567692836734481374617414176888966841362695558630069204507)
private def keyH72251 : TinyKey := (3, 71874, 58560, 11, 20736226029834915237485247717686927452774196516255497755)
private def keyH68792 : TinyKey := (3, 6353046, 5490280, 7, 4636087269370787744511129575784638529435)
private def keyH74660 : TinyKey := (3, 118638, 95200, 13, 1391175567692836734481374617414176888966841362695558630069204507)
private def keyH75422 : TinyKey := (3, 1026, 800, 19, 684446083063876221866484700028650572528501992144843468035436373459428980251)
private def keyH75128 : TinyKey := (3, 15606, 12280, 17, 500126513185764445421881276768861621497356953380596455349935221447801058843)
private def keyH74932 : TinyKey := (3, 1542294, 1237640, 13, 1391175567692836734481374617414176888966841362695558630069204507)
private def keyH68705 : TinyKey := (3, 907578, 784320, 7, 4636087269370787744511129575784638529435)
private def keyH68945 : TinyKey := (3, 44471322, 38432000, 7, 4636087269370787744511129575784638529435)
private def keyH75833 : TinyKey := (3, 1242, 960, 23, 392120996105304636874161906862363409480448984181606384719382848169159177755)
private def keyH75672 : TinyKey := (3, 19494, 15240, 19, 684446083063876221866484700028650572528501992144843468035436373459428980251)
private def keyH75355 : TinyKey := (3, 4510134, 3549640, 17, 500126513185764445421881276768861621497356953380596455349935221447801058843)
private def keyH73021 : TinyKey := (3, 95664294, 77948680, 11, 20736226029834915237485247717686927452774196516255497755)
private def keyH75735 : TinyKey := (3, 370386, 289600, 19, 684446083063876221866484700028650572528501992144843468035436373459428980251)
private def keyH57659 : TinyKey := (3, 54, 40, 5, 1859049764379)
private def rows2 : ℕ → List TinyKey
  | 2 => [keyH41231]
  | 3 => [keyH39312, keyH39454, keyH39479, keyH41210, keyH41319, keyH48917, keyH48918, keyH48919, keyH48920, keyH48921, keyH48922, keyH48933, keyH48934, keyH48924, keyH48925, keyH48926, keyH48923, keyH48936, keyH48937, keyH48935, keyH48939, keyH48927, keyH48929, keyH48938, keyH48940, keyH48928, keyH48941, keyH48930, keyH48932, keyH48942, keyH48931, keyH48943, keyH48946, keyH48944, keyH48945, keyH48947, keyH48948, keyH48949, keyH48950, keyH48951, keyH48952, keyH48953, keyH57665, keyH57669, keyH57670, keyH57666, keyH57671, keyH57667, keyH57668, keyH57911, keyH58041, keyH58046, keyH58369, keyH59168, keyH59169, keyH59170, keyH59171, keyH59180, keyH59172, keyH59181, keyH59182, keyH59173, keyH59175, keyH59183, keyH59186, keyH59184, keyH59185, keyH59174, keyH59176, keyH59177, keyH59178, keyH59179, keyH59188, keyH59187, keyH59189, keyH59190, keyH59191, keyH59192, keyH59193, keyH59194, keyH59195, keyH59196, keyH59197, keyH59198, keyH59199, keyH59250, keyH59251, keyH59254, keyH59255, keyH59252, keyH59253, keyH59256, keyH59257, keyH59258, keyH59259, keyH59260]
  | 4 => [keyH39278, keyH39307, keyH39449, keyH39614, keyH40454, keyH41209, keyH41627, keyH41539, keyH46654, keyH48916, keyH49534, keyH51302, keyH57664, keyH57717, keyH57747, keyH57990, keyH57910, keyH58040, keyH58108, keyH57949, keyH58146, keyH58367, keyH58850, keyH59249, keyH59167, keyH59327, keyH59363, keyH59387, keyH59559, keyH60302, keyH60262, keyH60881, keyH61012, keyH61160, keyH65655, keyH65662, keyH65677, keyH65729, keyH69086, keyH69147]
  | 5 => [keyH39423, keyH39258, keyH39818, keyH40238, keyH40453, keyH40770, keyH41208, keyH42303, keyH42834, keyH42677, keyH42182, keyH43132, keyH43337, keyH43720, keyH44479, keyH45023, keyH44860, keyH46653, keyH47166, keyH47455, keyH47909, keyH48915, keyH49533, keyH49796, keyH53101, keyH57662, keyH57909, keyH58366, keyH58294, keyH58592, keyH58848, keyH59166, keyH59750, keyH59663, keyH59558, keyH59499, keyH59135, keyH60244, keyH60472, keyH61500, keyH60880, keyH61877, keyH62210, keyH61785, keyH61406, keyH63068, keyH63274, keyH65654, keyH65728, keyH66018, keyH66075, keyH66219, keyH66353, keyH66491, keyH69085, keyH69027, keyH69671, keyH69588, keyH69519, keyH71052, keyH70974]
  | 6 => [keyH40452, keyH39257, keyH41207, keyH40084, keyH44478, keyH40223, keyH45684, keyH43336, keyH44218, keyH46019, keyH46210, keyH41139, keyH45567, keyH45495, keyH46652, keyH47908, keyH48492, keyH46579, keyH48374, keyH49309, keyH48887, keyH50483, keyH50168, keyH49532, keyH50888, keyH49254, keyH49216, keyH50419, keyH51568, keyH51287, keyH52019, keyH51498, keyH52262, keyH53100, keyH54186, keyH53815, keyH54485, keyH54068, keyH54675, keyH55075, keyH54964, keyH55563, keyH60243, keyH59134, keyH57661, keyH60879, keyH58982, keyH62575, keyH63067, keyH58826, keyH60091, keyH63863, keyH62827, keyH64282, keyH60812, keyH64153, keyH63761, keyH63697, keyH64678, keyH65007, keyH64856, keyH64918, keyH65192, keyH65384, keyH66352, keyH66011, keyH65653, keyH67010, keyH66218, keyH67304, keyH66874, keyH65955, keyH67485, keyH68055, keyH67844, keyH67727, keyH67976, keyH68364, keyH69026, keyH70130, keyH70480, keyH70046, keyH70335, keyH70411, keyH70973, keyH71588, keyH71810, keyH71907, keyH72252, keyH73356, keyH73082, keyH73870, keyH73691, keyH73988, keyH74120]
  | 7 => [keyH39256, keyH46537, keyH51286, keyH48886, keyH52992, keyH54914, keyH55519, keyH52669, keyH55952, keyH56645, keyH57003, keyH52510, keyH52845, keyH56494, keyH57242, keyH56323, keyH57469, keyH57366, keyH56198, keyH56241, keyH56933, keyH67726, keyH65652, keyH64644, keyH72693, keyH57660, keyH70972, keyH69025, keyH74344, keyH73081, keyH72251, keyH68792, keyH74660, keyH75422, keyH75128, keyH74932, keyH68705, keyH68945, keyH75833, keyH75672, keyH75355, keyH73021, keyH75735]
  | 8 => [keyH39255, keyH57659]
  | _ => []
private def flags2 : ℕ → ℕ
  | 2 => 42307582002575910332922579714097346549017899709713998034217522897561970639123926132812109468141778230245837569601494931472384
  | 3 => 16368179888280915166056380683635231236659394445257402650611985698796690980044183507470166377274946831494147891677152455859864979356367342046184279785536
  | 4 => 445181172621947419915328958538305219870695230097222243733287072915685743970971088518524957940094724452213652660085449207269326383799084075492041799237642
  | 5 => 130935627487133691857374198993050328076668126989276984599043744550817341281057859897528318879529138654388865117459638214300511680476926115817455985164288
  | 6 => 428814335087073717180137727455805368955764301546452574992447286890945460079085584205155692519013295633635098940665314523864864079166982512992010989733888
  | 7 => 6546781240192852815029101258782194285787717810414286671326415896589678312640675102194740909578302928650381791630038930056000170820654696283909709103360
  | 8 => 18014398509744128
  | _ => 0
private def pl2 : TinyPlan := ⟨rows2,flags2⟩

section
set_option maxHeartbeats 30000000 in
set_option maxRecDepth 12000 in
private theorem bH39312 : leafH pl2 3 keyH39312 = true := by decide +kernel
set_option maxHeartbeats 30000000 in
set_option maxRecDepth 12000 in
private theorem bH39278 : leafH pl2 4 keyH39278 = true := by decide +kernel
set_option maxHeartbeats 30000000 in
set_option maxRecDepth 12000 in
private theorem bH39307 : leafH pl2 4 keyH39307 = true := by decide +kernel
set_option maxHeartbeats 30000000 in
set_option maxRecDepth 12000 in
private theorem bH39454 : leafH pl2 3 keyH39454 = true := by decide +kernel
set_option maxHeartbeats 30000000 in
set_option maxRecDepth 12000 in
private theorem bH39479 : leafH pl2 3 keyH39479 = true := by decide +kernel
set_option maxHeartbeats 30000000 in
set_option maxRecDepth 12000 in
private theorem bH39449 : leafH pl2 4 keyH39449 = true := by decide +kernel
set_option maxHeartbeats 30000000 in
set_option maxRecDepth 12000 in
private theorem bH39614 : leafH pl2 4 keyH39614 = true := by decide +kernel
set_option maxHeartbeats 30000000 in
set_option maxRecDepth 12000 in
private theorem bH39423 : leafH pl2 5 keyH39423 = true := by decide +kernel
set_option maxHeartbeats 30000000 in
set_option maxRecDepth 12000 in
private theorem bH39258 : leafH pl2 5 keyH39258 = true := by decide +kernel
set_option maxHeartbeats 30000000 in
set_option maxRecDepth 12000 in
private theorem bH39818 : leafH pl2 5 keyH39818 = true := by decide +kernel
set_option maxHeartbeats 30000000 in
set_option maxRecDepth 12000 in
private theorem bH40238 : leafH pl2 5 keyH40238 = true := by decide +kernel
set_option maxHeartbeats 30000000 in
set_option maxRecDepth 12000 in
private theorem bH40454 : leafH pl2 4 keyH40454 = true := by decide +kernel
set_option maxHeartbeats 30000000 in
set_option maxRecDepth 12000 in
private theorem bH40453 : leafH pl2 5 keyH40453 = true := by decide +kernel
set_option maxHeartbeats 30000000 in
set_option maxRecDepth 12000 in
private theorem bH40770 : leafH pl2 5 keyH40770 = true := by decide +kernel
set_option maxHeartbeats 30000000 in
set_option maxRecDepth 12000 in
private theorem bH41231 : leafH pl2 2 keyH41231 = true := by decide +kernel
set_option maxHeartbeats 30000000 in
set_option maxRecDepth 12000 in
private theorem bH41210 : leafH pl2 3 keyH41210 = true := by decide +kernel
set_option maxHeartbeats 30000000 in
set_option maxRecDepth 12000 in
private theorem bH41319 : leafH pl2 3 keyH41319 = true := by decide +kernel
set_option maxHeartbeats 30000000 in
set_option maxRecDepth 12000 in
private theorem bH41209 : leafH pl2 4 keyH41209 = true := by decide +kernel
set_option maxHeartbeats 30000000 in
set_option maxRecDepth 12000 in
private theorem bH41627 : leafH pl2 4 keyH41627 = true := by decide +kernel
set_option maxHeartbeats 30000000 in
set_option maxRecDepth 12000 in
private theorem bH41539 : leafH pl2 4 keyH41539 = true := by decide +kernel
set_option maxHeartbeats 30000000 in
set_option maxRecDepth 12000 in
private theorem bH41208 : leafH pl2 5 keyH41208 = true := by decide +kernel
set_option maxHeartbeats 30000000 in
set_option maxRecDepth 12000 in
private theorem bH42303 : leafH pl2 5 keyH42303 = true := by decide +kernel
set_option maxHeartbeats 30000000 in
set_option maxRecDepth 12000 in
private theorem bH42834 : leafH pl2 5 keyH42834 = true := by decide +kernel
set_option maxHeartbeats 30000000 in
set_option maxRecDepth 12000 in
private theorem bH42677 : leafH pl2 5 keyH42677 = true := by decide +kernel
set_option maxHeartbeats 30000000 in
set_option maxRecDepth 12000 in
private theorem bH42182 : leafH pl2 5 keyH42182 = true := by decide +kernel
set_option maxHeartbeats 30000000 in
set_option maxRecDepth 12000 in
private theorem bH43132 : leafH pl2 5 keyH43132 = true := by decide +kernel
set_option maxHeartbeats 30000000 in
set_option maxRecDepth 12000 in
private theorem bH43337 : leafH pl2 5 keyH43337 = true := by decide +kernel
set_option maxHeartbeats 30000000 in
set_option maxRecDepth 12000 in
private theorem bH43720 : leafH pl2 5 keyH43720 = true := by decide +kernel
set_option maxHeartbeats 30000000 in
set_option maxRecDepth 12000 in
private theorem bH44479 : leafH pl2 5 keyH44479 = true := by decide +kernel
set_option maxHeartbeats 30000000 in
set_option maxRecDepth 12000 in
private theorem bH45023 : leafH pl2 5 keyH45023 = true := by decide +kernel
set_option maxHeartbeats 30000000 in
set_option maxRecDepth 12000 in
private theorem bH44860 : leafH pl2 5 keyH44860 = true := by decide +kernel
set_option maxHeartbeats 30000000 in
set_option maxRecDepth 12000 in
private theorem bH40452 : leafH pl2 6 keyH40452 = true := by decide +kernel
set_option maxHeartbeats 30000000 in
set_option maxRecDepth 12000 in
private theorem bH39257 : leafH pl2 6 keyH39257 = true := by decide +kernel
set_option maxHeartbeats 30000000 in
set_option maxRecDepth 12000 in
private theorem bH41207 : leafH pl2 6 keyH41207 = true := by decide +kernel
set_option maxHeartbeats 30000000 in
set_option maxRecDepth 12000 in
private theorem bH40084 : leafH pl2 6 keyH40084 = true := by decide +kernel
set_option maxHeartbeats 30000000 in
set_option maxRecDepth 12000 in
private theorem bH44478 : leafH pl2 6 keyH44478 = true := by decide +kernel
set_option maxHeartbeats 30000000 in
set_option maxRecDepth 12000 in
private theorem bH40223 : leafH pl2 6 keyH40223 = true := by decide +kernel
set_option maxHeartbeats 30000000 in
set_option maxRecDepth 12000 in
private theorem bH45684 : leafH pl2 6 keyH45684 = true := by decide +kernel
set_option maxHeartbeats 30000000 in
set_option maxRecDepth 12000 in
private theorem bH43336 : leafH pl2 6 keyH43336 = true := by decide +kernel
set_option maxHeartbeats 30000000 in
set_option maxRecDepth 12000 in
private theorem bH44218 : leafH pl2 6 keyH44218 = true := by decide +kernel
set_option maxHeartbeats 30000000 in
set_option maxRecDepth 12000 in
private theorem bH46019 : leafH pl2 6 keyH46019 = true := by decide +kernel
set_option maxHeartbeats 30000000 in
set_option maxRecDepth 12000 in
private theorem bH46210 : leafH pl2 6 keyH46210 = true := by decide +kernel
set_option maxHeartbeats 30000000 in
set_option maxRecDepth 12000 in
private theorem bH41139 : leafH pl2 6 keyH41139 = true := by decide +kernel
set_option maxHeartbeats 30000000 in
set_option maxRecDepth 12000 in
private theorem bH45567 : leafH pl2 6 keyH45567 = true := by decide +kernel
set_option maxHeartbeats 30000000 in
set_option maxRecDepth 12000 in
private theorem bH45495 : leafH pl2 6 keyH45495 = true := by decide +kernel
set_option maxHeartbeats 30000000 in
set_option maxRecDepth 12000 in
private theorem bH46654 : leafH pl2 4 keyH46654 = true := by decide +kernel
set_option maxHeartbeats 30000000 in
set_option maxRecDepth 12000 in
private theorem bH46653 : leafH pl2 5 keyH46653 = true := by decide +kernel
set_option maxHeartbeats 30000000 in
set_option maxRecDepth 12000 in
private theorem bH47166 : leafH pl2 5 keyH47166 = true := by decide +kernel
set_option maxHeartbeats 30000000 in
set_option maxRecDepth 12000 in
private theorem bH47455 : leafH pl2 5 keyH47455 = true := by decide +kernel
set_option maxHeartbeats 30000000 in
set_option maxRecDepth 12000 in
private theorem bH47909 : leafH pl2 5 keyH47909 = true := by decide +kernel
set_option maxHeartbeats 30000000 in
set_option maxRecDepth 12000 in
private theorem bH46652 : leafH pl2 6 keyH46652 = true := by decide +kernel
set_option maxHeartbeats 30000000 in
set_option maxRecDepth 12000 in
private theorem bH47908 : leafH pl2 6 keyH47908 = true := by decide +kernel
set_option maxHeartbeats 30000000 in
set_option maxRecDepth 12000 in
private theorem bH48492 : leafH pl2 6 keyH48492 = true := by decide +kernel
set_option maxHeartbeats 30000000 in
set_option maxRecDepth 12000 in
private theorem bH46579 : leafH pl2 6 keyH46579 = true := by decide +kernel
set_option maxHeartbeats 30000000 in
set_option maxRecDepth 12000 in
private theorem bH48374 : leafH pl2 6 keyH48374 = true := by decide +kernel
set_option maxHeartbeats 30000000 in
set_option maxRecDepth 12000 in
private theorem bH48917 : leafH pl2 3 keyH48917 = true := by decide +kernel
set_option maxHeartbeats 30000000 in
set_option maxRecDepth 12000 in
private theorem bH48918 : leafH pl2 3 keyH48918 = true := by decide +kernel
set_option maxHeartbeats 30000000 in
set_option maxRecDepth 12000 in
private theorem bH48919 : leafH pl2 3 keyH48919 = true := by decide +kernel
set_option maxHeartbeats 30000000 in
set_option maxRecDepth 12000 in
private theorem bH48920 : leafH pl2 3 keyH48920 = true := by decide +kernel
set_option maxHeartbeats 30000000 in
set_option maxRecDepth 12000 in
private theorem bH48921 : leafH pl2 3 keyH48921 = true := by decide +kernel
set_option maxHeartbeats 30000000 in
set_option maxRecDepth 12000 in
private theorem bH48922 : leafH pl2 3 keyH48922 = true := by decide +kernel
set_option maxHeartbeats 30000000 in
set_option maxRecDepth 12000 in
private theorem bH48933 : leafH pl2 3 keyH48933 = true := by decide +kernel
set_option maxHeartbeats 30000000 in
set_option maxRecDepth 12000 in
private theorem bH48934 : leafH pl2 3 keyH48934 = true := by decide +kernel
set_option maxHeartbeats 30000000 in
set_option maxRecDepth 12000 in
private theorem bH48924 : leafH pl2 3 keyH48924 = true := by decide +kernel
set_option maxHeartbeats 30000000 in
set_option maxRecDepth 12000 in
private theorem bH48925 : leafH pl2 3 keyH48925 = true := by decide +kernel
set_option maxHeartbeats 30000000 in
set_option maxRecDepth 12000 in
private theorem bH48926 : leafH pl2 3 keyH48926 = true := by decide +kernel
set_option maxHeartbeats 30000000 in
set_option maxRecDepth 12000 in
private theorem bH48923 : leafH pl2 3 keyH48923 = true := by decide +kernel
set_option maxHeartbeats 30000000 in
set_option maxRecDepth 12000 in
private theorem bH48936 : leafH pl2 3 keyH48936 = true := by decide +kernel
set_option maxHeartbeats 30000000 in
set_option maxRecDepth 12000 in
private theorem bH48937 : leafH pl2 3 keyH48937 = true := by decide +kernel
set_option maxHeartbeats 30000000 in
set_option maxRecDepth 12000 in
private theorem bH48935 : leafH pl2 3 keyH48935 = true := by decide +kernel
set_option maxHeartbeats 30000000 in
set_option maxRecDepth 12000 in
private theorem bH48939 : leafH pl2 3 keyH48939 = true := by decide +kernel
set_option maxHeartbeats 30000000 in
set_option maxRecDepth 12000 in
private theorem bH48927 : leafH pl2 3 keyH48927 = true := by decide +kernel
set_option maxHeartbeats 30000000 in
set_option maxRecDepth 12000 in
private theorem bH48929 : leafH pl2 3 keyH48929 = true := by decide +kernel
set_option maxHeartbeats 30000000 in
set_option maxRecDepth 12000 in
private theorem bH48938 : leafH pl2 3 keyH48938 = true := by decide +kernel
set_option maxHeartbeats 30000000 in
set_option maxRecDepth 12000 in
private theorem bH48940 : leafH pl2 3 keyH48940 = true := by decide +kernel
set_option maxHeartbeats 30000000 in
set_option maxRecDepth 12000 in
private theorem bH48928 : leafH pl2 3 keyH48928 = true := by decide +kernel
set_option maxHeartbeats 30000000 in
set_option maxRecDepth 12000 in
private theorem bH48941 : leafH pl2 3 keyH48941 = true := by decide +kernel
set_option maxHeartbeats 30000000 in
set_option maxRecDepth 12000 in
private theorem bH48930 : leafH pl2 3 keyH48930 = true := by decide +kernel
set_option maxHeartbeats 30000000 in
set_option maxRecDepth 12000 in
private theorem bH48932 : leafH pl2 3 keyH48932 = true := by decide +kernel
set_option maxHeartbeats 30000000 in
set_option maxRecDepth 12000 in
private theorem bH48942 : leafH pl2 3 keyH48942 = true := by decide +kernel
set_option maxHeartbeats 30000000 in
set_option maxRecDepth 12000 in
private theorem bH48931 : leafH pl2 3 keyH48931 = true := by decide +kernel
set_option maxHeartbeats 30000000 in
set_option maxRecDepth 12000 in
private theorem bH48943 : leafH pl2 3 keyH48943 = true := by decide +kernel
set_option maxHeartbeats 30000000 in
set_option maxRecDepth 12000 in
private theorem bH48946 : leafH pl2 3 keyH48946 = true := by decide +kernel
set_option maxHeartbeats 30000000 in
set_option maxRecDepth 12000 in
private theorem bH48944 : leafH pl2 3 keyH48944 = true := by decide +kernel
set_option maxHeartbeats 30000000 in
set_option maxRecDepth 12000 in
private theorem bH48945 : leafH pl2 3 keyH48945 = true := by decide +kernel
set_option maxHeartbeats 30000000 in
set_option maxRecDepth 12000 in
private theorem bH48947 : leafH pl2 3 keyH48947 = true := by decide +kernel
set_option maxHeartbeats 30000000 in
set_option maxRecDepth 12000 in
private theorem bH48948 : leafH pl2 3 keyH48948 = true := by decide +kernel
set_option maxHeartbeats 30000000 in
set_option maxRecDepth 12000 in
private theorem bH48949 : leafH pl2 3 keyH48949 = true := by decide +kernel
set_option maxHeartbeats 30000000 in
set_option maxRecDepth 12000 in
private theorem bH48950 : leafH pl2 3 keyH48950 = true := by decide +kernel
set_option maxHeartbeats 30000000 in
set_option maxRecDepth 12000 in
private theorem bH48951 : leafH pl2 3 keyH48951 = true := by decide +kernel
set_option maxHeartbeats 30000000 in
set_option maxRecDepth 12000 in
private theorem bH48952 : leafH pl2 3 keyH48952 = true := by decide +kernel
set_option maxHeartbeats 30000000 in
set_option maxRecDepth 12000 in
private theorem bH48953 : leafH pl2 3 keyH48953 = true := by decide +kernel
set_option maxHeartbeats 30000000 in
set_option maxRecDepth 12000 in
private theorem bH48916 : leafH pl2 4 keyH48916 = true := by decide +kernel
set_option maxHeartbeats 30000000 in
set_option maxRecDepth 12000 in
private theorem bH48915 : leafH pl2 5 keyH48915 = true := by decide +kernel
set_option maxHeartbeats 30000000 in
set_option maxRecDepth 12000 in
private theorem bH49534 : leafH pl2 4 keyH49534 = true := by decide +kernel
set_option maxHeartbeats 30000000 in
set_option maxRecDepth 12000 in
private theorem bH49533 : leafH pl2 5 keyH49533 = true := by decide +kernel
set_option maxHeartbeats 30000000 in
set_option maxRecDepth 12000 in
private theorem bH49796 : leafH pl2 5 keyH49796 = true := by decide +kernel
set_option maxHeartbeats 30000000 in
set_option maxRecDepth 12000 in
private theorem bH49309 : leafH pl2 6 keyH49309 = true := by decide +kernel
set_option maxHeartbeats 30000000 in
set_option maxRecDepth 12000 in
private theorem bH48887 : leafH pl2 6 keyH48887 = true := by decide +kernel
set_option maxHeartbeats 30000000 in
set_option maxRecDepth 12000 in
private theorem bH50483 : leafH pl2 6 keyH50483 = true := by decide +kernel
set_option maxHeartbeats 30000000 in
set_option maxRecDepth 12000 in
private theorem bH50168 : leafH pl2 6 keyH50168 = true := by decide +kernel
set_option maxHeartbeats 30000000 in
set_option maxRecDepth 12000 in
private theorem bH49532 : leafH pl2 6 keyH49532 = true := by decide +kernel
set_option maxHeartbeats 30000000 in
set_option maxRecDepth 12000 in
private theorem bH50888 : leafH pl2 6 keyH50888 = true := by decide +kernel
set_option maxHeartbeats 30000000 in
set_option maxRecDepth 12000 in
private theorem bH49254 : leafH pl2 6 keyH49254 = true := by decide +kernel
set_option maxHeartbeats 30000000 in
set_option maxRecDepth 12000 in
private theorem bH49216 : leafH pl2 6 keyH49216 = true := by decide +kernel
set_option maxHeartbeats 30000000 in
set_option maxRecDepth 12000 in
private theorem bH50419 : leafH pl2 6 keyH50419 = true := by decide +kernel
set_option maxHeartbeats 30000000 in
set_option maxRecDepth 12000 in
private theorem bH51302 : leafH pl2 4 keyH51302 = true := by decide +kernel
set_option maxHeartbeats 30000000 in
set_option maxRecDepth 12000 in
private theorem bH51568 : leafH pl2 6 keyH51568 = true := by decide +kernel
set_option maxHeartbeats 30000000 in
set_option maxRecDepth 12000 in
private theorem bH51287 : leafH pl2 6 keyH51287 = true := by decide +kernel
set_option maxHeartbeats 30000000 in
set_option maxRecDepth 12000 in
private theorem bH52019 : leafH pl2 6 keyH52019 = true := by decide +kernel
set_option maxHeartbeats 30000000 in
set_option maxRecDepth 12000 in
private theorem bH51498 : leafH pl2 6 keyH51498 = true := by decide +kernel
set_option maxHeartbeats 30000000 in
set_option maxRecDepth 12000 in
private theorem bH52262 : leafH pl2 6 keyH52262 = true := by decide +kernel
set_option maxHeartbeats 30000000 in
set_option maxRecDepth 12000 in
private theorem bH53101 : leafH pl2 5 keyH53101 = true := by decide +kernel
set_option maxHeartbeats 30000000 in
set_option maxRecDepth 12000 in
private theorem bH53100 : leafH pl2 6 keyH53100 = true := by decide +kernel
set_option maxHeartbeats 30000000 in
set_option maxRecDepth 12000 in
private theorem bH54186 : leafH pl2 6 keyH54186 = true := by decide +kernel
set_option maxHeartbeats 30000000 in
set_option maxRecDepth 12000 in
private theorem bH53815 : leafH pl2 6 keyH53815 = true := by decide +kernel
set_option maxHeartbeats 30000000 in
set_option maxRecDepth 12000 in
private theorem bH54485 : leafH pl2 6 keyH54485 = true := by decide +kernel
set_option maxHeartbeats 30000000 in
set_option maxRecDepth 12000 in
private theorem bH54068 : leafH pl2 6 keyH54068 = true := by decide +kernel
set_option maxHeartbeats 30000000 in
set_option maxRecDepth 12000 in
private theorem bH54675 : leafH pl2 6 keyH54675 = true := by decide +kernel
set_option maxHeartbeats 30000000 in
set_option maxRecDepth 12000 in
private theorem bH55075 : leafH pl2 6 keyH55075 = true := by decide +kernel
set_option maxHeartbeats 30000000 in
set_option maxRecDepth 12000 in
private theorem bH54964 : leafH pl2 6 keyH54964 = true := by decide +kernel
set_option maxHeartbeats 30000000 in
set_option maxRecDepth 12000 in
private theorem bH55563 : leafH pl2 6 keyH55563 = true := by decide +kernel
set_option maxHeartbeats 30000000 in
set_option maxRecDepth 12000 in
private theorem bH39256 : leafH pl2 7 keyH39256 = true := by decide +kernel
set_option maxHeartbeats 30000000 in
set_option maxRecDepth 12000 in
private theorem bH46537 : leafH pl2 7 keyH46537 = true := by decide +kernel
set_option maxHeartbeats 30000000 in
set_option maxRecDepth 12000 in
private theorem bH51286 : leafH pl2 7 keyH51286 = true := by decide +kernel
set_option maxHeartbeats 30000000 in
set_option maxRecDepth 12000 in
private theorem bH48886 : leafH pl2 7 keyH48886 = true := by decide +kernel
set_option maxHeartbeats 30000000 in
set_option maxRecDepth 12000 in
private theorem bH52992 : leafH pl2 7 keyH52992 = true := by decide +kernel
set_option maxHeartbeats 30000000 in
set_option maxRecDepth 12000 in
private theorem bH54914 : leafH pl2 7 keyH54914 = true := by decide +kernel
set_option maxHeartbeats 30000000 in
set_option maxRecDepth 12000 in
private theorem bH55519 : leafH pl2 7 keyH55519 = true := by decide +kernel
set_option maxHeartbeats 30000000 in
set_option maxRecDepth 12000 in
private theorem bH52669 : leafH pl2 7 keyH52669 = true := by decide +kernel
set_option maxHeartbeats 30000000 in
set_option maxRecDepth 12000 in
private theorem bH55952 : leafH pl2 7 keyH55952 = true := by decide +kernel
set_option maxHeartbeats 30000000 in
set_option maxRecDepth 12000 in
private theorem bH56645 : leafH pl2 7 keyH56645 = true := by decide +kernel
set_option maxHeartbeats 30000000 in
set_option maxRecDepth 12000 in
private theorem bH57003 : leafH pl2 7 keyH57003 = true := by decide +kernel
set_option maxHeartbeats 30000000 in
set_option maxRecDepth 12000 in
private theorem bH52510 : leafH pl2 7 keyH52510 = true := by decide +kernel
set_option maxHeartbeats 30000000 in
set_option maxRecDepth 12000 in
private theorem bH52845 : leafH pl2 7 keyH52845 = true := by decide +kernel
set_option maxHeartbeats 30000000 in
set_option maxRecDepth 12000 in
private theorem bH56494 : leafH pl2 7 keyH56494 = true := by decide +kernel
set_option maxHeartbeats 30000000 in
set_option maxRecDepth 12000 in
private theorem bH57242 : leafH pl2 7 keyH57242 = true := by decide +kernel
set_option maxHeartbeats 30000000 in
set_option maxRecDepth 12000 in
private theorem bH56323 : leafH pl2 7 keyH56323 = true := by decide +kernel
set_option maxHeartbeats 30000000 in
set_option maxRecDepth 12000 in
private theorem bH57469 : leafH pl2 7 keyH57469 = true := by decide +kernel
set_option maxHeartbeats 30000000 in
set_option maxRecDepth 12000 in
private theorem bH57366 : leafH pl2 7 keyH57366 = true := by decide +kernel
set_option maxHeartbeats 30000000 in
set_option maxRecDepth 12000 in
private theorem bH56198 : leafH pl2 7 keyH56198 = true := by decide +kernel
set_option maxHeartbeats 30000000 in
set_option maxRecDepth 12000 in
private theorem bH56241 : leafH pl2 7 keyH56241 = true := by decide +kernel
set_option maxHeartbeats 30000000 in
set_option maxRecDepth 12000 in
private theorem bH56933 : leafH pl2 7 keyH56933 = true := by decide +kernel
set_option maxHeartbeats 30000000 in
set_option maxRecDepth 12000 in
private theorem bH39255 : leafH pl2 8 keyH39255 = true := by decide +kernel
set_option maxHeartbeats 30000000 in
set_option maxRecDepth 12000 in
private theorem bH57665 : leafH pl2 3 keyH57665 = true := by decide +kernel
set_option maxHeartbeats 30000000 in
set_option maxRecDepth 12000 in
private theorem bH57669 : leafH pl2 3 keyH57669 = true := by decide +kernel
set_option maxHeartbeats 30000000 in
set_option maxRecDepth 12000 in
private theorem bH57670 : leafH pl2 3 keyH57670 = true := by decide +kernel
set_option maxHeartbeats 30000000 in
set_option maxRecDepth 12000 in
private theorem bH57666 : leafH pl2 3 keyH57666 = true := by decide +kernel
set_option maxHeartbeats 30000000 in
set_option maxRecDepth 12000 in
private theorem bH57671 : leafH pl2 3 keyH57671 = true := by decide +kernel
set_option maxHeartbeats 30000000 in
set_option maxRecDepth 12000 in
private theorem bH57667 : leafH pl2 3 keyH57667 = true := by decide +kernel
set_option maxHeartbeats 30000000 in
set_option maxRecDepth 12000 in
private theorem bH57668 : leafH pl2 3 keyH57668 = true := by decide +kernel
set_option maxHeartbeats 30000000 in
set_option maxRecDepth 12000 in
private theorem bH57664 : leafH pl2 4 keyH57664 = true := by decide +kernel
set_option maxHeartbeats 30000000 in
set_option maxRecDepth 12000 in
private theorem bH57717 : leafH pl2 4 keyH57717 = true := by decide +kernel
set_option maxHeartbeats 30000000 in
set_option maxRecDepth 12000 in
private theorem bH57747 : leafH pl2 4 keyH57747 = true := by decide +kernel
set_option maxHeartbeats 30000000 in
set_option maxRecDepth 12000 in
private theorem bH57911 : leafH pl2 3 keyH57911 = true := by decide +kernel
set_option maxHeartbeats 30000000 in
set_option maxRecDepth 12000 in
private theorem bH58041 : leafH pl2 3 keyH58041 = true := by decide +kernel
set_option maxHeartbeats 30000000 in
set_option maxRecDepth 12000 in
private theorem bH58046 : leafH pl2 3 keyH58046 = true := by decide +kernel
set_option maxHeartbeats 30000000 in
set_option maxRecDepth 12000 in
private theorem bH57990 : leafH pl2 4 keyH57990 = true := by decide +kernel
set_option maxHeartbeats 30000000 in
set_option maxRecDepth 12000 in
private theorem bH57910 : leafH pl2 4 keyH57910 = true := by decide +kernel
set_option maxHeartbeats 30000000 in
set_option maxRecDepth 12000 in
private theorem bH58040 : leafH pl2 4 keyH58040 = true := by decide +kernel
set_option maxHeartbeats 30000000 in
set_option maxRecDepth 12000 in
private theorem bH58108 : leafH pl2 4 keyH58108 = true := by decide +kernel
set_option maxHeartbeats 30000000 in
set_option maxRecDepth 12000 in
private theorem bH57949 : leafH pl2 4 keyH57949 = true := by decide +kernel
set_option maxHeartbeats 30000000 in
set_option maxRecDepth 12000 in
private theorem bH58146 : leafH pl2 4 keyH58146 = true := by decide +kernel
set_option maxHeartbeats 30000000 in
set_option maxRecDepth 12000 in
private theorem bH58369 : leafH pl2 3 keyH58369 = true := by decide +kernel
set_option maxHeartbeats 30000000 in
set_option maxRecDepth 12000 in
private theorem bH58367 : leafH pl2 4 keyH58367 = true := by decide +kernel
set_option maxHeartbeats 30000000 in
set_option maxRecDepth 12000 in
private theorem bH57662 : leafH pl2 5 keyH57662 = true := by decide +kernel
set_option maxHeartbeats 30000000 in
set_option maxRecDepth 12000 in
private theorem bH57909 : leafH pl2 5 keyH57909 = true := by decide +kernel
set_option maxHeartbeats 30000000 in
set_option maxRecDepth 12000 in
private theorem bH58366 : leafH pl2 5 keyH58366 = true := by decide +kernel
set_option maxHeartbeats 30000000 in
set_option maxRecDepth 12000 in
private theorem bH58294 : leafH pl2 5 keyH58294 = true := by decide +kernel
set_option maxHeartbeats 30000000 in
set_option maxRecDepth 12000 in
private theorem bH58592 : leafH pl2 5 keyH58592 = true := by decide +kernel
set_option maxHeartbeats 30000000 in
set_option maxRecDepth 12000 in
private theorem bH58850 : leafH pl2 4 keyH58850 = true := by decide +kernel
set_option maxHeartbeats 30000000 in
set_option maxRecDepth 12000 in
private theorem bH58848 : leafH pl2 5 keyH58848 = true := by decide +kernel
set_option maxHeartbeats 30000000 in
set_option maxRecDepth 12000 in
private theorem bH59168 : leafH pl2 3 keyH59168 = true := by decide +kernel
set_option maxHeartbeats 30000000 in
set_option maxRecDepth 12000 in
private theorem bH59169 : leafH pl2 3 keyH59169 = true := by decide +kernel
set_option maxHeartbeats 30000000 in
set_option maxRecDepth 12000 in
private theorem bH59170 : leafH pl2 3 keyH59170 = true := by decide +kernel
set_option maxHeartbeats 30000000 in
set_option maxRecDepth 12000 in
private theorem bH59171 : leafH pl2 3 keyH59171 = true := by decide +kernel
set_option maxHeartbeats 30000000 in
set_option maxRecDepth 12000 in
private theorem bH59180 : leafH pl2 3 keyH59180 = true := by decide +kernel
set_option maxHeartbeats 30000000 in
set_option maxRecDepth 12000 in
private theorem bH59172 : leafH pl2 3 keyH59172 = true := by decide +kernel
set_option maxHeartbeats 30000000 in
set_option maxRecDepth 12000 in
private theorem bH59181 : leafH pl2 3 keyH59181 = true := by decide +kernel
set_option maxHeartbeats 30000000 in
set_option maxRecDepth 12000 in
private theorem bH59182 : leafH pl2 3 keyH59182 = true := by decide +kernel
set_option maxHeartbeats 30000000 in
set_option maxRecDepth 12000 in
private theorem bH59173 : leafH pl2 3 keyH59173 = true := by decide +kernel
set_option maxHeartbeats 30000000 in
set_option maxRecDepth 12000 in
private theorem bH59175 : leafH pl2 3 keyH59175 = true := by decide +kernel
set_option maxHeartbeats 30000000 in
set_option maxRecDepth 12000 in
private theorem bH59183 : leafH pl2 3 keyH59183 = true := by decide +kernel
set_option maxHeartbeats 30000000 in
set_option maxRecDepth 12000 in
private theorem bH59186 : leafH pl2 3 keyH59186 = true := by decide +kernel
set_option maxHeartbeats 30000000 in
set_option maxRecDepth 12000 in
private theorem bH59184 : leafH pl2 3 keyH59184 = true := by decide +kernel
set_option maxHeartbeats 30000000 in
set_option maxRecDepth 12000 in
private theorem bH59185 : leafH pl2 3 keyH59185 = true := by decide +kernel
set_option maxHeartbeats 30000000 in
set_option maxRecDepth 12000 in
private theorem bH59174 : leafH pl2 3 keyH59174 = true := by decide +kernel
set_option maxHeartbeats 30000000 in
set_option maxRecDepth 12000 in
private theorem bH59176 : leafH pl2 3 keyH59176 = true := by decide +kernel
set_option maxHeartbeats 30000000 in
set_option maxRecDepth 12000 in
private theorem bH59177 : leafH pl2 3 keyH59177 = true := by decide +kernel
set_option maxHeartbeats 30000000 in
set_option maxRecDepth 12000 in
private theorem bH59178 : leafH pl2 3 keyH59178 = true := by decide +kernel
set_option maxHeartbeats 30000000 in
set_option maxRecDepth 12000 in
private theorem bH59179 : leafH pl2 3 keyH59179 = true := by decide +kernel
set_option maxHeartbeats 30000000 in
set_option maxRecDepth 12000 in
private theorem bH59188 : leafH pl2 3 keyH59188 = true := by decide +kernel
set_option maxHeartbeats 30000000 in
set_option maxRecDepth 12000 in
private theorem bH59187 : leafH pl2 3 keyH59187 = true := by decide +kernel
set_option maxHeartbeats 30000000 in
set_option maxRecDepth 12000 in
private theorem bH59189 : leafH pl2 3 keyH59189 = true := by decide +kernel
set_option maxHeartbeats 30000000 in
set_option maxRecDepth 12000 in
private theorem bH59190 : leafH pl2 3 keyH59190 = true := by decide +kernel
set_option maxHeartbeats 30000000 in
set_option maxRecDepth 12000 in
private theorem bH59191 : leafH pl2 3 keyH59191 = true := by decide +kernel
set_option maxHeartbeats 30000000 in
set_option maxRecDepth 12000 in
private theorem bH59192 : leafH pl2 3 keyH59192 = true := by decide +kernel
set_option maxHeartbeats 30000000 in
set_option maxRecDepth 12000 in
private theorem bH59193 : leafH pl2 3 keyH59193 = true := by decide +kernel
set_option maxHeartbeats 30000000 in
set_option maxRecDepth 12000 in
private theorem bH59194 : leafH pl2 3 keyH59194 = true := by decide +kernel
set_option maxHeartbeats 30000000 in
set_option maxRecDepth 12000 in
private theorem bH59195 : leafH pl2 3 keyH59195 = true := by decide +kernel
set_option maxHeartbeats 30000000 in
set_option maxRecDepth 12000 in
private theorem bH59196 : leafH pl2 3 keyH59196 = true := by decide +kernel
set_option maxHeartbeats 30000000 in
set_option maxRecDepth 12000 in
private theorem bH59197 : leafH pl2 3 keyH59197 = true := by decide +kernel
set_option maxHeartbeats 30000000 in
set_option maxRecDepth 12000 in
private theorem bH59198 : leafH pl2 3 keyH59198 = true := by decide +kernel
set_option maxHeartbeats 30000000 in
set_option maxRecDepth 12000 in
private theorem bH59199 : leafH pl2 3 keyH59199 = true := by decide +kernel
set_option maxHeartbeats 30000000 in
set_option maxRecDepth 12000 in
private theorem bH59250 : leafH pl2 3 keyH59250 = true := by decide +kernel
set_option maxHeartbeats 30000000 in
set_option maxRecDepth 12000 in
private theorem bH59251 : leafH pl2 3 keyH59251 = true := by decide +kernel
set_option maxHeartbeats 30000000 in
set_option maxRecDepth 12000 in
private theorem bH59254 : leafH pl2 3 keyH59254 = true := by decide +kernel
set_option maxHeartbeats 30000000 in
set_option maxRecDepth 12000 in
private theorem bH59255 : leafH pl2 3 keyH59255 = true := by decide +kernel
set_option maxHeartbeats 30000000 in
set_option maxRecDepth 12000 in
private theorem bH59252 : leafH pl2 3 keyH59252 = true := by decide +kernel
set_option maxHeartbeats 30000000 in
set_option maxRecDepth 12000 in
private theorem bH59253 : leafH pl2 3 keyH59253 = true := by decide +kernel
set_option maxHeartbeats 30000000 in
set_option maxRecDepth 12000 in
private theorem bH59256 : leafH pl2 3 keyH59256 = true := by decide +kernel
set_option maxHeartbeats 30000000 in
set_option maxRecDepth 12000 in
private theorem bH59257 : leafH pl2 3 keyH59257 = true := by decide +kernel
set_option maxHeartbeats 30000000 in
set_option maxRecDepth 12000 in
private theorem bH59258 : leafH pl2 3 keyH59258 = true := by decide +kernel
set_option maxHeartbeats 30000000 in
set_option maxRecDepth 12000 in
private theorem bH59259 : leafH pl2 3 keyH59259 = true := by decide +kernel
set_option maxHeartbeats 30000000 in
set_option maxRecDepth 12000 in
private theorem bH59260 : leafH pl2 3 keyH59260 = true := by decide +kernel
set_option maxHeartbeats 30000000 in
set_option maxRecDepth 12000 in
private theorem bH59249 : leafH pl2 4 keyH59249 = true := by decide +kernel
set_option maxHeartbeats 30000000 in
set_option maxRecDepth 12000 in
private theorem bH59167 : leafH pl2 4 keyH59167 = true := by decide +kernel
set_option maxHeartbeats 30000000 in
set_option maxRecDepth 12000 in
private theorem bH59327 : leafH pl2 4 keyH59327 = true := by decide +kernel
set_option maxHeartbeats 30000000 in
set_option maxRecDepth 12000 in
private theorem bH59363 : leafH pl2 4 keyH59363 = true := by decide +kernel
set_option maxHeartbeats 30000000 in
set_option maxRecDepth 12000 in
private theorem bH59387 : leafH pl2 4 keyH59387 = true := by decide +kernel
set_option maxHeartbeats 30000000 in
set_option maxRecDepth 12000 in
private theorem bH59559 : leafH pl2 4 keyH59559 = true := by decide +kernel
set_option maxHeartbeats 30000000 in
set_option maxRecDepth 12000 in
private theorem bH59166 : leafH pl2 5 keyH59166 = true := by decide +kernel
set_option maxHeartbeats 30000000 in
set_option maxRecDepth 12000 in
private theorem bH59750 : leafH pl2 5 keyH59750 = true := by decide +kernel
set_option maxHeartbeats 30000000 in
set_option maxRecDepth 12000 in
private theorem bH59663 : leafH pl2 5 keyH59663 = true := by decide +kernel
set_option maxHeartbeats 30000000 in
set_option maxRecDepth 12000 in
private theorem bH59558 : leafH pl2 5 keyH59558 = true := by decide +kernel
set_option maxHeartbeats 30000000 in
set_option maxRecDepth 12000 in
private theorem bH59499 : leafH pl2 5 keyH59499 = true := by decide +kernel
set_option maxHeartbeats 30000000 in
set_option maxRecDepth 12000 in
private theorem bH59135 : leafH pl2 5 keyH59135 = true := by decide +kernel
set_option maxHeartbeats 30000000 in
set_option maxRecDepth 12000 in
private theorem bH60302 : leafH pl2 4 keyH60302 = true := by decide +kernel
set_option maxHeartbeats 30000000 in
set_option maxRecDepth 12000 in
private theorem bH60262 : leafH pl2 4 keyH60262 = true := by decide +kernel
set_option maxHeartbeats 30000000 in
set_option maxRecDepth 12000 in
private theorem bH60244 : leafH pl2 5 keyH60244 = true := by decide +kernel
set_option maxHeartbeats 30000000 in
set_option maxRecDepth 12000 in
private theorem bH60472 : leafH pl2 5 keyH60472 = true := by decide +kernel
set_option maxHeartbeats 30000000 in
set_option maxRecDepth 12000 in
private theorem bH60881 : leafH pl2 4 keyH60881 = true := by decide +kernel
set_option maxHeartbeats 30000000 in
set_option maxRecDepth 12000 in
private theorem bH61012 : leafH pl2 4 keyH61012 = true := by decide +kernel
set_option maxHeartbeats 30000000 in
set_option maxRecDepth 12000 in
private theorem bH61160 : leafH pl2 4 keyH61160 = true := by decide +kernel
set_option maxHeartbeats 30000000 in
set_option maxRecDepth 12000 in
private theorem bH61500 : leafH pl2 5 keyH61500 = true := by decide +kernel
set_option maxHeartbeats 30000000 in
set_option maxRecDepth 12000 in
private theorem bH60880 : leafH pl2 5 keyH60880 = true := by decide +kernel
set_option maxHeartbeats 30000000 in
set_option maxRecDepth 12000 in
private theorem bH61877 : leafH pl2 5 keyH61877 = true := by decide +kernel
set_option maxHeartbeats 30000000 in
set_option maxRecDepth 12000 in
private theorem bH62210 : leafH pl2 5 keyH62210 = true := by decide +kernel
set_option maxHeartbeats 30000000 in
set_option maxRecDepth 12000 in
private theorem bH61785 : leafH pl2 5 keyH61785 = true := by decide +kernel
set_option maxHeartbeats 30000000 in
set_option maxRecDepth 12000 in
private theorem bH61406 : leafH pl2 5 keyH61406 = true := by decide +kernel
set_option maxHeartbeats 30000000 in
set_option maxRecDepth 12000 in
private theorem bH63068 : leafH pl2 5 keyH63068 = true := by decide +kernel
set_option maxHeartbeats 30000000 in
set_option maxRecDepth 12000 in
private theorem bH63274 : leafH pl2 5 keyH63274 = true := by decide +kernel
set_option maxHeartbeats 30000000 in
set_option maxRecDepth 12000 in
private theorem bH60243 : leafH pl2 6 keyH60243 = true := by decide +kernel
set_option maxHeartbeats 30000000 in
set_option maxRecDepth 12000 in
private theorem bH59134 : leafH pl2 6 keyH59134 = true := by decide +kernel
set_option maxHeartbeats 30000000 in
set_option maxRecDepth 12000 in
private theorem bH57661 : leafH pl2 6 keyH57661 = true := by decide +kernel
set_option maxHeartbeats 30000000 in
set_option maxRecDepth 12000 in
private theorem bH60879 : leafH pl2 6 keyH60879 = true := by decide +kernel
set_option maxHeartbeats 30000000 in
set_option maxRecDepth 12000 in
private theorem bH58982 : leafH pl2 6 keyH58982 = true := by decide +kernel
set_option maxHeartbeats 30000000 in
set_option maxRecDepth 12000 in
private theorem bH62575 : leafH pl2 6 keyH62575 = true := by decide +kernel
set_option maxHeartbeats 30000000 in
set_option maxRecDepth 12000 in
private theorem bH63067 : leafH pl2 6 keyH63067 = true := by decide +kernel
set_option maxHeartbeats 30000000 in
set_option maxRecDepth 12000 in
private theorem bH58826 : leafH pl2 6 keyH58826 = true := by decide +kernel
set_option maxHeartbeats 30000000 in
set_option maxRecDepth 12000 in
private theorem bH60091 : leafH pl2 6 keyH60091 = true := by decide +kernel
set_option maxHeartbeats 30000000 in
set_option maxRecDepth 12000 in
private theorem bH63863 : leafH pl2 6 keyH63863 = true := by decide +kernel
set_option maxHeartbeats 30000000 in
set_option maxRecDepth 12000 in
private theorem bH62827 : leafH pl2 6 keyH62827 = true := by decide +kernel
set_option maxHeartbeats 30000000 in
set_option maxRecDepth 12000 in
private theorem bH64282 : leafH pl2 6 keyH64282 = true := by decide +kernel
set_option maxHeartbeats 30000000 in
set_option maxRecDepth 12000 in
private theorem bH60812 : leafH pl2 6 keyH60812 = true := by decide +kernel
set_option maxHeartbeats 30000000 in
set_option maxRecDepth 12000 in
private theorem bH64153 : leafH pl2 6 keyH64153 = true := by decide +kernel
set_option maxHeartbeats 30000000 in
set_option maxRecDepth 12000 in
private theorem bH63761 : leafH pl2 6 keyH63761 = true := by decide +kernel
set_option maxHeartbeats 30000000 in
set_option maxRecDepth 12000 in
private theorem bH63697 : leafH pl2 6 keyH63697 = true := by decide +kernel
set_option maxHeartbeats 30000000 in
set_option maxRecDepth 12000 in
private theorem bH64678 : leafH pl2 6 keyH64678 = true := by decide +kernel
set_option maxHeartbeats 30000000 in
set_option maxRecDepth 12000 in
private theorem bH65007 : leafH pl2 6 keyH65007 = true := by decide +kernel
set_option maxHeartbeats 30000000 in
set_option maxRecDepth 12000 in
private theorem bH64856 : leafH pl2 6 keyH64856 = true := by decide +kernel
set_option maxHeartbeats 30000000 in
set_option maxRecDepth 12000 in
private theorem bH64918 : leafH pl2 6 keyH64918 = true := by decide +kernel
set_option maxHeartbeats 30000000 in
set_option maxRecDepth 12000 in
private theorem bH65192 : leafH pl2 6 keyH65192 = true := by decide +kernel
set_option maxHeartbeats 30000000 in
set_option maxRecDepth 12000 in
private theorem bH65384 : leafH pl2 6 keyH65384 = true := by decide +kernel
set_option maxHeartbeats 30000000 in
set_option maxRecDepth 12000 in
private theorem bH65655 : leafH pl2 4 keyH65655 = true := by decide +kernel
set_option maxHeartbeats 30000000 in
set_option maxRecDepth 12000 in
private theorem bH65662 : leafH pl2 4 keyH65662 = true := by decide +kernel
set_option maxHeartbeats 30000000 in
set_option maxRecDepth 12000 in
private theorem bH65677 : leafH pl2 4 keyH65677 = true := by decide +kernel
set_option maxHeartbeats 30000000 in
set_option maxRecDepth 12000 in
private theorem bH65729 : leafH pl2 4 keyH65729 = true := by decide +kernel
set_option maxHeartbeats 30000000 in
set_option maxRecDepth 12000 in
private theorem bH65654 : leafH pl2 5 keyH65654 = true := by decide +kernel
set_option maxHeartbeats 30000000 in
set_option maxRecDepth 12000 in
private theorem bH65728 : leafH pl2 5 keyH65728 = true := by decide +kernel
set_option maxHeartbeats 30000000 in
set_option maxRecDepth 12000 in
private theorem bH66018 : leafH pl2 5 keyH66018 = true := by decide +kernel
set_option maxHeartbeats 30000000 in
set_option maxRecDepth 12000 in
private theorem bH66075 : leafH pl2 5 keyH66075 = true := by decide +kernel
set_option maxHeartbeats 30000000 in
set_option maxRecDepth 12000 in
private theorem bH66219 : leafH pl2 5 keyH66219 = true := by decide +kernel
set_option maxHeartbeats 30000000 in
set_option maxRecDepth 12000 in
private theorem bH66353 : leafH pl2 5 keyH66353 = true := by decide +kernel
set_option maxHeartbeats 30000000 in
set_option maxRecDepth 12000 in
private theorem bH66491 : leafH pl2 5 keyH66491 = true := by decide +kernel
set_option maxHeartbeats 30000000 in
set_option maxRecDepth 12000 in
private theorem bH66352 : leafH pl2 6 keyH66352 = true := by decide +kernel
set_option maxHeartbeats 30000000 in
set_option maxRecDepth 12000 in
private theorem bH66011 : leafH pl2 6 keyH66011 = true := by decide +kernel
set_option maxHeartbeats 30000000 in
set_option maxRecDepth 12000 in
private theorem bH65653 : leafH pl2 6 keyH65653 = true := by decide +kernel
set_option maxHeartbeats 30000000 in
set_option maxRecDepth 12000 in
private theorem bH67010 : leafH pl2 6 keyH67010 = true := by decide +kernel
set_option maxHeartbeats 30000000 in
set_option maxRecDepth 12000 in
private theorem bH66218 : leafH pl2 6 keyH66218 = true := by decide +kernel
set_option maxHeartbeats 30000000 in
set_option maxRecDepth 12000 in
private theorem bH67304 : leafH pl2 6 keyH67304 = true := by decide +kernel
set_option maxHeartbeats 30000000 in
set_option maxRecDepth 12000 in
private theorem bH66874 : leafH pl2 6 keyH66874 = true := by decide +kernel
set_option maxHeartbeats 30000000 in
set_option maxRecDepth 12000 in
private theorem bH65955 : leafH pl2 6 keyH65955 = true := by decide +kernel
set_option maxHeartbeats 30000000 in
set_option maxRecDepth 12000 in
private theorem bH67485 : leafH pl2 6 keyH67485 = true := by decide +kernel
set_option maxHeartbeats 30000000 in
set_option maxRecDepth 12000 in
private theorem bH68055 : leafH pl2 6 keyH68055 = true := by decide +kernel
set_option maxHeartbeats 30000000 in
set_option maxRecDepth 12000 in
private theorem bH67844 : leafH pl2 6 keyH67844 = true := by decide +kernel
set_option maxHeartbeats 30000000 in
set_option maxRecDepth 12000 in
private theorem bH67727 : leafH pl2 6 keyH67727 = true := by decide +kernel
set_option maxHeartbeats 30000000 in
set_option maxRecDepth 12000 in
private theorem bH67976 : leafH pl2 6 keyH67976 = true := by decide +kernel
set_option maxHeartbeats 30000000 in
set_option maxRecDepth 12000 in
private theorem bH68364 : leafH pl2 6 keyH68364 = true := by decide +kernel
set_option maxHeartbeats 30000000 in
set_option maxRecDepth 12000 in
private theorem bH69086 : leafH pl2 4 keyH69086 = true := by decide +kernel
set_option maxHeartbeats 30000000 in
set_option maxRecDepth 12000 in
private theorem bH69147 : leafH pl2 4 keyH69147 = true := by decide +kernel
set_option maxHeartbeats 30000000 in
set_option maxRecDepth 12000 in
private theorem bH69085 : leafH pl2 5 keyH69085 = true := by decide +kernel
set_option maxHeartbeats 30000000 in
set_option maxRecDepth 12000 in
private theorem bH69027 : leafH pl2 5 keyH69027 = true := by decide +kernel
set_option maxHeartbeats 30000000 in
set_option maxRecDepth 12000 in
private theorem bH69671 : leafH pl2 5 keyH69671 = true := by decide +kernel
set_option maxHeartbeats 30000000 in
set_option maxRecDepth 12000 in
private theorem bH69588 : leafH pl2 5 keyH69588 = true := by decide +kernel
set_option maxHeartbeats 30000000 in
set_option maxRecDepth 12000 in
private theorem bH69519 : leafH pl2 5 keyH69519 = true := by decide +kernel
set_option maxHeartbeats 30000000 in
set_option maxRecDepth 12000 in
private theorem bH69026 : leafH pl2 6 keyH69026 = true := by decide +kernel
set_option maxHeartbeats 30000000 in
set_option maxRecDepth 12000 in
private theorem bH70130 : leafH pl2 6 keyH70130 = true := by decide +kernel
set_option maxHeartbeats 30000000 in
set_option maxRecDepth 12000 in
private theorem bH70480 : leafH pl2 6 keyH70480 = true := by decide +kernel
set_option maxHeartbeats 30000000 in
set_option maxRecDepth 12000 in
private theorem bH70046 : leafH pl2 6 keyH70046 = true := by decide +kernel
set_option maxHeartbeats 30000000 in
set_option maxRecDepth 12000 in
private theorem bH70335 : leafH pl2 6 keyH70335 = true := by decide +kernel
set_option maxHeartbeats 30000000 in
set_option maxRecDepth 12000 in
private theorem bH70411 : leafH pl2 6 keyH70411 = true := by decide +kernel
set_option maxHeartbeats 30000000 in
set_option maxRecDepth 12000 in
private theorem bH71052 : leafH pl2 5 keyH71052 = true := by decide +kernel
set_option maxHeartbeats 30000000 in
set_option maxRecDepth 12000 in
private theorem bH70974 : leafH pl2 5 keyH70974 = true := by decide +kernel
set_option maxHeartbeats 30000000 in
set_option maxRecDepth 12000 in
private theorem bH70973 : leafH pl2 6 keyH70973 = true := by decide +kernel
set_option maxHeartbeats 30000000 in
set_option maxRecDepth 12000 in
private theorem bH71588 : leafH pl2 6 keyH71588 = true := by decide +kernel
set_option maxHeartbeats 30000000 in
set_option maxRecDepth 12000 in
private theorem bH71810 : leafH pl2 6 keyH71810 = true := by decide +kernel
set_option maxHeartbeats 30000000 in
set_option maxRecDepth 12000 in
private theorem bH71907 : leafH pl2 6 keyH71907 = true := by decide +kernel
set_option maxHeartbeats 30000000 in
set_option maxRecDepth 12000 in
private theorem bH72252 : leafH pl2 6 keyH72252 = true := by decide +kernel
set_option maxHeartbeats 30000000 in
set_option maxRecDepth 12000 in
private theorem bH73356 : leafH pl2 6 keyH73356 = true := by decide +kernel
set_option maxHeartbeats 30000000 in
set_option maxRecDepth 12000 in
private theorem bH73082 : leafH pl2 6 keyH73082 = true := by decide +kernel
set_option maxHeartbeats 30000000 in
set_option maxRecDepth 12000 in
private theorem bH73870 : leafH pl2 6 keyH73870 = true := by decide +kernel
set_option maxHeartbeats 30000000 in
set_option maxRecDepth 12000 in
private theorem bH73691 : leafH pl2 6 keyH73691 = true := by decide +kernel
set_option maxHeartbeats 30000000 in
set_option maxRecDepth 12000 in
private theorem bH73988 : leafH pl2 6 keyH73988 = true := by decide +kernel
set_option maxHeartbeats 30000000 in
set_option maxRecDepth 12000 in
private theorem bH74120 : leafH pl2 6 keyH74120 = true := by decide +kernel
set_option maxHeartbeats 30000000 in
set_option maxRecDepth 12000 in
private theorem bH67726 : leafH pl2 7 keyH67726 = true := by decide +kernel
set_option maxHeartbeats 30000000 in
set_option maxRecDepth 12000 in
private theorem bH65652 : leafH pl2 7 keyH65652 = true := by decide +kernel
set_option maxHeartbeats 30000000 in
set_option maxRecDepth 12000 in
private theorem bH64644 : leafH pl2 7 keyH64644 = true := by decide +kernel
set_option maxHeartbeats 30000000 in
set_option maxRecDepth 12000 in
private theorem bH72693 : leafH pl2 7 keyH72693 = true := by decide +kernel
set_option maxHeartbeats 30000000 in
set_option maxRecDepth 12000 in
private theorem bH57660 : leafH pl2 7 keyH57660 = true := by decide +kernel
set_option maxHeartbeats 30000000 in
set_option maxRecDepth 12000 in
private theorem bH70972 : leafH pl2 7 keyH70972 = true := by decide +kernel
set_option maxHeartbeats 30000000 in
set_option maxRecDepth 12000 in
private theorem bH69025 : leafH pl2 7 keyH69025 = true := by decide +kernel
set_option maxHeartbeats 30000000 in
set_option maxRecDepth 12000 in
private theorem bH74344 : leafH pl2 7 keyH74344 = true := by decide +kernel
set_option maxHeartbeats 30000000 in
set_option maxRecDepth 12000 in
private theorem bH73081 : leafH pl2 7 keyH73081 = true := by decide +kernel
set_option maxHeartbeats 30000000 in
set_option maxRecDepth 12000 in
private theorem bH72251 : leafH pl2 7 keyH72251 = true := by decide +kernel
set_option maxHeartbeats 30000000 in
set_option maxRecDepth 12000 in
private theorem bH68792 : leafH pl2 7 keyH68792 = true := by decide +kernel
set_option maxHeartbeats 30000000 in
set_option maxRecDepth 12000 in
private theorem bH74660 : leafH pl2 7 keyH74660 = true := by decide +kernel
set_option maxHeartbeats 30000000 in
set_option maxRecDepth 12000 in
private theorem bH75422 : leafH pl2 7 keyH75422 = true := by decide +kernel
set_option maxHeartbeats 30000000 in
set_option maxRecDepth 12000 in
private theorem bH75128 : leafH pl2 7 keyH75128 = true := by decide +kernel
set_option maxHeartbeats 30000000 in
set_option maxRecDepth 12000 in
private theorem bH74932 : leafH pl2 7 keyH74932 = true := by decide +kernel
set_option maxHeartbeats 30000000 in
set_option maxRecDepth 12000 in
private theorem bH68705 : leafH pl2 7 keyH68705 = true := by decide +kernel
set_option maxHeartbeats 30000000 in
set_option maxRecDepth 12000 in
private theorem bH68945 : leafH pl2 7 keyH68945 = true := by decide +kernel
set_option maxHeartbeats 30000000 in
set_option maxRecDepth 12000 in
private theorem bH75833 : leafH pl2 7 keyH75833 = true := by decide +kernel
set_option maxHeartbeats 30000000 in
set_option maxRecDepth 12000 in
private theorem bH75672 : leafH pl2 7 keyH75672 = true := by decide +kernel
set_option maxHeartbeats 30000000 in
set_option maxRecDepth 12000 in
private theorem bH75355 : leafH pl2 7 keyH75355 = true := by decide +kernel
set_option maxHeartbeats 30000000 in
set_option maxRecDepth 12000 in
private theorem bH73021 : leafH pl2 7 keyH73021 = true := by decide +kernel
set_option maxHeartbeats 30000000 in
set_option maxRecDepth 12000 in
private theorem bH75735 : leafH pl2 7 keyH75735 = true := by decide +kernel
set_option maxHeartbeats 30000000 in
set_option maxRecDepth 12000 in
private theorem bH57659 : leafH pl2 8 keyH57659 = true := by decide +kernel
set_option maxHeartbeats 30000000 in
set_option maxRecDepth 12000 in
private theorem layer20 : (rows2 0).all (leafH pl2 0) = true := rfl
set_option maxHeartbeats 30000000 in
set_option maxRecDepth 12000 in
private theorem layer21 : (rows2 1).all (leafH pl2 1) = true := rfl
set_option maxHeartbeats 30000000 in
set_option maxRecDepth 12000 in
private theorem layer22 : (rows2 2).all (leafH pl2 2) = true := by
  simp only [rows2,List.all_cons,List.all_nil,Bool.true_and, bH41231]
set_option maxHeartbeats 30000000 in
set_option maxRecDepth 12000 in
private theorem layer23 : (rows2 3).all (leafH pl2 3) = true := by
  simp only [rows2,List.all_cons,List.all_nil,Bool.true_and, bH39312, bH39454, bH39479, bH41210, bH41319, bH48917, bH48918, bH48919, bH48920, bH48921, bH48922, bH48933, bH48934, bH48924, bH48925, bH48926, bH48923, bH48936, bH48937, bH48935, bH48939, bH48927, bH48929, bH48938, bH48940, bH48928, bH48941, bH48930, bH48932, bH48942, bH48931, bH48943, bH48946, bH48944, bH48945, bH48947, bH48948, bH48949, bH48950, bH48951, bH48952, bH48953, bH57665, bH57669, bH57670, bH57666, bH57671, bH57667, bH57668, bH57911, bH58041, bH58046, bH58369, bH59168, bH59169, bH59170, bH59171, bH59180, bH59172, bH59181, bH59182, bH59173, bH59175, bH59183, bH59186, bH59184, bH59185, bH59174, bH59176, bH59177, bH59178, bH59179, bH59188, bH59187, bH59189, bH59190, bH59191, bH59192, bH59193, bH59194, bH59195, bH59196, bH59197, bH59198, bH59199, bH59250, bH59251, bH59254, bH59255, bH59252, bH59253, bH59256, bH59257, bH59258, bH59259, bH59260]
set_option maxHeartbeats 30000000 in
set_option maxRecDepth 12000 in
private theorem layer24 : (rows2 4).all (leafH pl2 4) = true := by
  simp only [rows2,List.all_cons,List.all_nil,Bool.true_and, bH39278, bH39307, bH39449, bH39614, bH40454, bH41209, bH41627, bH41539, bH46654, bH48916, bH49534, bH51302, bH57664, bH57717, bH57747, bH57990, bH57910, bH58040, bH58108, bH57949, bH58146, bH58367, bH58850, bH59249, bH59167, bH59327, bH59363, bH59387, bH59559, bH60302, bH60262, bH60881, bH61012, bH61160, bH65655, bH65662, bH65677, bH65729, bH69086, bH69147]
set_option maxHeartbeats 30000000 in
set_option maxRecDepth 12000 in
private theorem layer25 : (rows2 5).all (leafH pl2 5) = true := by
  simp only [rows2,List.all_cons,List.all_nil,Bool.true_and, bH39423, bH39258, bH39818, bH40238, bH40453, bH40770, bH41208, bH42303, bH42834, bH42677, bH42182, bH43132, bH43337, bH43720, bH44479, bH45023, bH44860, bH46653, bH47166, bH47455, bH47909, bH48915, bH49533, bH49796, bH53101, bH57662, bH57909, bH58366, bH58294, bH58592, bH58848, bH59166, bH59750, bH59663, bH59558, bH59499, bH59135, bH60244, bH60472, bH61500, bH60880, bH61877, bH62210, bH61785, bH61406, bH63068, bH63274, bH65654, bH65728, bH66018, bH66075, bH66219, bH66353, bH66491, bH69085, bH69027, bH69671, bH69588, bH69519, bH71052, bH70974]
set_option maxHeartbeats 30000000 in
set_option maxRecDepth 12000 in
private theorem layer26 : (rows2 6).all (leafH pl2 6) = true := by
  simp only [rows2,List.all_cons,List.all_nil,Bool.true_and, bH40452, bH39257, bH41207, bH40084, bH44478, bH40223, bH45684, bH43336, bH44218, bH46019, bH46210, bH41139, bH45567, bH45495, bH46652, bH47908, bH48492, bH46579, bH48374, bH49309, bH48887, bH50483, bH50168, bH49532, bH50888, bH49254, bH49216, bH50419, bH51568, bH51287, bH52019, bH51498, bH52262, bH53100, bH54186, bH53815, bH54485, bH54068, bH54675, bH55075, bH54964, bH55563, bH60243, bH59134, bH57661, bH60879, bH58982, bH62575, bH63067, bH58826, bH60091, bH63863, bH62827, bH64282, bH60812, bH64153, bH63761, bH63697, bH64678, bH65007, bH64856, bH64918, bH65192, bH65384, bH66352, bH66011, bH65653, bH67010, bH66218, bH67304, bH66874, bH65955, bH67485, bH68055, bH67844, bH67727, bH67976, bH68364, bH69026, bH70130, bH70480, bH70046, bH70335, bH70411, bH70973, bH71588, bH71810, bH71907, bH72252, bH73356, bH73082, bH73870, bH73691, bH73988, bH74120]
set_option maxHeartbeats 30000000 in
set_option maxRecDepth 12000 in
private theorem layer27 : (rows2 7).all (leafH pl2 7) = true := by
  simp only [rows2,List.all_cons,List.all_nil,Bool.true_and, bH39256, bH46537, bH51286, bH48886, bH52992, bH54914, bH55519, bH52669, bH55952, bH56645, bH57003, bH52510, bH52845, bH56494, bH57242, bH56323, bH57469, bH57366, bH56198, bH56241, bH56933, bH67726, bH65652, bH64644, bH72693, bH57660, bH70972, bH69025, bH74344, bH73081, bH72251, bH68792, bH74660, bH75422, bH75128, bH74932, bH68705, bH68945, bH75833, bH75672, bH75355, bH73021, bH75735]
set_option maxHeartbeats 30000000 in
set_option maxRecDepth 12000 in
private theorem layer28 : (rows2 8).all (leafH pl2 8) = true := by
  simp only [rows2,List.all_cons,List.all_nil,Bool.true_and, bH39255, bH57659]
set_option maxHeartbeats 30000000 in
set_option maxRecDepth 12000 in
private theorem cert2 : completeH pl2 := by
  intro k hk
  interval_cases k
  · exact layer20
  · exact layer21
  · exact layer22
  · exact layer23
  · exact layer24
  · exact layer25
  · exact layer26
  · exact layer27
  · exact layer28
set_option maxHeartbeats 30000000 in
set_option maxRecDepth 12000 in
private theorem top2 : ([2,3] : List ℕ).all (trunkH pl2) = true := by decide +kernel
set_option maxHeartbeats 30000000 in
set_option maxRecDepth 12000 in
theorem tiny_two : Tiny (fun e => 2 ≤ e ∧ e ≤ 3) := by
  refine tiny_of_group ?_ cert2 top2
  intro e _ _ se
  simp; omega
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

theorem tinySecond (h : Tiny (fun e => 2 ≤ e ∧ e ≤ 3)) : OMA.R_Erdos470_erdos_470_variants_odd_weird_10_pow_21_R1_H1_R3_H1_R1.H3 := by
  intro n cap odd ab prim three five nine high _E small
  refine tiny_repackage ab small (h n cap odd three five ab prim small ?_)
  intro e dv nd
  constructor
  · by_contra! lo
    exact nd ((pow_dvd_pow 3 (show e+1 ≤ 2 by omega)).trans nine)
  · by_contra! big
    exact high ((pow_dvd_pow 3 (show 4 ≤ e by omega)).trans dv)

end DenseH1

theorem OMA.solution : OMA.R_Erdos470_erdos_470_variants_odd_weird_10_pow_21_R1_H1_R3_H1_R1.H3 :=
  DenseH1.tinySecond DenseH1.tiny_two
