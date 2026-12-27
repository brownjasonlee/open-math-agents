import OMAReductions.R_Erdos470_erdos_470_variants_odd_weird_10_pow_21_R1_H1_R3_H2_R1

/-!
Short subset sums for odd primitive abundant multiples of 15 with
no factor 7 below 10^21. This case covers the range where one factor of 3 with at least three of 5, or at least four factors of 3.
We use bounds on the abundancy of a prime-power extension to
prune the tree. A mask records which small totals can be reached.
All subtrees and their coverage are checked by the kernel.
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

/-- Below the cube of its least prime p, a remaining composite number is p times
one prime. Both cases give a cheap obstruction to a small positive excess. -/
def quickPair (A B p : ℕ) : Bool :=
  let c := (A-B)*p-B
  decide (2*10^21 ≤ A*p^3 ∧ B ≤ p*c ∧ 248 < B*(p+1)%c)

lemma TinyStage.quickBad {A B l v d p : ℕ} (h : TinyStage A B l v d)
    (lt : B < A) (hv : 1 < v) (np : ¬ v.Prime) (pp : p.Prime) (pe : p = v.minFac)
    (hit : quickPair A B p = true) : False := by
  let c := (A-B)*p-B
  have z : 2*10^21 ≤ A*p^3 ∧ B ≤ p*c ∧ 248 < B*(p+1)%c := of_decide_eq_true hit
  have vb : v < p^3 := by
    by_contra! hge
    exact h.cap.not_ge (z.1.trans (Nat.mul_le_mul_left _ hge))
  have bl : B < (A-B)*p := by
    rw [mul_comm]
    apply (Nat.div_lt_iff_lt_mul (by omega : 0 < A-B)).mp
    rw [pe]
    exact h.prime_lower hv np
  have e : A*p = c+B+B*p := by
    have t : c+B = (A-B)*p := Nat.sub_add_cancel bl.le
    rw [t,Nat.sub_mul,Nat.sub_add_cancel (Nat.mul_le_mul_right p lt.le)]
  obtain ⟨q,eq⟩ := (show p ∣ v by rw [pe];exact Nat.minFac_dvd v)
  have qpos : 0 < q := Nat.pos_of_mul_pos_left (show 0 < p*q by rw [←eq];exact h.hv)
  have qp : q.Prime := by
    by_contra hq
    have nq : q ≠ 1 := by intro he; rw [he,mul_one] at eq; exact np (eq ▸ pp)
    have qmin : p ≤ q.minFac := by
      rw [pe]
      apply Nat.minFac_le_of_dvd (Nat.minFac_prime nq).one_lt
      exact dvd_trans (Nat.minFac_dvd _) (eq.symm ▸ dvd_mul_left _ _)
    have qs : p^2 ≤ q := (Nat.pow_le_pow_left qmin 2).trans (Nat.minFac_sq_le_self qpos hq)
    apply vb.not_ge
    rw [eq,show (3:ℕ)=2+1 by rfl,pow_succ']
    exact Nat.mul_le_mul_left _ qs
  have hvd := h.eq
  rw [eq, ← mul_assoc A p q, e] at hvd
  have hd := h.hd
  by_cases same : p = q
  · subst q
    have sig : sigmaD (p*p) = p*p+p+1 := by
      unfold sigmaD weight
      rw [← sq, Nat.sum_divisors_prime_pow pp, Finset.sum_range_succ,
          Finset.sum_range_succ, Finset.sum_range_one]
      ring
    rw [sig] at hvd
    nlinarith only [hvd, hd.1, z.2.1]
  have sig : sigmaD (p*q) = (p+1)*(q+1) := by
    unfold sigmaD weight
    rw [(Nat.coprime_primes pp qp).mpr same |>.sum_divisors_mul,
      pp.sum_divisors, qp.sum_divisors]
  rw [sig] at hvd
  have rem : B*(p+1) = c*q + d := by nlinarith only [hvd]
  have t := z.2.2
  rw [rem, Nat.mul_add_mod_self_left] at t
  exact t.not_ge ((Nat.mod_le d c).trans hd.2)

end DenseH1
open Finset
namespace DenseH1

def pushH (x w : ℕ) : ℕ :=
  if x < 249 then (w ||| (w <<< x)) &&& (2^249-1) else w

def shortH : List ℕ := [1,3,5,9,15,25,27,45,75,81,125,135,225,243]

def powersH (e f : ℕ) : List ℕ :=
  shortH.filter (fun d => decide (d ∣ 3^(min e 5) * 5^(min f 3)))

def initialH (e f : ℕ) : ℕ := (powersH e f).foldr pushH 1

def addH (e p w : ℕ) : ℕ :=
  if 249 ≤ p then w
  else
    let t := pushH (5*p) (pushH (3*p) (pushH p w))
    if 2 ≤ e then pushH (9*p) t else t

private def coinsH (e p : ℕ) : List ℕ :=
  if 2 ≤ e then [9*p,5*p,3*p,p] else [5*p,3*p,p]


private lemma foldH (e p w : ℕ) :
    addH e p w = (coinsH e p).foldr pushH w := by
  by_cases low : 249 ≤ p
  · have p3 : ¬ 3*p < 249 := by omega
    have p5 : ¬ 5*p < 249 := by omega
    have p9 : ¬ 9*p < 249 := by omega
    simp only [addH,if_pos low,coinsH]
    split <;> simp [pushH,p3,p5,p9,not_lt.mpr low]
  simp only [addH,if_neg low,coinsH]
  split <;> simp_all


private lemma flatH (e f : ℕ) (xs : List ℕ) :
    xs.foldr (addH e) (initialH e f) =
      (xs.flatMap (coinsH e) ++ powersH e f).foldr pushH 1 := by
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

private lemma powerDvH {e f d : ℕ} (h : d ∈ powersH e f) : d ∣ 3^e * 5^f := by
  have dvd : d ∣ 3^(min e 5)*5^(min f 3) := of_decide_eq_true (List.mem_filter.mp h).2
  exact dvd.trans (Nat.mul_dvd_mul (pow_dvd_pow 3 (min_le_left _ _))
    (pow_dvd_pow 5 (min_le_left _ _)))

private lemma hasCoinH {e f p d : ℕ} (he : 1 ≤ e) (hf : 1 ≤ f) (h : d ∈ coinsH e p) :
    ∃ b : ℕ, b ∣ 3^e * 5^f ∧ d = b*p := by
  have a : 3 ∣ 3^e*5^f := dvd_mul_of_dvd_left (dvd_pow_self _ (by omega)) _
  have b : 5 ∣ 3^e*5^f := dvd_mul_of_dvd_right (dvd_pow_self _ (by omega)) _
  rw [coinsH] at h
  split at h
  · simp only [List.mem_cons,List.not_mem_nil,or_false] at h
    rcases h with rfl|rfl|rfl|rfl
    · exact ⟨9,dvd_mul_of_dvd_left (pow_dvd_pow 3 (show 2 ≤ e by omega)) _,rfl⟩
    · exact ⟨5,b,rfl⟩
    · exact ⟨3,a,rfl⟩
    · exact ⟨1,one_dvd _,by simp⟩
  · simp only [List.mem_cons,List.not_mem_nil,or_false] at h
    rcases h with rfl|rfl|rfl
    · exact ⟨5,b,rfl⟩
    · exact ⟨3,a,rfl⟩
    · exact ⟨1,one_dvd _,by simp⟩

private lemma avoidH {p b e f : ℕ} (pr : p.Prime) (lo : 7 ≤ p) (dv : b ∣ 3^e*5^f) :
    ¬ p ∣ b := by
  intro d
  rcases pr.dvd_mul.mp (d.trans dv) with t|t
  · exact Nat.not_dvd_of_pos_of_lt (by decide) (by omega : 3 < p) (pr.dvd_of_dvd_pow t)
  exact Nat.not_dvd_of_pos_of_lt (by decide) (by omega : 5 < p) (pr.dvd_of_dvd_pow t)

private lemma uniqueH {xs : List ℕ} {e f : ℕ} (he : 1 ≤ e) (hf : 1 ≤ f) (nd : xs.Nodup)
    (val : ∀ p ∈ xs, p.Prime ∧ 7 ≤ p) :
    (xs.flatMap (coinsH e) ++ powersH e f).Nodup := by
  induction xs with
  | nil =>
    simp only [List.flatMap_nil,List.nil_append,powersH]
    exact (show shortH.Nodup by decide).filter _
  | cons p l ih =>
    obtain ⟨pp,pl⟩ := val p List.mem_cons_self
    obtain ⟨pm,nl⟩ := List.nodup_cons.mp nd
    have later : ∀ q ∈ l, q.Prime ∧ 7 ≤ q := fun q h => val q (List.mem_cons_of_mem _ h)
    have unique : (coinsH e p).Nodup := by rw [coinsH];split <;> simp <;> omega
    rw [List.flatMap_cons,List.append_assoc]
    refine unique.append (ih nl later) (List.disjoint_left.mpr ?_)
    intro d hp h
    obtain ⟨a,_,rfl⟩ := hasCoinH he hf hp
    have pd := dvd_mul_left p a
    rcases List.mem_append.mp h with h|h
    · obtain ⟨q,hq,h⟩ := List.mem_flatMap.mp h
      obtain ⟨b,dv,eq⟩ := hasCoinH he hf h
      rw [eq] at pd
      have pq := (pp.dvd_mul.mp pd).resolve_left (avoidH pp pl dv)
      exact pm (((Nat.prime_dvd_prime_iff_eq pp (later q hq).1).mp pq).symm ▸ hq)
    exact avoidH pp pl (powerDvH h) pd

lemma missH {n E e f : ℕ} (ln : 248 < n) (he : 1 ≤ e) (hf : 1 ≤ f) (de : 3^e ∣ n)
    (df : 5^f ∣ n) (xs : List ℕ) (nd : xs.Nodup) (val : ∀ p ∈ xs, p.Prime ∧ 7 ≤ p ∧ p ∣ n)
    (ne : ¬ ∃ T ⊆ n.properDivisors, weight T = E) :
    (xs.foldr (addH e) (initialH e f)).testBit E = false := by
  rw [flatH]
  apply Bool.eq_false_iff.mpr
  intro hit
  have nd' := uniqueH he hf nd (fun p m => ⟨(val p m).1,(val p m).2.1⟩)
  have cp : Nat.Coprime (3^e) (5^f) := ((show Nat.Coprime 3 5 by decide).pow_left _).pow_right _
  have full := cp.mul_dvd_of_dvd_of_dvd de df
  have dv : ∀ d ∈ xs.flatMap (coinsH e) ++ powersH e f, d ∣ n := by
    intro d h
    rcases List.mem_append.mp h with h|h
    · obtain ⟨p,hp,h⟩ := List.mem_flatMap.mp h
      obtain ⟨a,ha,rfl⟩ := hasCoinH he hf h
      obtain ⟨pp,pl,pd⟩ := val p hp
      exact (pp.coprime_iff_not_dvd.mpr (avoidH pp pl ha)).symm.mul_dvd_of_dvd_of_dvd
        (ha.trans full) pd
    exact (powerDvH h).trans full
  obtain ⟨s,sub,_,w⟩ := packed_hit ln nd' dv hit
  exact ne ⟨s,sub,w⟩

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
  bif ((4 : ℕ).ble w && w.ble 7) then 2 else
  bif ((4096 : ℕ).ble w && w.ble 8191) then 12 else
  bif ((1073741824 : ℕ).ble w && w.ble 2147483647) then 30 else
  bif ((4194304 : ℕ).ble w && w.ble 8388607) then 22 else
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

private lemma clearDiv {A B v d E : ℕ}
    (cap : v ≤ (2*10^21-1)/A) (div : B ∣ A*v+d) (hd : 0 < d)
    (ed : d ≤ E) (ok : tryClear A B E = true) : False := by
  let V := (2*10^21-1)/A
  let z := zFast B V E 14 (A%B) B 1 0
  have a : 0 < z ∧ (A*z % B)*V + E*z < B := of_decide_eq_true ok
  have b : B ∣ (A*z % B)*v + d*z := by
    apply (((Nat.mod_modEq (A*z) B).mul_right v).add_right
      (d*z)).dvd_iff (dvd_refl _) |>.mpr
    rw [mul_right_comm A z v, ← add_mul]
    exact dvd_mul_of_dvd_left div _
  have low := Nat.le_of_dvd (Nat.add_pos_right _ (Nat.mul_pos (by omega : 0 < d) a.1)) b
  exact a.2.not_ge (low.trans (Nat.add_le_add (Nat.mul_le_mul_left _ cap)
    (Nat.mul_le_mul_right _ (by omega))))

private lemma TinyStage.clearBad {A B l v d E : ℕ} (h : TinyStage A B l v d)
    (ed : d ≤ E) (ok : tryClear A B E = true) : False :=
  clearDiv h.cap' (show B ∣ A*v+d by rw [h.eq];exact dvd_mul_right _ _) h.hd.1 ed ok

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

/-- For an odd composite below the fourth power of its least prime,
the sum of divisors is even unless the number is that prime squared.
Below the third power, the nonsquare case has two distinct prime factors. -/
private lemma oddBlock {v : ℕ} (hv : 1 < v) (np : ¬v.Prime)
    (odd : 2 < v.minFac) (small : v < v.minFac^4) (ns : v ≠ v.minFac^2) :
    2 ∣ sigmaD v ∧ (v < v.minFac^3 → 4 ∣ sigmaD v) := by
  obtain ⟨p,a,w,pe,pp,ha,hw,eq,pw,r⟩ := extractBlock hv
  rw [←pe] at odd small ns ⊢
  have cp := (pp.coprime_iff_not_dvd.mpr pw).pow_left a
  have sig : sigmaD v = sigmaD (p^a) * sigmaD w := by rw [eq];exact cp.sum_divisors_mul
  have two {q : ℕ} (hq : q.Prime) (gt : 2 < q) : 2 ∣ q+1 := by
    by_contra nd
    have e := hq.eq_one_or_self_of_dvd 2 (show 2 ∣ q by omega)
    omega
  have cofactor (nw : w ≠ 1) (sw : w < p^2) : 2 ∣ sigmaD w := by
    have lp := r _ (Nat.minFac_prime nw) (Nat.minFac_dvd w)
    have wp : w.Prime := by
      by_contra h
      exact sw.not_ge ((Nat.pow_le_pow_left lp.le 2).trans (Nat.minFac_sq_le_self hw h))
    have lw : p < w := r _ wp (dvd_refl _)
    rw [show sigmaD w = w+1 from wp.sum_divisors]
    exact two wp (odd.trans lw)
  have ld : p^a ≤ v := eq.symm ▸ Nat.le_mul_of_pos_right _ hw
  have bound : a < 4 := by
    by_contra! nh
    exact small.not_ge ((Nat.pow_le_pow_right pp.pos nh).trans ld)
  rcases (show a=1 ∨ a=2 ∨ a=3 by omega) with h|h|h
  · subst a
    rw [sig,pow_one,show sigmaD p = p+1 from pp.sum_divisors]
    refine ⟨dvd_mul_of_dvd_left (two pp odd) _,?_⟩
    intro vb
    have nw : w ≠ 1 := by
      intro one
      rw [pow_one,one,mul_one] at eq
      exact np (eq ▸ pp)
    have sw : w < p^2 := by
      by_contra! ge
      apply vb.not_ge
      rw [eq,pow_one,show p^3 = p*p^2 by ring]
      exact Nat.mul_le_mul_left _ ge
    exact Nat.mul_dvd_mul (two pp odd) (cofactor nw sw)
  · subst a
    have nw : w ≠ 1 := by intro one;rw [one,mul_one] at eq;exact ns eq
    have sw : w < p^2 := by
      by_contra! ge
      apply small.not_ge
      rw [eq,show p^4 = p^2*p^2 by ring]
      exact Nat.mul_le_mul_left _ ge
    rw [sig]
    refine ⟨dvd_mul_of_dvd_right (cofactor nw sw) _,?_⟩
    intro vb
    have lp := r _ (Nat.minFac_prime nw) (Nat.minFac_dvd w)
    have lw := lp.le.trans (Nat.le_of_dvd hw (Nat.minFac_dvd w))
    apply False.elim
    apply vb.not_ge
    rw [eq,show p^3 = p^2*p by ring]
    exact Nat.mul_le_mul_left _ lw
  · subst a
    have g : sigmaD (p^3) = (p+1)*(p^2+1) := by
      unfold sigmaD weight
      rw [Nat.sum_divisors_prime_pow pp,Finset.sum_range_succ,Finset.sum_range_succ,
        Finset.sum_range_succ,Finset.sum_range_one]
      ring
    rw [sig,g]
    exact ⟨dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (two pp odd) _) _,
      fun vb => False.elim (vb.not_ge ld)⟩

private lemma TinyStage.noSquare {A B l v d lo : ℕ} (h : TinyStage A B l v d)
    (lt : B < A) (hv : 1 < v) (low : lo ≤ v.minFac) (bl : B < (A-B)*lo)
    (cut : B ≤ lo*((A-B)*lo-B) ∨ lo*((A-B)*lo-B)+248 < B) : v ≠ v.minFac^2 := by
  intro sq
  let p := v.minFac
  have pp : p.Prime := Nat.minFac_prime (by omega)
  have sig : sigmaD (p^2) = p*p+p+1 := by
    unfold sigmaD weight
    rw [Nat.sum_divisors_prime_pow pp,Finset.sum_range_succ,
      Finset.sum_range_succ,Finset.sum_range_one]
    ring
  have bp : (A-B)*lo ≤ (A-B)*p := Nat.mul_le_mul_left _ low
  have e : A*p = ((A-B)*p-B)+B+B*p := by
    rw [Nat.sub_add_cancel (bl.le.trans bp),Nat.sub_mul,Nat.sub_add_cancel
      (Nat.mul_le_mul_right p lt.le)]
  have eq := h.eq
  change v = p^2 at sq
  rw [sq,sig, pow_two,←mul_assoc A p p,e] at eq
  have value : B = p*((A-B)*p-B)+d := by nlinarith only [eq]
  have hd := h.hd
  have less : p*((A-B)*p-B) < B := by omega
  have lowp : lo ≤ p := low
  rcases cut with left|right
  · exact less.not_ge (left.trans (Nat.mul_le_mul lowp (Nat.sub_le_sub_right bp B)))
  rcases lowp.eq_or_lt with same|lower
  · rw [same] at right
    omega
  have t := Nat.mul_le_mul_left (A-B) lower
  rw [Nat.mul_succ] at t
  have lb : A-B ≤ (A-B)*p-B := by omega
  have q := Nat.mul_le_mul_left p lb
  rw [mul_comm p (A-B)] at q
  omega

noncomputable def secondClear (A B l w : ℕ) : Bool :=
  let lo := tryLow A B l
  let r := lo*((A-B)*lo-B)
  let ps := possibleBits A B w
  let E := candidateCap ps
  decide (100 < lo ∧ 2*10^21 ≤ A*lo^4 ∧
    (B ≤ r ∨ r+248 < B) ∧ ps < 2^(E+1)) &&
  tryClear A (if 2*10^21 ≤ A*lo^3 then 4*B else 2*B) E

lemma TinyStage.secondBad {A B l v d bits : ℕ} (h : TinyStage A B l v d)
    (lt : B < A) (hv : 1 < v) (np : ¬v.Prime) (miss : bits.testBit d = false)
    (ok : secondClear A B l bits = true) : False := by
  let lo := tryLow A B l
  let ps := possibleBits A B bits
  let E := candidateCap ps
  obtain ⟨s,t⟩ := Bool.and_eq_true_iff.mp ok
  have r : 100 < lo ∧ 2*10^21 ≤ A*lo^4 ∧
      (B ≤ lo*((A-B)*lo-B) ∨ lo*((A-B)*lo-B)+248 < B) ∧ ps < 2^(E+1) :=
    of_decide_eq_true s
  obtain ⟨first,cap,cut,mlo⟩ := r
  have ed : d ≤ E := by
    by_contra! high
    have bad := Nat.testBit_lt_two_pow (mlo.trans_le
      (Nat.pow_le_pow_right (by decide : 0 < 2) high))
    exact Bool.false_ne_true (bad.symm.trans (h.bit miss))
  have low : lo ≤ v.minFac := h.lo_bound hv np
  have bl : B < (A-B)*lo := by
    rw [mul_comm]
    apply (Nat.div_lt_iff_lt_mul (by omega : 0 < A-B)).mp
    exact Nat.le_max_right (l+1) (B/(A-B)+1)
  have small (k : ℕ) (c : 2*10^21 ≤ A*lo^k) : v < v.minFac^k := by
    by_contra! he
    exact h.cap.not_ge (c.trans (Nat.mul_le_mul_left _ ((Nat.pow_le_pow_left low k).trans he)))
  have par := oddBlock hv np (by omega) (small 4 cap) (h.noSquare lt hv low bl cut)
  let M := if 2*10^21 ≤ A*lo^3 then 4*B else 2*B
  have div : M ∣ A*v+d := by
    rw [h.eq]
    unfold M
    split
    · rename_i q
      rw [mul_comm 4 B]
      exact Nat.mul_dvd_mul_left _ (par.2 (small 3 q))
    · rw [mul_comm 2 B]
      exact Nat.mul_dvd_mul_left _ par.1
  exact clearDiv h.cap' div h.hd.1 ed t
end DenseH1
namespace DenseH1
abbrev TinyKey := ℕ × ℕ × ℕ × ℕ × ℕ

structure TinyPlan where
  rows : ℕ → List TinyKey
  flags : ℕ → ℕ
  mode : ℕ

def delegated (pl : TinyPlan) (k e A B l w : ℕ) : Bool :=
  (pl.flags k).testBit (A%509) && (pl.rows k).contains (e,A,B,l,w)

def skipH (mode l p : ℕ) : Bool :=
  decide (l < 17) && (decide (mode = 1 ∧ 17 < p) || decide (mode = 2 ∧ p = 17))

noncomputable def descend (mode A B l w : ℕ) (f : ℕ → ℕ → ℕ → Bool) : Bool :=
  let low := tryLow A B l
  let k := tryK A B l
  let high := min 405000 (tryCut A B l k)
  decide (B < A) && primeGone A B l (possibleBits A B w) && cutGood A B high k &&
    (decide (high ≤ low) || (secondClear A B l w || roughAll low high (fun p =>
       decide (2*10^21 ≤ A*p*p) || (quickPair A B p || (skipH mode l p || powRun A B p (fun a b => f a b p))))))

noncomputable def walkH (pl : TinyPlan) (e : ℕ) : ℕ → ℕ → ℕ → ℕ → ℕ → Bool
  | 0,A,B,l,w => screenH A B l w
  | n+1,A,B,l,w =>
    screenH A B l w ||
      (delegated pl n e A B l w || descend pl.mode A B l w
        (fun a b p => walkH pl e n a b p (addH e p w)))

noncomputable def leafH (pl : TinyPlan) (n : ℕ) (t : TinyKey) : Bool :=
  let e := t.1
  let w := t.2.2.2.2
  descend pl.mode t.2.1 t.2.2.1 t.2.2.2.1 w
    (fun a b p => walkH pl e n a b p (addH e p w))

def completeH (pl : TinyPlan) : Prop :=
  ∀ k : ℕ, k ≤ 8 → (pl.rows k).all (leafH pl k) = true

noncomputable def trunkH (pl : TinyPlan) (e f : ℕ) : Bool :=
  let A := 2*(3^e*5^f)
  let B := ((3^(e+1)-1)/2)*((5^(f+1)-1)/4)
  decide (2*10^21 ≤ A) || walkH pl e 9 A B 7 (initialH e f)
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

private structure AppliesH (mode n l v : ℕ) : Prop where
  keep : mode = 1 → l < 17 → 17 ∣ v
  avoid : mode = 2 → ¬17 ∣ n

private lemma walk_bad {pl : TinyPlan} (cert : completeH pl) (k : ℕ) (bk : k ≤ 9)
    {n E e f : ℕ} (ln : 248 < n) (he : 1 ≤ e) (hf : 1 ≤ f) (de : 3^e ∣ n) (df : 5^f ∣ n)
    (nohit : ¬ ∃ T ⊆ n.properDivisors, weight T = E)
    {A B l v : ℕ} (h : TinyStage A B l v E) (dv : v ∣ n) (okMode : AppliesH pl.mode n l v)
    {xs : List ℕ} (c : SupportH1 n l xs)
    (ok : walkH pl e k A B l (xs.foldr (addH e) (initialH e f)) = true) : False := by
  induction k generalizing A B l v xs with
  | zero =>
    rw [walkH] at ok
    apply h.screen_bad _ ok
    exact missH ln he hf de df xs c.uniq (fun p hp => by obtain ⟨a,b,d,_⟩ := c.valid p hp;exact ⟨a,b,d⟩) nohit
  | succ k ih =>
    rw [walkH] at ok
    let w := xs.foldr (addH e) (initialH e f)
    have miss : w.testBit E = false :=
      missH ln he hf de df xs c.uniq (fun p hp => by obtain ⟨a,b,d,_⟩ := c.valid p hp;exact ⟨a,b,d⟩) nohit
    have rem := (Bool.or_eq_true_iff.mp ok).resolve_left (h.screen_bad miss)
    have nx : descend pl.mode A B l w (fun a b p => walkH pl e k a b p (addH e p w)) = true := by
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
    have visit0 := (Bool.or_eq_true_iff.mp rg).resolve_left
      (fun ge => high.not_ge ((of_decide_eq_true ge).trans low))
    have visit := (Bool.or_eq_true_iff.mp visit0).resolve_left (h.secondBad lt' hv np miss)
    have use := roughAll_ok visit pp (lt_of_le_of_lt h.hl lp)
      (lt_of_lt_of_le (pe.symm ▸ high) hi) (pe.symm ▸ low) (pe.symm ▸ high)
    have lower : A*p*p < 2*10^21 := by
      rw [mul_assoc,← sq,pe]
      exact lt_of_le_of_lt (Nat.mul_le_mul_left _ (Nat.minFac_sq_le_self h.hv np)) h.cap
    have trial0 := (Bool.or_eq_true_iff.mp use).resolve_left
      (fun bad => lower.not_ge (of_decide_eq_true bad))
    have trial1 := (Bool.or_eq_true_iff.mp trial0).resolve_left (h.quickBad lt' hv np pp pe)
    have trial := (Bool.or_eq_true_iff.mp trial1).resolve_left (by
      intro skip
      obtain ⟨ll,sk⟩ := Bool.and_eq_true_iff.mp skip
      rcases Bool.or_eq_true_iff.mp sk with sk|sk
      · obtain ⟨mode,gt⟩ := of_decide_eq_true sk
        have lt17 : p ≤ 17 := by
          rw [pe]
          exact Nat.minFac_le_of_dvd (by decide) (okMode.keep mode (of_decide_eq_true ll))
        exact gt.not_ge lt17
      · obtain ⟨mode,eqp⟩ := of_decide_eq_true sk
        exact okMode.avoid mode (eqp ▸ dvd_trans pd dv))
    have nextMode : AppliesH pl.mode n p t := by
      refine ⟨?_,okMode.avoid⟩
      intro mode small
      have d17 := okMode.keep mode (by omega)
      rw [eq] at d17
      exact ((by decide : Nat.Prime 17).dvd_mul.mp d17).resolve_left (fun da =>
        Nat.not_dvd_of_pos_of_lt pp.pos small ((by decide : Nat.Prime 17).dvd_of_dvd_pow da))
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
    exact ih (by omega) step (dvd_trans tv dv) nextMode sup recurse

lemma noTiny {pl : TinyPlan} (cert : completeH pl)
    {n E e f v : ℕ} (ln : 248 < n) (he : 1 ≤ e) (hf : 1 ≤ f) (de : 3^e ∣ n) (df : 5^f ∣ n)
    (eq : n = 3^e*5^f*v)
    (st : TinyStage (2*(3^e*5^f)) (((3^(e+1)-1)/2)*((5^(f+1)-1)/4)) 7 v E)
    (keep : pl.mode = 1 → 17 ∣ n) (avoid : pl.mode = 2 → ¬17 ∣ n)
    (trunk : trunkH pl e f = true) : ∃ T ⊆ n.properDivisors, weight T = E := by
  have okMode : AppliesH pl.mode n 7 v := by
    refine ⟨?_,avoid⟩
    intro mode _
    have q := keep mode
    rw [eq] at q
    have p17 : Nat.Prime 17 := by decide
    refine (p17.dvd_mul.mp q).resolve_left ?_
    intro impossible
    rcases p17.dvd_mul.mp impossible with h|h
    · exact (by decide : ¬17 ∣ 3) (p17.dvd_of_dvd_pow h)
    · exact (by decide : ¬17 ∣ 5) (p17.dvd_of_dvd_pow h)
  have cap := lt_of_le_of_lt (Nat.le_mul_of_pos_right _ st.hv) st.cap
  by_contra nohit
  exact walk_bad cert 9 le_rfl ln he hf de df nohit st (eq.symm ▸ dvd_mul_left _ _) okMode
    (xs:=[]) ⟨by simp,by simp⟩ ((Bool.or_eq_true_iff.mp trunk).resolve_left
      (fun bad => cap.not_ge (of_decide_eq_true bad)))
end DenseH1
namespace DenseH1
def Tiny (s : ℕ → Prop) : Prop := ∀ n : ℕ, n < 10^21 → Odd n → 15 ∣ n → ¬7 ∣ n →
  n.Abundant → (∀ d ∈ n.properDivisors, d.Deficient) →
  weight n.properDivisors - n < 249 → s n → n.Pseudoperfect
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
namespace DenseH1

lemma tiny_pp {n E : ℕ} (eq : E = weight n.properDivisors - n) (ab : n.Abundant)
    (hit : ∃ T ⊆ n.properDivisors, weight T = E) : n.Pseudoperfect := by
  obtain ⟨T,sub,hw⟩ := hit
  refine ⟨ab.pos,n.properDivisors \ T,sdiff_subset,?_⟩
  have h := Finset.sum_sdiff (f := fun x => x) sub
  change n < weight n.properDivisors at ab
  unfold weight at hw eq ab
  omega

private lemma minOddH {n : ℕ} (odd : Odd n) (fifteen : 15 ∣ n) (seven : ¬7 ∣ n)
    (ab : n.Abundant) : 248 < n := by
  obtain ⟨u,hu⟩ := fifteen
  by_contra! h
  have small : ∀ i : Fin 17, (15*i.val)%2 = 1 → ¬7 ∣ 15*i.val →
      ¬ (15*i.val).Abundant := by decide +kernel
  rw [hu] at odd seven ab
  exact small ⟨u,by omega⟩ (Nat.odd_iff.mp odd) seven ab

private lemma partsH (d : ℕ) : sigmaD d = weight d.properDivisors + d :=
  Nat.sum_divisors_eq_sum_properDivisors_add_self

lemma tiny_start {n E : ℕ} (cap : n < 10^21) (odd : Odd n) (fifteen : 15 ∣ n)
    (seven : ¬7 ∣ n) (ab : n.Abundant) (prim : ∀ d ∈ n.properDivisors, d.Deficient)
    (eq : E = weight n.properDivisors - n) (small : E < 249) :
    248 < n ∧ ∃ e f v : ℕ, 1 ≤ e ∧ e ≤ 44 ∧ 1 ≤ f ∧ f ≤ 30 ∧
      3^e ∣ n ∧ ¬3^(e+1) ∣ n ∧ 5^f ∣ n ∧ ¬5^(f+1) ∣ n ∧ n = 3^e*5^f*v ∧
      TinyStage (2*(3^e*5^f)) (((3^(e+1)-1)/2)*((5^(f+1)-1)/4)) 7 v E := by
  have lo := minOddH odd fifteen seven ab
  obtain ⟨e,f,v,ep,fp,vp,eqn,ev,fv,rough⟩ := baseFactors odd fifteen seven
  have de : 3^e ∣ n := by rw [eqn,mul_assoc];exact dvd_mul_right _ _
  have nf : n = 5^f*(3^e*v) := by rw [eqn,mul_comm (3^e),mul_assoc]
  have df : 5^f ∣ n := by rw [nf];exact dvd_mul_right _ _
  have mx : e ≤ 44 := by
    by_contra! h
    have u := (Nat.pow_le_pow_right (by decide : 0 < 3) (show 45 ≤ e by omega)).trans
      (Nat.le_of_dvd ab.pos de)
    omega
  have my : f ≤ 30 := by
    by_contra! h
    have u := (Nat.pow_le_pow_right (by decide : 0 < 5) (show 31 ≤ f by omega)).trans
      (Nat.le_of_dvd ab.pos df)
    omega
  have next : ¬3^(e+1) ∣ n := by
    rw [eqn,mul_assoc,pow_succ]
    exact fun h => ev (Nat.dvd_of_mul_dvd_mul_left (by positivity : 0 < 3^e) h)
  have pp : Nat.Prime 5 := by decide
  have nextf : ¬5^(f+1) ∣ n := by
    rw [nf,pow_succ]
    intro h
    have d := Nat.dvd_of_mul_dvd_mul_left (by positivity : 0 < 5^f) h
    exact fv ((pp.dvd_mul.mp d).resolve_left
      (fun x => (by decide : ¬ 5 ∣ 3) (pp.dvd_of_dvd_pow x)))
  have cv : ¬3 ∣ v := fun d => ev (dvd_mul_of_dvd_right d _)
  have cp : Nat.Coprime (3^e*5^f) v :=
    ((Nat.prime_three.coprime_iff_not_dvd.mpr cv).pow_left _).mul_left
      ((pp.coprime_iff_not_dvd.mpr fv).pow_left _)
  have big : n < weight n.properDivisors := ab
  have sig : sigmaD n = sigmaD (3^e*5^f) * sigmaD v := by
    rw [eqn]; exact cp.sum_divisors_mul
  have coeff : sigmaD (3^e*5^f) = ((3^(e+1)-1)/2)*((5^(f+1)-1)/4) := by
    rw [show sigmaD (3^e*5^f) = sigmaD (3^e) * sigmaD (5^f) from
      (((show Nat.Coprime 3 5 by decide).pow_left e).pow_right f).sum_divisors_mul,
      powerTotal Nat.prime_three, powerTotal pp]
  have s : 0 < sigmaD (3^e*5^f) := by
    rw [partsH]
    positivity
  refine ⟨lo,e,f,v,ep,mx,fp,my,de,next,df,nextf,eqn,by positivity,by rw [←coeff];exact s,
    vp,by decide,⟨by omega,by omega⟩,?_,?_,?_,?_⟩
  · rw [mul_assoc 2,←eqn]; omega
  · rw [mul_assoc 2,←eqn,←coeff,←sig,partsH]
    omega
  · intro p pr pd
    exact lt_of_lt_of_le (by decide : 7 < 11) (rough p pr pd)
  · intro t _ tv lt
    have defic := prim (3^e*5^f*t) (Nat.mem_properDivisors.mpr
      ⟨by rw [eqn]; exact Nat.mul_dvd_mul_left _ tv,
       by rw [eqn];exact Nat.mul_lt_mul_of_pos_left lt (by positivity)⟩)
    change weight (3^e*5^f*t).properDivisors < 3^e*5^f*t at defic
    have eqt : sigmaD (3^e*5^f*t) = sigmaD (3^e*5^f) * sigmaD t :=
      (cp.of_dvd_right tv).sum_divisors_mul
    rw [←coeff,←eqt,partsH,mul_assoc 2]
    omega

end DenseH1
namespace DenseH1

private lemma pow_exponent {p n e : ℕ} (pe : p^e ∣ n) (ne : ¬p^(e+1) ∣ n)
    (r : ℕ) : p^r ∣ n ↔ r ≤ e := by
  constructor
  · intro h
    by_contra! he
    exact ne ((pow_dvd_pow p he).trans h)
  · exact fun h => (pow_dvd_pow p h).trans pe

theorem tiny_of_group {pl : TinyPlan} {s : ℕ → Prop} {es fs : List ℕ}
    (covered : ∀ n e f : ℕ, 1 ≤ e → e ≤ 44 → 1 ≤ f → f ≤ 30 →
      (9 ∣ n ↔ 2 ≤ e) → (81 ∣ n ↔ 4 ≤ e) →
      (25 ∣ n ↔ 2 ≤ f) → (125 ∣ n ↔ 3 ≤ f) → s n →
      (pl.mode = 1 → 17 ∣ n) ∧ (pl.mode = 2 → ¬17 ∣ n) ∧ e ∈ es ∧ f ∈ fs)
    (cert : completeH pl) (top : es.all (fun e => fs.all (trunkH pl e)) = true) : Tiny s := by
  intro n cap odd fifteen seven ab prim small se
  obtain ⟨ln,e,f,v,he,te,hf,tf,de,nde,df,ndf,eq,st⟩ :=
    tiny_start cap odd fifteen seven ab prim rfl small
  obtain ⟨keep,avoid,ee,ff⟩ := covered n e f he te hf tf
    (pow_exponent de nde 2) (pow_exponent de nde 4)
    (pow_exponent df ndf 2) (pow_exponent df ndf 3) se
  have row := List.all_eq_true.mp (List.all_eq_true.mp top e ee) f ff
  exact tiny_pp rfl ab (noTiny cert ln he hf de df eq st keep avoid row)
end DenseH1

namespace DenseH1
private def keyH55602 : TinyKey := (1, 9090750, 8626176, 31, 904625697166532776746648320380374280103671755200316906558262375061821293435)
private def keyH55582 : TinyKey := (1, 293250, 269568, 23, 904625697166532776746648320380374280103671755200316906558262375061821293435)
private def keyH55443 : TinyKey := (1, 4602750, 4279392, 19, 904625697166532776746648320380374280103671755200316906558262375061821293435)
private def keyH56300 : TinyKey := (1, 395250, 359424, 31, 904625697166532776746648320380374280103671755200316906558262375061687075707)
private def keyH56139 : TinyKey := (1, 6744750, 6211296, 23, 904625697166532776746648320380374280103671755200316906558262375061821293435)
private def keyH56570 : TinyKey := (1, 471750, 426816, 37, 904625697166532776746648320380374280103671755200316906539815630438221710203)
private def keyH57697 : TinyKey := (1, 534750, 479232, 31, 904625697166532776746648320380374280103671755200239535305807038794635772795)
private def keyH56961 : TinyKey := (1, 216750, 191568, 17, 904625697166532776746648320380374280103671755200316906539806623238966969211)
private def keyH55442 : TinyKey := (1, 12750, 11232, 17, 904625697166532776746648320380374280103671755200316906539806623238966969211)
private def keyH57647 : TinyKey := (1, 17250, 14976, 23, 904625697166532776745115824839508391245313408173084390373044056410187203451)
private def keyH57372 : TinyKey := (1, 270750, 237744, 19, 904625697166532776746648320380374280103671755199697913516954728272456680315)
private def keyH58164 : TinyKey := (1, 396750, 345072, 23, 904625697166532776745115824839508391245313408173084390373044056410187203451)
private def keyH58399 : TinyKey := (1, 23250, 19968, 31, 904625697166532776746648320380374280103671755194161044543134838139618427771)
private def keyH55441 : TinyKey := (1, 750, 624, 7, 669683127094026243491886955268043591369148082221790970946078024803628712827)
private def keyH58802 : TinyKey := (1, 2153921250, 2153910528, 113, 904625697166532776746648320380374280103671755200316906558262375061821318011)
private def keyH58801 : TinyKey := (1, 19061250, 18893952, 23, 904625697166532776746648320380374280103671755200316906558262375061821318011)
private def keyH58946 : TinyKey := (1, 30663750, 29915424, 37, 904625697166532776746648320380374280103671755200316906558262375061687100283)
private def keyH58850 : TinyKey := (1, 438408750, 435348144, 23, 904625697166532776746648320380374280103671755200316906558262375061821318011)
private def keyH58881 : TinyKey := (1, 25691250, 25191936, 31, 904625697166532776746648320380374280103671755200316906558262375061687100283)
private def keyH59002 : TinyKey := (1, 33978750, 33064416, 41, 904625697166532776746648320380374280103671755200316906558262375061687100283)
private def keyH59057 : TinyKey := (1, 35636250, 34638912, 43, 904625697166532776746648320380374280103671755200316906558262375061687100283)
private def keyH59258 : TinyKey := (1, 324041250, 322246848, 23, 904625697166532776746648320380374280103671755200316906558262375061821318011)
private def keyH59710 : TinyKey := (1, 34758750, 33589248, 31, 904625697166532776746648320380374280103671755200316906558262375061821318011)
private def keyH59792 : TinyKey := (1, 41486250, 39887232, 37, 904625697166532776746648320380374280103671755200316906558262375027461579643)
private def keyH58800 : TinyKey := (1, 828750, 787248, 17, 904625697166532776746648320380374280103671755200316906558262375061687100283)
private def keyH59257 : TinyKey := (1, 14088750, 13426952, 17, 904625697166532776746648320380374280103671755200316906558262375061687100283)
private def keyH59709 : TinyKey := (1, 1121250, 1049664, 23, 904625697166532776746648320380374280103671755200316906558261249127554737019)
private def keyH59563 : TinyKey := (1, 17598750, 16663416, 19, 904625697166532776746648320380374280103671755200316906558262375061821318011)
private def keyH60137 : TinyKey := (1, 1511250, 1399552, 31, 904625697166532776746648320380374280103671755200316906558262375061687100283)
private def keyH59482 : TinyKey := (1, 926250, 874720, 19, 904625697166532776746648320380374280103671755200316906558262375061821318011)
private def keyH60608 : TinyKey := (1, 247796250, 246970944, 23, 904625697166532776746648320380374280103671755200316906558262375061821318011)
private def keyH60607 : TinyKey := (1, 10773750, 10290456, 17, 904625697166532776746648320380374280103671755200316906558262375061687100283)
private def keyH61404 : TinyKey := (1, 1466250, 1349568, 23, 904625697166532776746648320380374280103671755200316906558262375061821293435)
private def keyH60606 : TinyKey := (1, 633750, 571692, 13, 904625697166532776746648320380374280103671755200316906558258997327606834043)
private def keyH58799 : TinyKey := (1, 48750, 43736, 13, 904625697166532776746648320380374280103671755200316906558258997327606834043)
private def keyH61314 : TinyKey := (1, 63750, 56232, 17, 904625697166532776746648320380374280103671755200316906539806623238966969211)
private def keyH61939 : TinyKey := (1, 1083750, 959068, 17, 904625697166532776746648320380374280103671755200316906539806623238966969211)
private def keyH62484 : TinyKey := (1, 86250, 74976, 23, 904625697166532776745115824839508391245313408173084390373044056410187203451)
private def keyH62297 : TinyKey := (1, 1353750, 1190244, 19, 904625697166532776746648320380374280103671755199697913516954728272456680315)
private def keyH58705 : TinyKey := (1, 453750, 415492, 11, 904625697166532776746648320380374280103671755200316906558262375061817121659)
private def keyH61239 : TinyKey := (1, 107103750, 96659684, 13, 904625697166532776746648320380374280103671755200316906558258997327606834043)
private def keyH62749 : TinyKey := (1, 1983750, 1727572, 23, 904625697166532776745115824839508391245313408173084390373044056410187203451)
private def keyH58704 : TinyKey := (1, 3750, 3124, 7, 669683127094026243491886955268043591369148082221790970946078024803628712827)
private def keyH63150 : TinyKey := (1, 95306250, 94493952, 23, 904625697166532776746648320380374280103671755200316906558262375061821318011)
private def keyH63149 : TinyKey := (1, 4143750, 3937248, 17, 904625697166532776746648320380374280103671755200316906558262375061687100283)
private def keyH63424 : TinyKey := (1, 5606250, 5249664, 23, 904625697166532776746648320380374280103671755200316906558261249127554737019)
private def keyH63148 : TinyKey := (1, 243750, 218736, 13, 904625697166532776746648320380374280103671755200316906558258997327606834043)
private def keyH63783 : TinyKey := (1, 3168750, 2859192, 13, 904625697166532776746648320380374280103671755200316906558258997327606834043)
private def keyH63977 : TinyKey := (1, 318750, 281232, 17, 904625697166532776746648320380374280103671755200316906539806623238966969211)
private def keyH63147 : TinyKey := (1, 18750, 15624, 7, 669683127094026243491886955268043591369148082221790970946078024803628712827)
private def keyH64617 : TinyKey := (1, 476531250, 472493952, 23, 904625697166532776746648320380374280103671755200316906558262375061821318011)
private def keyH64616 : TinyKey := (1, 20718750, 19687248, 17, 904625697166532776746648320380374280103671755200316906558262375061687100283)
private def keyH64615 : TinyKey := (1, 1218750, 1093736, 13, 904625697166532776746648320380374280103671755200316906558258997327606834043)
private def keyH65319 : TinyKey := (1, 1593750, 1406232, 17, 904625697166532776746648320380374280103671755200316906539806623238966969211)
private def keyH65208 : TinyKey := (1, 15843750, 14296692, 13, 904625697166532776746648320380374280103671755200316906558258997327606834043)
private def keyH64546 : TinyKey := (1, 93750, 78124, 7, 669683127094026243491886955268043591369148082221790970946078024803628712827)
private def keyH65901 : TinyKey := (1, 468750, 390624, 7, 669683127094026243491886955268043591369148082221790970946078024803628712827)
private def keyH66135 : TinyKey := (1, 2343750, 1953124, 7, 669683127094026243491886955268043591369148082221790970946078024803628712827)
private def keyH66319 : TinyKey := (1, 11718750, 9765624, 7, 669683127094026243491886955268043591369148082221790970946078024803628712827)
private def keyH66431 : TinyKey := (1, 58593750, 48828124, 7, 669683127094026243491886955268043591369148082221790970946078024803628712827)
private def keyH66495 : TinyKey := (1, 292968750, 244140624, 7, 669683127094026243491886955268043591369148082221790970946078024803628712827)
private def keyH66508 : TinyKey := (1, 1464843750, 1220703124, 7, 669683127094026243491886955268043591369148082221790970946078024803628712827)
private def keyH66521 : TinyKey := (1, 7324218750, 6103515624, 7, 669683127094026243491886955268043591369148082221790970946078024803628712827)
private def rows4 : ℕ → List TinyKey
  | 4 => [keyH58802]
  | 5 => [keyH55602, keyH58801, keyH58946, keyH58850, keyH58881, keyH59002, keyH59057, keyH59258, keyH59710, keyH59792, keyH60608, keyH63150, keyH64617]
  | 6 => [keyH55582, keyH55443, keyH56300, keyH56139, keyH56570, keyH57697, keyH58800, keyH59257, keyH59709, keyH59563, keyH60137, keyH59482, keyH60607, keyH61404, keyH63149, keyH63424, keyH64616]
  | 7 => [keyH56961, keyH55442, keyH57647, keyH57372, keyH58164, keyH58399, keyH60606, keyH58799, keyH61314, keyH61939, keyH62484, keyH62297, keyH58705, keyH61239, keyH62749, keyH63148, keyH63783, keyH63977, keyH64615, keyH65319, keyH65208]
  | 8 => [keyH55441, keyH58704, keyH63147, keyH64546, keyH65901, keyH66135, keyH66319, keyH66431, keyH66495, keyH66508, keyH66521]
  | _ => []
private def flags4 : ℕ → ℕ
  | 4 => 6427752177035961102167848369364650410088811975131171341205504
  | 5 => 25573364124281643738369239741422450700731842580836153222725577603216870787871138427555738195130916193282174597105268045672797517346192021118754227200
  | 6 => 3276587278411665446069215342705300628072526255946995908778131773915629873483975586526874017088169682329155284121660441680824181624666101018792235630592
  | 7 => 1566971464281010026418671207084481643160772288801700540625574231530380448496859055182297193359021169784438532588939022943847331567697688675745792
  | 8 => 3048582568668134455645001580043736920820081970477485984240738422990889931429794420591386643784498046403578949772465810274532479789783207378944
  | _ => 0
private def pl4 : TinyPlan := ⟨rows4,flags4,4⟩

section
set_option maxHeartbeats 30000000 in
set_option maxRecDepth 12000 in
private theorem bH55602 : leafH pl4 5 keyH55602 = true := by decide +kernel
set_option maxHeartbeats 30000000 in
set_option maxRecDepth 12000 in
private theorem bH55582 : leafH pl4 6 keyH55582 = true := by decide +kernel
set_option maxHeartbeats 30000000 in
set_option maxRecDepth 12000 in
private theorem bH55443 : leafH pl4 6 keyH55443 = true := by decide +kernel
set_option maxHeartbeats 30000000 in
set_option maxRecDepth 12000 in
private theorem bH56300 : leafH pl4 6 keyH56300 = true := by decide +kernel
set_option maxHeartbeats 30000000 in
set_option maxRecDepth 12000 in
private theorem bH56139 : leafH pl4 6 keyH56139 = true := by decide +kernel
set_option maxHeartbeats 30000000 in
set_option maxRecDepth 12000 in
private theorem bH56570 : leafH pl4 6 keyH56570 = true := by decide +kernel
set_option maxHeartbeats 30000000 in
set_option maxRecDepth 12000 in
private theorem bH57697 : leafH pl4 6 keyH57697 = true := by decide +kernel
set_option maxHeartbeats 30000000 in
set_option maxRecDepth 12000 in
private theorem bH56961 : leafH pl4 7 keyH56961 = true := by decide +kernel
set_option maxHeartbeats 30000000 in
set_option maxRecDepth 12000 in
private theorem bH55442 : leafH pl4 7 keyH55442 = true := by decide +kernel
set_option maxHeartbeats 30000000 in
set_option maxRecDepth 12000 in
private theorem bH57647 : leafH pl4 7 keyH57647 = true := by decide +kernel
set_option maxHeartbeats 30000000 in
set_option maxRecDepth 12000 in
private theorem bH57372 : leafH pl4 7 keyH57372 = true := by decide +kernel
set_option maxHeartbeats 30000000 in
set_option maxRecDepth 12000 in
private theorem bH58164 : leafH pl4 7 keyH58164 = true := by decide +kernel
set_option maxHeartbeats 30000000 in
set_option maxRecDepth 12000 in
private theorem bH58399 : leafH pl4 7 keyH58399 = true := by decide +kernel
set_option maxHeartbeats 30000000 in
set_option maxRecDepth 12000 in
private theorem bH55441 : leafH pl4 8 keyH55441 = true := by decide +kernel
set_option maxHeartbeats 30000000 in
set_option maxRecDepth 12000 in
private theorem bH58802 : leafH pl4 4 keyH58802 = true := by decide +kernel
set_option maxHeartbeats 30000000 in
set_option maxRecDepth 12000 in
private theorem bH58801 : leafH pl4 5 keyH58801 = true := by decide +kernel
set_option maxHeartbeats 30000000 in
set_option maxRecDepth 12000 in
private theorem bH58946 : leafH pl4 5 keyH58946 = true := by decide +kernel
set_option maxHeartbeats 30000000 in
set_option maxRecDepth 12000 in
private theorem bH58850 : leafH pl4 5 keyH58850 = true := by decide +kernel
set_option maxHeartbeats 30000000 in
set_option maxRecDepth 12000 in
private theorem bH58881 : leafH pl4 5 keyH58881 = true := by decide +kernel
set_option maxHeartbeats 30000000 in
set_option maxRecDepth 12000 in
private theorem bH59002 : leafH pl4 5 keyH59002 = true := by decide +kernel
set_option maxHeartbeats 30000000 in
set_option maxRecDepth 12000 in
private theorem bH59057 : leafH pl4 5 keyH59057 = true := by decide +kernel
set_option maxHeartbeats 30000000 in
set_option maxRecDepth 12000 in
private theorem bH59258 : leafH pl4 5 keyH59258 = true := by decide +kernel
set_option maxHeartbeats 30000000 in
set_option maxRecDepth 12000 in
private theorem bH59710 : leafH pl4 5 keyH59710 = true := by decide +kernel
set_option maxHeartbeats 30000000 in
set_option maxRecDepth 12000 in
private theorem bH59792 : leafH pl4 5 keyH59792 = true := by decide +kernel
set_option maxHeartbeats 30000000 in
set_option maxRecDepth 12000 in
private theorem bH58800 : leafH pl4 6 keyH58800 = true := by decide +kernel
set_option maxHeartbeats 30000000 in
set_option maxRecDepth 12000 in
private theorem bH59257 : leafH pl4 6 keyH59257 = true := by decide +kernel
set_option maxHeartbeats 30000000 in
set_option maxRecDepth 12000 in
private theorem bH59709 : leafH pl4 6 keyH59709 = true := by decide +kernel
set_option maxHeartbeats 30000000 in
set_option maxRecDepth 12000 in
private theorem bH59563 : leafH pl4 6 keyH59563 = true := by decide +kernel
set_option maxHeartbeats 30000000 in
set_option maxRecDepth 12000 in
private theorem bH60137 : leafH pl4 6 keyH60137 = true := by decide +kernel
set_option maxHeartbeats 30000000 in
set_option maxRecDepth 12000 in
private theorem bH59482 : leafH pl4 6 keyH59482 = true := by decide +kernel
set_option maxHeartbeats 30000000 in
set_option maxRecDepth 12000 in
private theorem bH60608 : leafH pl4 5 keyH60608 = true := by decide +kernel
set_option maxHeartbeats 30000000 in
set_option maxRecDepth 12000 in
private theorem bH60607 : leafH pl4 6 keyH60607 = true := by decide +kernel
set_option maxHeartbeats 30000000 in
set_option maxRecDepth 12000 in
private theorem bH61404 : leafH pl4 6 keyH61404 = true := by decide +kernel
set_option maxHeartbeats 30000000 in
set_option maxRecDepth 12000 in
private theorem bH60606 : leafH pl4 7 keyH60606 = true := by decide +kernel
set_option maxHeartbeats 30000000 in
set_option maxRecDepth 12000 in
private theorem bH58799 : leafH pl4 7 keyH58799 = true := by decide +kernel
set_option maxHeartbeats 30000000 in
set_option maxRecDepth 12000 in
private theorem bH61314 : leafH pl4 7 keyH61314 = true := by decide +kernel
set_option maxHeartbeats 30000000 in
set_option maxRecDepth 12000 in
private theorem bH61939 : leafH pl4 7 keyH61939 = true := by decide +kernel
set_option maxHeartbeats 30000000 in
set_option maxRecDepth 12000 in
private theorem bH62484 : leafH pl4 7 keyH62484 = true := by decide +kernel
set_option maxHeartbeats 30000000 in
set_option maxRecDepth 12000 in
private theorem bH62297 : leafH pl4 7 keyH62297 = true := by decide +kernel
set_option maxHeartbeats 30000000 in
set_option maxRecDepth 12000 in
private theorem bH58705 : leafH pl4 7 keyH58705 = true := by decide +kernel
set_option maxHeartbeats 30000000 in
set_option maxRecDepth 12000 in
private theorem bH61239 : leafH pl4 7 keyH61239 = true := by decide +kernel
set_option maxHeartbeats 30000000 in
set_option maxRecDepth 12000 in
private theorem bH62749 : leafH pl4 7 keyH62749 = true := by decide +kernel
set_option maxHeartbeats 30000000 in
set_option maxRecDepth 12000 in
private theorem bH58704 : leafH pl4 8 keyH58704 = true := by decide +kernel
set_option maxHeartbeats 30000000 in
set_option maxRecDepth 12000 in
private theorem bH63150 : leafH pl4 5 keyH63150 = true := by decide +kernel
set_option maxHeartbeats 30000000 in
set_option maxRecDepth 12000 in
private theorem bH63149 : leafH pl4 6 keyH63149 = true := by decide +kernel
set_option maxHeartbeats 30000000 in
set_option maxRecDepth 12000 in
private theorem bH63424 : leafH pl4 6 keyH63424 = true := by decide +kernel
set_option maxHeartbeats 30000000 in
set_option maxRecDepth 12000 in
private theorem bH63148 : leafH pl4 7 keyH63148 = true := by decide +kernel
set_option maxHeartbeats 30000000 in
set_option maxRecDepth 12000 in
private theorem bH63783 : leafH pl4 7 keyH63783 = true := by decide +kernel
set_option maxHeartbeats 30000000 in
set_option maxRecDepth 12000 in
private theorem bH63977 : leafH pl4 7 keyH63977 = true := by decide +kernel
set_option maxHeartbeats 30000000 in
set_option maxRecDepth 12000 in
private theorem bH63147 : leafH pl4 8 keyH63147 = true := by decide +kernel
set_option maxHeartbeats 30000000 in
set_option maxRecDepth 12000 in
private theorem bH64617 : leafH pl4 5 keyH64617 = true := by decide +kernel
set_option maxHeartbeats 30000000 in
set_option maxRecDepth 12000 in
private theorem bH64616 : leafH pl4 6 keyH64616 = true := by decide +kernel
set_option maxHeartbeats 30000000 in
set_option maxRecDepth 12000 in
private theorem bH64615 : leafH pl4 7 keyH64615 = true := by decide +kernel
set_option maxHeartbeats 30000000 in
set_option maxRecDepth 12000 in
private theorem bH65319 : leafH pl4 7 keyH65319 = true := by decide +kernel
set_option maxHeartbeats 30000000 in
set_option maxRecDepth 12000 in
private theorem bH65208 : leafH pl4 7 keyH65208 = true := by decide +kernel
set_option maxHeartbeats 30000000 in
set_option maxRecDepth 12000 in
private theorem bH64546 : leafH pl4 8 keyH64546 = true := by decide +kernel
set_option maxHeartbeats 30000000 in
set_option maxRecDepth 12000 in
private theorem bH65901 : leafH pl4 8 keyH65901 = true := by decide +kernel
set_option maxHeartbeats 30000000 in
set_option maxRecDepth 12000 in
private theorem bH66135 : leafH pl4 8 keyH66135 = true := by decide +kernel
set_option maxHeartbeats 30000000 in
set_option maxRecDepth 12000 in
private theorem bH66319 : leafH pl4 8 keyH66319 = true := by decide +kernel
set_option maxHeartbeats 30000000 in
set_option maxRecDepth 12000 in
private theorem bH66431 : leafH pl4 8 keyH66431 = true := by decide +kernel
set_option maxHeartbeats 30000000 in
set_option maxRecDepth 12000 in
private theorem bH66495 : leafH pl4 8 keyH66495 = true := by decide +kernel
set_option maxHeartbeats 30000000 in
set_option maxRecDepth 12000 in
private theorem bH66508 : leafH pl4 8 keyH66508 = true := by decide +kernel
set_option maxHeartbeats 30000000 in
set_option maxRecDepth 12000 in
private theorem bH66521 : leafH pl4 8 keyH66521 = true := by decide +kernel
set_option maxHeartbeats 30000000 in
set_option maxRecDepth 12000 in
private theorem layer40 : (rows4 0).all (leafH pl4 0) = true := rfl
set_option maxHeartbeats 30000000 in
set_option maxRecDepth 12000 in
private theorem layer41 : (rows4 1).all (leafH pl4 1) = true := rfl
set_option maxHeartbeats 30000000 in
set_option maxRecDepth 12000 in
private theorem layer42 : (rows4 2).all (leafH pl4 2) = true := rfl
set_option maxHeartbeats 30000000 in
set_option maxRecDepth 12000 in
private theorem layer43 : (rows4 3).all (leafH pl4 3) = true := rfl
set_option maxHeartbeats 30000000 in
set_option maxRecDepth 12000 in
private theorem layer44 : (rows4 4).all (leafH pl4 4) = true := by
  simp only [rows4,List.all_cons,List.all_nil,Bool.true_and, bH58802]
set_option maxHeartbeats 30000000 in
set_option maxRecDepth 12000 in
private theorem layer45 : (rows4 5).all (leafH pl4 5) = true := by
  simp only [rows4,List.all_cons,List.all_nil,Bool.true_and, bH55602, bH58801, bH58946, bH58850, bH58881, bH59002, bH59057, bH59258, bH59710, bH59792, bH60608, bH63150, bH64617]
set_option maxHeartbeats 30000000 in
set_option maxRecDepth 12000 in
private theorem layer46 : (rows4 6).all (leafH pl4 6) = true := by
  simp only [rows4,List.all_cons,List.all_nil,Bool.true_and, bH55582, bH55443, bH56300, bH56139, bH56570, bH57697, bH58800, bH59257, bH59709, bH59563, bH60137, bH59482, bH60607, bH61404, bH63149, bH63424, bH64616]
set_option maxHeartbeats 30000000 in
set_option maxRecDepth 12000 in
private theorem layer47 : (rows4 7).all (leafH pl4 7) = true := by
  simp only [rows4,List.all_cons,List.all_nil,Bool.true_and, bH56961, bH55442, bH57647, bH57372, bH58164, bH58399, bH60606, bH58799, bH61314, bH61939, bH62484, bH62297, bH58705, bH61239, bH62749, bH63148, bH63783, bH63977, bH64615, bH65319, bH65208]
set_option maxHeartbeats 30000000 in
set_option maxRecDepth 12000 in
private theorem layer48 : (rows4 8).all (leafH pl4 8) = true := by
  simp only [rows4,List.all_cons,List.all_nil,Bool.true_and, bH55441, bH58704, bH63147, bH64546, bH65901, bH66135, bH66319, bH66431, bH66495, bH66508, bH66521]
set_option maxHeartbeats 30000000 in
set_option maxRecDepth 12000 in
private theorem cert4 : completeH pl4 := by
  intro k hk
  interval_cases k
  · exact layer40
  · exact layer41
  · exact layer42
  · exact layer43
  · exact layer44
  · exact layer45
  · exact layer46
  · exact layer47
  · exact layer48
set_option maxHeartbeats 30000000 in
set_option maxRecDepth 12000 in
private theorem top4 : ([1] : List ℕ).all (fun e => (List.range' 3 28 : List ℕ).all (trunkH pl4 e)) = true := by decide +kernel
set_option maxHeartbeats 30000000 in
set_option maxRecDepth 12000 in
theorem tiny4 : Tiny (fun n => ¬9 ∣ n ∧ 125 ∣ n) := by
  refine tiny_of_group ?_ cert4 top4
  intro n e f he te hf tf E2 E4 F2 F3 hs
  refine ⟨(fun hm => False.elim ((by decide : ¬(4:ℕ)=1) hm)),(fun hm => False.elim ((by decide : ¬(4:ℕ)=2) hm)),?_⟩
  have a := E2.not.mp hs.1; have b := F3.mp hs.2
  exact ⟨List.mem_singleton.mpr (by omega),List.mem_range'.mpr ⟨f-3,by omega,by omega⟩⟩
end
end DenseH1

namespace DenseH1
private def keyH79307 : TinyKey := (4, 524369728350, 524353550336, 25087, 904625697166532776746648320380374280103671755200316906558262375061821323131)
private def keyH79306 : TinyKey := (4, 452884717350, 452873594096, 21667, 904625697166532776746648320380374280103671755200316906558262375061821323131)
private def keyH79305 : TinyKey := (4, 437835241350, 437825182256, 20947, 904625697166532776746648320380374280103671755200316906558262375061821323131)
private def keyH79304 : TinyKey := (4, 393815524050, 393808577624, 18841, 904625697166532776746648320380374280103671755200316906558262375061821323131)
private def keyH79308 : TinyKey := (4, 710481581550, 710452243424, 33991, 904625697166532776746648320380374280103671755200316906558262375061821323131)
private def keyH79340 : TinyKey := (4, 61524104850, 61523511896, 2557, 904625697166532776746648320380374280103671755200316906558262375061821323131)
private def keyH79360 : TinyKey := (4, 57944010150, 57943527488, 2377, 904625697166532776746648320380374280103671755200316906558262375061821323131)
private def keyH79533 : TinyKey := (4, 34585416450, 34585090232, 1093, 904625697166532776746648320380374280103671755200316906558262375061821323131)
private def keyH79573 : TinyKey := (4, 34738943850, 34738221056, 1087, 904625697166532776746648320380374280103671755200316906558262375061821323131)
private def keyH79615 : TinyKey := (4, 34307740350, 34307186144, 1063, 904625697166532776746648320380374280103671755200316906558262375061821323131)
private def keyH79698 : TinyKey := (4, 33549264450, 33548463872, 991, 904625697166532776746648320380374280103671755200316906558262375061821323131)
private def keyH79742 : TinyKey := (4, 32609146050, 32608883384, 937, 904625697166532776746648320380374280103671755200316906558262375061821323131)
private def keyH79872 : TinyKey := (4, 31761586350, 31761307424, 823, 904625697166532776746648320380374280103671755200316906558262375061821323131)
private def keyH79873 : TinyKey := (4, 32919359850, 32917665704, 853, 904625697166532776746648320380374280103671755200316906558262375061821323131)
private def keyH79874 : TinyKey := (4, 33845578650, 33842752328, 877, 904625697166532776746648320380374280103671755200316906558262375061821323131)
private def keyH79901 : TinyKey := (4, 62789916150, 62751709328, 1627, 904625697166532776746648320380374280103671755200316906558262375061821323131)
private def keyH79917 : TinyKey := (4, 32067061650, 32066308736, 811, 904625697166532776746648320380374280103671755200316906558262375061821323131)
private def keyH79960 : TinyKey := (4, 32323256550, 32322156944, 811, 904625697166532776746648320380374280103671755200316906558262375061821323131)
private def keyH79961 : TinyKey := (4, 32801529150, 32799824288, 823, 904625697166532776746648320380374280103671755200316906558262375061821323131)
private def keyH79989 : TinyKey := (4, 63650111850, 63609367976, 1597, 904625697166532776746648320380374280103671755200316906558262375061821323131)
private def keyH80104 : TinyKey := (4, 59840041950, 59801262752, 1381, 904625697166532776746648320380374280103671755200316906558262375061821323131)
private def keyH79741 : TinyKey := (4, 34801650, 34764268, 661, 904625697166532776746648320380374280103671755200316906558262375061821323131)
private def keyH79916 : TinyKey := (4, 39540150, 39490528, 751, 904625697166532776746648320380374280103671755200316906558262375061821323131)
private def keyH79697 : TinyKey := (4, 33853950, 33819016, 643, 904625697166532776746648320380374280103671755200316906558262375061821323131)
private def keyH79871 : TinyKey := (4, 38592450, 38545276, 733, 904625697166532776746648320380374280103671755200316906558262375061821323131)
private def keyH79959 : TinyKey := (4, 39856050, 39805612, 757, 904625697166532776746648320380374280103671755200316906558262375061821323131)
private def keyH80084 : TinyKey := (4, 43330950, 43271536, 823, 904625697166532776746648320380374280103671755200316906558262375061821323131)
private def keyH80005 : TinyKey := (4, 41435550, 41381032, 787, 904625697166532776746648320380374280103671755200316906558262375061821323131)
private def keyH80045 : TinyKey := (4, 42699150, 42641368, 811, 904625697166532776746648320380374280103671755200316906558262375061821323131)
private def keyH79658 : TinyKey := (4, 33222150, 33188848, 631, 904625697166532776746648320380374280103671755200316906558262375061821323131)
private def keyH79786 : TinyKey := (4, 35433450, 35394436, 673, 904625697166532776746648320380374280103671755200316906558262375061821323131)
private def keyH79830 : TinyKey := (4, 36381150, 36339688, 691, 904625697166532776746648320380374280103671755200316906558262375061821323131)
private def keyH79302 : TinyKey := (4, 20902050, 20900572, 397, 904625697166532776746648320380374280103671755200316906558262375061821323131)
private def keyH79311 : TinyKey := (4, 22165650, 22160908, 421, 904625697166532776746648320380374280103671755200316906558262375061821323131)
private def keyH79572 : TinyKey := (4, 31958550, 31928512, 607, 904625697166532776746648320380374280103671755200316906558262375061821323131)
private def keyH80155 : TinyKey := (4, 46174050, 46107292, 877, 904625697166532776746648320380374280103671755200316906558262375061821323131)
private def keyH79614 : TinyKey := (4, 32274450, 32243596, 613, 904625697166532776746648320380374280103671755200316906558262375061821323131)
private def keyH79339 : TinyKey := (4, 24061050, 24051412, 457, 904625697166532776746648320380374280103671755200316906558262375061821323131)
private def keyH79531 : TinyKey := (4, 31642650, 31613428, 601, 904625697166532776746648320380374280103671755200316906558262375061821323131)
private def keyH80122 : TinyKey := (4, 44910450, 44846956, 853, 904625697166532776746648320380374280103671755200316906558262375061821323131)
private def keyH79500 : TinyKey := (4, 30379050, 30353092, 577, 904625697166532776746648320380374280103671755200316906558262375061821323131)
private def keyH79379 : TinyKey := (4, 25640550, 25626832, 487, 904625697166532776746648320380374280103671755200316906558262375061821323131)
private def keyH79359 : TinyKey := (4, 24376950, 24366496, 463, 904625697166532776746648320380374280103671755200316906558262375061821323131)
private def keyH80236 : TinyKey := (4, 50912550, 50833552, 967, 904625697166532776746648320380374280103671755200316906558262375061821323131)
private def keyH79467 : TinyKey := (4, 28799550, 28777672, 547, 904625697166532776746648320380374280103671755200316906558262375061821323131)
private def keyH80186 : TinyKey := (4, 47753550, 47682712, 907, 904625697166532776746648320380374280103671755200316906558262375061821323131)
private def keyH80211 : TinyKey := (4, 49333050, 49258132, 937, 904625697166532776746648320380374280103671755200316906558262375061821323131)
private def keyH79326 : TinyKey := (4, 22797450, 22791076, 433, 904625697166532776746648320380374280103671755200316906558262375061821323131)
private def keyH80262 : TinyKey := (4, 52176150, 52093888, 991, 904625697166532776746648320380374280103671755200316906558262375061821323131)
private def keyH80297 : TinyKey := (4, 53755650, 53669308, 1021, 904625697166532776746648320380374280103671755200316906558262375061821323131)
private def keyH79408 : TinyKey := (4, 27535950, 27517336, 523, 904625697166532776746648320380374280103671755200316906558262375061821323131)
private def keyH80320 : TinyKey := (4, 54387450, 54299476, 1033, 904625697166532776746648320380374280103671755200316906558262375061821323131)
private def keyH80281 : TinyKey := (4, 52492050, 52408972, 997, 904625697166532776746648320380374280103671755200316906558262375061821323131)
private def keyH79438 : TinyKey := (4, 28483650, 28462588, 541, 904625697166532776746648320380374280103671755200316906558262375061821323131)
private def keyH80369 : TinyKey := (4, 57230550, 57135232, 1087, 904625697166532776746648320380374280103671755200316906558262375061821323131)
private def keyH80340 : TinyKey := (4, 55335150, 55244728, 1051, 904625697166532776746648320380374280103671755200316906558262375061821323131)
private def keyH80388 : TinyKey := (4, 57546450, 57450316, 1093, 904625697166532776746648320380374280103671755200316906558262375061821323131)
private def keyH80408 : TinyKey := (4, 59125950, 59025736, 1123, 904625697166532776746648320380374280103671755200316906558262375061821323131)
private def keyH80423 : TinyKey := (4, 60705450, 60601156, 1153, 904625697166532776746648320380374280103671755200316906558262375061821323131)
private def keyH80355 : TinyKey := (4, 55966950, 55874896, 1063, 904625697166532776746648320380374280103671755200316906558262375061821323131)
private def keyH79301 : TinyKey := (4, 7967050650, 7966951454, 389, 904625697166532776746648320380374280103671755200316906558262375061821323131)
private def keyH80439 : TinyKey := (4, 61653150, 61546408, 1171, 904625697166532776746648320380374280103671755200316906558262375061821323131)
private def keyH80459 : TinyKey := (4, 63864450, 63751996, 1213, 904625697166532776746648320380374280103671755200316906558262375061821323131)
private def keyH80471 : TinyKey := (4, 64812150, 64697248, 1231, 904625697166532776746648320380374280103671755200316906558262375061821323131)
private def keyH80451 : TinyKey := (4, 63232650, 63121828, 1201, 904625697166532776746648320380374280103671755200316906558262375061821323131)
private def keyH80480 : TinyKey := (4, 65128050, 65012332, 1237, 904625697166532776746648320380374280103671755200316906558262375061821323131)
private def keyH80492 : TinyKey := (4, 68287050, 68163172, 1297, 904625697166532776746648320380374280103671755200316906558262375061821323131)
private def keyH80506 : TinyKey := (4, 69550650, 69423508, 1321, 904625697166532776746648320380374280103671755200316906558262375061821323131)
private def keyH80501 : TinyKey := (4, 68602950, 68478256, 1303, 904625697166532776746648320380374280103671755200316906558262375061821323131)
private def keyH80542 : TinyKey := (4, 78079950, 77930776, 1483, 904625697166532776746648320380374280103671755200316906558262375061821323131)
private def keyH79338 : TinyKey := (4, 10614292650, 10610506214, 449, 904625697166532776746648320380374280103671755200316906558262375061821323131)
private def keyH79377 : TinyKey := (4, 11482385850, 11477302298, 467, 904625697166532776746648320380374280103671755200316906558262375061821323131)
private def keyH79358 : TinyKey := (4, 11189230650, 11184589262, 461, 904625697166532776746648320380374280103671755200316906558262375061821323131)
private def keyH79378 : TinyKey := (4, 12080068650, 12074071394, 479, 904625697166532776746648320380374280103671755200316906558262375061821323131)
private def keyH79405 : TinyKey := (4, 12692914650, 12685964522, 491, 904625697166532776746648320380374280103671755200316906558262375061821323131)
private def keyH79337 : TinyKey := (4, 10332509850, 10329136202, 443, 904625697166532776746648320380374280103671755200316906558262375061821323131)
private def keyH79406 : TinyKey := (4, 13640614650, 13632161774, 509, 904625697166532776746648320380374280103671755200316906558262375061821323131)
private def keyH80489 : TinyKey := (4, 67971150, 67848088, 1291, 904625697166532776746648320380374280103671755200316906558262375061821323131)
private def keyH79407 : TinyKey := (4, 14291368650, 14281864982, 521, 904625697166532776746648320380374280103671755200316906558262375061821323131)
private def keyH80516 : TinyKey := (4, 69866550, 69738592, 1327, 904625697166532776746648320380374280103671755200316906558262375061821323131)
private def keyH80525 : TinyKey := (4, 74920950, 74779936, 1423, 904625697166532776746648320380374280103671755200316906558262375061821323131)
private def keyH79325 : TinyKey := (4, 9780316650, 9777739202, 431, 904625697166532776746648320380374280103671755200316906558262375061821323131)
private def keyH80520 : TinyKey := (4, 72709650, 72574348, 1381, 904625697166532776746648320380374280103671755200316906558262375061821323131)
private def keyH79497 : TinyKey := (4, 16334609850, 16321718798, 557, 904625697166532776746648320380374280103671755200316906558262375061821323131)
private def keyH79498 : TinyKey := (4, 16688417850, 16674927962, 563, 904625697166532776746648320380374280103671755200316906558262375061821323131)
private def keyH80537 : TinyKey := (4, 77448150, 77300608, 1471, 904625697166532776746648320380374280103671755200316906558262375061821323131)
private def keyH79499 : TinyKey := (4, 17046016650, 17031918134, 569, 904625697166532776746648320380374280103671755200316906558262375061821323131)
private def keyH79528 : TinyKey := (4, 18141557850, 18125574698, 587, 904625697166532776746648320380374280103671755200316906558262375061821323131)
private def keyH80585 : TinyKey := (4, 85442850, 85215218, 73, 904625697166532776746648320380374280103671755200316906558262375061821323131)
private def keyH80635 : TinyKey := (4, 120556350, 119761928, 103, 904625697166532776746648320380374280103671755200316906558262375061821323131)
private def keyH80612 : TinyKey := (4, 113533650, 112852586, 97, 904625697166532776746648320380374280103671755200316906558262375061821323131)
private def keyH80583 : TinyKey := (4, 71397450, 71396534, 61, 904625697166532776746648320380374280103671755200316906558262375061821323131)
private def keyH80807 : TinyKey := (4, 79270650, 78823514, 37, 904625697166532776746648320380374280103671755200316906558262375061817128827)
private def keyH81046 : TinyKey := (4, 149850, 142538, 37, 904625697166532776746648320380374280103671755200316906558262375061817128827)
private def keyH79300 : TinyKey := (4, 52650, 52514, 13, 904625697166532776746648320380374280103671755200316906558262375061821323131)
private def keyH80582 : TinyKey := (4, 1170450, 1151557, 17, 904625697166532776746648320380374280103671755200316906558262375061821323131)
private def keyH80806 : TinyKey := (4, 2142450, 2074303, 23, 904625697166532776746648320380374280103671755200316906558262375061817128827)
private def keyH81323 : TinyKey := (4, 174150, 165044, 43, 904625697166532776746648320380374280103671755200316906558262375061817128827)
private def keyH79299 : TinyKey := (4, 4050, 3751, 7, 904625697166532776746648320380374280103671755200316906558262375061817128827)
private def keyH81679 : TinyKey := (4, 3138750, 3024032, 31, 904625697166532776746648320380374280103671755200316906558262375061817128827)
private def keyH81604 : TinyKey := (4, 29261250, 29011807, 17, 904625697166532776746648320380374280103671755200316906558262375061821323131)
private def keyH81603 : TinyKey := (4, 101250, 94501, 7, 904625697166532776746648320380374280103671755200316906558262375061817128827)
private def keyH81949 : TinyKey := (4, 2531250, 2363251, 7, 904625697166532776746648320380374280103671755200316906558262375061817128827)
private def keyH82041 : TinyKey := (4, 63281250, 59082001, 7, 904625697166532776746648320380374280103671755200316906558262375061817128827)
private def keyH82062 : TinyKey := (4, 1582031250, 1477050751, 7, 904625697166532776746648320380374280103671755200316906558262375061817128827)
private def keyH82126 : TinyKey := (5, 237811950, 237121976, 37, 904625697166532776746648320380374280103671755200316906558262375061817128827)
private def keyH82125 : TinyKey := (5, 6427350, 6240052, 23, 904625697166532776746648320380374280103671755200316906558262375061817128827)
private def keyH82364 : TinyKey := (5, 449550, 428792, 37, 904625697166532776746648320380374280103671755200316906558262375061817128827)
private def keyH82071 : TinyKey := (5, 3511350, 3464188, 17, 904625697166532776746648320380374280103671755200316906558262375061821323131)
private def keyH82282 : TinyKey := (5, 10218150, 9828364, 29, 904625697166532776746648320380374280103671755200316906558262375061817128827)
private def keyH82070 : TinyKey := (5, 12150, 11284, 7, 904625697166532776746648320380374280103671755200316906558262375061817128827)
private def keyH82773 : TinyKey := (5, 9416250, 9097088, 31, 904625697166532776746648320380374280103671755200316906558262375061817128827)
private def keyH82715 : TinyKey := (5, 87783750, 87275188, 17, 904625697166532776746648320380374280103671755200316906558262375061821323131)
private def keyH82714 : TinyKey := (5, 303750, 284284, 7, 904625697166532776746648320380374280103671755200316906558262375061817128827)
private def keyH83020 : TinyKey := (5, 7593750, 7109284, 7, 904625697166532776746648320380374280103671755200316906558262375061817128827)
private def keyH83076 : TinyKey := (5, 189843750, 177734284, 7, 904625697166532776746648320380374280103671755200316906558262375061817128827)
private def keyH83087 : TinyKey := (5, 4746093750, 4443359284, 7, 904625697166532776746648320380374280103671755200316906558262375061817128827)
private def keyH83124 : TinyKey := (6, 19282050, 18737299, 23, 904625697166532776746648320380374280103671755200316906558262375061817128827)
private def keyH83191 : TinyKey := (6, 30654450, 29512093, 29, 904625697166532776746648320380374280103671755200316906558262375061817128827)
private def keyH83094 : TinyKey := (6, 36450, 33883, 7, 904625697166532776746648320380374280103671755200316906558262375061817128827)
private def keyH83441 : TinyKey := (6, 911250, 853633, 7, 904625697166532776746648320380374280103671755200316906558262375061817128827)
private def keyH83607 : TinyKey := (6, 22781250, 21347383, 7, 904625697166532776746648320380374280103671755200316906558262375061817128827)
private def keyH83652 : TinyKey := (6, 569531250, 533691133, 7, 904625697166532776746648320380374280103671755200316906558262375061817128827)
private def keyH83663 : TinyKey := (8, 328050, 305071, 7, 904625697166532776746648320380374280103671755200316906558262375061817128827)
private def keyH83829 : TinyKey := (8, 8201250, 7685821, 7, 904625697166532776746648320380374280103671755200316906558262375061817128827)
private def keyH83882 : TinyKey := (8, 205031250, 192204571, 7, 904625697166532776746648320380374280103671755200316906558262375061817128827)
private def keyH83897 : TinyKey := (9, 984150, 915244, 7, 904625697166532776746648320380374280103671755200316906558262375061817128827)
private def keyH83987 : TinyKey := (9, 24603750, 23058244, 7, 904625697166532776746648320380374280103671755200316906558262375061817128827)
private def keyH84020 : TinyKey := (9, 615093750, 576633244, 7, 904625697166532776746648320380374280103671755200316906558262375061817128827)
private def keyH84029 : TinyKey := (10, 2952450, 2745763, 7, 904625697166532776746648320380374280103671755200316906558262375061817128827)
private def keyH84085 : TinyKey := (10, 73811250, 69175513, 7, 904625697166532776746648320380374280103671755200316906558262375061817128827)
private def keyH84110 : TinyKey := (10, 1845281250, 1729919263, 7, 904625697166532776746648320380374280103671755200316906558262375061817128827)
private def keyH84118 : TinyKey := (12, 26572050, 24711991, 7, 904625697166532776746648320380374280103671755200316906558262375061817128827)
private def keyH84146 : TinyKey := (12, 664301250, 622582741, 7, 904625697166532776746648320380374280103671755200316906558262375061817128827)
private def keyH84155 : TinyKey := (13, 79716150, 74136004, 7, 904625697166532776746648320380374280103671755200316906558262375061817128827)
private def keyH84174 : TinyKey := (13, 1992903750, 1867749004, 7, 904625697166532776746648320380374280103671755200316906558262375061817128827)
private def keyH84182 : TinyKey := (14, 239148450, 222408043, 7, 904625697166532776746648320380374280103671755200316906558262375061817128827)
private def keyH84197 : TinyKey := (16, 2152336050, 2001672511, 7, 904625697166532776746648320380374280103671755200316906558262375061817128827)
private def rows6 : ℕ → List TinyKey
  | 5 => [keyH79307, keyH79306, keyH79305, keyH79304, keyH79308, keyH79340, keyH79360, keyH79533, keyH79573, keyH79615, keyH79698, keyH79742, keyH79872, keyH79873, keyH79874, keyH79901, keyH79917, keyH79960, keyH79961, keyH79989, keyH80104]
  | 6 => [keyH79741, keyH79916, keyH79697, keyH79871, keyH79959, keyH80084, keyH80005, keyH80045, keyH79658, keyH79786, keyH79830, keyH79302, keyH79311, keyH79572, keyH80155, keyH79614, keyH79339, keyH79531, keyH80122, keyH79500, keyH79379, keyH79359, keyH80236, keyH79467, keyH80186, keyH80211, keyH79326, keyH80262, keyH80297, keyH79408, keyH80320, keyH80281, keyH79438, keyH80369, keyH80340, keyH80388, keyH80408, keyH80423, keyH80355, keyH79301, keyH80439, keyH80459, keyH80471, keyH80451, keyH80480, keyH80492, keyH80506, keyH80501, keyH80542, keyH79338, keyH79377, keyH79358, keyH79378, keyH79405, keyH79337, keyH79406, keyH80489, keyH79407, keyH80516, keyH80525, keyH79325, keyH80520, keyH79497, keyH79498, keyH80537, keyH79499, keyH79528, keyH80585, keyH80635, keyH80612, keyH80583, keyH80807, keyH82126]
  | 7 => [keyH81046, keyH79300, keyH80582, keyH80806, keyH81323, keyH81679, keyH81604, keyH82125, keyH82364, keyH82071, keyH82282, keyH82773, keyH82715, keyH83124, keyH83191]
  | 8 => [keyH79299, keyH81603, keyH81949, keyH82041, keyH82062, keyH82070, keyH82714, keyH83020, keyH83076, keyH83087, keyH83094, keyH83441, keyH83607, keyH83652, keyH83663, keyH83829, keyH83882, keyH83897, keyH83987, keyH84020, keyH84029, keyH84085, keyH84110, keyH84118, keyH84146, keyH84155, keyH84174, keyH84182, keyH84197]
  | _ => []
private def flags6 : ℕ → ℕ
  | 5 => 16368552935615723427499246369118850310708309321969257143155823943230406775405374902820452815069081519881660043078841061738725674567327132513036973113344
  | 6 => 37704869209287146641447853889580281290950142566556368141817270189071906201861590136034343577418868354580509633288331662797596243575723318828143875
  | 7 => 49947976805055920064820661609728414447217967167029446566593233756581616579196102478549257536712940329193743117015757474730410043002554665538682880
  | 8 => 13324921460913692220434517196712709216067251377891674286150096577520054053824589497696135415232055537410377534561279177182589408817363008018224391389184
  | _ => 0
private def pl6 : TinyPlan := ⟨rows6,flags6,6⟩

section
set_option maxHeartbeats 30000000 in
set_option maxRecDepth 12000 in
private theorem bH79307 : leafH pl6 5 keyH79307 = true := by decide +kernel
set_option maxHeartbeats 30000000 in
set_option maxRecDepth 12000 in
private theorem bH79306 : leafH pl6 5 keyH79306 = true := by decide +kernel
set_option maxHeartbeats 30000000 in
set_option maxRecDepth 12000 in
private theorem bH79305 : leafH pl6 5 keyH79305 = true := by decide +kernel
set_option maxHeartbeats 30000000 in
set_option maxRecDepth 12000 in
private theorem bH79304 : leafH pl6 5 keyH79304 = true := by decide +kernel
set_option maxHeartbeats 30000000 in
set_option maxRecDepth 12000 in
private theorem bH79308 : leafH pl6 5 keyH79308 = true := by decide +kernel
set_option maxHeartbeats 30000000 in
set_option maxRecDepth 12000 in
private theorem bH79340 : leafH pl6 5 keyH79340 = true := by decide +kernel
set_option maxHeartbeats 30000000 in
set_option maxRecDepth 12000 in
private theorem bH79360 : leafH pl6 5 keyH79360 = true := by decide +kernel
set_option maxHeartbeats 30000000 in
set_option maxRecDepth 12000 in
private theorem bH79533 : leafH pl6 5 keyH79533 = true := by decide +kernel
set_option maxHeartbeats 30000000 in
set_option maxRecDepth 12000 in
private theorem bH79573 : leafH pl6 5 keyH79573 = true := by decide +kernel
set_option maxHeartbeats 30000000 in
set_option maxRecDepth 12000 in
private theorem bH79615 : leafH pl6 5 keyH79615 = true := by decide +kernel
set_option maxHeartbeats 30000000 in
set_option maxRecDepth 12000 in
private theorem bH79698 : leafH pl6 5 keyH79698 = true := by decide +kernel
set_option maxHeartbeats 30000000 in
set_option maxRecDepth 12000 in
private theorem bH79742 : leafH pl6 5 keyH79742 = true := by decide +kernel
set_option maxHeartbeats 30000000 in
set_option maxRecDepth 12000 in
private theorem bH79872 : leafH pl6 5 keyH79872 = true := by decide +kernel
set_option maxHeartbeats 30000000 in
set_option maxRecDepth 12000 in
private theorem bH79873 : leafH pl6 5 keyH79873 = true := by decide +kernel
set_option maxHeartbeats 30000000 in
set_option maxRecDepth 12000 in
private theorem bH79874 : leafH pl6 5 keyH79874 = true := by decide +kernel
set_option maxHeartbeats 30000000 in
set_option maxRecDepth 12000 in
private theorem bH79901 : leafH pl6 5 keyH79901 = true := by decide +kernel
set_option maxHeartbeats 30000000 in
set_option maxRecDepth 12000 in
private theorem bH79917 : leafH pl6 5 keyH79917 = true := by decide +kernel
set_option maxHeartbeats 30000000 in
set_option maxRecDepth 12000 in
private theorem bH79960 : leafH pl6 5 keyH79960 = true := by decide +kernel
set_option maxHeartbeats 30000000 in
set_option maxRecDepth 12000 in
private theorem bH79961 : leafH pl6 5 keyH79961 = true := by decide +kernel
set_option maxHeartbeats 30000000 in
set_option maxRecDepth 12000 in
private theorem bH79989 : leafH pl6 5 keyH79989 = true := by decide +kernel
set_option maxHeartbeats 30000000 in
set_option maxRecDepth 12000 in
private theorem bH80104 : leafH pl6 5 keyH80104 = true := by decide +kernel
set_option maxHeartbeats 30000000 in
set_option maxRecDepth 12000 in
private theorem bH79741 : leafH pl6 6 keyH79741 = true := by decide +kernel
set_option maxHeartbeats 30000000 in
set_option maxRecDepth 12000 in
private theorem bH79916 : leafH pl6 6 keyH79916 = true := by decide +kernel
set_option maxHeartbeats 30000000 in
set_option maxRecDepth 12000 in
private theorem bH79697 : leafH pl6 6 keyH79697 = true := by decide +kernel
set_option maxHeartbeats 30000000 in
set_option maxRecDepth 12000 in
private theorem bH79871 : leafH pl6 6 keyH79871 = true := by decide +kernel
set_option maxHeartbeats 30000000 in
set_option maxRecDepth 12000 in
private theorem bH79959 : leafH pl6 6 keyH79959 = true := by decide +kernel
set_option maxHeartbeats 30000000 in
set_option maxRecDepth 12000 in
private theorem bH80084 : leafH pl6 6 keyH80084 = true := by decide +kernel
set_option maxHeartbeats 30000000 in
set_option maxRecDepth 12000 in
private theorem bH80005 : leafH pl6 6 keyH80005 = true := by decide +kernel
set_option maxHeartbeats 30000000 in
set_option maxRecDepth 12000 in
private theorem bH80045 : leafH pl6 6 keyH80045 = true := by decide +kernel
set_option maxHeartbeats 30000000 in
set_option maxRecDepth 12000 in
private theorem bH79658 : leafH pl6 6 keyH79658 = true := by decide +kernel
set_option maxHeartbeats 30000000 in
set_option maxRecDepth 12000 in
private theorem bH79786 : leafH pl6 6 keyH79786 = true := by decide +kernel
set_option maxHeartbeats 30000000 in
set_option maxRecDepth 12000 in
private theorem bH79830 : leafH pl6 6 keyH79830 = true := by decide +kernel
set_option maxHeartbeats 30000000 in
set_option maxRecDepth 12000 in
private theorem bH79302 : leafH pl6 6 keyH79302 = true := by decide +kernel
set_option maxHeartbeats 30000000 in
set_option maxRecDepth 12000 in
private theorem bH79311 : leafH pl6 6 keyH79311 = true := by decide +kernel
set_option maxHeartbeats 30000000 in
set_option maxRecDepth 12000 in
private theorem bH79572 : leafH pl6 6 keyH79572 = true := by decide +kernel
set_option maxHeartbeats 30000000 in
set_option maxRecDepth 12000 in
private theorem bH80155 : leafH pl6 6 keyH80155 = true := by decide +kernel
set_option maxHeartbeats 30000000 in
set_option maxRecDepth 12000 in
private theorem bH79614 : leafH pl6 6 keyH79614 = true := by decide +kernel
set_option maxHeartbeats 30000000 in
set_option maxRecDepth 12000 in
private theorem bH79339 : leafH pl6 6 keyH79339 = true := by decide +kernel
set_option maxHeartbeats 30000000 in
set_option maxRecDepth 12000 in
private theorem bH79531 : leafH pl6 6 keyH79531 = true := by decide +kernel
set_option maxHeartbeats 30000000 in
set_option maxRecDepth 12000 in
private theorem bH80122 : leafH pl6 6 keyH80122 = true := by decide +kernel
set_option maxHeartbeats 30000000 in
set_option maxRecDepth 12000 in
private theorem bH79500 : leafH pl6 6 keyH79500 = true := by decide +kernel
set_option maxHeartbeats 30000000 in
set_option maxRecDepth 12000 in
private theorem bH79379 : leafH pl6 6 keyH79379 = true := by decide +kernel
set_option maxHeartbeats 30000000 in
set_option maxRecDepth 12000 in
private theorem bH79359 : leafH pl6 6 keyH79359 = true := by decide +kernel
set_option maxHeartbeats 30000000 in
set_option maxRecDepth 12000 in
private theorem bH80236 : leafH pl6 6 keyH80236 = true := by decide +kernel
set_option maxHeartbeats 30000000 in
set_option maxRecDepth 12000 in
private theorem bH79467 : leafH pl6 6 keyH79467 = true := by decide +kernel
set_option maxHeartbeats 30000000 in
set_option maxRecDepth 12000 in
private theorem bH80186 : leafH pl6 6 keyH80186 = true := by decide +kernel
set_option maxHeartbeats 30000000 in
set_option maxRecDepth 12000 in
private theorem bH80211 : leafH pl6 6 keyH80211 = true := by decide +kernel
set_option maxHeartbeats 30000000 in
set_option maxRecDepth 12000 in
private theorem bH79326 : leafH pl6 6 keyH79326 = true := by decide +kernel
set_option maxHeartbeats 30000000 in
set_option maxRecDepth 12000 in
private theorem bH80262 : leafH pl6 6 keyH80262 = true := by decide +kernel
set_option maxHeartbeats 30000000 in
set_option maxRecDepth 12000 in
private theorem bH80297 : leafH pl6 6 keyH80297 = true := by decide +kernel
set_option maxHeartbeats 30000000 in
set_option maxRecDepth 12000 in
private theorem bH79408 : leafH pl6 6 keyH79408 = true := by decide +kernel
set_option maxHeartbeats 30000000 in
set_option maxRecDepth 12000 in
private theorem bH80320 : leafH pl6 6 keyH80320 = true := by decide +kernel
set_option maxHeartbeats 30000000 in
set_option maxRecDepth 12000 in
private theorem bH80281 : leafH pl6 6 keyH80281 = true := by decide +kernel
set_option maxHeartbeats 30000000 in
set_option maxRecDepth 12000 in
private theorem bH79438 : leafH pl6 6 keyH79438 = true := by decide +kernel
set_option maxHeartbeats 30000000 in
set_option maxRecDepth 12000 in
private theorem bH80369 : leafH pl6 6 keyH80369 = true := by decide +kernel
set_option maxHeartbeats 30000000 in
set_option maxRecDepth 12000 in
private theorem bH80340 : leafH pl6 6 keyH80340 = true := by decide +kernel
set_option maxHeartbeats 30000000 in
set_option maxRecDepth 12000 in
private theorem bH80388 : leafH pl6 6 keyH80388 = true := by decide +kernel
set_option maxHeartbeats 30000000 in
set_option maxRecDepth 12000 in
private theorem bH80408 : leafH pl6 6 keyH80408 = true := by decide +kernel
set_option maxHeartbeats 30000000 in
set_option maxRecDepth 12000 in
private theorem bH80423 : leafH pl6 6 keyH80423 = true := by decide +kernel
set_option maxHeartbeats 30000000 in
set_option maxRecDepth 12000 in
private theorem bH80355 : leafH pl6 6 keyH80355 = true := by decide +kernel
set_option maxHeartbeats 30000000 in
set_option maxRecDepth 12000 in
private theorem bH79301 : leafH pl6 6 keyH79301 = true := by decide +kernel
set_option maxHeartbeats 30000000 in
set_option maxRecDepth 12000 in
private theorem bH80439 : leafH pl6 6 keyH80439 = true := by decide +kernel
set_option maxHeartbeats 30000000 in
set_option maxRecDepth 12000 in
private theorem bH80459 : leafH pl6 6 keyH80459 = true := by decide +kernel
set_option maxHeartbeats 30000000 in
set_option maxRecDepth 12000 in
private theorem bH80471 : leafH pl6 6 keyH80471 = true := by decide +kernel
set_option maxHeartbeats 30000000 in
set_option maxRecDepth 12000 in
private theorem bH80451 : leafH pl6 6 keyH80451 = true := by decide +kernel
set_option maxHeartbeats 30000000 in
set_option maxRecDepth 12000 in
private theorem bH80480 : leafH pl6 6 keyH80480 = true := by decide +kernel
set_option maxHeartbeats 30000000 in
set_option maxRecDepth 12000 in
private theorem bH80492 : leafH pl6 6 keyH80492 = true := by decide +kernel
set_option maxHeartbeats 30000000 in
set_option maxRecDepth 12000 in
private theorem bH80506 : leafH pl6 6 keyH80506 = true := by decide +kernel
set_option maxHeartbeats 30000000 in
set_option maxRecDepth 12000 in
private theorem bH80501 : leafH pl6 6 keyH80501 = true := by decide +kernel
set_option maxHeartbeats 30000000 in
set_option maxRecDepth 12000 in
private theorem bH80542 : leafH pl6 6 keyH80542 = true := by decide +kernel
set_option maxHeartbeats 30000000 in
set_option maxRecDepth 12000 in
private theorem bH79338 : leafH pl6 6 keyH79338 = true := by decide +kernel
set_option maxHeartbeats 30000000 in
set_option maxRecDepth 12000 in
private theorem bH79377 : leafH pl6 6 keyH79377 = true := by decide +kernel
set_option maxHeartbeats 30000000 in
set_option maxRecDepth 12000 in
private theorem bH79358 : leafH pl6 6 keyH79358 = true := by decide +kernel
set_option maxHeartbeats 30000000 in
set_option maxRecDepth 12000 in
private theorem bH79378 : leafH pl6 6 keyH79378 = true := by decide +kernel
set_option maxHeartbeats 30000000 in
set_option maxRecDepth 12000 in
private theorem bH79405 : leafH pl6 6 keyH79405 = true := by decide +kernel
set_option maxHeartbeats 30000000 in
set_option maxRecDepth 12000 in
private theorem bH79337 : leafH pl6 6 keyH79337 = true := by decide +kernel
set_option maxHeartbeats 30000000 in
set_option maxRecDepth 12000 in
private theorem bH79406 : leafH pl6 6 keyH79406 = true := by decide +kernel
set_option maxHeartbeats 30000000 in
set_option maxRecDepth 12000 in
private theorem bH80489 : leafH pl6 6 keyH80489 = true := by decide +kernel
set_option maxHeartbeats 30000000 in
set_option maxRecDepth 12000 in
private theorem bH79407 : leafH pl6 6 keyH79407 = true := by decide +kernel
set_option maxHeartbeats 30000000 in
set_option maxRecDepth 12000 in
private theorem bH80516 : leafH pl6 6 keyH80516 = true := by decide +kernel
set_option maxHeartbeats 30000000 in
set_option maxRecDepth 12000 in
private theorem bH80525 : leafH pl6 6 keyH80525 = true := by decide +kernel
set_option maxHeartbeats 30000000 in
set_option maxRecDepth 12000 in
private theorem bH79325 : leafH pl6 6 keyH79325 = true := by decide +kernel
set_option maxHeartbeats 30000000 in
set_option maxRecDepth 12000 in
private theorem bH80520 : leafH pl6 6 keyH80520 = true := by decide +kernel
set_option maxHeartbeats 30000000 in
set_option maxRecDepth 12000 in
private theorem bH79497 : leafH pl6 6 keyH79497 = true := by decide +kernel
set_option maxHeartbeats 30000000 in
set_option maxRecDepth 12000 in
private theorem bH79498 : leafH pl6 6 keyH79498 = true := by decide +kernel
set_option maxHeartbeats 30000000 in
set_option maxRecDepth 12000 in
private theorem bH80537 : leafH pl6 6 keyH80537 = true := by decide +kernel
set_option maxHeartbeats 30000000 in
set_option maxRecDepth 12000 in
private theorem bH79499 : leafH pl6 6 keyH79499 = true := by decide +kernel
set_option maxHeartbeats 30000000 in
set_option maxRecDepth 12000 in
private theorem bH79528 : leafH pl6 6 keyH79528 = true := by decide +kernel
set_option maxHeartbeats 30000000 in
set_option maxRecDepth 12000 in
private theorem bH80585 : leafH pl6 6 keyH80585 = true := by decide +kernel
set_option maxHeartbeats 30000000 in
set_option maxRecDepth 12000 in
private theorem bH80635 : leafH pl6 6 keyH80635 = true := by decide +kernel
set_option maxHeartbeats 30000000 in
set_option maxRecDepth 12000 in
private theorem bH80612 : leafH pl6 6 keyH80612 = true := by decide +kernel
set_option maxHeartbeats 30000000 in
set_option maxRecDepth 12000 in
private theorem bH80583 : leafH pl6 6 keyH80583 = true := by decide +kernel
set_option maxHeartbeats 30000000 in
set_option maxRecDepth 12000 in
private theorem bH80807 : leafH pl6 6 keyH80807 = true := by decide +kernel
set_option maxHeartbeats 30000000 in
set_option maxRecDepth 12000 in
private theorem bH81046 : leafH pl6 7 keyH81046 = true := by decide +kernel
set_option maxHeartbeats 30000000 in
set_option maxRecDepth 12000 in
private theorem bH79300 : leafH pl6 7 keyH79300 = true := by decide +kernel
set_option maxHeartbeats 30000000 in
set_option maxRecDepth 12000 in
private theorem bH80582 : leafH pl6 7 keyH80582 = true := by decide +kernel
set_option maxHeartbeats 30000000 in
set_option maxRecDepth 12000 in
private theorem bH80806 : leafH pl6 7 keyH80806 = true := by decide +kernel
set_option maxHeartbeats 30000000 in
set_option maxRecDepth 12000 in
private theorem bH81323 : leafH pl6 7 keyH81323 = true := by decide +kernel
set_option maxHeartbeats 30000000 in
set_option maxRecDepth 12000 in
private theorem bH79299 : leafH pl6 8 keyH79299 = true := by decide +kernel
set_option maxHeartbeats 30000000 in
set_option maxRecDepth 12000 in
private theorem bH81679 : leafH pl6 7 keyH81679 = true := by decide +kernel
set_option maxHeartbeats 30000000 in
set_option maxRecDepth 12000 in
private theorem bH81604 : leafH pl6 7 keyH81604 = true := by decide +kernel
set_option maxHeartbeats 30000000 in
set_option maxRecDepth 12000 in
private theorem bH81603 : leafH pl6 8 keyH81603 = true := by decide +kernel
set_option maxHeartbeats 30000000 in
set_option maxRecDepth 12000 in
private theorem bH81949 : leafH pl6 8 keyH81949 = true := by decide +kernel
set_option maxHeartbeats 30000000 in
set_option maxRecDepth 12000 in
private theorem bH82041 : leafH pl6 8 keyH82041 = true := by decide +kernel
set_option maxHeartbeats 30000000 in
set_option maxRecDepth 12000 in
private theorem bH82062 : leafH pl6 8 keyH82062 = true := by decide +kernel
set_option maxHeartbeats 30000000 in
set_option maxRecDepth 12000 in
private theorem bH82126 : leafH pl6 6 keyH82126 = true := by decide +kernel
set_option maxHeartbeats 30000000 in
set_option maxRecDepth 12000 in
private theorem bH82125 : leafH pl6 7 keyH82125 = true := by decide +kernel
set_option maxHeartbeats 30000000 in
set_option maxRecDepth 12000 in
private theorem bH82364 : leafH pl6 7 keyH82364 = true := by decide +kernel
set_option maxHeartbeats 30000000 in
set_option maxRecDepth 12000 in
private theorem bH82071 : leafH pl6 7 keyH82071 = true := by decide +kernel
set_option maxHeartbeats 30000000 in
set_option maxRecDepth 12000 in
private theorem bH82282 : leafH pl6 7 keyH82282 = true := by decide +kernel
set_option maxHeartbeats 30000000 in
set_option maxRecDepth 12000 in
private theorem bH82070 : leafH pl6 8 keyH82070 = true := by decide +kernel
set_option maxHeartbeats 30000000 in
set_option maxRecDepth 12000 in
private theorem bH82773 : leafH pl6 7 keyH82773 = true := by decide +kernel
set_option maxHeartbeats 30000000 in
set_option maxRecDepth 12000 in
private theorem bH82715 : leafH pl6 7 keyH82715 = true := by decide +kernel
set_option maxHeartbeats 30000000 in
set_option maxRecDepth 12000 in
private theorem bH82714 : leafH pl6 8 keyH82714 = true := by decide +kernel
set_option maxHeartbeats 30000000 in
set_option maxRecDepth 12000 in
private theorem bH83020 : leafH pl6 8 keyH83020 = true := by decide +kernel
set_option maxHeartbeats 30000000 in
set_option maxRecDepth 12000 in
private theorem bH83076 : leafH pl6 8 keyH83076 = true := by decide +kernel
set_option maxHeartbeats 30000000 in
set_option maxRecDepth 12000 in
private theorem bH83087 : leafH pl6 8 keyH83087 = true := by decide +kernel
set_option maxHeartbeats 30000000 in
set_option maxRecDepth 12000 in
private theorem bH83124 : leafH pl6 7 keyH83124 = true := by decide +kernel
set_option maxHeartbeats 30000000 in
set_option maxRecDepth 12000 in
private theorem bH83191 : leafH pl6 7 keyH83191 = true := by decide +kernel
set_option maxHeartbeats 30000000 in
set_option maxRecDepth 12000 in
private theorem bH83094 : leafH pl6 8 keyH83094 = true := by decide +kernel
set_option maxHeartbeats 30000000 in
set_option maxRecDepth 12000 in
private theorem bH83441 : leafH pl6 8 keyH83441 = true := by decide +kernel
set_option maxHeartbeats 30000000 in
set_option maxRecDepth 12000 in
private theorem bH83607 : leafH pl6 8 keyH83607 = true := by decide +kernel
set_option maxHeartbeats 30000000 in
set_option maxRecDepth 12000 in
private theorem bH83652 : leafH pl6 8 keyH83652 = true := by decide +kernel
set_option maxHeartbeats 30000000 in
set_option maxRecDepth 12000 in
private theorem bH83663 : leafH pl6 8 keyH83663 = true := by decide +kernel
set_option maxHeartbeats 30000000 in
set_option maxRecDepth 12000 in
private theorem bH83829 : leafH pl6 8 keyH83829 = true := by decide +kernel
set_option maxHeartbeats 30000000 in
set_option maxRecDepth 12000 in
private theorem bH83882 : leafH pl6 8 keyH83882 = true := by decide +kernel
set_option maxHeartbeats 30000000 in
set_option maxRecDepth 12000 in
private theorem bH83897 : leafH pl6 8 keyH83897 = true := by decide +kernel
set_option maxHeartbeats 30000000 in
set_option maxRecDepth 12000 in
private theorem bH83987 : leafH pl6 8 keyH83987 = true := by decide +kernel
set_option maxHeartbeats 30000000 in
set_option maxRecDepth 12000 in
private theorem bH84020 : leafH pl6 8 keyH84020 = true := by decide +kernel
set_option maxHeartbeats 30000000 in
set_option maxRecDepth 12000 in
private theorem bH84029 : leafH pl6 8 keyH84029 = true := by decide +kernel
set_option maxHeartbeats 30000000 in
set_option maxRecDepth 12000 in
private theorem bH84085 : leafH pl6 8 keyH84085 = true := by decide +kernel
set_option maxHeartbeats 30000000 in
set_option maxRecDepth 12000 in
private theorem bH84110 : leafH pl6 8 keyH84110 = true := by decide +kernel
set_option maxHeartbeats 30000000 in
set_option maxRecDepth 12000 in
private theorem bH84118 : leafH pl6 8 keyH84118 = true := by decide +kernel
set_option maxHeartbeats 30000000 in
set_option maxRecDepth 12000 in
private theorem bH84146 : leafH pl6 8 keyH84146 = true := by decide +kernel
set_option maxHeartbeats 30000000 in
set_option maxRecDepth 12000 in
private theorem bH84155 : leafH pl6 8 keyH84155 = true := by decide +kernel
set_option maxHeartbeats 30000000 in
set_option maxRecDepth 12000 in
private theorem bH84174 : leafH pl6 8 keyH84174 = true := by decide +kernel
set_option maxHeartbeats 30000000 in
set_option maxRecDepth 12000 in
private theorem bH84182 : leafH pl6 8 keyH84182 = true := by decide +kernel
set_option maxHeartbeats 30000000 in
set_option maxRecDepth 12000 in
private theorem bH84197 : leafH pl6 8 keyH84197 = true := by decide +kernel
set_option maxHeartbeats 30000000 in
set_option maxRecDepth 12000 in
private theorem layer60 : (rows6 0).all (leafH pl6 0) = true := rfl
set_option maxHeartbeats 30000000 in
set_option maxRecDepth 12000 in
private theorem layer61 : (rows6 1).all (leafH pl6 1) = true := rfl
set_option maxHeartbeats 30000000 in
set_option maxRecDepth 12000 in
private theorem layer62 : (rows6 2).all (leafH pl6 2) = true := rfl
set_option maxHeartbeats 30000000 in
set_option maxRecDepth 12000 in
private theorem layer63 : (rows6 3).all (leafH pl6 3) = true := rfl
set_option maxHeartbeats 30000000 in
set_option maxRecDepth 12000 in
private theorem layer64 : (rows6 4).all (leafH pl6 4) = true := rfl
set_option maxHeartbeats 30000000 in
set_option maxRecDepth 12000 in
private theorem layer65 : (rows6 5).all (leafH pl6 5) = true := by
  simp only [rows6,List.all_cons,List.all_nil,Bool.true_and, bH79307, bH79306, bH79305, bH79304, bH79308, bH79340, bH79360, bH79533, bH79573, bH79615, bH79698, bH79742, bH79872, bH79873, bH79874, bH79901, bH79917, bH79960, bH79961, bH79989, bH80104]
set_option maxHeartbeats 30000000 in
set_option maxRecDepth 12000 in
private theorem layer66 : (rows6 6).all (leafH pl6 6) = true := by
  simp only [rows6,List.all_cons,List.all_nil,Bool.true_and, bH79741, bH79916, bH79697, bH79871, bH79959, bH80084, bH80005, bH80045, bH79658, bH79786, bH79830, bH79302, bH79311, bH79572, bH80155, bH79614, bH79339, bH79531, bH80122, bH79500, bH79379, bH79359, bH80236, bH79467, bH80186, bH80211, bH79326, bH80262, bH80297, bH79408, bH80320, bH80281, bH79438, bH80369, bH80340, bH80388, bH80408, bH80423, bH80355, bH79301, bH80439, bH80459, bH80471, bH80451, bH80480, bH80492, bH80506, bH80501, bH80542, bH79338, bH79377, bH79358, bH79378, bH79405, bH79337, bH79406, bH80489, bH79407, bH80516, bH80525, bH79325, bH80520, bH79497, bH79498, bH80537, bH79499, bH79528, bH80585, bH80635, bH80612, bH80583, bH80807, bH82126]
set_option maxHeartbeats 30000000 in
set_option maxRecDepth 12000 in
private theorem layer67 : (rows6 7).all (leafH pl6 7) = true := by
  simp only [rows6,List.all_cons,List.all_nil,Bool.true_and, bH81046, bH79300, bH80582, bH80806, bH81323, bH81679, bH81604, bH82125, bH82364, bH82071, bH82282, bH82773, bH82715, bH83124, bH83191]
set_option maxHeartbeats 30000000 in
set_option maxRecDepth 12000 in
private theorem layer68 : (rows6 8).all (leafH pl6 8) = true := by
  simp only [rows6,List.all_cons,List.all_nil,Bool.true_and, bH79299, bH81603, bH81949, bH82041, bH82062, bH82070, bH82714, bH83020, bH83076, bH83087, bH83094, bH83441, bH83607, bH83652, bH83663, bH83829, bH83882, bH83897, bH83987, bH84020, bH84029, bH84085, bH84110, bH84118, bH84146, bH84155, bH84174, bH84182, bH84197]
set_option maxHeartbeats 30000000 in
set_option maxRecDepth 12000 in
private theorem cert6 : completeH pl6 := by
  intro k hk
  interval_cases k
  · exact layer60
  · exact layer61
  · exact layer62
  · exact layer63
  · exact layer64
  · exact layer65
  · exact layer66
  · exact layer67
  · exact layer68
set_option maxHeartbeats 30000000 in
set_option maxRecDepth 12000 in
private theorem top6 : (List.range' 4 41 : List ℕ).all (fun e => (List.range' 1 30 : List ℕ).all (trunkH pl6 e)) = true := by decide +kernel
set_option maxHeartbeats 30000000 in
set_option maxRecDepth 12000 in
theorem tiny6 : Tiny (fun n => 81 ∣ n) := by
  refine tiny_of_group ?_ cert6 top6
  intro n e f he te hf tf E2 E4 F2 F3 hs
  refine ⟨(fun hm => False.elim ((by decide : ¬(6:ℕ)=1) hm)),(fun hm => False.elim ((by decide : ¬(6:ℕ)=2) hm)),?_⟩
  have a := E4.mp hs
  exact ⟨List.mem_range'.mpr ⟨e-4,by omega,by omega⟩,List.mem_range'.mpr ⟨f-1,by omega,by omega⟩⟩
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


end DenseH1

theorem OMA.solution : OMA.R_Erdos470_erdos_470_variants_odd_weird_10_pow_21_R1_H1_R3_H2_R1.H4 := by
  intro n cap odd ab prim fifteen seven cases _E small
  apply DenseH1.tiny_repackage ab small
  rcases cases with h|h
  · exact DenseH1.tiny4 n cap odd fifteen seven ab prim small h
  · exact DenseH1.tiny6 n cap odd fifteen seven ab prim small h
