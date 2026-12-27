import OMAReductions.R_Erdos470_erdos_470_variants_odd_weird_10_pow_21_R1_H1_R3_H2_R1

/-!
Short subset sums for odd primitive abundant multiples of 15 with
no factor 7 below 10^21. This case covers the range where one factor of 3 and two of 5, or two or three factors of 3.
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
private def keyH42551 : TinyKey := (1, 14392950, 14315056, 61, 904625697166532776746648320380374280103671755200316906558262375061821324155)
private def keyH42585 : TinyKey := (1, 15808650, 15700384, 67, 904625697166532776746648320380374280103671755200316906558262375061821324155)
private def keyH42622 : TinyKey := (1, 17224350, 17085712, 73, 904625697166532776746648320380374280103671755200316906558262375061821324155)
private def keyH42686 : TinyKey := (1, 22887150, 22627024, 97, 904625697166532776746648320380374280103671755200316906558262375061821324155)
private def keyH42545 : TinyKey := (1, 235950, 230888, 13, 904625697166532776746648320380374280103671755200316906558262375061821324155)
private def keyH42837 : TinyKey := (1, 5245350, 5063044, 17, 904625697166532776746648320380374280103671755200316906558262375061821315963)
private def keyH43371 : TinyKey := (1, 191944500150, 191939715072, 4127, 904625697166532776746648320380374280103671755200316906558262375061821318011)
private def keyH43372 : TinyKey := (1, 194269972650, 194264566272, 4177, 904625697166532776746648320380374280103671755200316906558262375061821318011)
private def keyH43370 : TinyKey := (1, 183572799150, 183570250752, 3947, 904625697166532776746648320380374280103671755200316906558262375061821318011)
private def keyH43373 : TinyKey := (1, 197339596350, 197333369856, 4243, 904625697166532776746648320380374280103671755200316906558262375061821318011)
private def keyH43374 : TinyKey := (1, 199851106650, 199844209152, 4297, 904625697166532776746648320380374280103671755200316906558262375061821318011)
private def keyH43397 : TinyKey := (1, 21491178150, 21490624512, 397, 904625697166532776746648320380374280103671755200316906558262375061821318011)
private def keyH43398 : TinyKey := (1, 21707713950, 21706610688, 401, 904625697166532776746648320380374280103671755200316906558262375061821318011)
private def keyH43407 : TinyKey := (1, 26579769450, 26566299648, 491, 904625697166532776746648320380374280103671755200316906558262375061821318011)
private def keyH43406 : TinyKey := (1, 26363233650, 26350313472, 487, 904625697166532776746648320380374280103671755200316906558262375061821318011)
private def keyH43408 : TinyKey := (1, 27229376850, 27214258176, 503, 904625697166532776746648320380374280103671755200316906558262375061821318011)
private def keyH43411 : TinyKey := (1, 29286466950, 29266126848, 541, 904625697166532776746648320380374280103671755200316906558262375061821318011)
private def keyH43409 : TinyKey := (1, 28203787950, 28186195968, 521, 904625697166532776746648320380374280103671755200316906558262375061821318011)
private def keyH43412 : TinyKey := (1, 29611270650, 29590106112, 547, 904625697166532776746648320380374280103671755200316906558262375061821318011)
private def keyH43410 : TinyKey := (1, 28312055850, 28294189056, 523, 904625697166532776746648320380374280103671755200316906558262375061821318011)
private def keyH43413 : TinyKey := (1, 30152610150, 30130071552, 557, 904625697166532776746648320380374280103671755200316906558262375061821318011)
private def keyH43414 : TinyKey := (1, 30477413850, 30454050816, 563, 904625697166532776746648320380374280103671755200316906558262375061821318011)
private def keyH43415 : TinyKey := (1, 31776628650, 31749967872, 587, 904625697166532776746648320380374280103671755200316906558262375061821318011)
private def keyH43416 : TinyKey := (1, 32101432350, 32073947136, 593, 904625697166532776746648320380374280103671755200316906558262375061821318011)
private def keyH43417 : TinyKey := (1, 32534503950, 32505919488, 601, 904625697166532776746648320380374280103671755200316906558262375061821318011)
private def keyH43418 : TinyKey := (1, 32859307650, 32829898752, 607, 904625697166532776746648320380374280103671755200316906558262375061821318011)
private def keyH43405 : TinyKey := (1, 25064018850, 25054396416, 463, 904625697166532776746648320380374280103671755200316906558262375061821318011)
private def keyH43420 : TinyKey := (1, 33400647150, 33369864192, 617, 904625697166532776746648320380374280103671755200316906558262375061821318011)
private def keyH43419 : TinyKey := (1, 33184111350, 33153878016, 613, 904625697166532776746648320380374280103671755200316906558262375061821318011)
private def keyH43404 : TinyKey := (1, 24955750950, 24946403328, 461, 904625697166532776746648320380374280103671755200316906558262375061821318011)
private def keyH43421 : TinyKey := (1, 34158522450, 34125815808, 631, 904625697166532776746648320380374280103671755200316906558262375061821318011)
private def keyH43422 : TinyKey := (1, 34699861950, 34665781248, 641, 904625697166532776746648320380374280103671755200316906558262375061821318011)
private def keyH43423 : TinyKey := (1, 35024665650, 34989760512, 647, 904625697166532776746648320380374280103671755200316906558262375061821318011)
private def keyH43424 : TinyKey := (1, 35349469350, 35313739776, 653, 904625697166532776746648320380374280103671755200316906558262375061821318011)
private def keyH43425 : TinyKey := (1, 35782540950, 35745712128, 661, 904625697166532776746648320380374280103671755200316906558262375061821318011)
private def keyH43426 : TinyKey := (1, 36432148350, 36393670656, 673, 904625697166532776746648320380374280103671755200316906558262375061821318011)
private def keyH43427 : TinyKey := (1, 36648684150, 36609656832, 677, 904625697166532776746648320380374280103671755200316906558262375061821318011)
private def keyH43403 : TinyKey := (1, 24739215150, 24730417152, 457, 904625697166532776746648320380374280103671755200316906558262375061821318011)
private def keyH43428 : TinyKey := (1, 36973487850, 36933636096, 683, 904625697166532776746648320380374280103671755200316906558262375061821318011)
private def keyH43429 : TinyKey := (1, 37406559450, 37365608448, 691, 904625697166532776746648320380374280103671755200316906558262375061821318011)
private def keyH43430 : TinyKey := (1, 39680185350, 39633463296, 733, 904625697166532776746648320380374280103671755200316906558262375061821318011)
private def keyH43431 : TinyKey := (1, 40221524850, 40173428736, 743, 904625697166532776746648320380374280103671755200316906558262375061821318011)
private def keyH43506 : TinyKey := (1, 19313620950, 19312763904, 347, 904625697166532776746648320380374280103671755200316906558262375061821318011)
private def keyH43511 : TinyKey := (1, 23432375850, 23419501056, 421, 904625697166532776746648320380374280103671755200316906558262375061821318011)
private def keyH43512 : TinyKey := (1, 23988964350, 23974465536, 431, 904625697166532776746648320380374280103671755200316906558262375061821318011)
private def keyH43514 : TinyKey := (1, 24656870550, 24640422912, 443, 904625697166532776746648320380374280103671755200316906558262375061821318011)
private def keyH43513 : TinyKey := (1, 24100282050, 24085458432, 433, 904625697166532776746648320380374280103671755200316906558262375061821318011)
private def keyH43515 : TinyKey := (1, 25436094450, 25417373184, 457, 904625697166532776746648320380374280103671755200316906558262375061821318011)
private def keyH43510 : TinyKey := (1, 22319198850, 22309572096, 401, 904625697166532776746648320380374280103671755200316906558262375061821318011)
private def keyH43516 : TinyKey := (1, 25658729850, 25639358976, 461, 904625697166532776746648320380374280103671755200316906558262375061821318011)
private def keyH43517 : TinyKey := (1, 25770047550, 25750351872, 463, 904625697166532776746648320380374280103671755200316906558262375061821318011)
private def keyH43509 : TinyKey := (1, 22096563450, 22087586304, 397, 904625697166532776746648320380374280103671755200316906558262375061821318011)
private def keyH43518 : TinyKey := (1, 27105859950, 27082266624, 487, 904625697166532776746648320380374280103671755200316906558262375061821318011)
private def keyH43519 : TinyKey := (1, 27328495350, 27304252416, 491, 904625697166532776746648320380374280103671755200316906558262375061821318011)
private def keyH43520 : TinyKey := (1, 27996401550, 27970209792, 503, 904625697166532776746648320380374280103671755200316906558262375061821318011)
private def keyH43521 : TinyKey := (1, 28998260850, 28969145856, 521, 904625697166532776746648320380374280103671755200316906558262375061821318011)
private def keyH43522 : TinyKey := (1, 29109578550, 29080138752, 523, 904625697166532776746648320380374280103671755200316906558262375061821318011)
private def keyH43507 : TinyKey := (1, 19647574050, 19645742592, 353, 904625697166532776746648320380374280103671755200316906558262375061821318011)
private def keyH43523 : TinyKey := (1, 30111437850, 30079074816, 541, 904625697166532776746648320380374280103671755200316906558262375061821318011)
private def keyH43524 : TinyKey := (1, 30445390950, 30412053504, 547, 904625697166532776746648320380374280103671755200316906558262375061821318011)
private def keyH43508 : TinyKey := (1, 21317339550, 21310636032, 383, 904625697166532776746648320380374280103671755200316906558262375061821318011)
private def keyH43525 : TinyKey := (1, 31001979450, 30967017984, 557, 904625697166532776746648320380374280103671755200316906558262375061821318011)
private def keyH43505 : TinyKey := (1, 55658850, 55496448, 73, 904625697166532776746648320380374280103671755200316906558262375061821318011)
private def keyH43396 : TinyKey := (1, 54133950, 53996544, 71, 904625697166532776746648320380374280103671755200316906558262375061821318011)
private def keyH43602 : TinyKey := (1, 63283350, 62995968, 83, 904625697166532776746648320380374280103671755200316906558262375061821318011)
private def keyH43368 : TinyKey := (1, 46509450, 46497024, 61, 904625697166532776746648320380374280103671755200316906558262375061821318011)
private def keyH43668 : TinyKey := (1, 73957650, 73495296, 97, 904625697166532776746648320380374280103671755200316906558262375061821318011)
private def keyH43720 : TinyKey := (1, 81582150, 80994816, 107, 904625697166532776746648320380374280103671755200316906558262375061821318011)
private def keyH43764 : TinyKey := (1, 86156850, 85494528, 113, 904625697166532776746648320380374280103671755200316906558262375061821318011)
private def keyH43804 : TinyKey := (1, 96831150, 95993856, 127, 904625697166532776746648320380374280103671755200316906558262375061821318011)
private def keyH43841 : TinyKey := (1, 99880950, 98993664, 131, 904625697166532776746648320380374280103671755200316906558262375061821318011)
private def keyH43877 : TinyKey := (1, 115129950, 113992704, 151, 904625697166532776746648320380374280103671755200316906558262375061821318011)
private def keyH43910 : TinyKey := (1, 119704650, 118492416, 157, 904625697166532776746648320380374280103671755200316906558262375061821318011)
private def keyH43940 : TinyKey := (1, 124279350, 122992128, 163, 904625697166532776746648320380374280103671755200316906558262375061821318011)
private def keyH43970 : TinyKey := (1, 127329150, 125991936, 167, 904625697166532776746648320380374280103671755200316906558262375061821318011)
private def keyH43999 : TinyKey := (1, 131903850, 130491648, 173, 904625697166532776746648320380374280103671755200316906558262375061821318011)
private def keyH44337 : TinyKey := (1, 50288550, 49871808, 41, 904625697166532776746648320380374280103671755200316906558262375061687100283)
private def keyH44383 : TinyKey := (1, 52741650, 52246656, 43, 904625697166532776746648320380374280103671755200316906558262375061687100283)
private def keyH44428 : TinyKey := (1, 57647850, 56996352, 47, 904625697166532776746648320380374280103671755200316906558262375061687100283)
private def keyH44467 : TinyKey := (1, 65007150, 64120896, 53, 904625697166532776746648320380374280103671755200316906558262375061687100283)
private def keyH44728 : TinyKey := (1, 58443450, 57746304, 43, 904625697166532776746648320380374280103671755200316906558262375061687100283)
private def keyH44768 : TinyKey := (1, 63880050, 62995968, 47, 904625697166532776746648320380374280103671755200316906558262375061687100283)
private def keyH43367 : TinyKey := (1, 762450, 749952, 23, 904625697166532776746648320380374280103671755200316906558262375061821318011)
private def keyH45040 : TinyKey := (1, 1425450, 1374912, 43, 904625697166532776746648320380374280103671755200316906558262375061687100283)
private def keyH44727 : TinyKey := (1, 1359150, 1312416, 41, 904625697166532776746648320380374280103671755200316906558262375061687100283)
private def keyH44336 : TinyKey := (1, 1226550, 1187424, 37, 904625697166532776746648320380374280103671755200316906558262375061687100283)
private def keyH43307 : TinyKey := (1, 11967150, 11905488, 19, 904625697166532776746648320380374280103671755200316906558262375061821318011)
private def keyH45298 : TinyKey := (1, 1558050, 1499904, 47, 904625697166532776746648320380374280103671755200316906558262375061687100283)
private def keyH44284 : TinyKey := (1, 17536350, 17280144, 23, 904625697166532776746648320380374280103671755200316906558262375061821318011)
private def keyH45482 : TinyKey := (1, 1756950, 1687392, 53, 904625697166532776746648320380374280103671755200316906558262375061687100283)
private def keyH44689 : TinyKey := (1, 45382350, 43965936, 37, 904625697166532776746648320380374280103671755200316906558262375061687100283)
private def keyH46021 : TinyKey := (1, 980013450, 972104448, 47, 904625697166532776746648320380374280103671755200316906558262375061687100283)
private def keyH46005 : TinyKey := (1, 20851350, 20252176, 37, 904625697166532776746648320380374280103671755200316906558262375061687100283)
private def keyH46138 : TinyKey := (1, 23105550, 22383984, 41, 904625697166532776746648320380374280103671755200316906558262375061687100283)
private def keyH46246 : TinyKey := (1, 24232650, 23449888, 43, 904625697166532776746648320380374280103671755200316906558262375061687100283)
private def keyH45924 : TinyKey := (1, 12961650, 12790848, 23, 904625697166532776746648320380374280103671755200316906558262375061821318011)
private def keyH45870 : TinyKey := (1, 10707450, 10659040, 19, 904625697166532776746648320380374280103671755200316906558262375061821318011)
private def keyH46351 : TinyKey := (1, 26486850, 25581696, 47, 904625697166532776746648320380374280103671755200316906558262375061687100283)
private def keyH45902 : TinyKey := (1, 203441550, 203054712, 19, 904625697166532776746648320380374280103671755200316906558262375061821318011)
private def keyH46846 : TinyKey := (1, 28861950, 27779472, 41, 904625697166532776746648320380374280103671755200316906558262375061821318011)
private def keyH46745 : TinyKey := (1, 16190850, 15873984, 23, 904625697166532776746648320380374280103671755200316906558262375061821318011)
private def keyH46949 : TinyKey := (1, 30269850, 29102304, 43, 904625697166532776746648320380374280103671755200316906558262375061821318011)
private def keyH47232 : TinyKey := (1, 1659450, 1583232, 37, 904625697166532776746648320380374280103671755200316906558262375027461579643)
private def keyH47462 : TinyKey := (1, 1838850, 1749888, 41, 904625697166532776746648320380374280103671755200316906558262375027461579643)
private def keyH47661 : TinyKey := (1, 1928550, 1833216, 43, 904625697166532776746648320380374280103671755200316906558261249127554737019)
private def keyH47813 : TinyKey := (1, 2107950, 1999872, 47, 904625697166532776746648320380374280103671755200316906558262375027461579643)
private def keyH48235 : TinyKey := (1, 38167350, 36480304, 37, 904625697166532776746648320380374280103671755200316906558262375027461579643)
private def keyH43306 : TinyKey := (1, 33150, 31248, 17, 904625697166532776746648320380374280103671755200316906558262375061687100283)
private def keyH47230 : TinyKey := (1, 44850, 41664, 23, 904625697166532776746648320380374280103671755200316906558261249127554737019)
private def keyH45869 : TinyKey := (1, 563550, 532952, 17, 904625697166532776746648320380374280103671755200316906558262375061687100283)
private def keyH46744 : TinyKey := (1, 703950, 661416, 19, 904625697166532776746648320380374280103671755200316906558262375061821318011)
private def keyH48234 : TinyKey := (1, 1031550, 960008, 23, 904625697166532776746648320380374280103671755200316906558261249127554737019)
private def keyH48594 : TinyKey := (1, 72150, 65968, 37, 904625697166532776746648320380374280103671755200316906558262375027327361915)
private def keyH46606 : TinyKey := (1, 37050, 34720, 19, 904625697166532776746648320380374280103671755200316906558262375061821318011)
private def keyH48957 : TinyKey := (1, 79950, 72912, 41, 904625697166532776746648320380374280103671755200316906558260123227513676667)
private def keyH49227 : TinyKey := (1, 83850, 76384, 43, 904625697166532776746648320380374280103671755200316906558261249127420519291)
private def keyH49702 : TinyKey := (1, 685641450, 682938432, 43, 904625697166532776746648320380374280103671755200316906558262375061687100283)
private def keyH49836 : TinyKey := (1, 17668950, 17155152, 41, 904625697166532776746648320380374280103671755200316906558262375061687100283)
private def keyH49697 : TinyKey := (1, 15945150, 15521328, 37, 904625697166532776746648320380374280103671755200316906558262375061687100283)
private def keyH49598 : TinyKey := (1, 9911850, 9802944, 23, 904625697166532776746648320380374280103671755200316906558262375061821318011)
private def keyH49962 : TinyKey := (1, 18530850, 17972064, 43, 904625697166532776746648320380374280103671755200316906558262375061687100283)
private def keyH50081 : TinyKey := (1, 20254650, 19605888, 47, 904625697166532776746648320380374280103671755200316906558262375061687100283)
private def keyH50635 : TinyKey := (1, 21572850, 20695104, 37, 904625697166532776746648320380374280103671755200316906558262375027461579643)
private def keyH50760 : TinyKey := (1, 23905050, 22873536, 41, 904625697166532776746648320380374280103671755200316906558262375027461579643)
private def keyH49597 : TinyKey := (1, 430950, 408456, 17, 904625697166532776746648320380374280103671755200316906558262375061687100283)
private def keyH50326 : TinyKey := (1, 7326150, 6966444, 17, 904625697166532776746648320380374280103671755200316906558262375061687100283)
private def keyH50634 : TinyKey := (1, 583050, 544608, 23, 904625697166532776746648320380374280103671755200316906558261249127554737019)
private def keyH50508 : TinyKey := (1, 9151350, 8645652, 19, 904625697166532776746648320380374280103671755200316906558262375061821318011)
private def keyH51867 : TinyKey := (1, 21172650, 20409408, 23, 904625697166532776746648320380374280103671755200316906558262375061821293435)
private def keyH52283 : TinyKey := (1, 2170050, 2035584, 37, 904625697166532776746648320380374280103671755200316906558262375061821293435)
private def keyH52210 : TinyKey := (1, 58650, 53568, 23, 904625697166532776746648320380374280103671755200316906558262375061821293435)
private def keyH51866 : TinyKey := (1, 920550, 850392, 19, 904625697166532776746648320380374280103671755200316906558262375061821293435)
private def keyH52724 : TinyKey := (1, 1348950, 1234296, 23, 904625697166532776746648320380374280103671755200316906558262375061821293435)
private def keyH53471 : TinyKey := (1, 997050, 913632, 23, 904625697166532776746648320380374280103671755200316906558262375061821293435)
private def keyH49596 : TinyKey := (1, 25350, 22692, 13, 6150318686852819495279623225646848934645984590790328800459866761655739259)
private def keyH42544 : TinyKey := (1, 18150, 16492, 11, 23469828287196273261275774366891305570243556607125762025355535702907)
private def keyH53337 : TinyKey := (1, 43350, 38068, 17, 904183958427227477055043053000933709994625406549091692334635101678244692859)
private def keyH51865 : TinyKey := (1, 2550, 2232, 17, 904183958427227477055043053000933709994625406549091692334635101678244692859)
private def keyH43305 : TinyKey := (1, 1950, 1736, 13, 6150318686852819495279623225646848934645984590790328800459866761655739259)
private def keyH54140 : TinyKey := (1, 54150, 47244, 19, 870171987313631434836632883350941161612404706079847595215061865779286606715)
private def keyH51622 : TinyKey := (1, 4284150, 3836684, 13, 6150318686852819495279623225646848934645984590790328800459866761655739259)
private def keyH54631 : TinyKey := (1, 3450, 2976, 23, 848086591093624478198450304812880503353422003710948011774253667696057877371)
private def keyH54989 : TinyKey := (1, 79350, 68572, 23, 848086591093624478198450304812880503353422003710948011774253667696057877371)
private def keyH43229 : TinyKey := (1, 2196150, 1997020, 11, 23469828287196273261275774366891305570243556607125762025355535702907)
private def keyH54058 : TinyKey := (1, 2850, 2480, 19, 870171987313631434836632883350941161612404706079847595215061865779286606715)
private def keyH51799 : TinyKey := (1, 55693950, 49877016, 13, 6150318686852819495279623225646848934645984590790328800459866761655739259)
private def keyH42542 : TinyKey := (1, 150, 124, 7, 37011822587359290720126810858226287483)
private def rows3 : ℕ → List TinyKey
  | 3 => [keyH43371, keyH43372, keyH43370, keyH43373, keyH43374, keyH43397, keyH43398, keyH43407, keyH43406, keyH43408, keyH43411, keyH43409, keyH43412, keyH43410, keyH43413, keyH43414, keyH43415, keyH43416, keyH43417, keyH43418, keyH43405, keyH43420, keyH43419, keyH43404, keyH43421, keyH43422, keyH43423, keyH43424, keyH43425, keyH43426, keyH43427, keyH43403, keyH43428, keyH43429, keyH43430, keyH43431, keyH43506, keyH43511, keyH43512, keyH43514, keyH43513, keyH43515, keyH43510, keyH43516, keyH43517, keyH43509, keyH43518, keyH43519, keyH43520, keyH43521, keyH43522, keyH43507, keyH43523, keyH43524, keyH43508, keyH43525]
  | 4 => [keyH43505, keyH43396, keyH43602, keyH43368, keyH43668, keyH43720, keyH43764, keyH43804, keyH43841, keyH43877, keyH43910, keyH43940, keyH43970, keyH43999, keyH44337, keyH44383, keyH44428, keyH44467, keyH44728, keyH44768, keyH46021, keyH49702]
  | 5 => [keyH42551, keyH42585, keyH42622, keyH42686, keyH43367, keyH45040, keyH44727, keyH44336, keyH43307, keyH45298, keyH44284, keyH45482, keyH44689, keyH46005, keyH46138, keyH46246, keyH45924, keyH45870, keyH46351, keyH45902, keyH46846, keyH46745, keyH46949, keyH47232, keyH47462, keyH47661, keyH47813, keyH48235, keyH49836, keyH49697, keyH49598, keyH49962, keyH50081, keyH50635, keyH50760, keyH51867, keyH52283]
  | 6 => [keyH42545, keyH42837, keyH43306, keyH47230, keyH45869, keyH46744, keyH48234, keyH48594, keyH46606, keyH48957, keyH49227, keyH49597, keyH50326, keyH50634, keyH50508, keyH52210, keyH51866, keyH52724, keyH53471]
  | 7 => [keyH49596, keyH42544, keyH53337, keyH51865, keyH43305, keyH54140, keyH51622, keyH54631, keyH54989, keyH43229, keyH54058, keyH51799]
  | 8 => [keyH42542]
  | _ => []
private def flags3 : ℕ → ℕ
  | 3 => 119881430510134983553165266389632754119838086658120591950200116840494522903255745121008550044350974770538567014979754347361918703354671202134382346560
  | 4 => 1674636420777078276472485088698299316329269863167295479712892859438878733901088461244841037942307062046445913893440846622451719128060264704
  | 5 => 51147167435547798300791265641650750861250093032502099208603532719262695895029630535389846954721561715224341379025944050901490839586146990844853493778
  | 6 => 693167433859208190971534130275816934377721906154739459743293980109118044405822445171969739860707452803600384366608029400520720392
  | 7 => 93035356731500651512952708939900369943848156636917999807489540548863919168007507390338780403755758983110273301400676810790957457371824160
  | 8 => 1427247692705959881058285969449495136382746624
  | _ => 0
private def pl3 : TinyPlan := ⟨rows3,flags3,3⟩

section
set_option maxHeartbeats 30000000 in
set_option maxRecDepth 12000 in
private theorem bH42551 : leafH pl3 5 keyH42551 = true := by decide +kernel
set_option maxHeartbeats 30000000 in
set_option maxRecDepth 12000 in
private theorem bH42585 : leafH pl3 5 keyH42585 = true := by decide +kernel
set_option maxHeartbeats 30000000 in
set_option maxRecDepth 12000 in
private theorem bH42622 : leafH pl3 5 keyH42622 = true := by decide +kernel
set_option maxHeartbeats 30000000 in
set_option maxRecDepth 12000 in
private theorem bH42686 : leafH pl3 5 keyH42686 = true := by decide +kernel
set_option maxHeartbeats 30000000 in
set_option maxRecDepth 12000 in
private theorem bH42545 : leafH pl3 6 keyH42545 = true := by decide +kernel
set_option maxHeartbeats 30000000 in
set_option maxRecDepth 12000 in
private theorem bH42837 : leafH pl3 6 keyH42837 = true := by decide +kernel
set_option maxHeartbeats 30000000 in
set_option maxRecDepth 12000 in
private theorem bH43371 : leafH pl3 3 keyH43371 = true := by decide +kernel
set_option maxHeartbeats 30000000 in
set_option maxRecDepth 12000 in
private theorem bH43372 : leafH pl3 3 keyH43372 = true := by decide +kernel
set_option maxHeartbeats 30000000 in
set_option maxRecDepth 12000 in
private theorem bH43370 : leafH pl3 3 keyH43370 = true := by decide +kernel
set_option maxHeartbeats 30000000 in
set_option maxRecDepth 12000 in
private theorem bH43373 : leafH pl3 3 keyH43373 = true := by decide +kernel
set_option maxHeartbeats 30000000 in
set_option maxRecDepth 12000 in
private theorem bH43374 : leafH pl3 3 keyH43374 = true := by decide +kernel
set_option maxHeartbeats 30000000 in
set_option maxRecDepth 12000 in
private theorem bH43397 : leafH pl3 3 keyH43397 = true := by decide +kernel
set_option maxHeartbeats 30000000 in
set_option maxRecDepth 12000 in
private theorem bH43398 : leafH pl3 3 keyH43398 = true := by decide +kernel
set_option maxHeartbeats 30000000 in
set_option maxRecDepth 12000 in
private theorem bH43407 : leafH pl3 3 keyH43407 = true := by decide +kernel
set_option maxHeartbeats 30000000 in
set_option maxRecDepth 12000 in
private theorem bH43406 : leafH pl3 3 keyH43406 = true := by decide +kernel
set_option maxHeartbeats 30000000 in
set_option maxRecDepth 12000 in
private theorem bH43408 : leafH pl3 3 keyH43408 = true := by decide +kernel
set_option maxHeartbeats 30000000 in
set_option maxRecDepth 12000 in
private theorem bH43411 : leafH pl3 3 keyH43411 = true := by decide +kernel
set_option maxHeartbeats 30000000 in
set_option maxRecDepth 12000 in
private theorem bH43409 : leafH pl3 3 keyH43409 = true := by decide +kernel
set_option maxHeartbeats 30000000 in
set_option maxRecDepth 12000 in
private theorem bH43412 : leafH pl3 3 keyH43412 = true := by decide +kernel
set_option maxHeartbeats 30000000 in
set_option maxRecDepth 12000 in
private theorem bH43410 : leafH pl3 3 keyH43410 = true := by decide +kernel
set_option maxHeartbeats 30000000 in
set_option maxRecDepth 12000 in
private theorem bH43413 : leafH pl3 3 keyH43413 = true := by decide +kernel
set_option maxHeartbeats 30000000 in
set_option maxRecDepth 12000 in
private theorem bH43414 : leafH pl3 3 keyH43414 = true := by decide +kernel
set_option maxHeartbeats 30000000 in
set_option maxRecDepth 12000 in
private theorem bH43415 : leafH pl3 3 keyH43415 = true := by decide +kernel
set_option maxHeartbeats 30000000 in
set_option maxRecDepth 12000 in
private theorem bH43416 : leafH pl3 3 keyH43416 = true := by decide +kernel
set_option maxHeartbeats 30000000 in
set_option maxRecDepth 12000 in
private theorem bH43417 : leafH pl3 3 keyH43417 = true := by decide +kernel
set_option maxHeartbeats 30000000 in
set_option maxRecDepth 12000 in
private theorem bH43418 : leafH pl3 3 keyH43418 = true := by decide +kernel
set_option maxHeartbeats 30000000 in
set_option maxRecDepth 12000 in
private theorem bH43405 : leafH pl3 3 keyH43405 = true := by decide +kernel
set_option maxHeartbeats 30000000 in
set_option maxRecDepth 12000 in
private theorem bH43420 : leafH pl3 3 keyH43420 = true := by decide +kernel
set_option maxHeartbeats 30000000 in
set_option maxRecDepth 12000 in
private theorem bH43419 : leafH pl3 3 keyH43419 = true := by decide +kernel
set_option maxHeartbeats 30000000 in
set_option maxRecDepth 12000 in
private theorem bH43404 : leafH pl3 3 keyH43404 = true := by decide +kernel
set_option maxHeartbeats 30000000 in
set_option maxRecDepth 12000 in
private theorem bH43421 : leafH pl3 3 keyH43421 = true := by decide +kernel
set_option maxHeartbeats 30000000 in
set_option maxRecDepth 12000 in
private theorem bH43422 : leafH pl3 3 keyH43422 = true := by decide +kernel
set_option maxHeartbeats 30000000 in
set_option maxRecDepth 12000 in
private theorem bH43423 : leafH pl3 3 keyH43423 = true := by decide +kernel
set_option maxHeartbeats 30000000 in
set_option maxRecDepth 12000 in
private theorem bH43424 : leafH pl3 3 keyH43424 = true := by decide +kernel
set_option maxHeartbeats 30000000 in
set_option maxRecDepth 12000 in
private theorem bH43425 : leafH pl3 3 keyH43425 = true := by decide +kernel
set_option maxHeartbeats 30000000 in
set_option maxRecDepth 12000 in
private theorem bH43426 : leafH pl3 3 keyH43426 = true := by decide +kernel
set_option maxHeartbeats 30000000 in
set_option maxRecDepth 12000 in
private theorem bH43427 : leafH pl3 3 keyH43427 = true := by decide +kernel
set_option maxHeartbeats 30000000 in
set_option maxRecDepth 12000 in
private theorem bH43403 : leafH pl3 3 keyH43403 = true := by decide +kernel
set_option maxHeartbeats 30000000 in
set_option maxRecDepth 12000 in
private theorem bH43428 : leafH pl3 3 keyH43428 = true := by decide +kernel
set_option maxHeartbeats 30000000 in
set_option maxRecDepth 12000 in
private theorem bH43429 : leafH pl3 3 keyH43429 = true := by decide +kernel
set_option maxHeartbeats 30000000 in
set_option maxRecDepth 12000 in
private theorem bH43430 : leafH pl3 3 keyH43430 = true := by decide +kernel
set_option maxHeartbeats 30000000 in
set_option maxRecDepth 12000 in
private theorem bH43431 : leafH pl3 3 keyH43431 = true := by decide +kernel
set_option maxHeartbeats 30000000 in
set_option maxRecDepth 12000 in
private theorem bH43506 : leafH pl3 3 keyH43506 = true := by decide +kernel
set_option maxHeartbeats 30000000 in
set_option maxRecDepth 12000 in
private theorem bH43511 : leafH pl3 3 keyH43511 = true := by decide +kernel
set_option maxHeartbeats 30000000 in
set_option maxRecDepth 12000 in
private theorem bH43512 : leafH pl3 3 keyH43512 = true := by decide +kernel
set_option maxHeartbeats 30000000 in
set_option maxRecDepth 12000 in
private theorem bH43514 : leafH pl3 3 keyH43514 = true := by decide +kernel
set_option maxHeartbeats 30000000 in
set_option maxRecDepth 12000 in
private theorem bH43513 : leafH pl3 3 keyH43513 = true := by decide +kernel
set_option maxHeartbeats 30000000 in
set_option maxRecDepth 12000 in
private theorem bH43515 : leafH pl3 3 keyH43515 = true := by decide +kernel
set_option maxHeartbeats 30000000 in
set_option maxRecDepth 12000 in
private theorem bH43510 : leafH pl3 3 keyH43510 = true := by decide +kernel
set_option maxHeartbeats 30000000 in
set_option maxRecDepth 12000 in
private theorem bH43516 : leafH pl3 3 keyH43516 = true := by decide +kernel
set_option maxHeartbeats 30000000 in
set_option maxRecDepth 12000 in
private theorem bH43517 : leafH pl3 3 keyH43517 = true := by decide +kernel
set_option maxHeartbeats 30000000 in
set_option maxRecDepth 12000 in
private theorem bH43509 : leafH pl3 3 keyH43509 = true := by decide +kernel
set_option maxHeartbeats 30000000 in
set_option maxRecDepth 12000 in
private theorem bH43518 : leafH pl3 3 keyH43518 = true := by decide +kernel
set_option maxHeartbeats 30000000 in
set_option maxRecDepth 12000 in
private theorem bH43519 : leafH pl3 3 keyH43519 = true := by decide +kernel
set_option maxHeartbeats 30000000 in
set_option maxRecDepth 12000 in
private theorem bH43520 : leafH pl3 3 keyH43520 = true := by decide +kernel
set_option maxHeartbeats 30000000 in
set_option maxRecDepth 12000 in
private theorem bH43521 : leafH pl3 3 keyH43521 = true := by decide +kernel
set_option maxHeartbeats 30000000 in
set_option maxRecDepth 12000 in
private theorem bH43522 : leafH pl3 3 keyH43522 = true := by decide +kernel
set_option maxHeartbeats 30000000 in
set_option maxRecDepth 12000 in
private theorem bH43507 : leafH pl3 3 keyH43507 = true := by decide +kernel
set_option maxHeartbeats 30000000 in
set_option maxRecDepth 12000 in
private theorem bH43523 : leafH pl3 3 keyH43523 = true := by decide +kernel
set_option maxHeartbeats 30000000 in
set_option maxRecDepth 12000 in
private theorem bH43524 : leafH pl3 3 keyH43524 = true := by decide +kernel
set_option maxHeartbeats 30000000 in
set_option maxRecDepth 12000 in
private theorem bH43508 : leafH pl3 3 keyH43508 = true := by decide +kernel
set_option maxHeartbeats 30000000 in
set_option maxRecDepth 12000 in
private theorem bH43525 : leafH pl3 3 keyH43525 = true := by decide +kernel
set_option maxHeartbeats 30000000 in
set_option maxRecDepth 12000 in
private theorem bH43505 : leafH pl3 4 keyH43505 = true := by decide +kernel
set_option maxHeartbeats 30000000 in
set_option maxRecDepth 12000 in
private theorem bH43396 : leafH pl3 4 keyH43396 = true := by decide +kernel
set_option maxHeartbeats 30000000 in
set_option maxRecDepth 12000 in
private theorem bH43602 : leafH pl3 4 keyH43602 = true := by decide +kernel
set_option maxHeartbeats 30000000 in
set_option maxRecDepth 12000 in
private theorem bH43368 : leafH pl3 4 keyH43368 = true := by decide +kernel
set_option maxHeartbeats 30000000 in
set_option maxRecDepth 12000 in
private theorem bH43668 : leafH pl3 4 keyH43668 = true := by decide +kernel
set_option maxHeartbeats 30000000 in
set_option maxRecDepth 12000 in
private theorem bH43720 : leafH pl3 4 keyH43720 = true := by decide +kernel
set_option maxHeartbeats 30000000 in
set_option maxRecDepth 12000 in
private theorem bH43764 : leafH pl3 4 keyH43764 = true := by decide +kernel
set_option maxHeartbeats 30000000 in
set_option maxRecDepth 12000 in
private theorem bH43804 : leafH pl3 4 keyH43804 = true := by decide +kernel
set_option maxHeartbeats 30000000 in
set_option maxRecDepth 12000 in
private theorem bH43841 : leafH pl3 4 keyH43841 = true := by decide +kernel
set_option maxHeartbeats 30000000 in
set_option maxRecDepth 12000 in
private theorem bH43877 : leafH pl3 4 keyH43877 = true := by decide +kernel
set_option maxHeartbeats 30000000 in
set_option maxRecDepth 12000 in
private theorem bH43910 : leafH pl3 4 keyH43910 = true := by decide +kernel
set_option maxHeartbeats 30000000 in
set_option maxRecDepth 12000 in
private theorem bH43940 : leafH pl3 4 keyH43940 = true := by decide +kernel
set_option maxHeartbeats 30000000 in
set_option maxRecDepth 12000 in
private theorem bH43970 : leafH pl3 4 keyH43970 = true := by decide +kernel
set_option maxHeartbeats 30000000 in
set_option maxRecDepth 12000 in
private theorem bH43999 : leafH pl3 4 keyH43999 = true := by decide +kernel
set_option maxHeartbeats 30000000 in
set_option maxRecDepth 12000 in
private theorem bH44337 : leafH pl3 4 keyH44337 = true := by decide +kernel
set_option maxHeartbeats 30000000 in
set_option maxRecDepth 12000 in
private theorem bH44383 : leafH pl3 4 keyH44383 = true := by decide +kernel
set_option maxHeartbeats 30000000 in
set_option maxRecDepth 12000 in
private theorem bH44428 : leafH pl3 4 keyH44428 = true := by decide +kernel
set_option maxHeartbeats 30000000 in
set_option maxRecDepth 12000 in
private theorem bH44467 : leafH pl3 4 keyH44467 = true := by decide +kernel
set_option maxHeartbeats 30000000 in
set_option maxRecDepth 12000 in
private theorem bH44728 : leafH pl3 4 keyH44728 = true := by decide +kernel
set_option maxHeartbeats 30000000 in
set_option maxRecDepth 12000 in
private theorem bH44768 : leafH pl3 4 keyH44768 = true := by decide +kernel
set_option maxHeartbeats 30000000 in
set_option maxRecDepth 12000 in
private theorem bH43367 : leafH pl3 5 keyH43367 = true := by decide +kernel
set_option maxHeartbeats 30000000 in
set_option maxRecDepth 12000 in
private theorem bH45040 : leafH pl3 5 keyH45040 = true := by decide +kernel
set_option maxHeartbeats 30000000 in
set_option maxRecDepth 12000 in
private theorem bH44727 : leafH pl3 5 keyH44727 = true := by decide +kernel
set_option maxHeartbeats 30000000 in
set_option maxRecDepth 12000 in
private theorem bH44336 : leafH pl3 5 keyH44336 = true := by decide +kernel
set_option maxHeartbeats 30000000 in
set_option maxRecDepth 12000 in
private theorem bH43307 : leafH pl3 5 keyH43307 = true := by decide +kernel
set_option maxHeartbeats 30000000 in
set_option maxRecDepth 12000 in
private theorem bH45298 : leafH pl3 5 keyH45298 = true := by decide +kernel
set_option maxHeartbeats 30000000 in
set_option maxRecDepth 12000 in
private theorem bH44284 : leafH pl3 5 keyH44284 = true := by decide +kernel
set_option maxHeartbeats 30000000 in
set_option maxRecDepth 12000 in
private theorem bH45482 : leafH pl3 5 keyH45482 = true := by decide +kernel
set_option maxHeartbeats 30000000 in
set_option maxRecDepth 12000 in
private theorem bH44689 : leafH pl3 5 keyH44689 = true := by decide +kernel
set_option maxHeartbeats 30000000 in
set_option maxRecDepth 12000 in
private theorem bH46021 : leafH pl3 4 keyH46021 = true := by decide +kernel
set_option maxHeartbeats 30000000 in
set_option maxRecDepth 12000 in
private theorem bH46005 : leafH pl3 5 keyH46005 = true := by decide +kernel
set_option maxHeartbeats 30000000 in
set_option maxRecDepth 12000 in
private theorem bH46138 : leafH pl3 5 keyH46138 = true := by decide +kernel
set_option maxHeartbeats 30000000 in
set_option maxRecDepth 12000 in
private theorem bH46246 : leafH pl3 5 keyH46246 = true := by decide +kernel
set_option maxHeartbeats 30000000 in
set_option maxRecDepth 12000 in
private theorem bH45924 : leafH pl3 5 keyH45924 = true := by decide +kernel
set_option maxHeartbeats 30000000 in
set_option maxRecDepth 12000 in
private theorem bH45870 : leafH pl3 5 keyH45870 = true := by decide +kernel
set_option maxHeartbeats 30000000 in
set_option maxRecDepth 12000 in
private theorem bH46351 : leafH pl3 5 keyH46351 = true := by decide +kernel
set_option maxHeartbeats 30000000 in
set_option maxRecDepth 12000 in
private theorem bH45902 : leafH pl3 5 keyH45902 = true := by decide +kernel
set_option maxHeartbeats 30000000 in
set_option maxRecDepth 12000 in
private theorem bH46846 : leafH pl3 5 keyH46846 = true := by decide +kernel
set_option maxHeartbeats 30000000 in
set_option maxRecDepth 12000 in
private theorem bH46745 : leafH pl3 5 keyH46745 = true := by decide +kernel
set_option maxHeartbeats 30000000 in
set_option maxRecDepth 12000 in
private theorem bH46949 : leafH pl3 5 keyH46949 = true := by decide +kernel
set_option maxHeartbeats 30000000 in
set_option maxRecDepth 12000 in
private theorem bH47232 : leafH pl3 5 keyH47232 = true := by decide +kernel
set_option maxHeartbeats 30000000 in
set_option maxRecDepth 12000 in
private theorem bH47462 : leafH pl3 5 keyH47462 = true := by decide +kernel
set_option maxHeartbeats 30000000 in
set_option maxRecDepth 12000 in
private theorem bH47661 : leafH pl3 5 keyH47661 = true := by decide +kernel
set_option maxHeartbeats 30000000 in
set_option maxRecDepth 12000 in
private theorem bH47813 : leafH pl3 5 keyH47813 = true := by decide +kernel
set_option maxHeartbeats 30000000 in
set_option maxRecDepth 12000 in
private theorem bH48235 : leafH pl3 5 keyH48235 = true := by decide +kernel
set_option maxHeartbeats 30000000 in
set_option maxRecDepth 12000 in
private theorem bH43306 : leafH pl3 6 keyH43306 = true := by decide +kernel
set_option maxHeartbeats 30000000 in
set_option maxRecDepth 12000 in
private theorem bH47230 : leafH pl3 6 keyH47230 = true := by decide +kernel
set_option maxHeartbeats 30000000 in
set_option maxRecDepth 12000 in
private theorem bH45869 : leafH pl3 6 keyH45869 = true := by decide +kernel
set_option maxHeartbeats 30000000 in
set_option maxRecDepth 12000 in
private theorem bH46744 : leafH pl3 6 keyH46744 = true := by decide +kernel
set_option maxHeartbeats 30000000 in
set_option maxRecDepth 12000 in
private theorem bH48234 : leafH pl3 6 keyH48234 = true := by decide +kernel
set_option maxHeartbeats 30000000 in
set_option maxRecDepth 12000 in
private theorem bH48594 : leafH pl3 6 keyH48594 = true := by decide +kernel
set_option maxHeartbeats 30000000 in
set_option maxRecDepth 12000 in
private theorem bH46606 : leafH pl3 6 keyH46606 = true := by decide +kernel
set_option maxHeartbeats 30000000 in
set_option maxRecDepth 12000 in
private theorem bH48957 : leafH pl3 6 keyH48957 = true := by decide +kernel
set_option maxHeartbeats 30000000 in
set_option maxRecDepth 12000 in
private theorem bH49227 : leafH pl3 6 keyH49227 = true := by decide +kernel
set_option maxHeartbeats 30000000 in
set_option maxRecDepth 12000 in
private theorem bH49702 : leafH pl3 4 keyH49702 = true := by decide +kernel
set_option maxHeartbeats 30000000 in
set_option maxRecDepth 12000 in
private theorem bH49836 : leafH pl3 5 keyH49836 = true := by decide +kernel
set_option maxHeartbeats 30000000 in
set_option maxRecDepth 12000 in
private theorem bH49697 : leafH pl3 5 keyH49697 = true := by decide +kernel
set_option maxHeartbeats 30000000 in
set_option maxRecDepth 12000 in
private theorem bH49598 : leafH pl3 5 keyH49598 = true := by decide +kernel
set_option maxHeartbeats 30000000 in
set_option maxRecDepth 12000 in
private theorem bH49962 : leafH pl3 5 keyH49962 = true := by decide +kernel
set_option maxHeartbeats 30000000 in
set_option maxRecDepth 12000 in
private theorem bH50081 : leafH pl3 5 keyH50081 = true := by decide +kernel
set_option maxHeartbeats 30000000 in
set_option maxRecDepth 12000 in
private theorem bH50635 : leafH pl3 5 keyH50635 = true := by decide +kernel
set_option maxHeartbeats 30000000 in
set_option maxRecDepth 12000 in
private theorem bH50760 : leafH pl3 5 keyH50760 = true := by decide +kernel
set_option maxHeartbeats 30000000 in
set_option maxRecDepth 12000 in
private theorem bH49597 : leafH pl3 6 keyH49597 = true := by decide +kernel
set_option maxHeartbeats 30000000 in
set_option maxRecDepth 12000 in
private theorem bH50326 : leafH pl3 6 keyH50326 = true := by decide +kernel
set_option maxHeartbeats 30000000 in
set_option maxRecDepth 12000 in
private theorem bH50634 : leafH pl3 6 keyH50634 = true := by decide +kernel
set_option maxHeartbeats 30000000 in
set_option maxRecDepth 12000 in
private theorem bH50508 : leafH pl3 6 keyH50508 = true := by decide +kernel
set_option maxHeartbeats 30000000 in
set_option maxRecDepth 12000 in
private theorem bH51867 : leafH pl3 5 keyH51867 = true := by decide +kernel
set_option maxHeartbeats 30000000 in
set_option maxRecDepth 12000 in
private theorem bH52283 : leafH pl3 5 keyH52283 = true := by decide +kernel
set_option maxHeartbeats 30000000 in
set_option maxRecDepth 12000 in
private theorem bH52210 : leafH pl3 6 keyH52210 = true := by decide +kernel
set_option maxHeartbeats 30000000 in
set_option maxRecDepth 12000 in
private theorem bH51866 : leafH pl3 6 keyH51866 = true := by decide +kernel
set_option maxHeartbeats 30000000 in
set_option maxRecDepth 12000 in
private theorem bH52724 : leafH pl3 6 keyH52724 = true := by decide +kernel
set_option maxHeartbeats 30000000 in
set_option maxRecDepth 12000 in
private theorem bH53471 : leafH pl3 6 keyH53471 = true := by decide +kernel
set_option maxHeartbeats 30000000 in
set_option maxRecDepth 12000 in
private theorem bH49596 : leafH pl3 7 keyH49596 = true := by decide +kernel
set_option maxHeartbeats 30000000 in
set_option maxRecDepth 12000 in
private theorem bH42544 : leafH pl3 7 keyH42544 = true := by decide +kernel
set_option maxHeartbeats 30000000 in
set_option maxRecDepth 12000 in
private theorem bH53337 : leafH pl3 7 keyH53337 = true := by decide +kernel
set_option maxHeartbeats 30000000 in
set_option maxRecDepth 12000 in
private theorem bH51865 : leafH pl3 7 keyH51865 = true := by decide +kernel
set_option maxHeartbeats 30000000 in
set_option maxRecDepth 12000 in
private theorem bH43305 : leafH pl3 7 keyH43305 = true := by decide +kernel
set_option maxHeartbeats 30000000 in
set_option maxRecDepth 12000 in
private theorem bH54140 : leafH pl3 7 keyH54140 = true := by decide +kernel
set_option maxHeartbeats 30000000 in
set_option maxRecDepth 12000 in
private theorem bH51622 : leafH pl3 7 keyH51622 = true := by decide +kernel
set_option maxHeartbeats 30000000 in
set_option maxRecDepth 12000 in
private theorem bH54631 : leafH pl3 7 keyH54631 = true := by decide +kernel
set_option maxHeartbeats 30000000 in
set_option maxRecDepth 12000 in
private theorem bH54989 : leafH pl3 7 keyH54989 = true := by decide +kernel
set_option maxHeartbeats 30000000 in
set_option maxRecDepth 12000 in
private theorem bH43229 : leafH pl3 7 keyH43229 = true := by decide +kernel
set_option maxHeartbeats 30000000 in
set_option maxRecDepth 12000 in
private theorem bH54058 : leafH pl3 7 keyH54058 = true := by decide +kernel
set_option maxHeartbeats 30000000 in
set_option maxRecDepth 12000 in
private theorem bH51799 : leafH pl3 7 keyH51799 = true := by decide +kernel
set_option maxHeartbeats 30000000 in
set_option maxRecDepth 12000 in
private theorem bH42542 : leafH pl3 8 keyH42542 = true := by decide +kernel
set_option maxHeartbeats 30000000 in
set_option maxRecDepth 12000 in
private theorem layer30 : (rows3 0).all (leafH pl3 0) = true := rfl
set_option maxHeartbeats 30000000 in
set_option maxRecDepth 12000 in
private theorem layer31 : (rows3 1).all (leafH pl3 1) = true := rfl
set_option maxHeartbeats 30000000 in
set_option maxRecDepth 12000 in
private theorem layer32 : (rows3 2).all (leafH pl3 2) = true := rfl
set_option maxHeartbeats 30000000 in
set_option maxRecDepth 12000 in
private theorem layer33 : (rows3 3).all (leafH pl3 3) = true := by
  simp only [rows3,List.all_cons,List.all_nil,Bool.true_and, bH43371, bH43372, bH43370, bH43373, bH43374, bH43397, bH43398, bH43407, bH43406, bH43408, bH43411, bH43409, bH43412, bH43410, bH43413, bH43414, bH43415, bH43416, bH43417, bH43418, bH43405, bH43420, bH43419, bH43404, bH43421, bH43422, bH43423, bH43424, bH43425, bH43426, bH43427, bH43403, bH43428, bH43429, bH43430, bH43431, bH43506, bH43511, bH43512, bH43514, bH43513, bH43515, bH43510, bH43516, bH43517, bH43509, bH43518, bH43519, bH43520, bH43521, bH43522, bH43507, bH43523, bH43524, bH43508, bH43525]
set_option maxHeartbeats 30000000 in
set_option maxRecDepth 12000 in
private theorem layer34 : (rows3 4).all (leafH pl3 4) = true := by
  simp only [rows3,List.all_cons,List.all_nil,Bool.true_and, bH43505, bH43396, bH43602, bH43368, bH43668, bH43720, bH43764, bH43804, bH43841, bH43877, bH43910, bH43940, bH43970, bH43999, bH44337, bH44383, bH44428, bH44467, bH44728, bH44768, bH46021, bH49702]
set_option maxHeartbeats 30000000 in
set_option maxRecDepth 12000 in
private theorem layer35 : (rows3 5).all (leafH pl3 5) = true := by
  simp only [rows3,List.all_cons,List.all_nil,Bool.true_and, bH42551, bH42585, bH42622, bH42686, bH43367, bH45040, bH44727, bH44336, bH43307, bH45298, bH44284, bH45482, bH44689, bH46005, bH46138, bH46246, bH45924, bH45870, bH46351, bH45902, bH46846, bH46745, bH46949, bH47232, bH47462, bH47661, bH47813, bH48235, bH49836, bH49697, bH49598, bH49962, bH50081, bH50635, bH50760, bH51867, bH52283]
set_option maxHeartbeats 30000000 in
set_option maxRecDepth 12000 in
private theorem layer36 : (rows3 6).all (leafH pl3 6) = true := by
  simp only [rows3,List.all_cons,List.all_nil,Bool.true_and, bH42545, bH42837, bH43306, bH47230, bH45869, bH46744, bH48234, bH48594, bH46606, bH48957, bH49227, bH49597, bH50326, bH50634, bH50508, bH52210, bH51866, bH52724, bH53471]
set_option maxHeartbeats 30000000 in
set_option maxRecDepth 12000 in
private theorem layer37 : (rows3 7).all (leafH pl3 7) = true := by
  simp only [rows3,List.all_cons,List.all_nil,Bool.true_and, bH49596, bH42544, bH53337, bH51865, bH43305, bH54140, bH51622, bH54631, bH54989, bH43229, bH54058, bH51799]
set_option maxHeartbeats 30000000 in
set_option maxRecDepth 12000 in
private theorem layer38 : (rows3 8).all (leafH pl3 8) = true := by
  simp only [rows3,List.all_cons,List.all_nil,Bool.true_and, bH42542]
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
private theorem top3 : ([1] : List ℕ).all (fun e => ([2] : List ℕ).all (trunkH pl3 e)) = true := by decide +kernel
set_option maxHeartbeats 30000000 in
set_option maxRecDepth 12000 in
theorem tiny3 : Tiny (fun n => ¬9 ∣ n ∧ 25 ∣ n ∧ ¬125 ∣ n) := by
  refine tiny_of_group ?_ cert3 top3
  intro n e f he te hf tf E2 E4 F2 F3 hs
  refine ⟨(fun hm => False.elim ((by decide : ¬(3:ℕ)=1) hm)),(fun hm => False.elim ((by decide : ¬(3:ℕ)=2) hm)),?_⟩
  have a := E2.not.mp hs.1; have b := F2.mp hs.2.1; have c := F3.not.mp hs.2.2
  simp only [List.mem_singleton];omega
end
end DenseH1

namespace DenseH1
private def keyH66889 : TinyKey := (2, 3330, 2964, 37, 904624806645794420947686455957136949249761544999356159621992927160690538363)
private def keyH66535 : TinyKey := (2, 75690, 67938, 29, 904623860408271767211470297823433572296313931274466726382336511401558800251)
private def keyH67476 : TinyKey := (2, 3690, 3276, 41, 351599114912161307263375325500509557982921687764927697831889971520129202043)
private def keyH67883 : TinyKey := (2, 3870, 3432, 43, 904625697114288007051694052413231056636386426758886946322106663028672952187)
private def keyH66530 : TinyKey := (2, 90, 78, 7, 526396212150275200251771)
private def keyH68222 : TinyKey := (2, 3965539050, 3965468416, 1087, 904625697166532776746648320380374280103671755200316906558262375061817130875)
private def keyH68223 : TinyKey := (2, 3987427950, 3987336808, 1093, 904625697166532776746648320380374280103671755200316906558262375061817130875)
private def keyH68224 : TinyKey := (2, 4074983550, 4074810376, 1117, 904625697166532776746648320380374280103671755200316906558262375061817130875)
private def keyH68243 : TinyKey := (2, 5585317650, 5583729424, 1531, 904625697166532776746648320380374280103671755200316906558262375061817130875)
private def keyH68244 : TinyKey := (2, 5629095450, 5627466208, 1543, 904625697166532776746648320380374280103671755200316906558262375061817130875)
private def keyH68245 : TinyKey := (2, 5716651050, 5714939776, 1567, 904625697166532776746648320380374280103671755200316906558262375061817130875)
private def keyH68246 : TinyKey := (2, 5826095550, 5824281736, 1597, 904625697166532776746648320380374280103671755200316906558262375061817130875)
private def keyH68247 : TinyKey := (2, 5913651150, 5911755304, 1621, 904625697166532776746648320380374280103671755200316906558262375061817130875)
private def keyH68248 : TinyKey := (2, 5935540050, 5933623696, 1627, 904625697166532776746648320380374280103671755200316906558262375061817130875)
private def keyH68249 : TinyKey := (2, 6044984550, 6042965656, 1657, 904625697166532776746648320380374280103671755200316906558262375061817130875)
private def keyH68250 : TinyKey := (2, 6066873450, 6064834048, 1663, 904625697166532776746648320380374280103671755200316906558262375061817130875)
private def keyH68255 : TinyKey := (2, 6504651450, 6502201888, 1783, 904625697166532776746648320380374280103671755200316906558262375061817130875)
private def keyH68251 : TinyKey := (2, 6285762450, 6283517968, 1723, 904625697166532776746648320380374280103671755200316906558262375061817130875)
private def keyH68256 : TinyKey := (2, 6570318150, 6567807064, 1801, 904625697166532776746648320380374280103671755200316906558262375061817130875)
private def keyH68254 : TinyKey := (2, 6482762550, 6480333496, 1777, 904625697166532776746648320380374280103671755200316906558262375061817130875)
private def keyH68252 : TinyKey := (2, 6373318050, 6370991536, 1747, 904625697166532776746648320380374280103671755200316906558262375061817130875)
private def keyH68253 : TinyKey := (2, 6395206950, 6392859928, 1753, 904625697166532776746648320380374280103671755200316906558262375061817130875)
private def keyH68225 : TinyKey := (2, 4096872450, 4096678768, 1123, 904625697166532776746648320380374280103671755200316906558262375061817130875)
private def keyH68257 : TinyKey := (2, 6679762650, 6677149024, 1831, 904625697166532776746648320380374280103671755200316906558262375061817130875)
private def keyH68258 : TinyKey := (2, 6789207150, 6786490984, 1861, 904625697166532776746648320380374280103671755200316906558262375061817130875)
private def keyH68259 : TinyKey := (2, 6811096050, 6808359376, 1867, 904625697166532776746648320380374280103671755200316906558262375061817130875)
private def keyH68260 : TinyKey := (2, 6832984950, 6830227768, 1873, 904625697166532776746648320380374280103671755200316906558262375061817130875)
private def keyH68261 : TinyKey := (2, 7051873950, 7048911688, 1933, 904625697166532776746648320380374280103671755200316906558262375061817130875)
private def keyH68262 : TinyKey := (2, 7117540650, 7114516864, 1951, 904625697166532776746648320380374280103671755200316906558262375061817130875)
private def keyH68266 : TinyKey := (2, 7358318550, 7355069176, 2017, 904625697166532776746648320380374280103671755200316906558262375061817130875)
private def keyH68263 : TinyKey := (2, 7248874050, 7245727216, 1987, 904625697166532776746648320380374280103671755200316906558262375061817130875)
private def keyH68264 : TinyKey := (2, 7270762950, 7267595608, 1993, 904625697166532776746648320380374280103671755200316906558262375061817130875)
private def keyH68265 : TinyKey := (2, 7336429650, 7333200784, 2011, 904625697166532776746648320380374280103671755200316906558262375061817130875)
private def keyH68267 : TinyKey := (2, 7489651950, 7486279528, 2053, 904625697166532776746648320380374280103671755200316906558262375061817130875)
private def keyH68268 : TinyKey := (2, 7599096450, 7595621488, 2083, 904625697166532776746648320380374280103671755200316906558262375061817130875)
private def keyH68270 : TinyKey := (2, 7774207650, 7770568624, 2131, 904625697166532776746648320380374280103671755200316906558262375061817130875)
private def keyH68269 : TinyKey := (2, 7708540950, 7704963448, 2113, 904625697166532776746648320380374280103671755200316906558262375061817130875)
private def keyH68271 : TinyKey := (2, 7796096550, 7792437016, 2137, 904625697166532776746648320380374280103671755200316906558262375061817130875)
private def keyH68242 : TinyKey := (2, 5410206450, 5408782288, 1483, 904625697166532776746648320380374280103671755200316906558262375061817130875)
private def keyH68241 : TinyKey := (2, 5366428650, 5365045504, 1471, 904625697166532776746648320380374280103671755200316906558262375061817130875)
private def keyH68272 : TinyKey := (2, 7883652150, 7879910584, 2161, 904625697166532776746648320380374280103671755200316906558262375061817130875)
private def keyH68240 : TinyKey := (2, 5300761950, 5299440328, 1453, 904625697166532776746648320380374280103671755200316906558262375061817130875)
private def keyH68239 : TinyKey := (2, 5278873050, 5277571936, 1447, 904625697166532776746648320380374280103671755200316906558262375061817130875)
private def keyH68273 : TinyKey := (2, 8036874450, 8032989328, 2203, 904625697166532776746648320380374280103671755200316906558262375061817130875)
private def keyH68274 : TinyKey := (2, 8102541150, 8098594504, 2221, 904625697166532776746648320380374280103671755200316906558262375061817130875)
private def keyH68238 : TinyKey := (2, 5191317450, 5190098368, 1423, 904625697166532776746648320380374280103671755200316906558262375061817130875)
private def keyH68275 : TinyKey := (2, 8211985650, 8207936464, 2251, 904625697166532776746648320380374280103671755200316906558262375061817130875)
private def keyH68276 : TinyKey := (2, 8321430150, 8317278424, 2281, 904625697166532776746648320380374280103671755200316906558262375061817130875)
private def keyH68277 : TinyKey := (2, 8343319050, 8339146816, 2287, 904625697166532776746648320380374280103671755200316906558262375061817130875)
private def keyH68278 : TinyKey := (2, 8365207950, 8361015208, 2293, 904625697166532776746648320380374280103671755200316906558262375061817130875)
private def keyH68279 : TinyKey := (2, 8430874650, 8426620384, 2311, 904625697166532776746648320380374280103671755200316906558262375061817130875)
private def keyH68237 : TinyKey := (2, 5038095150, 5037019624, 1381, 904625697166532776746648320380374280103671755200316906558262375061817130875)
private def keyH68280 : TinyKey := (2, 8540319150, 8535962344, 2341, 904625697166532776746648320380374280103671755200316906558262375061817130875)
private def keyH68281 : TinyKey := (2, 8562208050, 8557830736, 2347, 904625697166532776746648320380374280103671755200316906558262375061817130875)
private def keyH68282 : TinyKey := (2, 8649763650, 8645304304, 2371, 904625697166532776746648320380374280103671755200316906558262375061817130875)
private def keyH68283 : TinyKey := (2, 8671652550, 8667172696, 2377, 904625697166532776746648320380374280103671755200316906558262375061817130875)
private def keyH68284 : TinyKey := (2, 8693541450, 8689041088, 2383, 904625697166532776746648320380374280103671755200316906558262375061817130875)
private def keyH68285 : TinyKey := (2, 8890541550, 8885856616, 2437, 904625697166532776746648320380374280103671755200316906558262375061817130875)
private def keyH68226 : TinyKey := (2, 4206316950, 4206020728, 1153, 904625697166532776746648320380374280103671755200316906558262375061817130875)
private def keyH68286 : TinyKey := (2, 8999986050, 8995198576, 2467, 904625697166532776746648320380374280103671755200316906558262375061817130875)
private def keyH68287 : TinyKey := (2, 9021874950, 9017066968, 2473, 904625697166532776746648320380374280103671755200316906558262375061817130875)
private def keyH68288 : TinyKey := (2, 9131319450, 9126408928, 2503, 904625697166532776746648320380374280103671755200316906558262375061817130875)
private def keyH68289 : TinyKey := (2, 9196986150, 9192014104, 2521, 904625697166532776746648320380374280103671755200316906558262375061817130875)
private def keyH68236 : TinyKey := (2, 4841095050, 4840204096, 1327, 904625697166532776746648320380374280103671755200316906558262375061817130875)
private def keyH68290 : TinyKey := (2, 9306430650, 9301356064, 2551, 904625697166532776746648320380374280103671755200316906558262375061817130875)
private def keyH68291 : TinyKey := (2, 9328319550, 9323224456, 2557, 904625697166532776746648320380374280103671755200316906558262375061817130875)
private def keyH68235 : TinyKey := (2, 4819206150, 4818335704, 1321, 904625697166532776746648320380374280103671755200316906558262375061817130875)
private def keyH68292 : TinyKey := (2, 9459652950, 9454434808, 2593, 904625697166532776746648320380374280103671755200316906558262375061817130875)
private def keyH68227 : TinyKey := (2, 4271983650, 4271625904, 1171, 904625697166532776746648320380374280103671755200316906558262375061817130875)
private def keyH68293 : TinyKey := (2, 9547208550, 9541908376, 2617, 904625697166532776746648320380374280103671755200316906558262375061817130875)
private def keyH68294 : TinyKey := (2, 9656653050, 9651250336, 2647, 904625697166532776746648320380374280103671755200316906558262375061817130875)
private def keyH68295 : TinyKey := (2, 9744208650, 9738723904, 2671, 904625697166532776746648320380374280103671755200316906558262375061817130875)
private def keyH68296 : TinyKey := (2, 9766097550, 9760592296, 2677, 904625697166532776746648320380374280103671755200316906558262375061817130875)
private def keyH68297 : TinyKey := (2, 9787986450, 9782460688, 2683, 904625697166532776746648320380374280103671755200316906558262375061817130875)
private def keyH68234 : TinyKey := (2, 4753539450, 4752730528, 1303, 904625697166532776746648320380374280103671755200316906558262375061817130875)
private def keyH68298 : TinyKey := (2, 9875542050, 9869934256, 2707, 904625697166532776746648320380374280103671755200316906558262375061817130875)
private def keyH68233 : TinyKey := (2, 4731650550, 4730862136, 1297, 904625697166532776746648320380374280103671755200316906558262375061817130875)
private def keyH68299 : TinyKey := (2, 9897430950, 9891802648, 2713, 904625697166532776746648320380374280103671755200316906558262375061817130875)
private def keyH68300 : TinyKey := (2, 9963097650, 9957407824, 2731, 904625697166532776746648320380374280103671755200316906558262375061817130875)
private def keyH68232 : TinyKey := (2, 4709761650, 4708993744, 1291, 904625697166532776746648320380374280103671755200316906558262375061817130875)
private def keyH68301 : TinyKey := (2, 10094431050, 10088618176, 2767, 904625697166532776746648320380374280103671755200316906558262375061817130875)
private def keyH68302 : TinyKey := (2, 10181986650, 10176091744, 2791, 904625697166532776746648320380374280103671755200316906558262375061817130875)
private def keyH68303 : TinyKey := (2, 10203875550, 10197960136, 2797, 904625697166532776746648320380374280103671755200316906558262375061817130875)
private def keyH68304 : TinyKey := (2, 10225764450, 10219828528, 2803, 904625697166532776746648320380374280103671755200316906558262375061817130875)
private def keyH68305 : TinyKey := (2, 10335208950, 10329170488, 2833, 904625697166532776746648320380374280103671755200316906558262375061817130875)
private def keyH68306 : TinyKey := (2, 10400875650, 10394775664, 2851, 904625697166532776746648320380374280103671755200316906558262375061817130875)
private def keyH68382 : TinyKey := (2, 2078846550, 2078354824, 523, 904625697166532776746648320380374280103671755200316906558262375061817130875)
private def keyH68383 : TinyKey := (2, 2150393850, 2149748692, 541, 904625697166532776746648320380374280103671755200316906558262375061817130875)
private def keyH68384 : TinyKey := (2, 2174242950, 2173546648, 547, 904625697166532776746648320380374280103671755200316906558262375061817130875)
private def keyH68385 : TinyKey := (2, 2269639350, 2268738472, 571, 904625697166532776746648320380374280103671755200316906558262375061817130875)
private def keyH68386 : TinyKey := (2, 2293488450, 2292536428, 577, 904625697166532776746648320380374280103671755200316906558262375061817130875)
private def keyH68387 : TinyKey := (2, 2388884850, 2387728252, 601, 904625697166532776746648320380374280103671755200316906558262375061817130875)
private def keyH68388 : TinyKey := (2, 2412733950, 2411526208, 607, 904625697166532776746648320380374280103671755200316906558262375061817130875)
private def keyH68389 : TinyKey := (2, 2436583050, 2435324164, 613, 904625697166532776746648320380374280103671755200316906558262375061817130875)
private def keyH68390 : TinyKey := (2, 2508130350, 2506718032, 631, 904625697166532776746648320380374280103671755200316906558262375061817130875)
private def keyH68391 : TinyKey := (2, 2555828550, 2554313944, 643, 904625697166532776746648320380374280103671755200316906558262375061817130875)
private def keyH68392 : TinyKey := (2, 2627375850, 2625707812, 661, 904625697166532776746648320380374280103671755200316906558262375061817130875)
private def keyH68393 : TinyKey := (2, 2675074050, 2673303724, 673, 904625697166532776746648320380374280103671755200316906558262375061817130875)
private def keyH68394 : TinyKey := (2, 2746621350, 2744697592, 691, 904625697166532776746648320380374280103671755200316906558262375061817130875)
private def keyH68396 : TinyKey := (2, 2913565050, 2911283284, 733, 904625697166532776746648320380374280103671755200316906558262375061817130875)
private def keyH68395 : TinyKey := (2, 2889715950, 2887485328, 727, 904625697166532776746648320380374280103671755200316906558262375061817130875)
private def keyH68221 : TinyKey := (2, 3648150, 3644732, 67, 904625697166532776746648320380374280103671755200316906558262375061817130875)
private def keyH68379 : TinyKey := (2, 3974850, 3966326, 73, 904625697166532776746648320380374280103671755200316906558262375061817130875)
private def keyH68541 : TinyKey := (2, 5608350, 5574296, 103, 904625697166532776746648320380374280103671755200316906558262375061817130875)
private def keyH68616 : TinyKey := (2, 6915150, 6860672, 127, 904625697166532776746648320380374280103671755200316906558262375061817130875)
private def keyH68482 : TinyKey := (2, 5281650, 5252702, 97, 904625697166532776746648320380374280103671755200316906558262375061817130875)
private def keyH68450 : TinyKey := (2, 375106050, 373745827, 83, 904625697166532776746648320380374280103671755200316906558262375061817130875)
private def keyH68685 : TinyKey := (2, 8221950, 8147048, 151, 904625697166532776746648320380374280103671755200316906558262375061817130875)
private def keyH68721 : TinyKey := (2, 8548650, 8468642, 157, 904625697166532776746648320380374280103671755200316906558262375061817130875)
private def keyH68467 : TinyKey := (2, 431298450, 429381589, 89, 904625697166532776746648320380374280103671755200316906558262375061817130875)
private def keyH68371 : TinyKey := (2, 274482450, 274051687, 71, 904625697166532776746648320380374280103671755200316906558262375061817130875)
private def keyH68524 : TinyKey := (2, 555444450, 552230497, 101, 904625697166532776746648320380374280103671755200316906558262375061817130875)
private def keyH68754 : TinyKey := (2, 8875350, 8790236, 163, 904625697166532776746648320380374280103671755200316906558262375061817130875)
private def keyH68600 : TinyKey := (2, 695272050, 690515917, 113, 904625697166532776746648320380374280103671755200316906558262375061817130875)
private def keyH68786 : TinyKey := (2, 9855450, 9755018, 181, 904625697166532776746648320380374280103671755200316906558262375061817130875)
private def keyH68993 : TinyKey := (2, 4811850, 4701398, 37, 904625697166532776746648320380374280103671755200316906558262375061821323131)
private def keyH68945 : TinyKey := (2, 68796450, 68417713, 23, 904625697166532776746648320380374280103671755200316906558262375061821323131)
private def keyH69429 : TinyKey := (2, 14002650, 13338494, 37, 904625697166532776746648320380374280103671755200316906558262374993097652091)
private def keyH70045 : TinyKey := (2, 29353950, 28300272, 43, 904625697166532776746648320380374280103671755200316906558262374993097652091)
private def keyH70044 : TinyKey := (2, 682650, 643188, 41, 904625697166532776746648320380374280103671755200316906558262374993097652091)
private def keyH70638 : TinyKey := (2, 715950, 673816, 43, 904625697166532776746648320380374280103671755200316906558262374993097652091)
private def keyH71021 : TinyKey := (2, 782550, 735072, 47, 904625697166532776746648320380374280103671755200316906558262374993097652091)
private def keyH71664 : TinyKey := (2, 793350, 744744, 43, 904625697166532776746648320380374280103671755200316906558262374993097652091)
private def keyH72036 : TinyKey := (2, 867150, 812448, 47, 904625697166532776746648320380374280103671755200316906558262374993097652091)
private def keyH69428 : TinyKey := (2, 378450, 351013, 29, 904625697166532776746648320380374280103671755200316906558262374993097652091)
private def keyH68944 : TinyKey := (2, 130050, 123721, 17, 904625697166532776746648320380374280103671755200316906558262375061821323131)
private def keyH68220 : TinyKey := (2, 54450, 53599, 11, 904625697166532776746648320380374280103671755200316906558262375061817130875)
private def keyH72743 : TinyKey := (2, 19350, 17732, 43, 904625697166532776746648320380374280103671755200316906558262374993097652091)
private def keyH70043 : TinyKey := (2, 16650, 15314, 37, 904625697166532776746648320380374280103671755200316906558262374993097652091)
private def keyH69232 : TinyKey := (2, 238050, 222859, 23, 904625697166532776746648320380374280103671755200316906558262375061817128827)
private def keyH71663 : TinyKey := (2, 18450, 16926, 41, 904625697166532776746648320380374280103671755200316906558262374993097652091)
private def keyH71438 : TinyKey := (2, 616050, 567021, 37, 904625697166532776746648320380374280103671755200316906558262374993097652091)
private def keyH72500 : TinyKey := (2, 756450, 694369, 41, 904625697166532776746648320380374280103671755200316906558262374993097652091)
private def keyH73258 : TinyKey := (2, 21150, 19344, 47, 904625697166532776746648320380374280103671755200316906558262374993097652091)
private def keyH68219 : TinyKey := (2, 450, 403, 7, 678351673587537471469869189245687694532477668239856502843108279652970395515)
private def keyH73690 : TinyKey := (2, 70013250, 67122744, 37, 904625697166532776746648320380374280103671755200316906558262374993097652091)
private def keyH74006 : TinyKey := (2, 3413250, 3236688, 41, 904625697166532776746648320380374280103671755200316906558262374993097652091)
private def keyH74740 : TinyKey := (2, 3966750, 3747744, 43, 904625697166532776746648320380374280103671755200316906558262374993097652091)
private def keyH74005 : TinyKey := (2, 83250, 77064, 37, 904625697166532776746648320380374280103671755200316906558262374993097652091)
private def keyH74739 : TinyKey := (2, 92250, 85176, 41, 904625697166532776746648320380374280103671755200316906558262374993097652091)
private def keyH73689 : TinyKey := (2, 1892250, 1766388, 29, 904625697166532776746648320380374280103671755200316906558262374993097652091)
private def keyH75337 : TinyKey := (2, 96750, 89232, 43, 904625697166532776746648320380374280103671755200316906558262374993097652091)
private def keyH75718 : TinyKey := (2, 105750, 97344, 47, 904625697166532776746648320380374280103671755200316906558262374993097652091)
private def keyH74639 : TinyKey := (2, 3080250, 2853396, 37, 904625697166532776746648320380374280103671755200316906558262374993097652091)
private def keyH73688 : TinyKey := (2, 2250, 2028, 7, 678358844933350927259220557723071736112688973263146988211145613721171130235)
private def keyH76255 : TinyKey := (2, 246386250, 245763518, 181, 904625697166532776746648320380374280103671755200316906558262375061817130875)
private def keyH76287 : TinyKey := (2, 262721250, 261967706, 193, 904625697166532776746648320380374280103671755200316906558262375061817130875)
private def keyH76224 : TinyKey := (2, 221883750, 221457236, 163, 904625697166532776746648320380374280103671755200316906558262375061817130875)
private def keyH76346 : TinyKey := (2, 303558750, 302478176, 223, 904625697166532776746648320380374280103671755200316906558262375061817130875)
private def keyH76201 : TinyKey := (2, 213716250, 213355142, 157, 904625697166532776746648320380374280103671755200316906558262375061817130875)
private def keyH76320 : TinyKey := (2, 287223750, 286273988, 211, 904625697166532776746648320380374280103671755200316906558262375061817130875)
private def keyH76380 : TinyKey := (2, 368898750, 367294928, 271, 904625697166532776746648320380374280103671755200316906558262375061817130875)
private def keyH76395 : TinyKey := (2, 377066250, 375397022, 277, 904625697166532776746648320380374280103671755200316906558262375061817130875)
private def keyH76185 : TinyKey := (2, 205548750, 205253048, 151, 904625697166532776746648320380374280103671755200316906558262375061817130875)
private def keyH76415 : TinyKey := (2, 385233750, 383499116, 283, 904625697166532776746648320380374280103671755200316906558262375061817130875)
private def keyH76180 : TinyKey := (2, 172878750, 172844672, 127, 904625697166532776746648320380374280103671755200316906558262375061817130875)
private def keyH76876 : TinyKey := (2, 416250, 385814, 37, 904625697166532776746648320380374280103671755200316906558262374993097652091)
private def keyH76179 : TinyKey := (2, 1361250, 1350349, 11, 904625697166532776746648320380374280103671755200316906558262375061817130875)
private def keyH77266 : TinyKey := (2, 461250, 426426, 41, 904625697166532776746648320380374280103671755200316906558262374993097652091)
private def keyH76510 : TinyKey := (2, 3251250, 3116971, 17, 904625697166532776746648320380374280103671755200316906558262375061821323131)
private def keyH76671 : TinyKey := (2, 9461250, 8843263, 29, 904625697166532776746648320380374280103671755200316906558262374993097652091)
private def keyH77571 : TinyKey := (2, 483750, 446732, 43, 904625697166532776746648320380374280103671755200316906558262374993097652091)
private def keyH76782 : TinyKey := (2, 348750, 324896, 31, 904625697166532776746648320380374280103671755200316906410688422472140715899)
private def keyH76178 : TinyKey := (2, 11250, 10153, 7, 678358844933350927259220557723071736112688973263146988211145613721171130235)
private def keyH78022 : TinyKey := (2, 2081250, 1929564, 37, 904625697166532776746648320380374280103671755200316906558262374993097652091)
private def keyH77947 : TinyKey := (2, 56250, 50778, 7, 678358844933350927259220557723071736112688973263146988211145613721171130235)
private def keyH78536 : TinyKey := (2, 281250, 253903, 7, 678358844933350927259220557723071736112688973263146988211145613721171130235)
private def keyH78928 : TinyKey := (2, 1406250, 1269528, 7, 678358844933350927259220557723071736112688973263146988211145613721171130235)
private def keyH79131 : TinyKey := (2, 7031250, 6347653, 7, 678358844933350927259220557723071736112688973263146988211145613721171130235)
private def keyH79211 : TinyKey := (2, 35156250, 31738278, 7, 678358844933350927259220557723071736112688973263146988211145613721171130235)
private def keyH79250 : TinyKey := (2, 175781250, 158691403, 7, 678358844933350927259220557723071736112688973263146988211145613721171130235)
private def keyH79277 : TinyKey := (2, 878906250, 793457028, 7, 678358844933350927259220557723071736112688973263146988211145613721171130235)
private def keyH79283 : TinyKey := (2, 4394531250, 3967285153, 7, 678358844933350927259220557723071736112688973263146988211145613721171130235)
private def keyH79293 : TinyKey := (3, 270, 240, 7, 3077315704688731250332092949166994190755841847812074154459254249102505851)
private def rows5 : ℕ → List TinyKey
  | 5 => [keyH68222, keyH68223, keyH68224, keyH68243, keyH68244, keyH68245, keyH68246, keyH68247, keyH68248, keyH68249, keyH68250, keyH68255, keyH68251, keyH68256, keyH68254, keyH68252, keyH68253, keyH68225, keyH68257, keyH68258, keyH68259, keyH68260, keyH68261, keyH68262, keyH68266, keyH68263, keyH68264, keyH68265, keyH68267, keyH68268, keyH68270, keyH68269, keyH68271, keyH68242, keyH68241, keyH68272, keyH68240, keyH68239, keyH68273, keyH68274, keyH68238, keyH68275, keyH68276, keyH68277, keyH68278, keyH68279, keyH68237, keyH68280, keyH68281, keyH68282, keyH68283, keyH68284, keyH68285, keyH68226, keyH68286, keyH68287, keyH68288, keyH68289, keyH68236, keyH68290, keyH68291, keyH68235, keyH68292, keyH68227, keyH68293, keyH68294, keyH68295, keyH68296, keyH68297, keyH68234, keyH68298, keyH68233, keyH68299, keyH68300, keyH68232, keyH68301, keyH68302, keyH68303, keyH68304, keyH68305, keyH68306, keyH68382, keyH68383, keyH68384, keyH68385, keyH68386, keyH68387, keyH68388, keyH68389, keyH68390, keyH68391, keyH68392, keyH68393, keyH68394, keyH68396, keyH68395, keyH70045]
  | 6 => [keyH68221, keyH68379, keyH68541, keyH68616, keyH68482, keyH68450, keyH68685, keyH68721, keyH68467, keyH68371, keyH68524, keyH68754, keyH68600, keyH68786, keyH68993, keyH68945, keyH69429, keyH70044, keyH70638, keyH71021, keyH71664, keyH72036, keyH73690, keyH74006, keyH74740, keyH76255, keyH76287, keyH76224, keyH76346, keyH76201, keyH76320, keyH76380, keyH76395, keyH76185, keyH76415, keyH76180]
  | 7 => [keyH66889, keyH66535, keyH67476, keyH67883, keyH69428, keyH68944, keyH68220, keyH72743, keyH70043, keyH69232, keyH71663, keyH71438, keyH72500, keyH73258, keyH74005, keyH74739, keyH73689, keyH75337, keyH75718, keyH74639, keyH76876, keyH76179, keyH77266, keyH76510, keyH76671, keyH77571, keyH76782, keyH78022]
  | 8 => [keyH66530, keyH68219, keyH73688, keyH76178, keyH77947, keyH78536, keyH78928, keyH79131, keyH79211, keyH79250, keyH79277, keyH79283, keyH79293]
  | _ => []
private def flags5 : ℕ → ℕ
  | 5 => 26193518320070695736109224768157879890128840311557543038297697348567693870538349431947857453099545300031305147248117534838085287987867949902303558893568
  | 6 => 52380643070441716873996438636256556473338477430853917159403106860502534319564961833854744369148991341942441099371553663348972591768893088782783776556032
  | 7 => 204586913375325970812998202940294431633623982150276403727141781498291267302017081952422193878172079214846825170826352529473927441125176611227853390080
  | 8 => 2907377078539980538803085445142621304091126579352123830639490960640425510852904632727284983709883054580827644225228904215829767761428480
  | _ => 0
private def pl5 : TinyPlan := ⟨rows5,flags5,5⟩

section
set_option maxHeartbeats 30000000 in
set_option maxRecDepth 12000 in
private theorem bH66889 : leafH pl5 7 keyH66889 = true := by decide +kernel
set_option maxHeartbeats 30000000 in
set_option maxRecDepth 12000 in
private theorem bH66535 : leafH pl5 7 keyH66535 = true := by decide +kernel
set_option maxHeartbeats 30000000 in
set_option maxRecDepth 12000 in
private theorem bH67476 : leafH pl5 7 keyH67476 = true := by decide +kernel
set_option maxHeartbeats 30000000 in
set_option maxRecDepth 12000 in
private theorem bH67883 : leafH pl5 7 keyH67883 = true := by decide +kernel
set_option maxHeartbeats 30000000 in
set_option maxRecDepth 12000 in
private theorem bH66530 : leafH pl5 8 keyH66530 = true := by decide +kernel
set_option maxHeartbeats 30000000 in
set_option maxRecDepth 12000 in
private theorem bH68222 : leafH pl5 5 keyH68222 = true := by decide +kernel
set_option maxHeartbeats 30000000 in
set_option maxRecDepth 12000 in
private theorem bH68223 : leafH pl5 5 keyH68223 = true := by decide +kernel
set_option maxHeartbeats 30000000 in
set_option maxRecDepth 12000 in
private theorem bH68224 : leafH pl5 5 keyH68224 = true := by decide +kernel
set_option maxHeartbeats 30000000 in
set_option maxRecDepth 12000 in
private theorem bH68243 : leafH pl5 5 keyH68243 = true := by decide +kernel
set_option maxHeartbeats 30000000 in
set_option maxRecDepth 12000 in
private theorem bH68244 : leafH pl5 5 keyH68244 = true := by decide +kernel
set_option maxHeartbeats 30000000 in
set_option maxRecDepth 12000 in
private theorem bH68245 : leafH pl5 5 keyH68245 = true := by decide +kernel
set_option maxHeartbeats 30000000 in
set_option maxRecDepth 12000 in
private theorem bH68246 : leafH pl5 5 keyH68246 = true := by decide +kernel
set_option maxHeartbeats 30000000 in
set_option maxRecDepth 12000 in
private theorem bH68247 : leafH pl5 5 keyH68247 = true := by decide +kernel
set_option maxHeartbeats 30000000 in
set_option maxRecDepth 12000 in
private theorem bH68248 : leafH pl5 5 keyH68248 = true := by decide +kernel
set_option maxHeartbeats 30000000 in
set_option maxRecDepth 12000 in
private theorem bH68249 : leafH pl5 5 keyH68249 = true := by decide +kernel
set_option maxHeartbeats 30000000 in
set_option maxRecDepth 12000 in
private theorem bH68250 : leafH pl5 5 keyH68250 = true := by decide +kernel
set_option maxHeartbeats 30000000 in
set_option maxRecDepth 12000 in
private theorem bH68255 : leafH pl5 5 keyH68255 = true := by decide +kernel
set_option maxHeartbeats 30000000 in
set_option maxRecDepth 12000 in
private theorem bH68251 : leafH pl5 5 keyH68251 = true := by decide +kernel
set_option maxHeartbeats 30000000 in
set_option maxRecDepth 12000 in
private theorem bH68256 : leafH pl5 5 keyH68256 = true := by decide +kernel
set_option maxHeartbeats 30000000 in
set_option maxRecDepth 12000 in
private theorem bH68254 : leafH pl5 5 keyH68254 = true := by decide +kernel
set_option maxHeartbeats 30000000 in
set_option maxRecDepth 12000 in
private theorem bH68252 : leafH pl5 5 keyH68252 = true := by decide +kernel
set_option maxHeartbeats 30000000 in
set_option maxRecDepth 12000 in
private theorem bH68253 : leafH pl5 5 keyH68253 = true := by decide +kernel
set_option maxHeartbeats 30000000 in
set_option maxRecDepth 12000 in
private theorem bH68225 : leafH pl5 5 keyH68225 = true := by decide +kernel
set_option maxHeartbeats 30000000 in
set_option maxRecDepth 12000 in
private theorem bH68257 : leafH pl5 5 keyH68257 = true := by decide +kernel
set_option maxHeartbeats 30000000 in
set_option maxRecDepth 12000 in
private theorem bH68258 : leafH pl5 5 keyH68258 = true := by decide +kernel
set_option maxHeartbeats 30000000 in
set_option maxRecDepth 12000 in
private theorem bH68259 : leafH pl5 5 keyH68259 = true := by decide +kernel
set_option maxHeartbeats 30000000 in
set_option maxRecDepth 12000 in
private theorem bH68260 : leafH pl5 5 keyH68260 = true := by decide +kernel
set_option maxHeartbeats 30000000 in
set_option maxRecDepth 12000 in
private theorem bH68261 : leafH pl5 5 keyH68261 = true := by decide +kernel
set_option maxHeartbeats 30000000 in
set_option maxRecDepth 12000 in
private theorem bH68262 : leafH pl5 5 keyH68262 = true := by decide +kernel
set_option maxHeartbeats 30000000 in
set_option maxRecDepth 12000 in
private theorem bH68266 : leafH pl5 5 keyH68266 = true := by decide +kernel
set_option maxHeartbeats 30000000 in
set_option maxRecDepth 12000 in
private theorem bH68263 : leafH pl5 5 keyH68263 = true := by decide +kernel
set_option maxHeartbeats 30000000 in
set_option maxRecDepth 12000 in
private theorem bH68264 : leafH pl5 5 keyH68264 = true := by decide +kernel
set_option maxHeartbeats 30000000 in
set_option maxRecDepth 12000 in
private theorem bH68265 : leafH pl5 5 keyH68265 = true := by decide +kernel
set_option maxHeartbeats 30000000 in
set_option maxRecDepth 12000 in
private theorem bH68267 : leafH pl5 5 keyH68267 = true := by decide +kernel
set_option maxHeartbeats 30000000 in
set_option maxRecDepth 12000 in
private theorem bH68268 : leafH pl5 5 keyH68268 = true := by decide +kernel
set_option maxHeartbeats 30000000 in
set_option maxRecDepth 12000 in
private theorem bH68270 : leafH pl5 5 keyH68270 = true := by decide +kernel
set_option maxHeartbeats 30000000 in
set_option maxRecDepth 12000 in
private theorem bH68269 : leafH pl5 5 keyH68269 = true := by decide +kernel
set_option maxHeartbeats 30000000 in
set_option maxRecDepth 12000 in
private theorem bH68271 : leafH pl5 5 keyH68271 = true := by decide +kernel
set_option maxHeartbeats 30000000 in
set_option maxRecDepth 12000 in
private theorem bH68242 : leafH pl5 5 keyH68242 = true := by decide +kernel
set_option maxHeartbeats 30000000 in
set_option maxRecDepth 12000 in
private theorem bH68241 : leafH pl5 5 keyH68241 = true := by decide +kernel
set_option maxHeartbeats 30000000 in
set_option maxRecDepth 12000 in
private theorem bH68272 : leafH pl5 5 keyH68272 = true := by decide +kernel
set_option maxHeartbeats 30000000 in
set_option maxRecDepth 12000 in
private theorem bH68240 : leafH pl5 5 keyH68240 = true := by decide +kernel
set_option maxHeartbeats 30000000 in
set_option maxRecDepth 12000 in
private theorem bH68239 : leafH pl5 5 keyH68239 = true := by decide +kernel
set_option maxHeartbeats 30000000 in
set_option maxRecDepth 12000 in
private theorem bH68273 : leafH pl5 5 keyH68273 = true := by decide +kernel
set_option maxHeartbeats 30000000 in
set_option maxRecDepth 12000 in
private theorem bH68274 : leafH pl5 5 keyH68274 = true := by decide +kernel
set_option maxHeartbeats 30000000 in
set_option maxRecDepth 12000 in
private theorem bH68238 : leafH pl5 5 keyH68238 = true := by decide +kernel
set_option maxHeartbeats 30000000 in
set_option maxRecDepth 12000 in
private theorem bH68275 : leafH pl5 5 keyH68275 = true := by decide +kernel
set_option maxHeartbeats 30000000 in
set_option maxRecDepth 12000 in
private theorem bH68276 : leafH pl5 5 keyH68276 = true := by decide +kernel
set_option maxHeartbeats 30000000 in
set_option maxRecDepth 12000 in
private theorem bH68277 : leafH pl5 5 keyH68277 = true := by decide +kernel
set_option maxHeartbeats 30000000 in
set_option maxRecDepth 12000 in
private theorem bH68278 : leafH pl5 5 keyH68278 = true := by decide +kernel
set_option maxHeartbeats 30000000 in
set_option maxRecDepth 12000 in
private theorem bH68279 : leafH pl5 5 keyH68279 = true := by decide +kernel
set_option maxHeartbeats 30000000 in
set_option maxRecDepth 12000 in
private theorem bH68237 : leafH pl5 5 keyH68237 = true := by decide +kernel
set_option maxHeartbeats 30000000 in
set_option maxRecDepth 12000 in
private theorem bH68280 : leafH pl5 5 keyH68280 = true := by decide +kernel
set_option maxHeartbeats 30000000 in
set_option maxRecDepth 12000 in
private theorem bH68281 : leafH pl5 5 keyH68281 = true := by decide +kernel
set_option maxHeartbeats 30000000 in
set_option maxRecDepth 12000 in
private theorem bH68282 : leafH pl5 5 keyH68282 = true := by decide +kernel
set_option maxHeartbeats 30000000 in
set_option maxRecDepth 12000 in
private theorem bH68283 : leafH pl5 5 keyH68283 = true := by decide +kernel
set_option maxHeartbeats 30000000 in
set_option maxRecDepth 12000 in
private theorem bH68284 : leafH pl5 5 keyH68284 = true := by decide +kernel
set_option maxHeartbeats 30000000 in
set_option maxRecDepth 12000 in
private theorem bH68285 : leafH pl5 5 keyH68285 = true := by decide +kernel
set_option maxHeartbeats 30000000 in
set_option maxRecDepth 12000 in
private theorem bH68226 : leafH pl5 5 keyH68226 = true := by decide +kernel
set_option maxHeartbeats 30000000 in
set_option maxRecDepth 12000 in
private theorem bH68286 : leafH pl5 5 keyH68286 = true := by decide +kernel
set_option maxHeartbeats 30000000 in
set_option maxRecDepth 12000 in
private theorem bH68287 : leafH pl5 5 keyH68287 = true := by decide +kernel
set_option maxHeartbeats 30000000 in
set_option maxRecDepth 12000 in
private theorem bH68288 : leafH pl5 5 keyH68288 = true := by decide +kernel
set_option maxHeartbeats 30000000 in
set_option maxRecDepth 12000 in
private theorem bH68289 : leafH pl5 5 keyH68289 = true := by decide +kernel
set_option maxHeartbeats 30000000 in
set_option maxRecDepth 12000 in
private theorem bH68236 : leafH pl5 5 keyH68236 = true := by decide +kernel
set_option maxHeartbeats 30000000 in
set_option maxRecDepth 12000 in
private theorem bH68290 : leafH pl5 5 keyH68290 = true := by decide +kernel
set_option maxHeartbeats 30000000 in
set_option maxRecDepth 12000 in
private theorem bH68291 : leafH pl5 5 keyH68291 = true := by decide +kernel
set_option maxHeartbeats 30000000 in
set_option maxRecDepth 12000 in
private theorem bH68235 : leafH pl5 5 keyH68235 = true := by decide +kernel
set_option maxHeartbeats 30000000 in
set_option maxRecDepth 12000 in
private theorem bH68292 : leafH pl5 5 keyH68292 = true := by decide +kernel
set_option maxHeartbeats 30000000 in
set_option maxRecDepth 12000 in
private theorem bH68227 : leafH pl5 5 keyH68227 = true := by decide +kernel
set_option maxHeartbeats 30000000 in
set_option maxRecDepth 12000 in
private theorem bH68293 : leafH pl5 5 keyH68293 = true := by decide +kernel
set_option maxHeartbeats 30000000 in
set_option maxRecDepth 12000 in
private theorem bH68294 : leafH pl5 5 keyH68294 = true := by decide +kernel
set_option maxHeartbeats 30000000 in
set_option maxRecDepth 12000 in
private theorem bH68295 : leafH pl5 5 keyH68295 = true := by decide +kernel
set_option maxHeartbeats 30000000 in
set_option maxRecDepth 12000 in
private theorem bH68296 : leafH pl5 5 keyH68296 = true := by decide +kernel
set_option maxHeartbeats 30000000 in
set_option maxRecDepth 12000 in
private theorem bH68297 : leafH pl5 5 keyH68297 = true := by decide +kernel
set_option maxHeartbeats 30000000 in
set_option maxRecDepth 12000 in
private theorem bH68234 : leafH pl5 5 keyH68234 = true := by decide +kernel
set_option maxHeartbeats 30000000 in
set_option maxRecDepth 12000 in
private theorem bH68298 : leafH pl5 5 keyH68298 = true := by decide +kernel
set_option maxHeartbeats 30000000 in
set_option maxRecDepth 12000 in
private theorem bH68233 : leafH pl5 5 keyH68233 = true := by decide +kernel
set_option maxHeartbeats 30000000 in
set_option maxRecDepth 12000 in
private theorem bH68299 : leafH pl5 5 keyH68299 = true := by decide +kernel
set_option maxHeartbeats 30000000 in
set_option maxRecDepth 12000 in
private theorem bH68300 : leafH pl5 5 keyH68300 = true := by decide +kernel
set_option maxHeartbeats 30000000 in
set_option maxRecDepth 12000 in
private theorem bH68232 : leafH pl5 5 keyH68232 = true := by decide +kernel
set_option maxHeartbeats 30000000 in
set_option maxRecDepth 12000 in
private theorem bH68301 : leafH pl5 5 keyH68301 = true := by decide +kernel
set_option maxHeartbeats 30000000 in
set_option maxRecDepth 12000 in
private theorem bH68302 : leafH pl5 5 keyH68302 = true := by decide +kernel
set_option maxHeartbeats 30000000 in
set_option maxRecDepth 12000 in
private theorem bH68303 : leafH pl5 5 keyH68303 = true := by decide +kernel
set_option maxHeartbeats 30000000 in
set_option maxRecDepth 12000 in
private theorem bH68304 : leafH pl5 5 keyH68304 = true := by decide +kernel
set_option maxHeartbeats 30000000 in
set_option maxRecDepth 12000 in
private theorem bH68305 : leafH pl5 5 keyH68305 = true := by decide +kernel
set_option maxHeartbeats 30000000 in
set_option maxRecDepth 12000 in
private theorem bH68306 : leafH pl5 5 keyH68306 = true := by decide +kernel
set_option maxHeartbeats 30000000 in
set_option maxRecDepth 12000 in
private theorem bH68382 : leafH pl5 5 keyH68382 = true := by decide +kernel
set_option maxHeartbeats 30000000 in
set_option maxRecDepth 12000 in
private theorem bH68383 : leafH pl5 5 keyH68383 = true := by decide +kernel
set_option maxHeartbeats 30000000 in
set_option maxRecDepth 12000 in
private theorem bH68384 : leafH pl5 5 keyH68384 = true := by decide +kernel
set_option maxHeartbeats 30000000 in
set_option maxRecDepth 12000 in
private theorem bH68385 : leafH pl5 5 keyH68385 = true := by decide +kernel
set_option maxHeartbeats 30000000 in
set_option maxRecDepth 12000 in
private theorem bH68386 : leafH pl5 5 keyH68386 = true := by decide +kernel
set_option maxHeartbeats 30000000 in
set_option maxRecDepth 12000 in
private theorem bH68387 : leafH pl5 5 keyH68387 = true := by decide +kernel
set_option maxHeartbeats 30000000 in
set_option maxRecDepth 12000 in
private theorem bH68388 : leafH pl5 5 keyH68388 = true := by decide +kernel
set_option maxHeartbeats 30000000 in
set_option maxRecDepth 12000 in
private theorem bH68389 : leafH pl5 5 keyH68389 = true := by decide +kernel
set_option maxHeartbeats 30000000 in
set_option maxRecDepth 12000 in
private theorem bH68390 : leafH pl5 5 keyH68390 = true := by decide +kernel
set_option maxHeartbeats 30000000 in
set_option maxRecDepth 12000 in
private theorem bH68391 : leafH pl5 5 keyH68391 = true := by decide +kernel
set_option maxHeartbeats 30000000 in
set_option maxRecDepth 12000 in
private theorem bH68392 : leafH pl5 5 keyH68392 = true := by decide +kernel
set_option maxHeartbeats 30000000 in
set_option maxRecDepth 12000 in
private theorem bH68393 : leafH pl5 5 keyH68393 = true := by decide +kernel
set_option maxHeartbeats 30000000 in
set_option maxRecDepth 12000 in
private theorem bH68394 : leafH pl5 5 keyH68394 = true := by decide +kernel
set_option maxHeartbeats 30000000 in
set_option maxRecDepth 12000 in
private theorem bH68396 : leafH pl5 5 keyH68396 = true := by decide +kernel
set_option maxHeartbeats 30000000 in
set_option maxRecDepth 12000 in
private theorem bH68395 : leafH pl5 5 keyH68395 = true := by decide +kernel
set_option maxHeartbeats 30000000 in
set_option maxRecDepth 12000 in
private theorem bH68221 : leafH pl5 6 keyH68221 = true := by decide +kernel
set_option maxHeartbeats 30000000 in
set_option maxRecDepth 12000 in
private theorem bH68379 : leafH pl5 6 keyH68379 = true := by decide +kernel
set_option maxHeartbeats 30000000 in
set_option maxRecDepth 12000 in
private theorem bH68541 : leafH pl5 6 keyH68541 = true := by decide +kernel
set_option maxHeartbeats 30000000 in
set_option maxRecDepth 12000 in
private theorem bH68616 : leafH pl5 6 keyH68616 = true := by decide +kernel
set_option maxHeartbeats 30000000 in
set_option maxRecDepth 12000 in
private theorem bH68482 : leafH pl5 6 keyH68482 = true := by decide +kernel
set_option maxHeartbeats 30000000 in
set_option maxRecDepth 12000 in
private theorem bH68450 : leafH pl5 6 keyH68450 = true := by decide +kernel
set_option maxHeartbeats 30000000 in
set_option maxRecDepth 12000 in
private theorem bH68685 : leafH pl5 6 keyH68685 = true := by decide +kernel
set_option maxHeartbeats 30000000 in
set_option maxRecDepth 12000 in
private theorem bH68721 : leafH pl5 6 keyH68721 = true := by decide +kernel
set_option maxHeartbeats 30000000 in
set_option maxRecDepth 12000 in
private theorem bH68467 : leafH pl5 6 keyH68467 = true := by decide +kernel
set_option maxHeartbeats 30000000 in
set_option maxRecDepth 12000 in
private theorem bH68371 : leafH pl5 6 keyH68371 = true := by decide +kernel
set_option maxHeartbeats 30000000 in
set_option maxRecDepth 12000 in
private theorem bH68524 : leafH pl5 6 keyH68524 = true := by decide +kernel
set_option maxHeartbeats 30000000 in
set_option maxRecDepth 12000 in
private theorem bH68754 : leafH pl5 6 keyH68754 = true := by decide +kernel
set_option maxHeartbeats 30000000 in
set_option maxRecDepth 12000 in
private theorem bH68600 : leafH pl5 6 keyH68600 = true := by decide +kernel
set_option maxHeartbeats 30000000 in
set_option maxRecDepth 12000 in
private theorem bH68786 : leafH pl5 6 keyH68786 = true := by decide +kernel
set_option maxHeartbeats 30000000 in
set_option maxRecDepth 12000 in
private theorem bH68993 : leafH pl5 6 keyH68993 = true := by decide +kernel
set_option maxHeartbeats 30000000 in
set_option maxRecDepth 12000 in
private theorem bH68945 : leafH pl5 6 keyH68945 = true := by decide +kernel
set_option maxHeartbeats 30000000 in
set_option maxRecDepth 12000 in
private theorem bH69429 : leafH pl5 6 keyH69429 = true := by decide +kernel
set_option maxHeartbeats 30000000 in
set_option maxRecDepth 12000 in
private theorem bH70045 : leafH pl5 5 keyH70045 = true := by decide +kernel
set_option maxHeartbeats 30000000 in
set_option maxRecDepth 12000 in
private theorem bH70044 : leafH pl5 6 keyH70044 = true := by decide +kernel
set_option maxHeartbeats 30000000 in
set_option maxRecDepth 12000 in
private theorem bH70638 : leafH pl5 6 keyH70638 = true := by decide +kernel
set_option maxHeartbeats 30000000 in
set_option maxRecDepth 12000 in
private theorem bH71021 : leafH pl5 6 keyH71021 = true := by decide +kernel
set_option maxHeartbeats 30000000 in
set_option maxRecDepth 12000 in
private theorem bH71664 : leafH pl5 6 keyH71664 = true := by decide +kernel
set_option maxHeartbeats 30000000 in
set_option maxRecDepth 12000 in
private theorem bH72036 : leafH pl5 6 keyH72036 = true := by decide +kernel
set_option maxHeartbeats 30000000 in
set_option maxRecDepth 12000 in
private theorem bH69428 : leafH pl5 7 keyH69428 = true := by decide +kernel
set_option maxHeartbeats 30000000 in
set_option maxRecDepth 12000 in
private theorem bH68944 : leafH pl5 7 keyH68944 = true := by decide +kernel
set_option maxHeartbeats 30000000 in
set_option maxRecDepth 12000 in
private theorem bH68220 : leafH pl5 7 keyH68220 = true := by decide +kernel
set_option maxHeartbeats 30000000 in
set_option maxRecDepth 12000 in
private theorem bH72743 : leafH pl5 7 keyH72743 = true := by decide +kernel
set_option maxHeartbeats 30000000 in
set_option maxRecDepth 12000 in
private theorem bH70043 : leafH pl5 7 keyH70043 = true := by decide +kernel
set_option maxHeartbeats 30000000 in
set_option maxRecDepth 12000 in
private theorem bH69232 : leafH pl5 7 keyH69232 = true := by decide +kernel
set_option maxHeartbeats 30000000 in
set_option maxRecDepth 12000 in
private theorem bH71663 : leafH pl5 7 keyH71663 = true := by decide +kernel
set_option maxHeartbeats 30000000 in
set_option maxRecDepth 12000 in
private theorem bH71438 : leafH pl5 7 keyH71438 = true := by decide +kernel
set_option maxHeartbeats 30000000 in
set_option maxRecDepth 12000 in
private theorem bH72500 : leafH pl5 7 keyH72500 = true := by decide +kernel
set_option maxHeartbeats 30000000 in
set_option maxRecDepth 12000 in
private theorem bH73258 : leafH pl5 7 keyH73258 = true := by decide +kernel
set_option maxHeartbeats 30000000 in
set_option maxRecDepth 12000 in
private theorem bH68219 : leafH pl5 8 keyH68219 = true := by decide +kernel
set_option maxHeartbeats 30000000 in
set_option maxRecDepth 12000 in
private theorem bH73690 : leafH pl5 6 keyH73690 = true := by decide +kernel
set_option maxHeartbeats 30000000 in
set_option maxRecDepth 12000 in
private theorem bH74006 : leafH pl5 6 keyH74006 = true := by decide +kernel
set_option maxHeartbeats 30000000 in
set_option maxRecDepth 12000 in
private theorem bH74740 : leafH pl5 6 keyH74740 = true := by decide +kernel
set_option maxHeartbeats 30000000 in
set_option maxRecDepth 12000 in
private theorem bH74005 : leafH pl5 7 keyH74005 = true := by decide +kernel
set_option maxHeartbeats 30000000 in
set_option maxRecDepth 12000 in
private theorem bH74739 : leafH pl5 7 keyH74739 = true := by decide +kernel
set_option maxHeartbeats 30000000 in
set_option maxRecDepth 12000 in
private theorem bH73689 : leafH pl5 7 keyH73689 = true := by decide +kernel
set_option maxHeartbeats 30000000 in
set_option maxRecDepth 12000 in
private theorem bH75337 : leafH pl5 7 keyH75337 = true := by decide +kernel
set_option maxHeartbeats 30000000 in
set_option maxRecDepth 12000 in
private theorem bH75718 : leafH pl5 7 keyH75718 = true := by decide +kernel
set_option maxHeartbeats 30000000 in
set_option maxRecDepth 12000 in
private theorem bH74639 : leafH pl5 7 keyH74639 = true := by decide +kernel
set_option maxHeartbeats 30000000 in
set_option maxRecDepth 12000 in
private theorem bH73688 : leafH pl5 8 keyH73688 = true := by decide +kernel
set_option maxHeartbeats 30000000 in
set_option maxRecDepth 12000 in
private theorem bH76255 : leafH pl5 6 keyH76255 = true := by decide +kernel
set_option maxHeartbeats 30000000 in
set_option maxRecDepth 12000 in
private theorem bH76287 : leafH pl5 6 keyH76287 = true := by decide +kernel
set_option maxHeartbeats 30000000 in
set_option maxRecDepth 12000 in
private theorem bH76224 : leafH pl5 6 keyH76224 = true := by decide +kernel
set_option maxHeartbeats 30000000 in
set_option maxRecDepth 12000 in
private theorem bH76346 : leafH pl5 6 keyH76346 = true := by decide +kernel
set_option maxHeartbeats 30000000 in
set_option maxRecDepth 12000 in
private theorem bH76201 : leafH pl5 6 keyH76201 = true := by decide +kernel
set_option maxHeartbeats 30000000 in
set_option maxRecDepth 12000 in
private theorem bH76320 : leafH pl5 6 keyH76320 = true := by decide +kernel
set_option maxHeartbeats 30000000 in
set_option maxRecDepth 12000 in
private theorem bH76380 : leafH pl5 6 keyH76380 = true := by decide +kernel
set_option maxHeartbeats 30000000 in
set_option maxRecDepth 12000 in
private theorem bH76395 : leafH pl5 6 keyH76395 = true := by decide +kernel
set_option maxHeartbeats 30000000 in
set_option maxRecDepth 12000 in
private theorem bH76185 : leafH pl5 6 keyH76185 = true := by decide +kernel
set_option maxHeartbeats 30000000 in
set_option maxRecDepth 12000 in
private theorem bH76415 : leafH pl5 6 keyH76415 = true := by decide +kernel
set_option maxHeartbeats 30000000 in
set_option maxRecDepth 12000 in
private theorem bH76180 : leafH pl5 6 keyH76180 = true := by decide +kernel
set_option maxHeartbeats 30000000 in
set_option maxRecDepth 12000 in
private theorem bH76876 : leafH pl5 7 keyH76876 = true := by decide +kernel
set_option maxHeartbeats 30000000 in
set_option maxRecDepth 12000 in
private theorem bH76179 : leafH pl5 7 keyH76179 = true := by decide +kernel
set_option maxHeartbeats 30000000 in
set_option maxRecDepth 12000 in
private theorem bH77266 : leafH pl5 7 keyH77266 = true := by decide +kernel
set_option maxHeartbeats 30000000 in
set_option maxRecDepth 12000 in
private theorem bH76510 : leafH pl5 7 keyH76510 = true := by decide +kernel
set_option maxHeartbeats 30000000 in
set_option maxRecDepth 12000 in
private theorem bH76671 : leafH pl5 7 keyH76671 = true := by decide +kernel
set_option maxHeartbeats 30000000 in
set_option maxRecDepth 12000 in
private theorem bH77571 : leafH pl5 7 keyH77571 = true := by decide +kernel
set_option maxHeartbeats 30000000 in
set_option maxRecDepth 12000 in
private theorem bH76782 : leafH pl5 7 keyH76782 = true := by decide +kernel
set_option maxHeartbeats 30000000 in
set_option maxRecDepth 12000 in
private theorem bH76178 : leafH pl5 8 keyH76178 = true := by decide +kernel
set_option maxHeartbeats 30000000 in
set_option maxRecDepth 12000 in
private theorem bH78022 : leafH pl5 7 keyH78022 = true := by decide +kernel
set_option maxHeartbeats 30000000 in
set_option maxRecDepth 12000 in
private theorem bH77947 : leafH pl5 8 keyH77947 = true := by decide +kernel
set_option maxHeartbeats 30000000 in
set_option maxRecDepth 12000 in
private theorem bH78536 : leafH pl5 8 keyH78536 = true := by decide +kernel
set_option maxHeartbeats 30000000 in
set_option maxRecDepth 12000 in
private theorem bH78928 : leafH pl5 8 keyH78928 = true := by decide +kernel
set_option maxHeartbeats 30000000 in
set_option maxRecDepth 12000 in
private theorem bH79131 : leafH pl5 8 keyH79131 = true := by decide +kernel
set_option maxHeartbeats 30000000 in
set_option maxRecDepth 12000 in
private theorem bH79211 : leafH pl5 8 keyH79211 = true := by decide +kernel
set_option maxHeartbeats 30000000 in
set_option maxRecDepth 12000 in
private theorem bH79250 : leafH pl5 8 keyH79250 = true := by decide +kernel
set_option maxHeartbeats 30000000 in
set_option maxRecDepth 12000 in
private theorem bH79277 : leafH pl5 8 keyH79277 = true := by decide +kernel
set_option maxHeartbeats 30000000 in
set_option maxRecDepth 12000 in
private theorem bH79283 : leafH pl5 8 keyH79283 = true := by decide +kernel
set_option maxHeartbeats 30000000 in
set_option maxRecDepth 12000 in
private theorem bH79293 : leafH pl5 8 keyH79293 = true := by decide +kernel
set_option maxHeartbeats 30000000 in
set_option maxRecDepth 12000 in
private theorem layer50 : (rows5 0).all (leafH pl5 0) = true := rfl
set_option maxHeartbeats 30000000 in
set_option maxRecDepth 12000 in
private theorem layer51 : (rows5 1).all (leafH pl5 1) = true := rfl
set_option maxHeartbeats 30000000 in
set_option maxRecDepth 12000 in
private theorem layer52 : (rows5 2).all (leafH pl5 2) = true := rfl
set_option maxHeartbeats 30000000 in
set_option maxRecDepth 12000 in
private theorem layer53 : (rows5 3).all (leafH pl5 3) = true := rfl
set_option maxHeartbeats 30000000 in
set_option maxRecDepth 12000 in
private theorem layer54 : (rows5 4).all (leafH pl5 4) = true := rfl
set_option maxHeartbeats 30000000 in
set_option maxRecDepth 12000 in
private theorem layer55 : (rows5 5).all (leafH pl5 5) = true := by
  simp only [rows5,List.all_cons,List.all_nil,Bool.true_and, bH68222, bH68223, bH68224, bH68243, bH68244, bH68245, bH68246, bH68247, bH68248, bH68249, bH68250, bH68255, bH68251, bH68256, bH68254, bH68252, bH68253, bH68225, bH68257, bH68258, bH68259, bH68260, bH68261, bH68262, bH68266, bH68263, bH68264, bH68265, bH68267, bH68268, bH68270, bH68269, bH68271, bH68242, bH68241, bH68272, bH68240, bH68239, bH68273, bH68274, bH68238, bH68275, bH68276, bH68277, bH68278, bH68279, bH68237, bH68280, bH68281, bH68282, bH68283, bH68284, bH68285, bH68226, bH68286, bH68287, bH68288, bH68289, bH68236, bH68290, bH68291, bH68235, bH68292, bH68227, bH68293, bH68294, bH68295, bH68296, bH68297, bH68234, bH68298, bH68233, bH68299, bH68300, bH68232, bH68301, bH68302, bH68303, bH68304, bH68305, bH68306, bH68382, bH68383, bH68384, bH68385, bH68386, bH68387, bH68388, bH68389, bH68390, bH68391, bH68392, bH68393, bH68394, bH68396, bH68395, bH70045]
set_option maxHeartbeats 30000000 in
set_option maxRecDepth 12000 in
private theorem layer56 : (rows5 6).all (leafH pl5 6) = true := by
  simp only [rows5,List.all_cons,List.all_nil,Bool.true_and, bH68221, bH68379, bH68541, bH68616, bH68482, bH68450, bH68685, bH68721, bH68467, bH68371, bH68524, bH68754, bH68600, bH68786, bH68993, bH68945, bH69429, bH70044, bH70638, bH71021, bH71664, bH72036, bH73690, bH74006, bH74740, bH76255, bH76287, bH76224, bH76346, bH76201, bH76320, bH76380, bH76395, bH76185, bH76415, bH76180]
set_option maxHeartbeats 30000000 in
set_option maxRecDepth 12000 in
private theorem layer57 : (rows5 7).all (leafH pl5 7) = true := by
  simp only [rows5,List.all_cons,List.all_nil,Bool.true_and, bH66889, bH66535, bH67476, bH67883, bH69428, bH68944, bH68220, bH72743, bH70043, bH69232, bH71663, bH71438, bH72500, bH73258, bH74005, bH74739, bH73689, bH75337, bH75718, bH74639, bH76876, bH76179, bH77266, bH76510, bH76671, bH77571, bH76782, bH78022]
set_option maxHeartbeats 30000000 in
set_option maxRecDepth 12000 in
private theorem layer58 : (rows5 8).all (leafH pl5 8) = true := by
  simp only [rows5,List.all_cons,List.all_nil,Bool.true_and, bH66530, bH68219, bH73688, bH76178, bH77947, bH78536, bH78928, bH79131, bH79211, bH79250, bH79277, bH79283, bH79293]
set_option maxHeartbeats 30000000 in
set_option maxRecDepth 12000 in
private theorem cert5 : completeH pl5 := by
  intro k hk
  interval_cases k
  · exact layer50
  · exact layer51
  · exact layer52
  · exact layer53
  · exact layer54
  · exact layer55
  · exact layer56
  · exact layer57
  · exact layer58
set_option maxHeartbeats 30000000 in
set_option maxRecDepth 12000 in
private theorem top5 : ([2,3] : List ℕ).all (fun e => (List.range' 1 30 : List ℕ).all (trunkH pl5 e)) = true := by decide +kernel
set_option maxHeartbeats 30000000 in
set_option maxRecDepth 12000 in
theorem tiny5 : Tiny (fun n => 9 ∣ n ∧ ¬81 ∣ n) := by
  refine tiny_of_group ?_ cert5 top5
  intro n e f he te hf tf E2 E4 F2 F3 hs
  refine ⟨(fun hm => False.elim ((by decide : ¬(5:ℕ)=1) hm)),(fun hm => False.elim ((by decide : ¬(5:ℕ)=2) hm)),?_⟩
  have a := E2.mp hs.1; have b := E4.not.mp hs.2
  exact ⟨by simp;omega,List.mem_range'.mpr ⟨f-1,by omega,by omega⟩⟩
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

theorem OMA.solution : OMA.R_Erdos470_erdos_470_variants_odd_weird_10_pow_21_R1_H1_R3_H2_R1.H3 := by
  intro n cap odd ab prim fifteen seven cases _E small
  apply DenseH1.tiny_repackage ab small
  rcases cases with h|h
  · exact DenseH1.tiny3 n cap odd fifteen seven ab prim small h
  · exact DenseH1.tiny5 n cap odd fifteen seven ab prim small h
