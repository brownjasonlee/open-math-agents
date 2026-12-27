import OMAReductions.R_Erdos470_erdos_470_variants_odd_weird_10_pow_21_R1_H1_R3_H2_R1

/-!
Short subset sums for odd primitive abundant multiples of 15 with
no factor 7 below 10^21. This case covers the range where both 3 and 5 divide exactly once.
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
private def keyH38 : TinyKey := (1, 74196330, 73737216, 31, 904625697166532776746648320380374280103671755200316906558262375061821318011)
private def keyH90 : TinyKey := (1, 98130630, 96780096, 41, 904625697166532776746648320380374280103671755200316906558262375061821318011)
private def keyH335 : TinyKey := (1, 345084870, 343719936, 73, 904625697166532776746648320380374280103671755200316906558262375061821318011)
private def keyH309 : TinyKey := (1, 335630490, 334430208, 71, 904625697166532776746648320380374280103671755200316906558262375061821318011)
private def keyH359 : TinyKey := (1, 392356770, 390168576, 83, 904625697166532776746648320380374280103671755200316906558262375061821318011)
private def keyH383 : TinyKey := (1, 458537430, 455196672, 97, 904625697166532776746648320380374280103671755200316906558262375061821318011)
private def keyH410 : TinyKey := (1, 505809330, 501645312, 107, 904625697166532776746648320380374280103671755200316906558262375061821318011)
private def keyH437 : TinyKey := (1, 534172470, 529514496, 113, 904625697166532776746648320380374280103671755200316906558262375061821318011)
private def keyH461 : TinyKey := (1, 600353130, 594542592, 127, 904625697166532776746648320380374280103671755200316906558262375061821318011)
private def keyH668 : TinyKey := (1, 344169930, 341978112, 61, 904625697166532776746648320380374280103671755200316906558262375061821318011)
private def keyH644 : TinyKey := (1, 299032890, 297851904, 53, 904625697166532776746648320380374280103671755200316906558262375061821318011)
private def keyH704 : TinyKey := (1, 400591230, 397135872, 71, 904625697166532776746648320380374280103671755200316906558262375061821318011)
private def keyH737 : TinyKey := (1, 468296790, 463325184, 83, 904625697166532776746648320380374280103671755200316906558262375061821318011)
private def keyH980 : TinyKey := (1, 293848230, 292626432, 47, 904625697166532776746648320380374280103671755200316906558262375061821318011)
private def keyH1013 : TinyKey := (1, 331360770, 329204736, 53, 904625697166532776746648320380374280103671755200316906558262375061821318011)
private def keyH960 : TinyKey := (1, 268839870, 268240896, 43, 904625697166532776746648320380374280103671755200316906558262375061821318011)
private def keyH1049 : TinyKey := (1, 381377490, 377975808, 61, 904625697166532776746648320380374280103671755200316906558262375061821318011)
private def keyH1081 : TinyKey := (1, 443898390, 438939648, 71, 904625697166532776746648320380374280103671755200316906558262375061821318011)
private def keyH1314 : TinyKey := (1, 308182290, 306561024, 47, 904625697166532776746648320380374280103671755200316906558262375061821318011)
private def keyH1347 : TinyKey := (1, 347524710, 344881152, 53, 904625697166532776746648320380374280103671755200316906558262375061821318011)
private def keyH1379 : TinyKey := (1, 399981270, 395974656, 61, 904625697166532776746648320380374280103671755200316906558262375061821318011)
private def keyH1438 : TinyKey := (1, 478666110, 472614912, 73, 904625697166532776746648320380374280103671755200316906558262375061821318011)
private def keyH1662 : TinyKey := (1, 437188830, 431972352, 61, 904625697166532776746648320380374280103671755200316906558262375061821318011)
private def keyH1633 : TinyKey := (1, 379852590, 376233984, 53, 904625697166532776746648320380374280103671755200316906558262375061821318011)
private def keyH634 : TinyKey := (1, 5642130, 5515776, 37, 904625697166532776746648320380374280103671755200316906558262375061821318011)
private def keyH959 : TinyKey := (1, 6252090, 6096384, 41, 904625697166532776746648320380374280103671755200316906558262375061821318011)
private def keyH1313 : TinyKey := (1, 6557070, 6386688, 43, 904625697166532776746648320380374280103671755200316906558262375061821318011)
private def keyH1632 : TinyKey := (1, 7167030, 6967296, 47, 904625697166532776746648320380374280103671755200316906558262375061821318011)
private def keyH1886 : TinyKey := (1, 8081970, 7838208, 53, 904625697166532776746648320380374280103671755200316906558262375061821318011)
private def keyH307 : TinyKey := (1, 4727190, 4644864, 31, 904625697166532776746648320380374280103671755200316906558262375061821318011)
private def keyH2089 : TinyKey := (1, 9301890, 8999424, 61, 904625697166532776746648320380374280103671755200316906558262375061821318011)
private def keyH2221 : TinyKey := (1, 10826790, 10450944, 71, 904625697166532776746648320380374280103671755200316906558262375061821318011)
private def keyH2455 : TinyKey := (1, 108725370, 107025408, 31, 904625697166532776746648320380374280103671755200316906558262375061821318011)
private def keyH2668 : TinyKey := (1, 311789010, 308883456, 41, 904625697166532776746648320380374280103671755200316906558262375061687100283)
private def keyH2703 : TinyKey := (1, 326998230, 323592192, 43, 904625697166532776746648320380374280103671755200316906558262375061687100283)
private def keyH2921 : TinyKey := (1, 8426730, 8128512, 41, 904625697166532776746648320380374280103671755200316906558262375061687100283)
private def keyH2667 : TinyKey := (1, 7604610, 7354368, 37, 904625697166532776746648320380374280103671755200316906558262375061687100283)
private def keyH3130 : TinyKey := (1, 8837790, 8515584, 43, 904625697166532776746648320380374280103671755200316906558262375061687100283)
private def keyH3689 : TinyKey := (1, 10057710, 9652608, 41, 904625697166532776746648320380374280103671755200316906558262375061687100283)
private def keyH305 : TinyKey := (1, 152490, 145152, 23, 904625697166532776746648320380374280103671755200316906558262375061821318011)
private def keyH3688 : TinyKey := (1, 245310, 229824, 37, 904625697166532776746648320380374280103671755200316906558262375061687100283)
private def keyH2666 : TinyKey := (1, 205530, 193536, 31, 904625697166532776746648320380374280103671755200316906558262375061687100283)
private def keyH4242 : TinyKey := (1, 271830, 254016, 41, 904625697166532776746648320380374280103671755200316906558262375061687100283)
private def keyH37 : TinyKey := (1, 2393430, 2304288, 19, 904625697166532776746648320380374280103671755200316906558262375061821318011)
private def keyH2454 : TinyKey := (1, 3507270, 3344544, 23, 904625697166532776746648320380374280103671755200316906558262375061821318011)
private def keyH4655 : TinyKey := (1, 285090, 266112, 43, 904625697166532776746648320380374280103671755200316906558262375061687100283)
private def keyH3588 : TinyKey := (1, 6371430, 6005664, 31, 904625697166532776746648320380374280103671755200316906558262375061687100283)
private def keyH4910 : TinyKey := (1, 311610, 290304, 47, 904625697166532776746648320380374280103671755200316906558262375061687100283)
private def keyH5277 : TinyKey := (1, 80362230, 79220736, 31, 904625697166532776746648320380374280103671755200316906558262375061821318011)
private def keyH5276 : TinyKey := (1, 2592330, 2475648, 23, 904625697166532776746648320380374280103671755200316906558262375061821318011)
private def keyH5558 : TinyKey := (1, 3494010, 3300864, 31, 904625697166532776746648320380374280103671755200316906558262375061687100283)
private def keyH5227 : TinyKey := (1, 40688310, 39300912, 19, 904625697166532776746648320380374280103671755200316906558262375061821318011)
private def keyH5504 : TinyKey := (1, 59623590, 57043056, 23, 904625697166532776746648320380374280103671755200316906558262375061821318011)
private def keyH5226 : TinyKey := (1, 112710, 103152, 17, 904625697166532776746648320380374280103671755200316906558262375061687100283)
private def keyH6204 : TinyKey := (1, 61453470, 60715008, 31, 904625697166532776746648320380374280103671755200316906558262375061821318011)
private def keyH6203 : TinyKey := (1, 1982370, 1897344, 23, 904625697166532776746648320380374280103671755200316906558262375061821318011)
private def keyH6498 : TinyKey := (1, 2671890, 2529792, 31, 904625697166532776746648320380374280103671755200316906558262375061687100283)
private def keyH6427 : TinyKey := (1, 45594510, 43717968, 23, 904625697166532776746648320380374280103671755200316906558262375061821318011)
private def keyH6145 : TinyKey := (1, 31114590, 30120336, 19, 904625697166532776746648320380374280103671755200316906558262375061821318011)
private def keyH7031 : TinyKey := (1, 33700290, 32360256, 23, 904625697166532776746648320380374280103671755200316906558262375061821318011)
private def keyH6144 : TinyKey := (1, 86190, 79056, 17, 904625697166532776746648320380374280103671755200316906558262375061687100283)
private def keyH7554 : TinyKey := (1, 297085710, 291962880, 43, 904625697166532776746648320380374280103671755200316906558262375060747551611)
private def keyH7513 : TinyKey := (1, 283267770, 278691840, 41, 904625697166532776746648320380374280103671755200316906558262375060747551611)
private def keyH7510 : TinyKey := (1, 6908970, 6635520, 31, 904625697166532776746648320380374280103671755200316906558262375060747551611)
private def keyH7863 : TinyKey := (1, 9137670, 8709120, 41, 904625697166532776746648320380374280103671755200316906558253367861492810619)
private def keyH8063 : TinyKey := (1, 9583410, 9123840, 43, 904625697166532776746648320380374280103671755200316906558253367861492810619)
private def keyH8227 : TinyKey := (1, 10474890, 9953280, 47, 904625697166532776746648320380374280103671755200316906558262375060747551611)
private def keyH7509 : TinyKey := (1, 222870, 207360, 23, 904625697166532776746648320380374280103671755200316906558253367861492810619)
private def keyH8936 : TinyKey := (1, 300390, 276480, 31, 904625697166532776746648320380374280103671755200316906558262375060210680699)
private def keyH9543 : TinyKey := (1, 397290, 362880, 41, 904625697166532776746648320380374280103671755200316906558253086383831745403)
private def keyH8702 : TinyKey := (1, 5126010, 4777920, 23, 904625697166532776746648320380374280103671755200316906558253367861492810619)
private def keyH9931 : TinyKey := (1, 416670, 380160, 43, 904625697166532776746648320380374280103671755200316906558252241958901613435)
private def keyH10190 : TinyKey := (1, 455430, 414720, 47, 904625697166532776746648320380374280103671755200316906558261741739365598075)
private def keyH10515 : TinyKey := (1, 4234530, 3950208, 23, 904625697166532776746648320380374280103671755200316906558253367861492810619)
private def keyH11440 : TinyKey := (1, 363630, 331776, 31, 904625697166532776746648320380374280103671755200314488669729657654979036027)
private def keyH11996 : TinyKey := (1, 434010, 393984, 37, 904625697166532776746648320380374280103671755200316906558261249143660839803)
private def keyH12337 : TinyKey := (1, 480930, 435456, 41, 904625697166532776746648320380374280103671755200316906558253367844312941435)
private def keyH12596 : TinyKey := (1, 504390, 456192, 43, 904625697166532776746648320380374280103671755200316906558252241944406098811)
private def keyH7508 : TinyKey := (1, 9690, 8640, 19, 904625697166532776746648320380374280103671755200316906539804442354029396859)
private def keyH10514 : TinyKey := (1, 184110, 164592, 19, 904625697166532776746648320380374280103671755200316906539804442354029396859)
private def keyH11371 : TinyKey := (1, 11730, 10368, 23, 904625697166532776746648320380374280103671755200314488665107838520210195323)
private def keyH13371 : TinyKey := (1, 15810, 13824, 31, 904515267539987461029134377119889404757705620314822039191538957425164911483)
private def keyH12909 : TinyKey := (1, 269790, 238896, 23, 904625697166532776746648320380374280103671755200314488665107838520210195323)
private def keyH11105 : TinyKey := (1, 3498090, 3127680, 19, 904625697166532776746648320380374280103671755200316906539804442354029396859)
private def keyH13823 : TinyKey := (1, 18870, 16416, 37, 904625697166532776746600429893294973384142095984299074999531103243024171899)
private def keyH13246 : TinyKey := (1, 428910, 376272, 29, 904625697166532776746648320380374280103671755200311164151107589413789467515)
private def keyH14234 : TinyKey := (1, 3788790, 3536640, 23, 904625697166532776746648320380374280103671755200316906558253367861492810619)
private def keyH14233 : TinyKey := (1, 164730, 147360, 19, 904625697166532776746648320380374280103671755200316906539804442354029396859)
private def keyH15168 : TinyKey := (1, 199410, 176832, 23, 904625697166532776746648320380374280103671755200314488665107838520210195323)
private def keyH14884 : TinyKey := (1, 3129870, 2807208, 19, 904625697166532776746648320380374280103671755200316906539804442354029396859)
private def keyH15464 : TinyKey := (1, 4586430, 4074504, 23, 904625697166532776746648320380374280103671755200314488665107838520210195323)
private def keyH15943 : TinyKey := (1, 2800410, 2505600, 19, 904625697166532776746648320380374280103671755200316906539804442354029396859)
private def keyH35 : TinyKey := (1, 390, 336, 13, 4851745839485693370188880685293595032281979)
private def keyH6143 : TinyKey := (1, 5070, 4392, 13, 4851745839485693370188880685293595032281979)
private def keyH7507 : TinyKey := (1, 510, 432, 17, 333374366704850088655171042085136931783540091100562299)
private def keyH14232 : TinyKey := (1, 8670, 7368, 17, 333374366704850088655171042085136931783540091100562299)
private def keyH15942 : TinyKey := (1, 147390, 125280, 17, 333374366704850088655171042085136931783540091100562299)
private def keyH1 : TinyKey := (1, 30, 24, 7, 29197179)
private def rows1 : ℕ → List TinyKey
  | 3 => [keyH335, keyH309, keyH359, keyH383, keyH410, keyH437, keyH461, keyH668, keyH644, keyH704, keyH737, keyH980, keyH1013, keyH960, keyH1049, keyH1081, keyH1314, keyH1347, keyH1379, keyH1438, keyH1662, keyH1633, keyH2668, keyH2703, keyH7554, keyH7513]
  | 4 => [keyH38, keyH90, keyH634, keyH959, keyH1313, keyH1632, keyH1886, keyH307, keyH2089, keyH2221, keyH2455, keyH2921, keyH2667, keyH3130, keyH3689, keyH5277, keyH6204, keyH7510, keyH7863, keyH8063, keyH8227]
  | 5 => [keyH305, keyH3688, keyH2666, keyH4242, keyH37, keyH2454, keyH4655, keyH3588, keyH4910, keyH5276, keyH5558, keyH5227, keyH5504, keyH6203, keyH6498, keyH6427, keyH6145, keyH7031, keyH7509, keyH8936, keyH9543, keyH8702, keyH9931, keyH10190, keyH10515, keyH11440, keyH11996, keyH12337, keyH12596, keyH14234]
  | 6 => [keyH5226, keyH6144, keyH7508, keyH10514, keyH11371, keyH13371, keyH12909, keyH11105, keyH13823, keyH13246, keyH14233, keyH15168, keyH14884, keyH15464, keyH15943]
  | 7 => [keyH35, keyH6143, keyH7507, keyH14232, keyH15942]
  | 8 => [keyH1]
  | _ => []
private def flags1 : ℕ → ℕ
  | 3 => 851132707957868299972163810603422547513659791173576122069689304014749200730067893014996367271998561346238618263395670448101826431859128111565625618333696
  | 4 => 381072821083625791245547836290127010927519028962509077735015404232139002168137401431827767419684142281484418269789145589947978904694530508800
  | 5 => 13093571796830218429138521486692382014608571456763243248892902630905462133039259030065685846173178980711113735395931267397847062928887649376842314416128
  | 6 => 5169543212971652760065068560567844717955631915997449479561714601685018428856537083353133100541372903655734908331429986304
  | 7 => 1598335257761788022467377781656622876939851495714051087806298549258188253162314096852841709188059816339508804908725584890735784467801251334951403522
  | 8 => 1073741824
  | _ => 0
private def pl1 : TinyPlan := ⟨rows1,flags1,1⟩

section
set_option maxHeartbeats 30000000 in
set_option maxRecDepth 12000 in
private theorem bH38 : leafH pl1 4 keyH38 = true := by decide +kernel
set_option maxHeartbeats 30000000 in
set_option maxRecDepth 12000 in
private theorem bH90 : leafH pl1 4 keyH90 = true := by decide +kernel
set_option maxHeartbeats 30000000 in
set_option maxRecDepth 12000 in
private theorem bH335 : leafH pl1 3 keyH335 = true := by decide +kernel
set_option maxHeartbeats 30000000 in
set_option maxRecDepth 12000 in
private theorem bH309 : leafH pl1 3 keyH309 = true := by decide +kernel
set_option maxHeartbeats 30000000 in
set_option maxRecDepth 12000 in
private theorem bH359 : leafH pl1 3 keyH359 = true := by decide +kernel
set_option maxHeartbeats 30000000 in
set_option maxRecDepth 12000 in
private theorem bH383 : leafH pl1 3 keyH383 = true := by decide +kernel
set_option maxHeartbeats 30000000 in
set_option maxRecDepth 12000 in
private theorem bH410 : leafH pl1 3 keyH410 = true := by decide +kernel
set_option maxHeartbeats 30000000 in
set_option maxRecDepth 12000 in
private theorem bH437 : leafH pl1 3 keyH437 = true := by decide +kernel
set_option maxHeartbeats 30000000 in
set_option maxRecDepth 12000 in
private theorem bH461 : leafH pl1 3 keyH461 = true := by decide +kernel
set_option maxHeartbeats 30000000 in
set_option maxRecDepth 12000 in
private theorem bH668 : leafH pl1 3 keyH668 = true := by decide +kernel
set_option maxHeartbeats 30000000 in
set_option maxRecDepth 12000 in
private theorem bH644 : leafH pl1 3 keyH644 = true := by decide +kernel
set_option maxHeartbeats 30000000 in
set_option maxRecDepth 12000 in
private theorem bH704 : leafH pl1 3 keyH704 = true := by decide +kernel
set_option maxHeartbeats 30000000 in
set_option maxRecDepth 12000 in
private theorem bH737 : leafH pl1 3 keyH737 = true := by decide +kernel
set_option maxHeartbeats 30000000 in
set_option maxRecDepth 12000 in
private theorem bH980 : leafH pl1 3 keyH980 = true := by decide +kernel
set_option maxHeartbeats 30000000 in
set_option maxRecDepth 12000 in
private theorem bH1013 : leafH pl1 3 keyH1013 = true := by decide +kernel
set_option maxHeartbeats 30000000 in
set_option maxRecDepth 12000 in
private theorem bH960 : leafH pl1 3 keyH960 = true := by decide +kernel
set_option maxHeartbeats 30000000 in
set_option maxRecDepth 12000 in
private theorem bH1049 : leafH pl1 3 keyH1049 = true := by decide +kernel
set_option maxHeartbeats 30000000 in
set_option maxRecDepth 12000 in
private theorem bH1081 : leafH pl1 3 keyH1081 = true := by decide +kernel
set_option maxHeartbeats 30000000 in
set_option maxRecDepth 12000 in
private theorem bH1314 : leafH pl1 3 keyH1314 = true := by decide +kernel
set_option maxHeartbeats 30000000 in
set_option maxRecDepth 12000 in
private theorem bH1347 : leafH pl1 3 keyH1347 = true := by decide +kernel
set_option maxHeartbeats 30000000 in
set_option maxRecDepth 12000 in
private theorem bH1379 : leafH pl1 3 keyH1379 = true := by decide +kernel
set_option maxHeartbeats 30000000 in
set_option maxRecDepth 12000 in
private theorem bH1438 : leafH pl1 3 keyH1438 = true := by decide +kernel
set_option maxHeartbeats 30000000 in
set_option maxRecDepth 12000 in
private theorem bH1662 : leafH pl1 3 keyH1662 = true := by decide +kernel
set_option maxHeartbeats 30000000 in
set_option maxRecDepth 12000 in
private theorem bH1633 : leafH pl1 3 keyH1633 = true := by decide +kernel
set_option maxHeartbeats 30000000 in
set_option maxRecDepth 12000 in
private theorem bH634 : leafH pl1 4 keyH634 = true := by decide +kernel
set_option maxHeartbeats 30000000 in
set_option maxRecDepth 12000 in
private theorem bH959 : leafH pl1 4 keyH959 = true := by decide +kernel
set_option maxHeartbeats 30000000 in
set_option maxRecDepth 12000 in
private theorem bH1313 : leafH pl1 4 keyH1313 = true := by decide +kernel
set_option maxHeartbeats 30000000 in
set_option maxRecDepth 12000 in
private theorem bH1632 : leafH pl1 4 keyH1632 = true := by decide +kernel
set_option maxHeartbeats 30000000 in
set_option maxRecDepth 12000 in
private theorem bH1886 : leafH pl1 4 keyH1886 = true := by decide +kernel
set_option maxHeartbeats 30000000 in
set_option maxRecDepth 12000 in
private theorem bH307 : leafH pl1 4 keyH307 = true := by decide +kernel
set_option maxHeartbeats 30000000 in
set_option maxRecDepth 12000 in
private theorem bH2089 : leafH pl1 4 keyH2089 = true := by decide +kernel
set_option maxHeartbeats 30000000 in
set_option maxRecDepth 12000 in
private theorem bH2221 : leafH pl1 4 keyH2221 = true := by decide +kernel
set_option maxHeartbeats 30000000 in
set_option maxRecDepth 12000 in
private theorem bH2455 : leafH pl1 4 keyH2455 = true := by decide +kernel
set_option maxHeartbeats 30000000 in
set_option maxRecDepth 12000 in
private theorem bH2668 : leafH pl1 3 keyH2668 = true := by decide +kernel
set_option maxHeartbeats 30000000 in
set_option maxRecDepth 12000 in
private theorem bH2703 : leafH pl1 3 keyH2703 = true := by decide +kernel
set_option maxHeartbeats 30000000 in
set_option maxRecDepth 12000 in
private theorem bH2921 : leafH pl1 4 keyH2921 = true := by decide +kernel
set_option maxHeartbeats 30000000 in
set_option maxRecDepth 12000 in
private theorem bH2667 : leafH pl1 4 keyH2667 = true := by decide +kernel
set_option maxHeartbeats 30000000 in
set_option maxRecDepth 12000 in
private theorem bH3130 : leafH pl1 4 keyH3130 = true := by decide +kernel
set_option maxHeartbeats 30000000 in
set_option maxRecDepth 12000 in
private theorem bH3689 : leafH pl1 4 keyH3689 = true := by decide +kernel
set_option maxHeartbeats 30000000 in
set_option maxRecDepth 12000 in
private theorem bH305 : leafH pl1 5 keyH305 = true := by decide +kernel
set_option maxHeartbeats 30000000 in
set_option maxRecDepth 12000 in
private theorem bH3688 : leafH pl1 5 keyH3688 = true := by decide +kernel
set_option maxHeartbeats 30000000 in
set_option maxRecDepth 12000 in
private theorem bH2666 : leafH pl1 5 keyH2666 = true := by decide +kernel
set_option maxHeartbeats 30000000 in
set_option maxRecDepth 12000 in
private theorem bH4242 : leafH pl1 5 keyH4242 = true := by decide +kernel
set_option maxHeartbeats 30000000 in
set_option maxRecDepth 12000 in
private theorem bH37 : leafH pl1 5 keyH37 = true := by decide +kernel
set_option maxHeartbeats 30000000 in
set_option maxRecDepth 12000 in
private theorem bH2454 : leafH pl1 5 keyH2454 = true := by decide +kernel
set_option maxHeartbeats 30000000 in
set_option maxRecDepth 12000 in
private theorem bH4655 : leafH pl1 5 keyH4655 = true := by decide +kernel
set_option maxHeartbeats 30000000 in
set_option maxRecDepth 12000 in
private theorem bH3588 : leafH pl1 5 keyH3588 = true := by decide +kernel
set_option maxHeartbeats 30000000 in
set_option maxRecDepth 12000 in
private theorem bH4910 : leafH pl1 5 keyH4910 = true := by decide +kernel
set_option maxHeartbeats 30000000 in
set_option maxRecDepth 12000 in
private theorem bH5277 : leafH pl1 4 keyH5277 = true := by decide +kernel
set_option maxHeartbeats 30000000 in
set_option maxRecDepth 12000 in
private theorem bH5276 : leafH pl1 5 keyH5276 = true := by decide +kernel
set_option maxHeartbeats 30000000 in
set_option maxRecDepth 12000 in
private theorem bH5558 : leafH pl1 5 keyH5558 = true := by decide +kernel
set_option maxHeartbeats 30000000 in
set_option maxRecDepth 12000 in
private theorem bH5227 : leafH pl1 5 keyH5227 = true := by decide +kernel
set_option maxHeartbeats 30000000 in
set_option maxRecDepth 12000 in
private theorem bH5504 : leafH pl1 5 keyH5504 = true := by decide +kernel
set_option maxHeartbeats 30000000 in
set_option maxRecDepth 12000 in
private theorem bH5226 : leafH pl1 6 keyH5226 = true := by decide +kernel
set_option maxHeartbeats 30000000 in
set_option maxRecDepth 12000 in
private theorem bH6204 : leafH pl1 4 keyH6204 = true := by decide +kernel
set_option maxHeartbeats 30000000 in
set_option maxRecDepth 12000 in
private theorem bH6203 : leafH pl1 5 keyH6203 = true := by decide +kernel
set_option maxHeartbeats 30000000 in
set_option maxRecDepth 12000 in
private theorem bH6498 : leafH pl1 5 keyH6498 = true := by decide +kernel
set_option maxHeartbeats 30000000 in
set_option maxRecDepth 12000 in
private theorem bH6427 : leafH pl1 5 keyH6427 = true := by decide +kernel
set_option maxHeartbeats 30000000 in
set_option maxRecDepth 12000 in
private theorem bH6145 : leafH pl1 5 keyH6145 = true := by decide +kernel
set_option maxHeartbeats 30000000 in
set_option maxRecDepth 12000 in
private theorem bH7031 : leafH pl1 5 keyH7031 = true := by decide +kernel
set_option maxHeartbeats 30000000 in
set_option maxRecDepth 12000 in
private theorem bH6144 : leafH pl1 6 keyH6144 = true := by decide +kernel
set_option maxHeartbeats 30000000 in
set_option maxRecDepth 12000 in
private theorem bH7554 : leafH pl1 3 keyH7554 = true := by decide +kernel
set_option maxHeartbeats 30000000 in
set_option maxRecDepth 12000 in
private theorem bH7513 : leafH pl1 3 keyH7513 = true := by decide +kernel
set_option maxHeartbeats 30000000 in
set_option maxRecDepth 12000 in
private theorem bH7510 : leafH pl1 4 keyH7510 = true := by decide +kernel
set_option maxHeartbeats 30000000 in
set_option maxRecDepth 12000 in
private theorem bH7863 : leafH pl1 4 keyH7863 = true := by decide +kernel
set_option maxHeartbeats 30000000 in
set_option maxRecDepth 12000 in
private theorem bH8063 : leafH pl1 4 keyH8063 = true := by decide +kernel
set_option maxHeartbeats 30000000 in
set_option maxRecDepth 12000 in
private theorem bH8227 : leafH pl1 4 keyH8227 = true := by decide +kernel
set_option maxHeartbeats 30000000 in
set_option maxRecDepth 12000 in
private theorem bH7509 : leafH pl1 5 keyH7509 = true := by decide +kernel
set_option maxHeartbeats 30000000 in
set_option maxRecDepth 12000 in
private theorem bH8936 : leafH pl1 5 keyH8936 = true := by decide +kernel
set_option maxHeartbeats 30000000 in
set_option maxRecDepth 12000 in
private theorem bH9543 : leafH pl1 5 keyH9543 = true := by decide +kernel
set_option maxHeartbeats 30000000 in
set_option maxRecDepth 12000 in
private theorem bH8702 : leafH pl1 5 keyH8702 = true := by decide +kernel
set_option maxHeartbeats 30000000 in
set_option maxRecDepth 12000 in
private theorem bH9931 : leafH pl1 5 keyH9931 = true := by decide +kernel
set_option maxHeartbeats 30000000 in
set_option maxRecDepth 12000 in
private theorem bH10190 : leafH pl1 5 keyH10190 = true := by decide +kernel
set_option maxHeartbeats 30000000 in
set_option maxRecDepth 12000 in
private theorem bH10515 : leafH pl1 5 keyH10515 = true := by decide +kernel
set_option maxHeartbeats 30000000 in
set_option maxRecDepth 12000 in
private theorem bH11440 : leafH pl1 5 keyH11440 = true := by decide +kernel
set_option maxHeartbeats 30000000 in
set_option maxRecDepth 12000 in
private theorem bH11996 : leafH pl1 5 keyH11996 = true := by decide +kernel
set_option maxHeartbeats 30000000 in
set_option maxRecDepth 12000 in
private theorem bH12337 : leafH pl1 5 keyH12337 = true := by decide +kernel
set_option maxHeartbeats 30000000 in
set_option maxRecDepth 12000 in
private theorem bH12596 : leafH pl1 5 keyH12596 = true := by decide +kernel
set_option maxHeartbeats 30000000 in
set_option maxRecDepth 12000 in
private theorem bH7508 : leafH pl1 6 keyH7508 = true := by decide +kernel
set_option maxHeartbeats 30000000 in
set_option maxRecDepth 12000 in
private theorem bH10514 : leafH pl1 6 keyH10514 = true := by decide +kernel
set_option maxHeartbeats 30000000 in
set_option maxRecDepth 12000 in
private theorem bH11371 : leafH pl1 6 keyH11371 = true := by decide +kernel
set_option maxHeartbeats 30000000 in
set_option maxRecDepth 12000 in
private theorem bH13371 : leafH pl1 6 keyH13371 = true := by decide +kernel
set_option maxHeartbeats 30000000 in
set_option maxRecDepth 12000 in
private theorem bH12909 : leafH pl1 6 keyH12909 = true := by decide +kernel
set_option maxHeartbeats 30000000 in
set_option maxRecDepth 12000 in
private theorem bH11105 : leafH pl1 6 keyH11105 = true := by decide +kernel
set_option maxHeartbeats 30000000 in
set_option maxRecDepth 12000 in
private theorem bH13823 : leafH pl1 6 keyH13823 = true := by decide +kernel
set_option maxHeartbeats 30000000 in
set_option maxRecDepth 12000 in
private theorem bH13246 : leafH pl1 6 keyH13246 = true := by decide +kernel
set_option maxHeartbeats 30000000 in
set_option maxRecDepth 12000 in
private theorem bH14234 : leafH pl1 5 keyH14234 = true := by decide +kernel
set_option maxHeartbeats 30000000 in
set_option maxRecDepth 12000 in
private theorem bH14233 : leafH pl1 6 keyH14233 = true := by decide +kernel
set_option maxHeartbeats 30000000 in
set_option maxRecDepth 12000 in
private theorem bH15168 : leafH pl1 6 keyH15168 = true := by decide +kernel
set_option maxHeartbeats 30000000 in
set_option maxRecDepth 12000 in
private theorem bH14884 : leafH pl1 6 keyH14884 = true := by decide +kernel
set_option maxHeartbeats 30000000 in
set_option maxRecDepth 12000 in
private theorem bH15464 : leafH pl1 6 keyH15464 = true := by decide +kernel
set_option maxHeartbeats 30000000 in
set_option maxRecDepth 12000 in
private theorem bH15943 : leafH pl1 6 keyH15943 = true := by decide +kernel
set_option maxHeartbeats 30000000 in
set_option maxRecDepth 12000 in
private theorem bH35 : leafH pl1 7 keyH35 = true := by decide +kernel
set_option maxHeartbeats 30000000 in
set_option maxRecDepth 12000 in
private theorem bH6143 : leafH pl1 7 keyH6143 = true := by decide +kernel
set_option maxHeartbeats 30000000 in
set_option maxRecDepth 12000 in
private theorem bH7507 : leafH pl1 7 keyH7507 = true := by decide +kernel
set_option maxHeartbeats 30000000 in
set_option maxRecDepth 12000 in
private theorem bH14232 : leafH pl1 7 keyH14232 = true := by decide +kernel
set_option maxHeartbeats 30000000 in
set_option maxRecDepth 12000 in
private theorem bH15942 : leafH pl1 7 keyH15942 = true := by decide +kernel
set_option maxHeartbeats 30000000 in
set_option maxRecDepth 12000 in
private theorem bH1 : leafH pl1 8 keyH1 = true := by decide +kernel
set_option maxHeartbeats 30000000 in
set_option maxRecDepth 12000 in
private theorem layer10 : (rows1 0).all (leafH pl1 0) = true := rfl
set_option maxHeartbeats 30000000 in
set_option maxRecDepth 12000 in
private theorem layer11 : (rows1 1).all (leafH pl1 1) = true := rfl
set_option maxHeartbeats 30000000 in
set_option maxRecDepth 12000 in
private theorem layer12 : (rows1 2).all (leafH pl1 2) = true := rfl
set_option maxHeartbeats 30000000 in
set_option maxRecDepth 12000 in
private theorem layer13 : (rows1 3).all (leafH pl1 3) = true := by
  simp only [rows1,List.all_cons,List.all_nil,Bool.true_and, bH335, bH309, bH359, bH383, bH410, bH437, bH461, bH668, bH644, bH704, bH737, bH980, bH1013, bH960, bH1049, bH1081, bH1314, bH1347, bH1379, bH1438, bH1662, bH1633, bH2668, bH2703, bH7554, bH7513]
set_option maxHeartbeats 30000000 in
set_option maxRecDepth 12000 in
private theorem layer14 : (rows1 4).all (leafH pl1 4) = true := by
  simp only [rows1,List.all_cons,List.all_nil,Bool.true_and, bH38, bH90, bH634, bH959, bH1313, bH1632, bH1886, bH307, bH2089, bH2221, bH2455, bH2921, bH2667, bH3130, bH3689, bH5277, bH6204, bH7510, bH7863, bH8063, bH8227]
set_option maxHeartbeats 30000000 in
set_option maxRecDepth 12000 in
private theorem layer15 : (rows1 5).all (leafH pl1 5) = true := by
  simp only [rows1,List.all_cons,List.all_nil,Bool.true_and, bH305, bH3688, bH2666, bH4242, bH37, bH2454, bH4655, bH3588, bH4910, bH5276, bH5558, bH5227, bH5504, bH6203, bH6498, bH6427, bH6145, bH7031, bH7509, bH8936, bH9543, bH8702, bH9931, bH10190, bH10515, bH11440, bH11996, bH12337, bH12596, bH14234]
set_option maxHeartbeats 30000000 in
set_option maxRecDepth 12000 in
private theorem layer16 : (rows1 6).all (leafH pl1 6) = true := by
  simp only [rows1,List.all_cons,List.all_nil,Bool.true_and, bH5226, bH6144, bH7508, bH10514, bH11371, bH13371, bH12909, bH11105, bH13823, bH13246, bH14233, bH15168, bH14884, bH15464, bH15943]
set_option maxHeartbeats 30000000 in
set_option maxRecDepth 12000 in
private theorem layer17 : (rows1 7).all (leafH pl1 7) = true := by
  simp only [rows1,List.all_cons,List.all_nil,Bool.true_and, bH35, bH6143, bH7507, bH14232, bH15942]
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
private theorem top1 : ([1] : List ℕ).all (fun e => ([1] : List ℕ).all (trunkH pl1 e)) = true := by decide +kernel
set_option maxHeartbeats 30000000 in
set_option maxRecDepth 12000 in
theorem tiny1 : Tiny (fun n => ¬9 ∣ n ∧ ¬25 ∣ n ∧ 17 ∣ n) := by
  refine tiny_of_group ?_ cert1 top1
  intro n e f he te hf tf E2 E4 F2 F3 hs
  refine ⟨(fun _ => hs.2.2),(fun hm => False.elim ((by decide : ¬(1:ℕ)=2) hm)),?_⟩
  have a := E2.not.mp hs.1; have b := F2.not.mp hs.2.1
  simp only [List.mem_singleton];omega
end
end DenseH1

namespace DenseH1
private def keyH16889 : TinyKey := (1, 107024415810, 107017666560, 431, 904625697166532776746648320380374280103671755200316906558262375060747576187)
private def keyH16888 : TinyKey := (1, 104541250710, 104540405760, 421, 904625697166532776746648320380374280103671755200316906558262375060747576187)
private def keyH16890 : TinyKey := (1, 109010947890, 108999475200, 439, 904625697166532776746648320380374280103671755200316906558262375060747576187)
private def keyH16923 : TinyKey := (1, 178539570690, 178362777600, 719, 904625697166532776746648320380374280103671755200316906558262375060747576187)
private def keyH16919 : TinyKey := (1, 167117011230, 166967377920, 673, 904625697166532776746648320380374280103671755200316906558262375060747576187)
private def keyH16920 : TinyKey := (1, 168110277270, 167958282240, 677, 904625697166532776746648320380374280103671755200316906558262375060747576187)
private def keyH16922 : TinyKey := (1, 176056405590, 175885516800, 709, 904625697166532776746648320380374280103671755200316906558262375060747576187)
private def keyH16921 : TinyKey := (1, 171586708410, 171426447360, 691, 904625697166532776746648320380374280103671755200316906558262375060747576187)
private def keyH16924 : TinyKey := (1, 182016001830, 181830942720, 733, 904625697166532776746648320380374280103671755200316906558262375060747576187)
private def keyH16926 : TinyKey := (1, 188968864110, 188767272960, 761, 904625697166532776746648320380374280103671755200316906558262375060747576187)
private def keyH16928 : TinyKey := (1, 191948662230, 191739985920, 773, 904625697166532776746648320380374280103671755200316906558262375060747576187)
private def keyH16925 : TinyKey := (1, 187975598070, 187776368640, 757, 904625697166532776746648320380374280103671755200316906558262375060747576187)
private def keyH16927 : TinyKey := (1, 190955396190, 190749081600, 769, 904625697166532776746648320380374280103671755200316906558262375060747576187)
private def keyH16929 : TinyKey := (1, 195425093370, 195208151040, 787, 904625697166532776746648320380374280103671755200316906558262375060747576187)
private def keyH16930 : TinyKey := (1, 204364487730, 204126289920, 823, 904625697166532776746648320380374280103671755200316906558262375060747576187)
private def keyH16931 : TinyKey := (1, 205854386790, 205612646400, 829, 904625697166532776746648320380374280103671755200316906558262375060747576187)
private def keyH16975 : TinyKey := (1, 70284138990, 70230343680, 251, 904625697166532776746648320380374280103671755200316906558262375060747576187)
private def keyH16971 : TinyKey := (1, 280016490, 278691840, 53, 904625697166532776746648320380374280103671755200316906558262375060747576187)
private def keyH16887 : TinyKey := (1, 248316510, 247726080, 47, 904625697166532776746648320380374280103671755200316906558262375060747576187)
private def keyH17045 : TinyKey := (1, 311716470, 309657600, 59, 904625697166532776746648320380374280103671755200316906558262375060747576187)
private def keyH17106 : TinyKey := (1, 353983110, 350945280, 67, 904625697166532776746648320380374280103671755200316906558262375060747576187)
private def keyH17198 : TinyKey := (1, 385683090, 381911040, 73, 904625697166532776746648320380374280103671755200316906558262375060747576187)
private def keyH17154 : TinyKey := (1, 375116430, 371589120, 71, 904625697166532776746648320380374280103671755200316906558262375060747576187)
private def keyH17240 : TinyKey := (1, 417383070, 412876800, 79, 904625697166532776746648320380374280103671755200316906558262375060747576187)
private def keyH17279 : TinyKey := (1, 438516390, 433520640, 83, 904625697166532776746648320380374280103671755200316906558262375060747576187)
private def keyH17316 : TinyKey := (1, 470216370, 464486400, 89, 904625697166532776746648320380374280103671755200316906558262375060747576187)
private def keyH16873 : TinyKey := (1, 227183190, 227082240, 43, 904625697166532776746648320380374280103671755200316906558262375060747576187)
private def keyH17352 : TinyKey := (1, 512483010, 505774080, 97, 904625697166532776746648320380374280103671755200316906558262375060747576187)
private def keyH17385 : TinyKey := (1, 533616330, 526417920, 101, 904625697166532776746648320380374280103671755200316906558262375060747576187)
private def keyH17978 : TinyKey := (1, 426245430, 419973120, 61, 904625697166532776746648320380374280103671755200316906558262375060747576187)
private def keyH17811 : TinyKey := (1, 300468090, 298045440, 43, 904625697166532776746648320380374280103671755200316906558262375060747576187)
private def keyH17861 : TinyKey := (1, 328418610, 325140480, 47, 904625697166532776746648320380374280103671755200316906558262375060747576187)
private def keyH17938 : TinyKey := (1, 412270170, 406425600, 59, 904625697166532776746648320380374280103671755200316906558262375060747576187)
private def keyH17901 : TinyKey := (1, 370344390, 365783040, 53, 904625697166532776746648320380374280103671755200316906558262375060747576187)
private def keyH18018 : TinyKey := (1, 468171210, 460615680, 67, 904625697166532776746648320380374280103671755200316906558262375060747576187)
private def keyH18374 : TinyKey := (1, 344439030, 340623360, 47, 904625697166532776746648320380374280103671755200316906558262375060747576187)
private def keyH18449 : TinyKey := (1, 432380910, 425779200, 59, 904625697166532776746648320380374280103671755200316906558262375060747576187)
private def keyH18412 : TinyKey := (1, 388409970, 383201280, 53, 904625697166532776746648320380374280103671755200316906558262375060747576187)
private def keyH18489 : TinyKey := (1, 447037890, 439971840, 61, 904625697166532776746648320380374280103671755200316906558262375060747576187)
private def keyH18527 : TinyKey := (1, 491008830, 482549760, 67, 904625697166532776746648320380374280103671755200316906558262375060747576187)
private def keyH18854 : TinyKey := (1, 424541130, 418037760, 53, 904625697166532776746648320380374280103671755200316906558261812110794154875)
private def keyH18893 : TinyKey := (1, 472602390, 464486400, 59, 904625697166532776746648320380374280103671755200316906558261812110794154875)
private def keyH18931 : TinyKey := (1, 488622810, 479969280, 61, 904625697166532776746648320380374280103671755200316906558261812110794154875)
private def keyH16872 : TinyKey := (1, 5283330, 5160960, 31, 904625697166532776746648320380374280103671755200316906558262375060747576187)
private def keyH17810 : TinyKey := (1, 6987630, 6773760, 41, 904625697166532776746648320380374280103671755200316906558262375060747576187)
private def keyH19239 : TinyKey := (1, 9032790, 8709120, 53, 904625697166532776746648320380374280103671755200316906558261812110794154875)
private def keyH18373 : TinyKey := (1, 7328490, 7096320, 43, 904625697166532776746648320380374280103671755200316906558262375060747576187)
private def keyH18853 : TinyKey := (1, 8010210, 7741440, 47, 904625697166532776746648320380374280103671755200316906558261812110794154875)
private def keyH19525 : TinyKey := (1, 10055370, 9676800, 59, 904625697166532776746648320380374280103671755200316906558261812110794154875)
private def keyH19751 : TinyKey := (1, 10396230, 9999360, 61, 904625697166532776746648320380374280103671755200316906558261812110794154875)
private def keyH19924 : TinyKey := (1, 11418810, 10967040, 67, 904625697166532776746648320380374280103671755200316906558261812110794154875)
private def keyH20062 : TinyKey := (1, 12100530, 11612160, 71, 904625697166532776746648320380374280103671755200316906558261812110794154875)
private def keyH20173 : TinyKey := (1, 12441390, 11934720, 73, 904625697166532776746648320380374280103671755200316906558261812110794154875)
private def keyH20467 : TinyKey := (1, 121516590, 118917120, 31, 904625697166532776746648320380374280103671755200316906558262375060747576187)
private def keyH20863 : TinyKey := (1, 9418110, 9031680, 41, 904625697166532776746648320380374280103671755200316906558262375060680467323)
private def keyH21142 : TinyKey := (1, 9877530, 9461760, 43, 904625697166532776746648320380374280103671755200316906558262375060680467323)
private def keyH21378 : TinyKey := (1, 10796370, 10321920, 47, 904625697166532776746648320380374280103671755200316906558262375060680467323)
private def keyH21552 : TinyKey := (1, 12174630, 11612160, 53, 904625697166532776746648320380374280103671755200316906558262375060680467323)
private def keyH22273 : TinyKey := (1, 13063830, 12418560, 43, 904625697166532776746648320380374280103671755200316906558262375060680467323)
private def keyH22442 : TinyKey := (1, 14279070, 13547520, 47, 904625697166532776746648320380374280103671755200316906558262375060680467323)
private def keyH16871 : TinyKey := (1, 170430, 161280, 23, 904625697166532776746648320380374280103671755200316906558261812110794154875)
private def keyH23063 : TinyKey := (1, 318630, 295680, 43, 904625697166532776746648320380374280103671755200316906558262375060680467323)
private def keyH20466 : TinyKey := (1, 3919890, 3716160, 23, 904625697166532776746648320380374280103671755200316906558261812110794154875)
private def keyH20841 : TinyKey := (1, 229710, 215040, 31, 904625697166532776746648320380374280103671755200316906558262375060680467323)
private def keyH22272 : TinyKey := (1, 303810, 282240, 41, 904625697166532776746648320380374280103671755200316906558262375060680467323)
private def keyH23614 : TinyKey := (1, 348270, 322560, 47, 904625697166532776746648320380374280103671755200316906558261741741982868347)
private def keyH22004 : TinyKey := (1, 7121010, 6672960, 31, 904625697166532776746648320380374280103671755200316906558262375060680467323)
private def keyH20736 : TinyKey := (1, 90157470, 85478400, 23, 904625697166532776746648320380374280103671755200316906558261812110794154875)
private def keyH23965 : TinyKey := (1, 392730, 362880, 53, 904625697166532776746648320380374280103671755200316906558261741741982868347)
private def keyH22163 : TinyKey := (1, 10144290, 9455040, 37, 904625697166532776746648320380374280103671755200316906558261812110727046011)
private def keyH22945 : TinyKey := (1, 12456210, 11578560, 41, 904625697166532776746648320380374280103671755200316906558262375060680467323)
private def keyH24193 : TinyKey := (1, 437190, 403200, 59, 904625697166532776746648320380374280103671755200316906558261741741982868347)
private def keyH24515 : TinyKey := (1, 100383270, 98316288, 31, 904625697166532776746648320380374280103671755200316906558262375060747576187)
private def keyH24568 : TinyKey := (1, 132764970, 129040128, 41, 904625697166532776746648320380374280103671755200316906558262375060747576187)
private def keyH24514 : TinyKey := (1, 3238170, 3072384, 23, 904625697166532776746648320380374280103671755200316906558261812110794154875)
private def keyH24909 : TinyKey := (1, 4364490, 4096512, 31, 904625697166532776746648320380374280103671755200316906558262375060680467323)
private def keyH24805 : TinyKey := (1, 74477910, 70792848, 23, 904625697166532776746648320380374280103671755200316906558261812110794154875)
private def keyH25144 : TinyKey := (1, 5772390, 5376672, 41, 904625697166532776746648320380374280103671755200316906558262375060680467323)
private def keyH26082 : TinyKey := (1, 10288590, 9805824, 37, 904625697166532776746648320380374280103671755200316906558262375060714021755)
private def keyH26311 : TinyKey := (1, 11400870, 10838016, 41, 904625697166532776746648320380374280103671755200316906558262375060714021755)
private def keyH26499 : TinyKey := (1, 11957010, 11354112, 43, 904625697166532776746648320380374280103671755200316906558262375060714021755)
private def keyH27200 : TinyKey := (1, 13607490, 12870144, 41, 904625697166532776746648320380374280103671755200316906558262375026354283387)
private def keyH26081 : TinyKey := (1, 278070, 258048, 31, 904625697166532776746648320380374280103671755200316906558262375060714021755)
private def keyH27868 : TinyKey := (1, 367770, 338688, 41, 904625697166532776746648320380374280103671755200316906558262375026354283387)
private def keyH27199 : TinyKey := (1, 331890, 306432, 37, 904625697166532776746648320380374280103671755200316906558261812076400862075)
private def keyH28426 : TinyKey := (1, 385710, 354816, 43, 904625697166532776746648320380374280103671755200316906558261249126447440763)
private def keyH28814 : TinyKey := (1, 421590, 387072, 47, 904625697166532776746648320380374280103671755200316906558261812076400862075)
private def keyH27054 : TinyKey := (1, 8620170, 8007552, 31, 904625697166532776746648320380374280103671755200316906558262375060714021755)
private def keyH29070 : TinyKey := (1, 475410, 435456, 53, 904625697166532776746648320380374280103671755200316906539813942102784467835)
private def keyH27779 : TinyKey := (1, 12279930, 11346048, 37, 904625697166532776746648320380374280103671755200316906558261812076400862075)
private def keyH29445 : TinyKey := (1, 6395610, 5945856, 31, 904625697166532776746648320380374280103671755200316906558262375060714021755)
private def keyH30121 : TinyKey := (1, 447330, 408576, 37, 904625697166532776746648320380374280103671755200316906558262375060512695163)
private def keyH30499 : TinyKey := (1, 495690, 451584, 41, 904625697166532776746648320380374280103671755200316906558262374785634788219)
private def keyH30813 : TinyKey := (1, 519870, 473088, 43, 904625697166532776746648320380374280103671755200316906558262372586611532667)
private def keyH31441 : TinyKey := (1, 591630, 536256, 41, 904625697166532776746648320380374280103671755200316906558262375026152956795)
private def keyH25622 : TinyKey := (1, 2675010, 2432640, 19, 904625697166532776746648320380374280103671755200316906558261741741982868347)
private def keyH24513 : TinyKey := (1, 140790, 128016, 19, 904625697166532776746648320380374280103671755200316906558261741741982868347)
private def keyH16870 : TinyKey := (1, 7410, 6720, 19, 904625697166532776746648320380374280103671755200316906558261741741982868347)
private def keyH26077 : TinyKey := (1, 8970, 8064, 23, 904625697166532776746648320380374280103671755200316906539813942102784467835)
private def keyH29443 : TinyKey := (1, 206310, 185808, 23, 904625697166532776746648320380374280103671755200316906539813942102784467835)
private def keyH30120 : TinyKey := (1, 12090, 10752, 31, 904625697166532776746648320380374255603341336853133304822431016873881494395)
private def keyH31440 : TinyKey := (1, 14430, 12768, 37, 904625697166532776746648320380374280103671755200316906539815068002489983867)
private def keyH32126 : TinyKey := (1, 15990, 14112, 41, 904625697113876630912369727031415266261836539032203778582987905400012006267)
private def keyH31248 : TinyKey := (1, 374790, 333648, 31, 904625697166532776746648320380374255603341336853133304822431016873881494395)
private def keyH29952 : TinyKey := (1, 4745130, 4273920, 23, 904625697166532776746648320380374280103671755200316906539813942102784467835)
private def keyH32569 : TinyKey := (1, 16770, 14784, 43, 904625697166532776746648319626787498354924937996590154531786293542658237307)
private def keyH32945 : TinyKey := (1, 90839190, 88542720, 41, 904625697166532776746648320380374280103671755200316906558262375060747576187)
private def keyH32865 : TinyKey := (1, 68683290, 67461120, 31, 904625697166532776746648320380374280103671755200316906558262375060747576187)
private def keyH33003 : TinyKey := (1, 95270370, 92759040, 43, 904625697166532776746648320380374280103671755200316906558262375060747576187)
private def keyH32904 : TinyKey := (1, 2129181990, 2093402880, 31, 904625697166532776746648320380374280103671755200316906558262375060747576187)
private def keyH32864 : TinyKey := (1, 2215590, 2108160, 23, 904625697166532776746648320380374280103671755200316906558261812110794154875)
private def keyH33432 : TinyKey := (1, 2986230, 2810880, 31, 904625697166532776746648320380374280103671755200316906558262375060680467323)
private def keyH33258 : TinyKey := (1, 50958570, 48575520, 23, 904625697166532776746648320380374280103671755200316906558261812110794154875)
private def keyH33774 : TinyKey := (1, 3949530, 3689280, 41, 904625697166532776746648320380374280103671755200316906558262375060680467323)
private def keyH34259 : TinyKey := (1, 42096210, 40160448, 23, 904625697166532776746648320380374280103671755200316906558261812110794154875)
private def keyH34824 : TinyKey := (1, 3614910, 3373056, 31, 904625697166532776746648320380374280103671755200316906558262375060714021755)
private def keyH34822 : TinyKey := (1, 116610, 105408, 23, 904625697166532776746648320380374280103671755200316906539813942102784467835)
private def keyH32863 : TinyKey := (1, 96330, 87840, 19, 904625697166532776746648320380374280103671755200316906558261741741982868347)
private def keyH34258 : TinyKey := (1, 1830270, 1673352, 19, 904625697166532776746648320380374280103671755200316906558261741741982868347)
private def keyH35533 : TinyKey := (1, 2682030, 2428776, 23, 904625697166532776746648320380374280103671755200316906539813942102784467835)
private def keyH35820 : TinyKey := (1, 157170, 140544, 31, 904625697166532776746648320380374255603341336853133304822431016873881494395)
private def keyH34715 : TinyKey := (1, 34775130, 31798080, 19, 904625697166532776746648320380374280103671755200316906558261741741982868347)
private def keyH36440 : TinyKey := (1, 28802670, 27417600, 23, 904625697166532776746648320380374280103671755200316906558261812110794154875)
private def keyH36439 : TinyKey := (1, 1252290, 1142400, 19, 904625697166532776746648320380374280103671755200316906558261741741982868347)
private def keyH37277 : TinyKey := (1, 1515930, 1370880, 23, 904625697166532776746648320380374280103671755200316906539813942102784467835)
private def keyH37777 : TinyKey := (1, 2043210, 1827840, 31, 904625697166532776746648320380374255603341336853133304822431016873881494395)
private def keyH37141 : TinyKey := (1, 23793510, 21762720, 19, 904625697166532776746648320380374280103671755200316906558261741741982868347)
private def keyH38725 : TinyKey := (1, 406410, 368640, 31, 904625697166532776746648320380374280103671755200316906392241678388771521403)
private def keyH39174 : TinyKey := (1, 537510, 483840, 41, 904625697166532776746648320380374280103671755200316904197011579554204844923)
private def keyH38724 : TinyKey := (1, 13110, 11520, 23, 904625697166532776746648320380374279720854092414261132338897463054432043899)
private def keyH39929 : TinyKey := (1, 17670, 15360, 31, 904625697166532776746648320380374280103671714634017973885692187933266510715)
private def keyH40391 : TinyKey := (1, 249090, 219456, 23, 904625697166532776746648320380374279720854092414261132338897463054432043899)
private def keyH41274 : TinyKey := (1, 21390, 18432, 31, 904625697166532776746648320380374280103671755197744838383748993386935059323)
private def keyH16869 : TinyKey := (1, 390, 336, 13, 4851745839485693370188880685293595032281979)
private def keyH38723 : TinyKey := (1, 570, 480, 19, 87391706659258625055956461939414344812222890754194875974523)
private def keyH32862 : TinyKey := (1, 5070, 4392, 13, 4851745839485693370188880685293595032281979)
private def keyH38235 : TinyKey := (1, 856830, 742584, 13, 4851745839485693370188880685293595032281979)
private def keyH36438 : TinyKey := (1, 65910, 57120, 13, 4851745839485693370188880685293595032281979)
private def keyH41180 : TinyKey := (1, 690, 576, 23, 6005511487026413641953682409911006429670838554383453984612109132858235)
private def keyH40390 : TinyKey := (1, 10830, 9144, 19, 87391706659258625055956461939414344812222890754194875974523)
private def keyH41784 : TinyKey := (1, 15870, 13272, 23, 6005511487026413641953682409911006429670838554383453984612109132858235)
private def keyH40899 : TinyKey := (1, 205770, 173760, 19, 87391706659258625055956461939414344812222890754194875974523)
private def keyH38569 : TinyKey := (1, 11138790, 9653616, 13, 4851745839485693370188880685293595032281979)
private def keyH42122 : TinyKey := (1, 25230, 20904, 29, 684618728869890674028132900045833123801911381197554253466450611714251391867)
private def keyH42263 : TinyKey := (1, 930, 768, 31, 452312848586130039358552894601830863811104234896550557311787510795375313787)
private def keyH41088 : TinyKey := (1, 3909630, 3301464, 19, 87391706659258625055956461939414344812222890754194875974523)
private def keyH16812 : TinyKey := (1, 30, 24, 7, 29197179)
private def rows2 : ℕ → List TinyKey
  | 2 => [keyH16889, keyH16888, keyH16890, keyH16923, keyH16919, keyH16920, keyH16922, keyH16921, keyH16924, keyH16926, keyH16928, keyH16925, keyH16927, keyH16929, keyH16930, keyH16931, keyH16975]
  | 3 => [keyH16971, keyH16887, keyH17045, keyH17106, keyH17198, keyH17154, keyH17240, keyH17279, keyH17316, keyH16873, keyH17352, keyH17385, keyH17978, keyH17811, keyH17861, keyH17938, keyH17901, keyH18018, keyH18374, keyH18449, keyH18412, keyH18489, keyH18527, keyH18854, keyH18893, keyH18931]
  | 4 => [keyH16872, keyH17810, keyH19239, keyH18373, keyH18853, keyH19525, keyH19751, keyH19924, keyH20062, keyH20173, keyH20467, keyH20863, keyH21142, keyH21378, keyH21552, keyH22273, keyH22442, keyH24515, keyH24568, keyH26082, keyH26311, keyH26499, keyH27200, keyH32945, keyH32865, keyH33003, keyH32904]
  | 5 => [keyH16871, keyH23063, keyH20466, keyH20841, keyH22272, keyH23614, keyH22004, keyH20736, keyH23965, keyH22163, keyH22945, keyH24193, keyH24514, keyH24909, keyH24805, keyH25144, keyH26081, keyH27868, keyH27199, keyH28426, keyH28814, keyH27054, keyH29070, keyH27779, keyH29445, keyH30121, keyH30499, keyH30813, keyH31441, keyH32864, keyH33432, keyH33258, keyH33774, keyH34259, keyH34824, keyH36440, keyH38725, keyH39174]
  | 6 => [keyH25622, keyH24513, keyH16870, keyH26077, keyH29443, keyH30120, keyH31440, keyH32126, keyH31248, keyH29952, keyH32569, keyH34822, keyH32863, keyH34258, keyH35533, keyH35820, keyH34715, keyH36439, keyH37277, keyH37777, keyH37141, keyH38724, keyH39929, keyH40391, keyH41274]
  | 7 => [keyH16869, keyH38723, keyH32862, keyH38235, keyH36438, keyH41180, keyH40390, keyH41784, keyH40899, keyH38569, keyH42122, keyH42263, keyH41088]
  | 8 => [keyH16812]
  | _ => []
private def flags2 : ℕ → ℕ
  | 2 => 381072821105676545623481081751149272555362649036890676058125617201869619180442138173973771838648005120607341797349658828100943339724434571776
  | 3 => 204586919090697263062014821165887874253484146261591182188647329180406253567091355051710518828696908783945860310599519869963517461350258355730972213760
  | 4 => 104748502672027366456424497570275925441000745755422679330603319869275164574177424550298109341016648879260903387068882564375435019502913475810188928745472
  | 5 => 111295280675328134541862814673145156762785754501441560106605014777371686321931156516560356184348138499536955772991511035673681955532709670353727119167568
  | 6 => 12486994201263968925611004728838791618455052666480168737704655728062696025247948261208813919856219806110655918741320645127179912540015960235446272
  | 7 => 1598335257761788022472793152152952593462465603835413485587006524880569890362873861923426396069037233873457540689459226687745046819815515380059734018
  | 8 => 1073741824
  | _ => 0
private def pl2 : TinyPlan := ⟨rows2,flags2,2⟩

section
set_option maxHeartbeats 30000000 in
set_option maxRecDepth 12000 in
private theorem bH16889 : leafH pl2 2 keyH16889 = true := by decide +kernel
set_option maxHeartbeats 30000000 in
set_option maxRecDepth 12000 in
private theorem bH16888 : leafH pl2 2 keyH16888 = true := by decide +kernel
set_option maxHeartbeats 30000000 in
set_option maxRecDepth 12000 in
private theorem bH16890 : leafH pl2 2 keyH16890 = true := by decide +kernel
set_option maxHeartbeats 30000000 in
set_option maxRecDepth 12000 in
private theorem bH16923 : leafH pl2 2 keyH16923 = true := by decide +kernel
set_option maxHeartbeats 30000000 in
set_option maxRecDepth 12000 in
private theorem bH16919 : leafH pl2 2 keyH16919 = true := by decide +kernel
set_option maxHeartbeats 30000000 in
set_option maxRecDepth 12000 in
private theorem bH16920 : leafH pl2 2 keyH16920 = true := by decide +kernel
set_option maxHeartbeats 30000000 in
set_option maxRecDepth 12000 in
private theorem bH16922 : leafH pl2 2 keyH16922 = true := by decide +kernel
set_option maxHeartbeats 30000000 in
set_option maxRecDepth 12000 in
private theorem bH16921 : leafH pl2 2 keyH16921 = true := by decide +kernel
set_option maxHeartbeats 30000000 in
set_option maxRecDepth 12000 in
private theorem bH16924 : leafH pl2 2 keyH16924 = true := by decide +kernel
set_option maxHeartbeats 30000000 in
set_option maxRecDepth 12000 in
private theorem bH16926 : leafH pl2 2 keyH16926 = true := by decide +kernel
set_option maxHeartbeats 30000000 in
set_option maxRecDepth 12000 in
private theorem bH16928 : leafH pl2 2 keyH16928 = true := by decide +kernel
set_option maxHeartbeats 30000000 in
set_option maxRecDepth 12000 in
private theorem bH16925 : leafH pl2 2 keyH16925 = true := by decide +kernel
set_option maxHeartbeats 30000000 in
set_option maxRecDepth 12000 in
private theorem bH16927 : leafH pl2 2 keyH16927 = true := by decide +kernel
set_option maxHeartbeats 30000000 in
set_option maxRecDepth 12000 in
private theorem bH16929 : leafH pl2 2 keyH16929 = true := by decide +kernel
set_option maxHeartbeats 30000000 in
set_option maxRecDepth 12000 in
private theorem bH16930 : leafH pl2 2 keyH16930 = true := by decide +kernel
set_option maxHeartbeats 30000000 in
set_option maxRecDepth 12000 in
private theorem bH16931 : leafH pl2 2 keyH16931 = true := by decide +kernel
set_option maxHeartbeats 30000000 in
set_option maxRecDepth 12000 in
private theorem bH16975 : leafH pl2 2 keyH16975 = true := by decide +kernel
set_option maxHeartbeats 30000000 in
set_option maxRecDepth 12000 in
private theorem bH16971 : leafH pl2 3 keyH16971 = true := by decide +kernel
set_option maxHeartbeats 30000000 in
set_option maxRecDepth 12000 in
private theorem bH16887 : leafH pl2 3 keyH16887 = true := by decide +kernel
set_option maxHeartbeats 30000000 in
set_option maxRecDepth 12000 in
private theorem bH17045 : leafH pl2 3 keyH17045 = true := by decide +kernel
set_option maxHeartbeats 30000000 in
set_option maxRecDepth 12000 in
private theorem bH17106 : leafH pl2 3 keyH17106 = true := by decide +kernel
set_option maxHeartbeats 30000000 in
set_option maxRecDepth 12000 in
private theorem bH17198 : leafH pl2 3 keyH17198 = true := by decide +kernel
set_option maxHeartbeats 30000000 in
set_option maxRecDepth 12000 in
private theorem bH17154 : leafH pl2 3 keyH17154 = true := by decide +kernel
set_option maxHeartbeats 30000000 in
set_option maxRecDepth 12000 in
private theorem bH17240 : leafH pl2 3 keyH17240 = true := by decide +kernel
set_option maxHeartbeats 30000000 in
set_option maxRecDepth 12000 in
private theorem bH17279 : leafH pl2 3 keyH17279 = true := by decide +kernel
set_option maxHeartbeats 30000000 in
set_option maxRecDepth 12000 in
private theorem bH17316 : leafH pl2 3 keyH17316 = true := by decide +kernel
set_option maxHeartbeats 30000000 in
set_option maxRecDepth 12000 in
private theorem bH16873 : leafH pl2 3 keyH16873 = true := by decide +kernel
set_option maxHeartbeats 30000000 in
set_option maxRecDepth 12000 in
private theorem bH17352 : leafH pl2 3 keyH17352 = true := by decide +kernel
set_option maxHeartbeats 30000000 in
set_option maxRecDepth 12000 in
private theorem bH17385 : leafH pl2 3 keyH17385 = true := by decide +kernel
set_option maxHeartbeats 30000000 in
set_option maxRecDepth 12000 in
private theorem bH17978 : leafH pl2 3 keyH17978 = true := by decide +kernel
set_option maxHeartbeats 30000000 in
set_option maxRecDepth 12000 in
private theorem bH17811 : leafH pl2 3 keyH17811 = true := by decide +kernel
set_option maxHeartbeats 30000000 in
set_option maxRecDepth 12000 in
private theorem bH17861 : leafH pl2 3 keyH17861 = true := by decide +kernel
set_option maxHeartbeats 30000000 in
set_option maxRecDepth 12000 in
private theorem bH17938 : leafH pl2 3 keyH17938 = true := by decide +kernel
set_option maxHeartbeats 30000000 in
set_option maxRecDepth 12000 in
private theorem bH17901 : leafH pl2 3 keyH17901 = true := by decide +kernel
set_option maxHeartbeats 30000000 in
set_option maxRecDepth 12000 in
private theorem bH18018 : leafH pl2 3 keyH18018 = true := by decide +kernel
set_option maxHeartbeats 30000000 in
set_option maxRecDepth 12000 in
private theorem bH18374 : leafH pl2 3 keyH18374 = true := by decide +kernel
set_option maxHeartbeats 30000000 in
set_option maxRecDepth 12000 in
private theorem bH18449 : leafH pl2 3 keyH18449 = true := by decide +kernel
set_option maxHeartbeats 30000000 in
set_option maxRecDepth 12000 in
private theorem bH18412 : leafH pl2 3 keyH18412 = true := by decide +kernel
set_option maxHeartbeats 30000000 in
set_option maxRecDepth 12000 in
private theorem bH18489 : leafH pl2 3 keyH18489 = true := by decide +kernel
set_option maxHeartbeats 30000000 in
set_option maxRecDepth 12000 in
private theorem bH18527 : leafH pl2 3 keyH18527 = true := by decide +kernel
set_option maxHeartbeats 30000000 in
set_option maxRecDepth 12000 in
private theorem bH18854 : leafH pl2 3 keyH18854 = true := by decide +kernel
set_option maxHeartbeats 30000000 in
set_option maxRecDepth 12000 in
private theorem bH18893 : leafH pl2 3 keyH18893 = true := by decide +kernel
set_option maxHeartbeats 30000000 in
set_option maxRecDepth 12000 in
private theorem bH18931 : leafH pl2 3 keyH18931 = true := by decide +kernel
set_option maxHeartbeats 30000000 in
set_option maxRecDepth 12000 in
private theorem bH16872 : leafH pl2 4 keyH16872 = true := by decide +kernel
set_option maxHeartbeats 30000000 in
set_option maxRecDepth 12000 in
private theorem bH17810 : leafH pl2 4 keyH17810 = true := by decide +kernel
set_option maxHeartbeats 30000000 in
set_option maxRecDepth 12000 in
private theorem bH19239 : leafH pl2 4 keyH19239 = true := by decide +kernel
set_option maxHeartbeats 30000000 in
set_option maxRecDepth 12000 in
private theorem bH18373 : leafH pl2 4 keyH18373 = true := by decide +kernel
set_option maxHeartbeats 30000000 in
set_option maxRecDepth 12000 in
private theorem bH18853 : leafH pl2 4 keyH18853 = true := by decide +kernel
set_option maxHeartbeats 30000000 in
set_option maxRecDepth 12000 in
private theorem bH19525 : leafH pl2 4 keyH19525 = true := by decide +kernel
set_option maxHeartbeats 30000000 in
set_option maxRecDepth 12000 in
private theorem bH19751 : leafH pl2 4 keyH19751 = true := by decide +kernel
set_option maxHeartbeats 30000000 in
set_option maxRecDepth 12000 in
private theorem bH19924 : leafH pl2 4 keyH19924 = true := by decide +kernel
set_option maxHeartbeats 30000000 in
set_option maxRecDepth 12000 in
private theorem bH20062 : leafH pl2 4 keyH20062 = true := by decide +kernel
set_option maxHeartbeats 30000000 in
set_option maxRecDepth 12000 in
private theorem bH20173 : leafH pl2 4 keyH20173 = true := by decide +kernel
set_option maxHeartbeats 30000000 in
set_option maxRecDepth 12000 in
private theorem bH20467 : leafH pl2 4 keyH20467 = true := by decide +kernel
set_option maxHeartbeats 30000000 in
set_option maxRecDepth 12000 in
private theorem bH20863 : leafH pl2 4 keyH20863 = true := by decide +kernel
set_option maxHeartbeats 30000000 in
set_option maxRecDepth 12000 in
private theorem bH21142 : leafH pl2 4 keyH21142 = true := by decide +kernel
set_option maxHeartbeats 30000000 in
set_option maxRecDepth 12000 in
private theorem bH21378 : leafH pl2 4 keyH21378 = true := by decide +kernel
set_option maxHeartbeats 30000000 in
set_option maxRecDepth 12000 in
private theorem bH21552 : leafH pl2 4 keyH21552 = true := by decide +kernel
set_option maxHeartbeats 30000000 in
set_option maxRecDepth 12000 in
private theorem bH22273 : leafH pl2 4 keyH22273 = true := by decide +kernel
set_option maxHeartbeats 30000000 in
set_option maxRecDepth 12000 in
private theorem bH22442 : leafH pl2 4 keyH22442 = true := by decide +kernel
set_option maxHeartbeats 30000000 in
set_option maxRecDepth 12000 in
private theorem bH16871 : leafH pl2 5 keyH16871 = true := by decide +kernel
set_option maxHeartbeats 30000000 in
set_option maxRecDepth 12000 in
private theorem bH23063 : leafH pl2 5 keyH23063 = true := by decide +kernel
set_option maxHeartbeats 30000000 in
set_option maxRecDepth 12000 in
private theorem bH20466 : leafH pl2 5 keyH20466 = true := by decide +kernel
set_option maxHeartbeats 30000000 in
set_option maxRecDepth 12000 in
private theorem bH20841 : leafH pl2 5 keyH20841 = true := by decide +kernel
set_option maxHeartbeats 30000000 in
set_option maxRecDepth 12000 in
private theorem bH22272 : leafH pl2 5 keyH22272 = true := by decide +kernel
set_option maxHeartbeats 30000000 in
set_option maxRecDepth 12000 in
private theorem bH23614 : leafH pl2 5 keyH23614 = true := by decide +kernel
set_option maxHeartbeats 30000000 in
set_option maxRecDepth 12000 in
private theorem bH22004 : leafH pl2 5 keyH22004 = true := by decide +kernel
set_option maxHeartbeats 30000000 in
set_option maxRecDepth 12000 in
private theorem bH20736 : leafH pl2 5 keyH20736 = true := by decide +kernel
set_option maxHeartbeats 30000000 in
set_option maxRecDepth 12000 in
private theorem bH23965 : leafH pl2 5 keyH23965 = true := by decide +kernel
set_option maxHeartbeats 30000000 in
set_option maxRecDepth 12000 in
private theorem bH22163 : leafH pl2 5 keyH22163 = true := by decide +kernel
set_option maxHeartbeats 30000000 in
set_option maxRecDepth 12000 in
private theorem bH22945 : leafH pl2 5 keyH22945 = true := by decide +kernel
set_option maxHeartbeats 30000000 in
set_option maxRecDepth 12000 in
private theorem bH24193 : leafH pl2 5 keyH24193 = true := by decide +kernel
set_option maxHeartbeats 30000000 in
set_option maxRecDepth 12000 in
private theorem bH24515 : leafH pl2 4 keyH24515 = true := by decide +kernel
set_option maxHeartbeats 30000000 in
set_option maxRecDepth 12000 in
private theorem bH24568 : leafH pl2 4 keyH24568 = true := by decide +kernel
set_option maxHeartbeats 30000000 in
set_option maxRecDepth 12000 in
private theorem bH24514 : leafH pl2 5 keyH24514 = true := by decide +kernel
set_option maxHeartbeats 30000000 in
set_option maxRecDepth 12000 in
private theorem bH24909 : leafH pl2 5 keyH24909 = true := by decide +kernel
set_option maxHeartbeats 30000000 in
set_option maxRecDepth 12000 in
private theorem bH24805 : leafH pl2 5 keyH24805 = true := by decide +kernel
set_option maxHeartbeats 30000000 in
set_option maxRecDepth 12000 in
private theorem bH25144 : leafH pl2 5 keyH25144 = true := by decide +kernel
set_option maxHeartbeats 30000000 in
set_option maxRecDepth 12000 in
private theorem bH26082 : leafH pl2 4 keyH26082 = true := by decide +kernel
set_option maxHeartbeats 30000000 in
set_option maxRecDepth 12000 in
private theorem bH26311 : leafH pl2 4 keyH26311 = true := by decide +kernel
set_option maxHeartbeats 30000000 in
set_option maxRecDepth 12000 in
private theorem bH26499 : leafH pl2 4 keyH26499 = true := by decide +kernel
set_option maxHeartbeats 30000000 in
set_option maxRecDepth 12000 in
private theorem bH27200 : leafH pl2 4 keyH27200 = true := by decide +kernel
set_option maxHeartbeats 30000000 in
set_option maxRecDepth 12000 in
private theorem bH26081 : leafH pl2 5 keyH26081 = true := by decide +kernel
set_option maxHeartbeats 30000000 in
set_option maxRecDepth 12000 in
private theorem bH27868 : leafH pl2 5 keyH27868 = true := by decide +kernel
set_option maxHeartbeats 30000000 in
set_option maxRecDepth 12000 in
private theorem bH27199 : leafH pl2 5 keyH27199 = true := by decide +kernel
set_option maxHeartbeats 30000000 in
set_option maxRecDepth 12000 in
private theorem bH28426 : leafH pl2 5 keyH28426 = true := by decide +kernel
set_option maxHeartbeats 30000000 in
set_option maxRecDepth 12000 in
private theorem bH28814 : leafH pl2 5 keyH28814 = true := by decide +kernel
set_option maxHeartbeats 30000000 in
set_option maxRecDepth 12000 in
private theorem bH27054 : leafH pl2 5 keyH27054 = true := by decide +kernel
set_option maxHeartbeats 30000000 in
set_option maxRecDepth 12000 in
private theorem bH29070 : leafH pl2 5 keyH29070 = true := by decide +kernel
set_option maxHeartbeats 30000000 in
set_option maxRecDepth 12000 in
private theorem bH27779 : leafH pl2 5 keyH27779 = true := by decide +kernel
set_option maxHeartbeats 30000000 in
set_option maxRecDepth 12000 in
private theorem bH29445 : leafH pl2 5 keyH29445 = true := by decide +kernel
set_option maxHeartbeats 30000000 in
set_option maxRecDepth 12000 in
private theorem bH30121 : leafH pl2 5 keyH30121 = true := by decide +kernel
set_option maxHeartbeats 30000000 in
set_option maxRecDepth 12000 in
private theorem bH30499 : leafH pl2 5 keyH30499 = true := by decide +kernel
set_option maxHeartbeats 30000000 in
set_option maxRecDepth 12000 in
private theorem bH30813 : leafH pl2 5 keyH30813 = true := by decide +kernel
set_option maxHeartbeats 30000000 in
set_option maxRecDepth 12000 in
private theorem bH31441 : leafH pl2 5 keyH31441 = true := by decide +kernel
set_option maxHeartbeats 30000000 in
set_option maxRecDepth 12000 in
private theorem bH25622 : leafH pl2 6 keyH25622 = true := by decide +kernel
set_option maxHeartbeats 30000000 in
set_option maxRecDepth 12000 in
private theorem bH24513 : leafH pl2 6 keyH24513 = true := by decide +kernel
set_option maxHeartbeats 30000000 in
set_option maxRecDepth 12000 in
private theorem bH16870 : leafH pl2 6 keyH16870 = true := by decide +kernel
set_option maxHeartbeats 30000000 in
set_option maxRecDepth 12000 in
private theorem bH26077 : leafH pl2 6 keyH26077 = true := by decide +kernel
set_option maxHeartbeats 30000000 in
set_option maxRecDepth 12000 in
private theorem bH29443 : leafH pl2 6 keyH29443 = true := by decide +kernel
set_option maxHeartbeats 30000000 in
set_option maxRecDepth 12000 in
private theorem bH30120 : leafH pl2 6 keyH30120 = true := by decide +kernel
set_option maxHeartbeats 30000000 in
set_option maxRecDepth 12000 in
private theorem bH31440 : leafH pl2 6 keyH31440 = true := by decide +kernel
set_option maxHeartbeats 30000000 in
set_option maxRecDepth 12000 in
private theorem bH32126 : leafH pl2 6 keyH32126 = true := by decide +kernel
set_option maxHeartbeats 30000000 in
set_option maxRecDepth 12000 in
private theorem bH31248 : leafH pl2 6 keyH31248 = true := by decide +kernel
set_option maxHeartbeats 30000000 in
set_option maxRecDepth 12000 in
private theorem bH29952 : leafH pl2 6 keyH29952 = true := by decide +kernel
set_option maxHeartbeats 30000000 in
set_option maxRecDepth 12000 in
private theorem bH32569 : leafH pl2 6 keyH32569 = true := by decide +kernel
set_option maxHeartbeats 30000000 in
set_option maxRecDepth 12000 in
private theorem bH32945 : leafH pl2 4 keyH32945 = true := by decide +kernel
set_option maxHeartbeats 30000000 in
set_option maxRecDepth 12000 in
private theorem bH32865 : leafH pl2 4 keyH32865 = true := by decide +kernel
set_option maxHeartbeats 30000000 in
set_option maxRecDepth 12000 in
private theorem bH33003 : leafH pl2 4 keyH33003 = true := by decide +kernel
set_option maxHeartbeats 30000000 in
set_option maxRecDepth 12000 in
private theorem bH32904 : leafH pl2 4 keyH32904 = true := by decide +kernel
set_option maxHeartbeats 30000000 in
set_option maxRecDepth 12000 in
private theorem bH32864 : leafH pl2 5 keyH32864 = true := by decide +kernel
set_option maxHeartbeats 30000000 in
set_option maxRecDepth 12000 in
private theorem bH33432 : leafH pl2 5 keyH33432 = true := by decide +kernel
set_option maxHeartbeats 30000000 in
set_option maxRecDepth 12000 in
private theorem bH33258 : leafH pl2 5 keyH33258 = true := by decide +kernel
set_option maxHeartbeats 30000000 in
set_option maxRecDepth 12000 in
private theorem bH33774 : leafH pl2 5 keyH33774 = true := by decide +kernel
set_option maxHeartbeats 30000000 in
set_option maxRecDepth 12000 in
private theorem bH34259 : leafH pl2 5 keyH34259 = true := by decide +kernel
set_option maxHeartbeats 30000000 in
set_option maxRecDepth 12000 in
private theorem bH34824 : leafH pl2 5 keyH34824 = true := by decide +kernel
set_option maxHeartbeats 30000000 in
set_option maxRecDepth 12000 in
private theorem bH34822 : leafH pl2 6 keyH34822 = true := by decide +kernel
set_option maxHeartbeats 30000000 in
set_option maxRecDepth 12000 in
private theorem bH32863 : leafH pl2 6 keyH32863 = true := by decide +kernel
set_option maxHeartbeats 30000000 in
set_option maxRecDepth 12000 in
private theorem bH34258 : leafH pl2 6 keyH34258 = true := by decide +kernel
set_option maxHeartbeats 30000000 in
set_option maxRecDepth 12000 in
private theorem bH35533 : leafH pl2 6 keyH35533 = true := by decide +kernel
set_option maxHeartbeats 30000000 in
set_option maxRecDepth 12000 in
private theorem bH35820 : leafH pl2 6 keyH35820 = true := by decide +kernel
set_option maxHeartbeats 30000000 in
set_option maxRecDepth 12000 in
private theorem bH34715 : leafH pl2 6 keyH34715 = true := by decide +kernel
set_option maxHeartbeats 30000000 in
set_option maxRecDepth 12000 in
private theorem bH36440 : leafH pl2 5 keyH36440 = true := by decide +kernel
set_option maxHeartbeats 30000000 in
set_option maxRecDepth 12000 in
private theorem bH36439 : leafH pl2 6 keyH36439 = true := by decide +kernel
set_option maxHeartbeats 30000000 in
set_option maxRecDepth 12000 in
private theorem bH37277 : leafH pl2 6 keyH37277 = true := by decide +kernel
set_option maxHeartbeats 30000000 in
set_option maxRecDepth 12000 in
private theorem bH37777 : leafH pl2 6 keyH37777 = true := by decide +kernel
set_option maxHeartbeats 30000000 in
set_option maxRecDepth 12000 in
private theorem bH37141 : leafH pl2 6 keyH37141 = true := by decide +kernel
set_option maxHeartbeats 30000000 in
set_option maxRecDepth 12000 in
private theorem bH38725 : leafH pl2 5 keyH38725 = true := by decide +kernel
set_option maxHeartbeats 30000000 in
set_option maxRecDepth 12000 in
private theorem bH39174 : leafH pl2 5 keyH39174 = true := by decide +kernel
set_option maxHeartbeats 30000000 in
set_option maxRecDepth 12000 in
private theorem bH38724 : leafH pl2 6 keyH38724 = true := by decide +kernel
set_option maxHeartbeats 30000000 in
set_option maxRecDepth 12000 in
private theorem bH39929 : leafH pl2 6 keyH39929 = true := by decide +kernel
set_option maxHeartbeats 30000000 in
set_option maxRecDepth 12000 in
private theorem bH40391 : leafH pl2 6 keyH40391 = true := by decide +kernel
set_option maxHeartbeats 30000000 in
set_option maxRecDepth 12000 in
private theorem bH41274 : leafH pl2 6 keyH41274 = true := by decide +kernel
set_option maxHeartbeats 30000000 in
set_option maxRecDepth 12000 in
private theorem bH16869 : leafH pl2 7 keyH16869 = true := by decide +kernel
set_option maxHeartbeats 30000000 in
set_option maxRecDepth 12000 in
private theorem bH38723 : leafH pl2 7 keyH38723 = true := by decide +kernel
set_option maxHeartbeats 30000000 in
set_option maxRecDepth 12000 in
private theorem bH32862 : leafH pl2 7 keyH32862 = true := by decide +kernel
set_option maxHeartbeats 30000000 in
set_option maxRecDepth 12000 in
private theorem bH38235 : leafH pl2 7 keyH38235 = true := by decide +kernel
set_option maxHeartbeats 30000000 in
set_option maxRecDepth 12000 in
private theorem bH36438 : leafH pl2 7 keyH36438 = true := by decide +kernel
set_option maxHeartbeats 30000000 in
set_option maxRecDepth 12000 in
private theorem bH41180 : leafH pl2 7 keyH41180 = true := by decide +kernel
set_option maxHeartbeats 30000000 in
set_option maxRecDepth 12000 in
private theorem bH40390 : leafH pl2 7 keyH40390 = true := by decide +kernel
set_option maxHeartbeats 30000000 in
set_option maxRecDepth 12000 in
private theorem bH41784 : leafH pl2 7 keyH41784 = true := by decide +kernel
set_option maxHeartbeats 30000000 in
set_option maxRecDepth 12000 in
private theorem bH40899 : leafH pl2 7 keyH40899 = true := by decide +kernel
set_option maxHeartbeats 30000000 in
set_option maxRecDepth 12000 in
private theorem bH38569 : leafH pl2 7 keyH38569 = true := by decide +kernel
set_option maxHeartbeats 30000000 in
set_option maxRecDepth 12000 in
private theorem bH42122 : leafH pl2 7 keyH42122 = true := by decide +kernel
set_option maxHeartbeats 30000000 in
set_option maxRecDepth 12000 in
private theorem bH42263 : leafH pl2 7 keyH42263 = true := by decide +kernel
set_option maxHeartbeats 30000000 in
set_option maxRecDepth 12000 in
private theorem bH41088 : leafH pl2 7 keyH41088 = true := by decide +kernel
set_option maxHeartbeats 30000000 in
set_option maxRecDepth 12000 in
private theorem bH16812 : leafH pl2 8 keyH16812 = true := by decide +kernel
set_option maxHeartbeats 30000000 in
set_option maxRecDepth 12000 in
private theorem layer20 : (rows2 0).all (leafH pl2 0) = true := rfl
set_option maxHeartbeats 30000000 in
set_option maxRecDepth 12000 in
private theorem layer21 : (rows2 1).all (leafH pl2 1) = true := rfl
set_option maxHeartbeats 30000000 in
set_option maxRecDepth 12000 in
private theorem layer22 : (rows2 2).all (leafH pl2 2) = true := by
  simp only [rows2,List.all_cons,List.all_nil,Bool.true_and, bH16889, bH16888, bH16890, bH16923, bH16919, bH16920, bH16922, bH16921, bH16924, bH16926, bH16928, bH16925, bH16927, bH16929, bH16930, bH16931, bH16975]
set_option maxHeartbeats 30000000 in
set_option maxRecDepth 12000 in
private theorem layer23 : (rows2 3).all (leafH pl2 3) = true := by
  simp only [rows2,List.all_cons,List.all_nil,Bool.true_and, bH16971, bH16887, bH17045, bH17106, bH17198, bH17154, bH17240, bH17279, bH17316, bH16873, bH17352, bH17385, bH17978, bH17811, bH17861, bH17938, bH17901, bH18018, bH18374, bH18449, bH18412, bH18489, bH18527, bH18854, bH18893, bH18931]
set_option maxHeartbeats 30000000 in
set_option maxRecDepth 12000 in
private theorem layer24 : (rows2 4).all (leafH pl2 4) = true := by
  simp only [rows2,List.all_cons,List.all_nil,Bool.true_and, bH16872, bH17810, bH19239, bH18373, bH18853, bH19525, bH19751, bH19924, bH20062, bH20173, bH20467, bH20863, bH21142, bH21378, bH21552, bH22273, bH22442, bH24515, bH24568, bH26082, bH26311, bH26499, bH27200, bH32945, bH32865, bH33003, bH32904]
set_option maxHeartbeats 30000000 in
set_option maxRecDepth 12000 in
private theorem layer25 : (rows2 5).all (leafH pl2 5) = true := by
  simp only [rows2,List.all_cons,List.all_nil,Bool.true_and, bH16871, bH23063, bH20466, bH20841, bH22272, bH23614, bH22004, bH20736, bH23965, bH22163, bH22945, bH24193, bH24514, bH24909, bH24805, bH25144, bH26081, bH27868, bH27199, bH28426, bH28814, bH27054, bH29070, bH27779, bH29445, bH30121, bH30499, bH30813, bH31441, bH32864, bH33432, bH33258, bH33774, bH34259, bH34824, bH36440, bH38725, bH39174]
set_option maxHeartbeats 30000000 in
set_option maxRecDepth 12000 in
private theorem layer26 : (rows2 6).all (leafH pl2 6) = true := by
  simp only [rows2,List.all_cons,List.all_nil,Bool.true_and, bH25622, bH24513, bH16870, bH26077, bH29443, bH30120, bH31440, bH32126, bH31248, bH29952, bH32569, bH34822, bH32863, bH34258, bH35533, bH35820, bH34715, bH36439, bH37277, bH37777, bH37141, bH38724, bH39929, bH40391, bH41274]
set_option maxHeartbeats 30000000 in
set_option maxRecDepth 12000 in
private theorem layer27 : (rows2 7).all (leafH pl2 7) = true := by
  simp only [rows2,List.all_cons,List.all_nil,Bool.true_and, bH16869, bH38723, bH32862, bH38235, bH36438, bH41180, bH40390, bH41784, bH40899, bH38569, bH42122, bH42263, bH41088]
set_option maxHeartbeats 30000000 in
set_option maxRecDepth 12000 in
private theorem layer28 : (rows2 8).all (leafH pl2 8) = true := by
  simp only [rows2,List.all_cons,List.all_nil,Bool.true_and, bH16812]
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
private theorem top2 : ([1] : List ℕ).all (fun e => ([1] : List ℕ).all (trunkH pl2 e)) = true := by decide +kernel
set_option maxHeartbeats 30000000 in
set_option maxRecDepth 12000 in
theorem tiny2 : Tiny (fun n => ¬9 ∣ n ∧ ¬25 ∣ n ∧ ¬17 ∣ n) := by
  refine tiny_of_group ?_ cert2 top2
  intro n e f he te hf tf E2 E4 F2 F3 hs
  refine ⟨(fun hm => False.elim ((by decide : ¬(2:ℕ)=1) hm)),(fun _ => hs.2.2),?_⟩
  have a := E2.not.mp hs.1; have b := F2.not.mp hs.2.1
  simp only [List.mem_singleton];omega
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

theorem OMA.solution : OMA.R_Erdos470_erdos_470_variants_odd_weird_10_pow_21_R1_H1_R3_H2_R1.H2 := by
  intro n cap odd ab prim fifteen seven cases _E small
  apply DenseH1.tiny_repackage ab small
  by_cases h : 17 ∣ n
  · exact DenseH1.tiny1 n cap odd fifteen seven ab prim small ⟨cases.1,cases.2,h⟩
  · exact DenseH1.tiny2 n cap odd fifteen seven ab prim small ⟨cases.1,cases.2,h⟩
