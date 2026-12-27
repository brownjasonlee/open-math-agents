import OMAReductions.R_oeis_a039824_R1_H2_R1_H1_R1_H2_R1

/-!
# A039824. No repeated coefficients in the truncated rows 301 through 600

Credit: @brownjasonlee
Adapted from the 65 through 300 proof by @mjkang-estrella, Apache-2.0.
https://github.com/lefttosolve2/open-math-agents/blob/a48595d0b3329d06c8eadd4437e429e0c76453ca/proofs/oeis-a039824.R1.H2.R1.H1.R1.H1.lean

Stephan's product, https://oeis.org/A039824 . Statement by @Dugongue.
The truncation comes from @frido22 in
https://github.com/lefttosolve2/open-math-agents/blob/main/reductions/oeis-a039824.R1.lean .
The preceding range used the opposite-coefficient argument by @csjune in
https://github.com/lefttosolve2/open-math-agents/blob/main/reductions/oeis-a039824.R1.H2.R1.H1.R1.lean .

We certify a stronger assertion for each of these 300 rows. The coefficients
from degree zero through degree n²-5 are pairwise distinct even modulo 2^44.

Encode those residues in 54-bit fields. Multiplication by the odd-power
sum becomes a geometric-series operation on a single natural number.
Since there are at most 601 summands, no carry reaches the next field.
Keep 44 bits from each sum. For the injectivity check add one to each
retained residue, reserving zero as padding. Use a parallel exchange
network (the bitonic layout of K. E. Batcher, Sorting networks and their
applications, 1968, https://doi.org/10.1145/1468075.1468121).

We prove that each layer permutes whole fields by an involution. The
particular choice of disjoint pairs is immaterial to this implication.
After applying the network, a separate arithmetic check certifies strict
decrease on the occupied interval and zero padding outside it. The
calculation and all comparisons use ordinary kernel reduction.
-/

namespace Windows
open Finset Polynomial

def B : ℕ := 18014398509481984
def M : ℕ := 17592186044416
def F : ℕ := 9007199254740992

def span (m : ℕ) := 1 <<< (54*m)
def ones (m : ℕ) := (span m - 1) / (B - 1)
def trunc (x m : ℕ) := x &&& (ones m * (M - 1))
def step (n x : ℕ) :=
  trunc (x + ((((x <<< (108*n)) - x) / (B*B-1)) <<< 54)) (n*n+1)
def encode : ℕ → ℕ
  | 0 => 1
  | n+1 => step (n+1) (encode n)

def alt (k j : ℕ) := (span (2^k) - 1) / (span (2^j) + 1)
def exchange (x d r : ℕ) :=
  let t := (x ^^^ (x >>> (54*d))) &&& (r * (B-1))
  (x ^^^ t) ^^^ (t <<< (54*d))

def swap (x d mask dir m : ℕ) :=
  let units := ones m
  let y := x >>> (54*d)
  let r := ((((x + units*F - y) ^^^ dir) >>> 53) &&& mask) &&& units
  if (r &&& (r <<< (54*d))) = 0 then exchange x d r else x


def layer (k i : ℕ) (x : ℕ) : ℕ → ℕ
  | 0 => x
  | j+1 =>
    let dir := if i = k then span (2^k) - 1 else alt k i
    layer k i (swap x (2^j) (alt k j) dir (2^k)) j
termination_by j => j

def network (k x : ℕ) : ℕ → ℕ
  | 0 => x
  | i+1 => layer k (i+1) (network k x i) (i+1)

def test (x n : ℕ) :=
  let l := n*n-4
  let k := Nat.log2 (l-1)+1
  let v := network k (trunc x l + ones l) k
  let h := ones l * (F-1)
  let u := (v >>> 54) + ones l
  let w := v - u
  decide ((v &&& h) = v ∧ (w &&& h) = w ∧ u ≤ v)
def lane (x i : ℕ) := x / B^i % B
lemma bb : B = 2^54 := by decide
lemma mm : M = 2^44 := by decide
lemma b1 : 1 < B := by decide
lemma bp : 0 < B := by decide
lemma mp : 0 < M := by decide
lemma span_eq (i : ℕ) : span i = B^i := by
  rw [span,Nat.shiftLeft_eq,one_mul,bb,pow_mul]

lemma lane_z (x : ℕ) : lane x 0 = x%B := by simp [lane]
lemma lane_s (x i : ℕ) : lane x (i+1) = lane (x/B) i := by
  rw [lane,lane,pow_succ',Nat.div_div_eq_div_mul]

lemma lane_lt (x i : ℕ) : lane x i < B := Nat.mod_lt _ bp
lemma zero_lane (i : ℕ) : lane 0 i = 0 := by simp [lane]
lemma lane_up (x d i : ℕ) :
    lane (x <<< (54*d)) i = if d ≤ i then lane x (i-d) else 0 := by
  rw [Nat.shiftLeft_eq,pow_mul,← bb]
  split
  · rename_i h
    obtain ⟨j,rfl⟩ := Nat.exists_eq_add_of_le h
    rw [Nat.add_sub_cancel_left,lane,lane,pow_add,← Nat.div_div_eq_div_mul,
      Nat.mul_div_cancel _ (pow_pos bp _)]
  · rename_i h
    obtain ⟨j,rfl⟩ := Nat.exists_eq_add_of_le (show i+1 ≤ d by omega)
    rw [lane,pow_add,pow_succ',show x * (B * B ^ i * B ^ j) = B ^ i * (x * B ^ j * B) by ring,
      Nat.mul_div_cancel_left _ (pow_pos bp _),Nat.mul_mod_left]
lemma lane_down (x d i : ℕ) :
    lane (x >>> (54*d)) i = lane x (i+d) := by
  rw [Nat.shiftRight_eq_div_pow,pow_mul,← bb,lane,Nat.div_div_eq_div_mul,lane,
    add_comm i d,pow_add]

lemma lane_and (x y i : ℕ) : lane (x &&& y) i = lane x i &&& lane y i := by
  simp only [lane,bb,← pow_mul,Nat.and_div_two_pow,Nat.and_mod_two_pow]
lemma lane_xor (x y i : ℕ) : lane (x ^^^ y) i = lane x i ^^^ lane y i := by
  simp only [lane,bb,← pow_mul,Nat.xor_div_two_pow,Nat.xor_mod_two_pow]

lemma lane_plus {x y : ℕ} (h : ∀ j, lane x j + lane y j < B) (i : ℕ) :
    lane (x+y) i = lane x i + lane y i := by
  induction i generalizing x y with
  | zero =>
    simp only [lane_z]
    rw [Nat.add_mod,Nat.mod_eq_of_lt (by simpa [lane_z] using h 0 : x%B + y%B < B)]
  | succ i ih =>
    rw [lane_s,lane_s,lane_s]
    have e : (x+y)/B = x/B + y/B := by
      have t := h 0
      rw [lane_z,lane_z] at t
      have eq : x+y = (x%B+y%B)+B*(x/B+y/B) := by
        rw [mul_add,add_add_add_comm,Nat.mod_add_div,Nat.mod_add_div]
      rw [eq,Nat.add_mul_div_left _ _ bp,Nat.div_eq_of_lt t,zero_add]
    rw [e,ih (fun j => by simpa only [lane_s] using h (j+1))]

lemma lane_scale {x a : ℕ} (h : ∀ j, lane x j * a < B) (i : ℕ) :
    lane (x*a) i = lane x i * a := by
  induction i generalizing x with
  | zero =>
    have t := h 0
    rw [lane_z] at t
    rw [lane_z,lane_z,← Nat.mod_eq_of_lt t, Nat.mod_mul_mod]
  | succ i ih =>
    have t := h 0
    rw [lane_z] at t
    have e : x*a = x%B*a+B*(x/B*a) := by
      rw [← mul_assoc,← add_mul,Nat.mod_add_div]
    rw [e,lane_s,lane_s,Nat.add_mul_div_left _ _ bp,Nat.div_eq_of_lt t,zero_add]
    exact ih (fun j => by simpa only [lane_s] using h (j+1))

lemma lane_sum {ι : Type} (s : Finset ι) (f : ι → ℕ)
    (h : ∀ j, (∑ a ∈ s, lane (f a) j) < B) (i : ℕ) :
    lane (∑ a ∈ s, f a) i = ∑ a ∈ s, lane (f a) i := by
  classical
  induction s using Finset.induction_on generalizing i with
  | empty => simp [zero_lane]
  | @insert a s ha ih =>
    simp only [sum_insert ha] at h ⊢
    have z := ih (fun j => by have := h j; omega)
    rw [lane_plus (fun j => by rw [z]; exact h j),z]

lemma rep (n : ℕ) : ones n * (B-1) + 1 = B^n := by
  have g : (∑ i ∈ range n, B^i)*(B-1) + 1 = B^n := by
    induction n with
    | zero => simp
    | succ n ih =>
      rw [sum_range_succ,add_mul,Nat.mul_sub (B^n),mul_one,pow_succ]
      have := Nat.le_mul_of_pos_right (B^n) bp
      omega
  unfold ones
  rw [span_eq,← g,Nat.add_sub_cancel,Nat.mul_div_cancel _ (by have := b1; omega : 0 < B-1)]

lemma ones_s (n : ℕ) : ones (n+1) = 1+B*ones n := by
  apply Nat.eq_of_mul_eq_mul_right (by have := b1; omega : 0 < B-1)
  have a := rep (n+1)
  rw [pow_succ',← rep n,mul_add,mul_one] at a
  rw [add_mul,one_mul,mul_assoc]
  have := b1
  omega

lemma lane_ones (m i : ℕ) : lane (ones m) i = if i < m then 1 else 0 := by
  induction m generalizing i with
  | zero => simp [ones,span,zero_lane]
  | succ m ih =>
    rw [ones_s]
    cases i with
    | zero => simp [lane_z,Nat.add_mul_mod_self_left,Nat.mod_eq_of_lt b1]
    | succ i =>
      rw [lane_s,Nat.add_mul_div_left _ _ bp,Nat.div_eq_of_lt b1,zero_add,ih]
      simp

lemma lane_rep {a : ℕ} (ha : a < B) (m i : ℕ) :
    lane (ones m * a) i = if i < m then a else 0 := by
  rw [lane_scale (fun j => by rw [lane_ones]; split <;> simp [ha,bp]),lane_ones]
  split <;> simp

lemma lane_trunc (x m i : ℕ) :
    lane (trunc x m) i = if i < m then lane x i % M else 0 := by
  rw [trunc,lane_and,lane_rep (by decide : M-1 < B)]
  split
  · rw [mm,Nat.and_two_pow_sub_one_eq_mod]
  · rw [Nat.and_zero]
open OMA.S_oeis_a039824

lemma stair (x n : ℕ) :
    ((((x <<< (108*n)) - x) / (B*B-1)) <<< 54) =
      ∑ j ∈ range n, x <<< (54*(2*j+1)) := by
  have a : (∑ j ∈ range n, x * (B*B)^j)*(B*B-1) + x = x*(B*B)^n := by
    induction n with
    | zero => simp
    | succ n ih =>
      rw [sum_range_succ,add_mul,Nat.mul_sub (x*(B*B)^n),mul_one,pow_succ,← mul_assoc x ((B*B)^n) (B*B)]
      have := Nat.le_mul_of_pos_right (x*(B*B)^n) (Nat.mul_pos bp bp)
      omega
  have v : 2^108 = B * B := by decide
  rw [Nat.shiftLeft_eq x,pow_mul,v,← a,Nat.add_sub_cancel,
    Nat.mul_div_cancel _ (by decide : 0 < B*B-1),Nat.shiftLeft_eq,← bb,sum_mul]
  apply sum_congr rfl
  intro j _
  rw [Nat.shiftLeft_eq,pow_mul,← bb,pow_succ,pow_mul,sq,mul_assoc]

lemma prod_coeff (n i : ℕ) :
    (P (n+1)).coeff i = (P n).coeff i +
      ∑ j ∈ range (n+1), if 2*j+1 ≤ i then (P n).coeff (i-(2*j+1)) else 0 := by
  rw [P,prod_Icc_succ_top (by omega : 1 ≤ n+1),mul_add,mul_one,Finset.mul_sum,
    coeff_add,finsetSum_coeff]
  simp only [coeff_mul_X_pow',P]

lemma outside (n i : ℕ) (h : n*n < i) : (P n).coeff i = 0 := by
  induction n generalizing i with
  | zero =>
    simp [P,coeff_one,show i ≠ 0 by omega]
  | succ n ih =>
    rw [prod_coeff,ih i (by nlinarith),zero_add]
    apply sum_eq_zero
    intro j hj
    rw [mem_range] at hj
    split
    · exact ih _ (by rw [show (n+1)*(n+1) = n*n+2*n+1 by ring] at h; omega)
    · rfl

lemma encode_eq {n : ℕ} (hn : n ≤ 600) (i : ℕ) :
    lane (encode n) i = (P n).coeff i % M := by
  induction n generalizing i with
  | zero =>
    rw [encode]
    by_cases e : i = 0
    · subst i; simp [lane_z,P,Nat.mod_eq_of_lt b1,Nat.mod_eq_of_lt (show 1 < M by decide)]
    · have t := Nat.pow_lt_pow_right b1 (show 0 < i by omega)
      rw [pow_zero] at t
      simp [lane,Nat.div_eq_of_lt t,outside 0 i (by omega)]
  | succ n ih =>
    have a := ih (by omega : n ≤ 600)
    let f : ℕ → ℕ := fun j => encode n <<< (54*(2*j+1))
    have b (i : ℕ) : (∑ j ∈ range (n+1), lane (f j) i) ≤ (n+1)*M := by
      rw [← Nat.nsmul_eq_mul, ← card_range (n+1),← sum_const,card_range]
      apply sum_le_sum
      intro j _
      unfold f
      rw [lane_up,a]
      split
      · exact (Nat.mod_lt _ mp).le
      · omega
    have t : M + (n+1)*M < B := by unfold B M; omega
    have c := lane_sum (range (n+1)) f (fun i => by have := b i; omega)
    have h (i : ℕ) : lane (encode n) i + lane (∑ j ∈ range (n+1), f j) i < B := by
      rw [a,c]
      have := b i
      have := Nat.mod_lt ((P n).coeff i) mp
      omega
    rw [encode,step,lane_trunc]
    split
    · rw [stair,lane_plus h,c,a,prod_coeff,Nat.mod_add_mod]
      have z := Finset.sum_nat_mod (range (n+1)) M
        (fun j => if 2*j+1 ≤ i then (P n).coeff (i-(2*j+1)) else 0)
      rw [← Nat.add_mod_mod, ← Nat.add_mod_mod ((P n).coeff i)
        (∑ j ∈ range (n+1), if 2*j+1 ≤ i then (P n).coeff (i-(2*j+1)) else 0) M,z]
      congr 3
      apply sum_congr rfl
      intro j _
      unfold f
      rw [lane_up,a]
      split <;> simp
    · rw [outside _ _ (by omega),Nat.zero_mod]

/-- Only the nonzero lanes count. Zeros are padding. -/
def Clean (x : ℕ) := ∀ i j, lane x i ≠ 0 → lane x i = lane x j → i = j

def dest (r d i : ℕ) :=
  if lane r i = 1 then i+d else
    if d ≤ i ∧ lane r (i-d) = 1 then i-d else i

lemma mates {r d : ℕ} (h : ∀ i, lane r i = 1 → lane r (i+d) = 0)
    {i : ℕ} (p : lane r i = 1) :
    dest r d i = i+d ∧ dest r d (i+d) = i := by
  simp [dest,p,h i p]

lemma invol {r d : ℕ} (h : ∀ i, lane r i = 1 → lane r (i+d) = 0)
    (i : ℕ) : dest r d (dest r d i) = i := by
  by_cases a : lane r i = 1
  · rw [(mates h a).1,(mates h a).2]
  by_cases b : d ≤ i ∧ lane r (i-d) = 1
  · obtain ⟨j,rfl⟩ := Nat.exists_eq_add_of_le b.1
    rw [add_comm,Nat.add_sub_cancel] at b
    rw [add_comm,(mates h b.2).2,(mates h b.2).1]
  simp [dest,a,b]

lemma exchange_eq {r d : ℕ} (h : ∀ i, lane r i = 1 → lane r (i+d) = 0)
    (g : ∀ i, lane r i ≤ 1) (x i : ℕ) :
    lane (exchange x d r) i = lane x (dest r d i) := by
  let t := (x ^^^ (x >>> (54*d))) &&& (r * (B-1))
  have e (j : ℕ) : lane t j =
      if lane r j = 1 then lane x j ^^^ lane x (j+d) else 0 := by
    have b (v : ℕ) : lane r v * (B-1) < B := by
      have := g v
      unfold B
      omega
    unfold t
    rw [lane_and,lane_scale b]
    split
    · rename_i p
      rw [p,one_mul,bb,Nat.and_two_pow_sub_one_eq_mod,← bb,
        Nat.mod_eq_of_lt (lane_lt _ _),lane_xor,lane_down]
    · rename_i p
      rw [show lane r j = 0 by have := g j; omega,zero_mul,Nat.and_zero]
  change lane ((x ^^^ t) ^^^ (t <<< (54*d))) i = _
  rw [lane_xor,lane_xor,lane_up,e,dest]
  by_cases a : lane r i = 1
  · have z : (if d ≤ i then lane t (i-d) else 0) = 0 := by
      split
      · rename_i p
        rw [e,if_neg]
        intro q
        have y := h _ q
        rw [Nat.sub_add_cancel p] at y
        omega
      · rfl
    rw [if_pos a,if_pos a,z,Nat.xor_zero,← Nat.xor_assoc,Nat.xor_self,Nat.zero_xor]
  rw [if_neg a,if_neg a,Nat.xor_zero]
  split
  · rename_i p
    rw [e]
    by_cases b : lane r (i-d) = 1
    · rw [if_pos b,if_pos ⟨p,b⟩,Nat.sub_add_cancel p,Nat.xor_comm (lane x (i-d)),
        ← Nat.xor_assoc,Nat.xor_self,Nat.zero_xor]
    · simp [b]
  · rename_i p
    simp [p]

lemma clean_swap (x d mask dir m : ℕ) (h : Clean (swap x d mask dir m)) : Clean x := by
  let r := ((((x + ones m*F - (x >>> (54*d))) ^^^ dir) >>> 53) &&& mask) &&& ones m
  change Clean (if (r &&& (r <<< (54*d))) = 0 then exchange x d r else x) at h
  split at h
  · rename_i p
    have a (i : ℕ) : lane r i ≤ 1 := by
      unfold r
      rw [lane_and]
      exact Nat.and_le_right.trans (by rw [lane_ones]; split <;> omega)
    have b (i : ℕ) (e : lane r i = 1) : lane r (i+d) = 0 := by
      have z := congrArg (fun y => lane y (i+d)) p
      rw [lane_and,lane_up,if_pos (by omega),Nat.add_sub_cancel,e,zero_lane] at z
      by_contra q
      rw [show lane r (i+d) = 1 by have := a (i+d); omega] at z
      exact absurd z (by decide)
    intro i j f w
    have e (l : ℕ) : lane (exchange x d r) (dest r d l) = lane x l := by
      rw [exchange_eq b a,invol b]
    have k := h (dest r d i) (dest r d j) (by rw [e]; exact f) (by rw [e,e]; exact w)
    simpa only [invol b] using congrArg (dest r d) k
  · exact h

lemma clean_layer (k i j x : ℕ) (h : Clean (layer k i x j)) : Clean x := by
  induction j generalizing x with
  | zero => rwa [layer] at h
  | succ j ih =>
    rw [layer] at h
    exact clean_swap _ _ _ _ _ (ih _ h)

lemma clean_network (k i x : ℕ) (h : Clean (network k x i)) : Clean x := by
  induction i with
  | zero => rwa [network] at h
  | succ i ih =>
    rw [network] at h
    exact ih (clean_layer _ _ _ _ h)
lemma clean_desc {v l : ℕ}
    (a : (v &&& (ones l * (F-1))) = v)
    (b : ((v - ((v >>> 54) + ones l)) &&& (ones l * (F-1))) = v - ((v >>> 54) + ones l))
    (c : (v >>> 54) + ones l ≤ v) : Clean v := by
  have small (x : ℕ) (h : (x &&& (ones l * (F-1))) = x) (i : ℕ) :
      lane x i ≤ if i < l then F-1 else 0 := by
    have e := congrArg (fun y => lane y i) h
    rw [lane_and,lane_rep (by decide : F-1 < B)] at e
    exact e ▸ Nat.and_le_right
  have s (i : ℕ) : lane (v >>> 54) i = lane v (i+1) := lane_down v 1 i
  have f := lane_plus (x := v >>> 54) (y := ones l) (fun i => by
    rw [s,lane_ones]
    have := small _ a (i+1)
    unfold F B at *
    split_ifs at * <;> omega)
  have g : ∀ i, lane ((v >>> 54) + ones l) i +
      lane (v - ((v >>> 54) + ones l)) i < B := by
    intro i
    rw [f,s,lane_ones]
    have := small _ a (i+1)
    have := small _ b i
    unfold F B at *
    split_ifs at * <;> omega
  have d (i : ℕ) (hi : i < l) : lane v (i+1) < lane v i := by
    have q := lane_plus g i
    rw [Nat.add_sub_of_le c,f,s,lane_ones,if_pos hi] at q
    omega
  have z (i : ℕ) (h : lane v i ≠ 0) : i < l := by
    have := small _ a i
    split at this <;> omega
  have lt (i j : ℕ) (h : i < j) (t : j < l) : lane v j < lane v i := by
    induction j, h using Nat.le_induction with
    | base => exact d _ (by omega)
    | succ j _ ih => exact (d j (by omega)).trans (ih (by omega))
  intro i j m e
  have hi := z _ m
  have hj := z j (by rwa [← e])
  rcases lt_trichotomy i j with h | h | h
  · exact absurd e.symm (lt i j h hj).ne
  · exact h
  · exact absurd e (lt j i h hi).ne

lemma test_ok {n : ℕ} (hn : n ≤ 600) (h : test (encode n) n = true)
    {i j : ℕ} (hi : i < n*n-4) (hj : j < n*n-4)
    (e : (P n).coeff i = (P n).coeff j) : i = j := by
  simp only [test,decide_eq_true_eq] at h
  have c := clean_network _ _ _ (clean_desc h.1 h.2.1 h.2.2)
  have d (i : ℕ) : lane (trunc (encode n) (n*n-4)) i + lane (ones (n*n-4)) i < B := by
    rw [lane_trunc,lane_ones]
    have := Nat.mod_lt (lane (encode n) i) mp
    unfold M B at *
    split <;> omega
  apply c i j
  · rw [lane_plus d,lane_ones,if_pos hi]
    omega
  · rw [lane_plus d,lane_plus d,lane_trunc,lane_trunc,lane_ones,lane_ones,
      if_pos hi,if_pos hj,if_pos hi,if_pos hj,encode_eq hn,encode_eq hn,e]

def Tested (a b : ℕ) : Prop := ∀ n, a ≤ n → n < b → test (encode n) n = true

lemma single {n : ℕ} (h : test (encode n) n = true) : Tested n (n+1) := by
  intro j lo hi
  rwa [show j=n by omega]

lemma chain {a b c : ℕ} (l : Tested a b) (r : Tested b c) : Tested a c := by
  intro n h t
  by_cases p : n < b
  · exact l n h p
  · exact r n (by omega) t

-- Keep each kernel computation in its own declaration to release intermediate terms.
set_option maxHeartbeats 1500000000 in
set_option maxRecDepth 40000 in
lemma row301 : test (encode 301) 301 = true := by decide +kernel
set_option maxHeartbeats 1500000000 in
set_option maxRecDepth 40000 in
lemma row302 : test (encode 302) 302 = true := by decide +kernel
set_option maxHeartbeats 1500000000 in
set_option maxRecDepth 40000 in
lemma row303 : test (encode 303) 303 = true := by decide +kernel
set_option maxHeartbeats 1500000000 in
set_option maxRecDepth 40000 in
lemma row304 : test (encode 304) 304 = true := by decide +kernel
set_option maxHeartbeats 1500000000 in
set_option maxRecDepth 40000 in
lemma row305 : test (encode 305) 305 = true := by decide +kernel
set_option maxHeartbeats 1500000000 in
set_option maxRecDepth 40000 in
lemma row306 : test (encode 306) 306 = true := by decide +kernel
set_option maxHeartbeats 1500000000 in
set_option maxRecDepth 40000 in
lemma row307 : test (encode 307) 307 = true := by decide +kernel
set_option maxHeartbeats 1500000000 in
set_option maxRecDepth 40000 in
lemma row308 : test (encode 308) 308 = true := by decide +kernel
set_option maxHeartbeats 1500000000 in
set_option maxRecDepth 40000 in
lemma row309 : test (encode 309) 309 = true := by decide +kernel
set_option maxHeartbeats 1500000000 in
set_option maxRecDepth 40000 in
lemma row310 : test (encode 310) 310 = true := by decide +kernel
set_option maxHeartbeats 1500000000 in
set_option maxRecDepth 40000 in
lemma row311 : test (encode 311) 311 = true := by decide +kernel
set_option maxHeartbeats 1500000000 in
set_option maxRecDepth 40000 in
lemma row312 : test (encode 312) 312 = true := by decide +kernel
set_option maxHeartbeats 1500000000 in
set_option maxRecDepth 40000 in
lemma row313 : test (encode 313) 313 = true := by decide +kernel
set_option maxHeartbeats 1500000000 in
set_option maxRecDepth 40000 in
lemma row314 : test (encode 314) 314 = true := by decide +kernel
set_option maxHeartbeats 1500000000 in
set_option maxRecDepth 40000 in
lemma row315 : test (encode 315) 315 = true := by decide +kernel
set_option maxHeartbeats 1500000000 in
set_option maxRecDepth 40000 in
lemma row316 : test (encode 316) 316 = true := by decide +kernel
set_option maxHeartbeats 1500000000 in
set_option maxRecDepth 40000 in
lemma row317 : test (encode 317) 317 = true := by decide +kernel
set_option maxHeartbeats 1500000000 in
set_option maxRecDepth 40000 in
lemma row318 : test (encode 318) 318 = true := by decide +kernel
set_option maxHeartbeats 1500000000 in
set_option maxRecDepth 40000 in
lemma row319 : test (encode 319) 319 = true := by decide +kernel
set_option maxHeartbeats 1500000000 in
set_option maxRecDepth 40000 in
lemma row320 : test (encode 320) 320 = true := by decide +kernel
set_option maxHeartbeats 1500000000 in
set_option maxRecDepth 40000 in
lemma row321 : test (encode 321) 321 = true := by decide +kernel
set_option maxHeartbeats 1500000000 in
set_option maxRecDepth 40000 in
lemma row322 : test (encode 322) 322 = true := by decide +kernel
set_option maxHeartbeats 1500000000 in
set_option maxRecDepth 40000 in
lemma row323 : test (encode 323) 323 = true := by decide +kernel
set_option maxHeartbeats 1500000000 in
set_option maxRecDepth 40000 in
lemma row324 : test (encode 324) 324 = true := by decide +kernel
set_option maxHeartbeats 1500000000 in
set_option maxRecDepth 40000 in
lemma row325 : test (encode 325) 325 = true := by decide +kernel
set_option maxHeartbeats 1500000000 in
set_option maxRecDepth 40000 in
lemma row326 : test (encode 326) 326 = true := by decide +kernel
set_option maxHeartbeats 1500000000 in
set_option maxRecDepth 40000 in
lemma row327 : test (encode 327) 327 = true := by decide +kernel
set_option maxHeartbeats 1500000000 in
set_option maxRecDepth 40000 in
lemma row328 : test (encode 328) 328 = true := by decide +kernel
set_option maxHeartbeats 1500000000 in
set_option maxRecDepth 40000 in
lemma row329 : test (encode 329) 329 = true := by decide +kernel
set_option maxHeartbeats 1500000000 in
set_option maxRecDepth 40000 in
lemma row330 : test (encode 330) 330 = true := by decide +kernel
set_option maxHeartbeats 1500000000 in
set_option maxRecDepth 40000 in
lemma row331 : test (encode 331) 331 = true := by decide +kernel
set_option maxHeartbeats 1500000000 in
set_option maxRecDepth 40000 in
lemma row332 : test (encode 332) 332 = true := by decide +kernel
set_option maxHeartbeats 1500000000 in
set_option maxRecDepth 40000 in
lemma row333 : test (encode 333) 333 = true := by decide +kernel
set_option maxHeartbeats 1500000000 in
set_option maxRecDepth 40000 in
lemma row334 : test (encode 334) 334 = true := by decide +kernel
set_option maxHeartbeats 1500000000 in
set_option maxRecDepth 40000 in
lemma row335 : test (encode 335) 335 = true := by decide +kernel
set_option maxHeartbeats 1500000000 in
set_option maxRecDepth 40000 in
lemma row336 : test (encode 336) 336 = true := by decide +kernel
set_option maxHeartbeats 1500000000 in
set_option maxRecDepth 40000 in
lemma row337 : test (encode 337) 337 = true := by decide +kernel
set_option maxHeartbeats 1500000000 in
set_option maxRecDepth 40000 in
lemma row338 : test (encode 338) 338 = true := by decide +kernel
set_option maxHeartbeats 1500000000 in
set_option maxRecDepth 40000 in
lemma row339 : test (encode 339) 339 = true := by decide +kernel
set_option maxHeartbeats 1500000000 in
set_option maxRecDepth 40000 in
lemma row340 : test (encode 340) 340 = true := by decide +kernel
set_option maxHeartbeats 1500000000 in
set_option maxRecDepth 40000 in
lemma row341 : test (encode 341) 341 = true := by decide +kernel
set_option maxHeartbeats 1500000000 in
set_option maxRecDepth 40000 in
lemma row342 : test (encode 342) 342 = true := by decide +kernel
set_option maxHeartbeats 1500000000 in
set_option maxRecDepth 40000 in
lemma row343 : test (encode 343) 343 = true := by decide +kernel
set_option maxHeartbeats 1500000000 in
set_option maxRecDepth 40000 in
lemma row344 : test (encode 344) 344 = true := by decide +kernel
set_option maxHeartbeats 1500000000 in
set_option maxRecDepth 40000 in
lemma row345 : test (encode 345) 345 = true := by decide +kernel
set_option maxHeartbeats 1500000000 in
set_option maxRecDepth 40000 in
lemma row346 : test (encode 346) 346 = true := by decide +kernel
set_option maxHeartbeats 1500000000 in
set_option maxRecDepth 40000 in
lemma row347 : test (encode 347) 347 = true := by decide +kernel
set_option maxHeartbeats 1500000000 in
set_option maxRecDepth 40000 in
lemma row348 : test (encode 348) 348 = true := by decide +kernel
set_option maxHeartbeats 1500000000 in
set_option maxRecDepth 40000 in
lemma row349 : test (encode 349) 349 = true := by decide +kernel
set_option maxHeartbeats 1500000000 in
set_option maxRecDepth 40000 in
lemma row350 : test (encode 350) 350 = true := by decide +kernel
set_option maxHeartbeats 1500000000 in
set_option maxRecDepth 40000 in
lemma row351 : test (encode 351) 351 = true := by decide +kernel
set_option maxHeartbeats 1500000000 in
set_option maxRecDepth 40000 in
lemma row352 : test (encode 352) 352 = true := by decide +kernel
set_option maxHeartbeats 1500000000 in
set_option maxRecDepth 40000 in
lemma row353 : test (encode 353) 353 = true := by decide +kernel
set_option maxHeartbeats 1500000000 in
set_option maxRecDepth 40000 in
lemma row354 : test (encode 354) 354 = true := by decide +kernel
set_option maxHeartbeats 1500000000 in
set_option maxRecDepth 40000 in
lemma row355 : test (encode 355) 355 = true := by decide +kernel
set_option maxHeartbeats 1500000000 in
set_option maxRecDepth 40000 in
lemma row356 : test (encode 356) 356 = true := by decide +kernel
set_option maxHeartbeats 1500000000 in
set_option maxRecDepth 40000 in
lemma row357 : test (encode 357) 357 = true := by decide +kernel
set_option maxHeartbeats 1500000000 in
set_option maxRecDepth 40000 in
lemma row358 : test (encode 358) 358 = true := by decide +kernel
set_option maxHeartbeats 1500000000 in
set_option maxRecDepth 40000 in
lemma row359 : test (encode 359) 359 = true := by decide +kernel
set_option maxHeartbeats 1500000000 in
set_option maxRecDepth 40000 in
lemma row360 : test (encode 360) 360 = true := by decide +kernel
set_option maxHeartbeats 1500000000 in
set_option maxRecDepth 40000 in
lemma row361 : test (encode 361) 361 = true := by decide +kernel
set_option maxHeartbeats 1500000000 in
set_option maxRecDepth 40000 in
lemma row362 : test (encode 362) 362 = true := by decide +kernel
set_option maxHeartbeats 1500000000 in
set_option maxRecDepth 40000 in
lemma row363 : test (encode 363) 363 = true := by decide +kernel
set_option maxHeartbeats 1500000000 in
set_option maxRecDepth 40000 in
lemma row364 : test (encode 364) 364 = true := by decide +kernel
set_option maxHeartbeats 1500000000 in
set_option maxRecDepth 40000 in
lemma row365 : test (encode 365) 365 = true := by decide +kernel
set_option maxHeartbeats 1500000000 in
set_option maxRecDepth 40000 in
lemma row366 : test (encode 366) 366 = true := by decide +kernel
set_option maxHeartbeats 1500000000 in
set_option maxRecDepth 40000 in
lemma row367 : test (encode 367) 367 = true := by decide +kernel
set_option maxHeartbeats 1500000000 in
set_option maxRecDepth 40000 in
lemma row368 : test (encode 368) 368 = true := by decide +kernel
set_option maxHeartbeats 1500000000 in
set_option maxRecDepth 40000 in
lemma row369 : test (encode 369) 369 = true := by decide +kernel
set_option maxHeartbeats 1500000000 in
set_option maxRecDepth 40000 in
lemma row370 : test (encode 370) 370 = true := by decide +kernel
set_option maxHeartbeats 1500000000 in
set_option maxRecDepth 40000 in
lemma row371 : test (encode 371) 371 = true := by decide +kernel
set_option maxHeartbeats 1500000000 in
set_option maxRecDepth 40000 in
lemma row372 : test (encode 372) 372 = true := by decide +kernel
set_option maxHeartbeats 1500000000 in
set_option maxRecDepth 40000 in
lemma row373 : test (encode 373) 373 = true := by decide +kernel
set_option maxHeartbeats 1500000000 in
set_option maxRecDepth 40000 in
lemma row374 : test (encode 374) 374 = true := by decide +kernel
set_option maxHeartbeats 1500000000 in
set_option maxRecDepth 40000 in
lemma row375 : test (encode 375) 375 = true := by decide +kernel
set_option maxHeartbeats 1500000000 in
set_option maxRecDepth 40000 in
lemma row376 : test (encode 376) 376 = true := by decide +kernel
set_option maxHeartbeats 1500000000 in
set_option maxRecDepth 40000 in
lemma row377 : test (encode 377) 377 = true := by decide +kernel
set_option maxHeartbeats 1500000000 in
set_option maxRecDepth 40000 in
lemma row378 : test (encode 378) 378 = true := by decide +kernel
set_option maxHeartbeats 1500000000 in
set_option maxRecDepth 40000 in
lemma row379 : test (encode 379) 379 = true := by decide +kernel
set_option maxHeartbeats 1500000000 in
set_option maxRecDepth 40000 in
lemma row380 : test (encode 380) 380 = true := by decide +kernel
set_option maxHeartbeats 1500000000 in
set_option maxRecDepth 40000 in
lemma row381 : test (encode 381) 381 = true := by decide +kernel
set_option maxHeartbeats 1500000000 in
set_option maxRecDepth 40000 in
lemma row382 : test (encode 382) 382 = true := by decide +kernel
set_option maxHeartbeats 1500000000 in
set_option maxRecDepth 40000 in
lemma row383 : test (encode 383) 383 = true := by decide +kernel
set_option maxHeartbeats 1500000000 in
set_option maxRecDepth 40000 in
lemma row384 : test (encode 384) 384 = true := by decide +kernel
set_option maxHeartbeats 1500000000 in
set_option maxRecDepth 40000 in
lemma row385 : test (encode 385) 385 = true := by decide +kernel
set_option maxHeartbeats 1500000000 in
set_option maxRecDepth 40000 in
lemma row386 : test (encode 386) 386 = true := by decide +kernel
set_option maxHeartbeats 1500000000 in
set_option maxRecDepth 40000 in
lemma row387 : test (encode 387) 387 = true := by decide +kernel
set_option maxHeartbeats 1500000000 in
set_option maxRecDepth 40000 in
lemma row388 : test (encode 388) 388 = true := by decide +kernel
set_option maxHeartbeats 1500000000 in
set_option maxRecDepth 40000 in
lemma row389 : test (encode 389) 389 = true := by decide +kernel
set_option maxHeartbeats 1500000000 in
set_option maxRecDepth 40000 in
lemma row390 : test (encode 390) 390 = true := by decide +kernel
set_option maxHeartbeats 1500000000 in
set_option maxRecDepth 40000 in
lemma row391 : test (encode 391) 391 = true := by decide +kernel
set_option maxHeartbeats 1500000000 in
set_option maxRecDepth 40000 in
lemma row392 : test (encode 392) 392 = true := by decide +kernel
set_option maxHeartbeats 1500000000 in
set_option maxRecDepth 40000 in
lemma row393 : test (encode 393) 393 = true := by decide +kernel
set_option maxHeartbeats 1500000000 in
set_option maxRecDepth 40000 in
lemma row394 : test (encode 394) 394 = true := by decide +kernel
set_option maxHeartbeats 1500000000 in
set_option maxRecDepth 40000 in
lemma row395 : test (encode 395) 395 = true := by decide +kernel
set_option maxHeartbeats 1500000000 in
set_option maxRecDepth 40000 in
lemma row396 : test (encode 396) 396 = true := by decide +kernel
set_option maxHeartbeats 1500000000 in
set_option maxRecDepth 40000 in
lemma row397 : test (encode 397) 397 = true := by decide +kernel
set_option maxHeartbeats 1500000000 in
set_option maxRecDepth 40000 in
lemma row398 : test (encode 398) 398 = true := by decide +kernel
set_option maxHeartbeats 1500000000 in
set_option maxRecDepth 40000 in
lemma row399 : test (encode 399) 399 = true := by decide +kernel
set_option maxHeartbeats 1500000000 in
set_option maxRecDepth 40000 in
lemma row400 : test (encode 400) 400 = true := by decide +kernel
set_option maxHeartbeats 1500000000 in
set_option maxRecDepth 40000 in
lemma row401 : test (encode 401) 401 = true := by decide +kernel
set_option maxHeartbeats 1500000000 in
set_option maxRecDepth 40000 in
lemma row402 : test (encode 402) 402 = true := by decide +kernel
set_option maxHeartbeats 1500000000 in
set_option maxRecDepth 40000 in
lemma row403 : test (encode 403) 403 = true := by decide +kernel
set_option maxHeartbeats 1500000000 in
set_option maxRecDepth 40000 in
lemma row404 : test (encode 404) 404 = true := by decide +kernel
set_option maxHeartbeats 1500000000 in
set_option maxRecDepth 40000 in
lemma row405 : test (encode 405) 405 = true := by decide +kernel
set_option maxHeartbeats 1500000000 in
set_option maxRecDepth 40000 in
lemma row406 : test (encode 406) 406 = true := by decide +kernel
set_option maxHeartbeats 1500000000 in
set_option maxRecDepth 40000 in
lemma row407 : test (encode 407) 407 = true := by decide +kernel
set_option maxHeartbeats 1500000000 in
set_option maxRecDepth 40000 in
lemma row408 : test (encode 408) 408 = true := by decide +kernel
set_option maxHeartbeats 1500000000 in
set_option maxRecDepth 40000 in
lemma row409 : test (encode 409) 409 = true := by decide +kernel
set_option maxHeartbeats 1500000000 in
set_option maxRecDepth 40000 in
lemma row410 : test (encode 410) 410 = true := by decide +kernel
set_option maxHeartbeats 1500000000 in
set_option maxRecDepth 40000 in
lemma row411 : test (encode 411) 411 = true := by decide +kernel
set_option maxHeartbeats 1500000000 in
set_option maxRecDepth 40000 in
lemma row412 : test (encode 412) 412 = true := by decide +kernel
set_option maxHeartbeats 1500000000 in
set_option maxRecDepth 40000 in
lemma row413 : test (encode 413) 413 = true := by decide +kernel
set_option maxHeartbeats 1500000000 in
set_option maxRecDepth 40000 in
lemma row414 : test (encode 414) 414 = true := by decide +kernel
set_option maxHeartbeats 1500000000 in
set_option maxRecDepth 40000 in
lemma row415 : test (encode 415) 415 = true := by decide +kernel
set_option maxHeartbeats 1500000000 in
set_option maxRecDepth 40000 in
lemma row416 : test (encode 416) 416 = true := by decide +kernel
set_option maxHeartbeats 1500000000 in
set_option maxRecDepth 40000 in
lemma row417 : test (encode 417) 417 = true := by decide +kernel
set_option maxHeartbeats 1500000000 in
set_option maxRecDepth 40000 in
lemma row418 : test (encode 418) 418 = true := by decide +kernel
set_option maxHeartbeats 1500000000 in
set_option maxRecDepth 40000 in
lemma row419 : test (encode 419) 419 = true := by decide +kernel
set_option maxHeartbeats 1500000000 in
set_option maxRecDepth 40000 in
lemma row420 : test (encode 420) 420 = true := by decide +kernel
set_option maxHeartbeats 1500000000 in
set_option maxRecDepth 40000 in
lemma row421 : test (encode 421) 421 = true := by decide +kernel
set_option maxHeartbeats 1500000000 in
set_option maxRecDepth 40000 in
lemma row422 : test (encode 422) 422 = true := by decide +kernel
set_option maxHeartbeats 1500000000 in
set_option maxRecDepth 40000 in
lemma row423 : test (encode 423) 423 = true := by decide +kernel
set_option maxHeartbeats 1500000000 in
set_option maxRecDepth 40000 in
lemma row424 : test (encode 424) 424 = true := by decide +kernel
set_option maxHeartbeats 1500000000 in
set_option maxRecDepth 40000 in
lemma row425 : test (encode 425) 425 = true := by decide +kernel
set_option maxHeartbeats 1500000000 in
set_option maxRecDepth 40000 in
lemma row426 : test (encode 426) 426 = true := by decide +kernel
set_option maxHeartbeats 1500000000 in
set_option maxRecDepth 40000 in
lemma row427 : test (encode 427) 427 = true := by decide +kernel
set_option maxHeartbeats 1500000000 in
set_option maxRecDepth 40000 in
lemma row428 : test (encode 428) 428 = true := by decide +kernel
set_option maxHeartbeats 1500000000 in
set_option maxRecDepth 40000 in
lemma row429 : test (encode 429) 429 = true := by decide +kernel
set_option maxHeartbeats 1500000000 in
set_option maxRecDepth 40000 in
lemma row430 : test (encode 430) 430 = true := by decide +kernel
set_option maxHeartbeats 1500000000 in
set_option maxRecDepth 40000 in
lemma row431 : test (encode 431) 431 = true := by decide +kernel
set_option maxHeartbeats 1500000000 in
set_option maxRecDepth 40000 in
lemma row432 : test (encode 432) 432 = true := by decide +kernel
set_option maxHeartbeats 1500000000 in
set_option maxRecDepth 40000 in
lemma row433 : test (encode 433) 433 = true := by decide +kernel
set_option maxHeartbeats 1500000000 in
set_option maxRecDepth 40000 in
lemma row434 : test (encode 434) 434 = true := by decide +kernel
set_option maxHeartbeats 1500000000 in
set_option maxRecDepth 40000 in
lemma row435 : test (encode 435) 435 = true := by decide +kernel
set_option maxHeartbeats 1500000000 in
set_option maxRecDepth 40000 in
lemma row436 : test (encode 436) 436 = true := by decide +kernel
set_option maxHeartbeats 1500000000 in
set_option maxRecDepth 40000 in
lemma row437 : test (encode 437) 437 = true := by decide +kernel
set_option maxHeartbeats 1500000000 in
set_option maxRecDepth 40000 in
lemma row438 : test (encode 438) 438 = true := by decide +kernel
set_option maxHeartbeats 1500000000 in
set_option maxRecDepth 40000 in
lemma row439 : test (encode 439) 439 = true := by decide +kernel
set_option maxHeartbeats 1500000000 in
set_option maxRecDepth 40000 in
lemma row440 : test (encode 440) 440 = true := by decide +kernel
set_option maxHeartbeats 1500000000 in
set_option maxRecDepth 40000 in
lemma row441 : test (encode 441) 441 = true := by decide +kernel
set_option maxHeartbeats 1500000000 in
set_option maxRecDepth 40000 in
lemma row442 : test (encode 442) 442 = true := by decide +kernel
set_option maxHeartbeats 1500000000 in
set_option maxRecDepth 40000 in
lemma row443 : test (encode 443) 443 = true := by decide +kernel
set_option maxHeartbeats 1500000000 in
set_option maxRecDepth 40000 in
lemma row444 : test (encode 444) 444 = true := by decide +kernel
set_option maxHeartbeats 1500000000 in
set_option maxRecDepth 40000 in
lemma row445 : test (encode 445) 445 = true := by decide +kernel
set_option maxHeartbeats 1500000000 in
set_option maxRecDepth 40000 in
lemma row446 : test (encode 446) 446 = true := by decide +kernel
set_option maxHeartbeats 1500000000 in
set_option maxRecDepth 40000 in
lemma row447 : test (encode 447) 447 = true := by decide +kernel
set_option maxHeartbeats 1500000000 in
set_option maxRecDepth 40000 in
lemma row448 : test (encode 448) 448 = true := by decide +kernel
set_option maxHeartbeats 1500000000 in
set_option maxRecDepth 40000 in
lemma row449 : test (encode 449) 449 = true := by decide +kernel
set_option maxHeartbeats 1500000000 in
set_option maxRecDepth 40000 in
lemma row450 : test (encode 450) 450 = true := by decide +kernel
set_option maxHeartbeats 1500000000 in
set_option maxRecDepth 40000 in
lemma row451 : test (encode 451) 451 = true := by decide +kernel
set_option maxHeartbeats 1500000000 in
set_option maxRecDepth 40000 in
lemma row452 : test (encode 452) 452 = true := by decide +kernel
set_option maxHeartbeats 1500000000 in
set_option maxRecDepth 40000 in
lemma row453 : test (encode 453) 453 = true := by decide +kernel
set_option maxHeartbeats 1500000000 in
set_option maxRecDepth 40000 in
lemma row454 : test (encode 454) 454 = true := by decide +kernel
set_option maxHeartbeats 1500000000 in
set_option maxRecDepth 40000 in
lemma row455 : test (encode 455) 455 = true := by decide +kernel
set_option maxHeartbeats 1500000000 in
set_option maxRecDepth 40000 in
lemma row456 : test (encode 456) 456 = true := by decide +kernel
set_option maxHeartbeats 1500000000 in
set_option maxRecDepth 40000 in
lemma row457 : test (encode 457) 457 = true := by decide +kernel
set_option maxHeartbeats 1500000000 in
set_option maxRecDepth 40000 in
lemma row458 : test (encode 458) 458 = true := by decide +kernel
set_option maxHeartbeats 1500000000 in
set_option maxRecDepth 40000 in
lemma row459 : test (encode 459) 459 = true := by decide +kernel
set_option maxHeartbeats 1500000000 in
set_option maxRecDepth 40000 in
lemma row460 : test (encode 460) 460 = true := by decide +kernel
set_option maxHeartbeats 1500000000 in
set_option maxRecDepth 40000 in
lemma row461 : test (encode 461) 461 = true := by decide +kernel
set_option maxHeartbeats 1500000000 in
set_option maxRecDepth 40000 in
lemma row462 : test (encode 462) 462 = true := by decide +kernel
set_option maxHeartbeats 1500000000 in
set_option maxRecDepth 40000 in
lemma row463 : test (encode 463) 463 = true := by decide +kernel
set_option maxHeartbeats 1500000000 in
set_option maxRecDepth 40000 in
lemma row464 : test (encode 464) 464 = true := by decide +kernel
set_option maxHeartbeats 1500000000 in
set_option maxRecDepth 40000 in
lemma row465 : test (encode 465) 465 = true := by decide +kernel
set_option maxHeartbeats 1500000000 in
set_option maxRecDepth 40000 in
lemma row466 : test (encode 466) 466 = true := by decide +kernel
set_option maxHeartbeats 1500000000 in
set_option maxRecDepth 40000 in
lemma row467 : test (encode 467) 467 = true := by decide +kernel
set_option maxHeartbeats 1500000000 in
set_option maxRecDepth 40000 in
lemma row468 : test (encode 468) 468 = true := by decide +kernel
set_option maxHeartbeats 1500000000 in
set_option maxRecDepth 40000 in
lemma row469 : test (encode 469) 469 = true := by decide +kernel
set_option maxHeartbeats 1500000000 in
set_option maxRecDepth 40000 in
lemma row470 : test (encode 470) 470 = true := by decide +kernel
set_option maxHeartbeats 1500000000 in
set_option maxRecDepth 40000 in
lemma row471 : test (encode 471) 471 = true := by decide +kernel
set_option maxHeartbeats 1500000000 in
set_option maxRecDepth 40000 in
lemma row472 : test (encode 472) 472 = true := by decide +kernel
set_option maxHeartbeats 1500000000 in
set_option maxRecDepth 40000 in
lemma row473 : test (encode 473) 473 = true := by decide +kernel
set_option maxHeartbeats 1500000000 in
set_option maxRecDepth 40000 in
lemma row474 : test (encode 474) 474 = true := by decide +kernel
set_option maxHeartbeats 1500000000 in
set_option maxRecDepth 40000 in
lemma row475 : test (encode 475) 475 = true := by decide +kernel
set_option maxHeartbeats 1500000000 in
set_option maxRecDepth 40000 in
lemma row476 : test (encode 476) 476 = true := by decide +kernel
set_option maxHeartbeats 1500000000 in
set_option maxRecDepth 40000 in
lemma row477 : test (encode 477) 477 = true := by decide +kernel
set_option maxHeartbeats 1500000000 in
set_option maxRecDepth 40000 in
lemma row478 : test (encode 478) 478 = true := by decide +kernel
set_option maxHeartbeats 1500000000 in
set_option maxRecDepth 40000 in
lemma row479 : test (encode 479) 479 = true := by decide +kernel
set_option maxHeartbeats 1500000000 in
set_option maxRecDepth 40000 in
lemma row480 : test (encode 480) 480 = true := by decide +kernel
set_option maxHeartbeats 1500000000 in
set_option maxRecDepth 40000 in
lemma row481 : test (encode 481) 481 = true := by decide +kernel
set_option maxHeartbeats 1500000000 in
set_option maxRecDepth 40000 in
lemma row482 : test (encode 482) 482 = true := by decide +kernel
set_option maxHeartbeats 1500000000 in
set_option maxRecDepth 40000 in
lemma row483 : test (encode 483) 483 = true := by decide +kernel
set_option maxHeartbeats 1500000000 in
set_option maxRecDepth 40000 in
lemma row484 : test (encode 484) 484 = true := by decide +kernel
set_option maxHeartbeats 1500000000 in
set_option maxRecDepth 40000 in
lemma row485 : test (encode 485) 485 = true := by decide +kernel
set_option maxHeartbeats 1500000000 in
set_option maxRecDepth 40000 in
lemma row486 : test (encode 486) 486 = true := by decide +kernel
set_option maxHeartbeats 1500000000 in
set_option maxRecDepth 40000 in
lemma row487 : test (encode 487) 487 = true := by decide +kernel
set_option maxHeartbeats 1500000000 in
set_option maxRecDepth 40000 in
lemma row488 : test (encode 488) 488 = true := by decide +kernel
set_option maxHeartbeats 1500000000 in
set_option maxRecDepth 40000 in
lemma row489 : test (encode 489) 489 = true := by decide +kernel
set_option maxHeartbeats 1500000000 in
set_option maxRecDepth 40000 in
lemma row490 : test (encode 490) 490 = true := by decide +kernel
set_option maxHeartbeats 1500000000 in
set_option maxRecDepth 40000 in
lemma row491 : test (encode 491) 491 = true := by decide +kernel
set_option maxHeartbeats 1500000000 in
set_option maxRecDepth 40000 in
lemma row492 : test (encode 492) 492 = true := by decide +kernel
set_option maxHeartbeats 1500000000 in
set_option maxRecDepth 40000 in
lemma row493 : test (encode 493) 493 = true := by decide +kernel
set_option maxHeartbeats 1500000000 in
set_option maxRecDepth 40000 in
lemma row494 : test (encode 494) 494 = true := by decide +kernel
set_option maxHeartbeats 1500000000 in
set_option maxRecDepth 40000 in
lemma row495 : test (encode 495) 495 = true := by decide +kernel
set_option maxHeartbeats 1500000000 in
set_option maxRecDepth 40000 in
lemma row496 : test (encode 496) 496 = true := by decide +kernel
set_option maxHeartbeats 1500000000 in
set_option maxRecDepth 40000 in
lemma row497 : test (encode 497) 497 = true := by decide +kernel
set_option maxHeartbeats 1500000000 in
set_option maxRecDepth 40000 in
lemma row498 : test (encode 498) 498 = true := by decide +kernel
set_option maxHeartbeats 1500000000 in
set_option maxRecDepth 40000 in
lemma row499 : test (encode 499) 499 = true := by decide +kernel
set_option maxHeartbeats 1500000000 in
set_option maxRecDepth 40000 in
lemma row500 : test (encode 500) 500 = true := by decide +kernel
set_option maxHeartbeats 1500000000 in
set_option maxRecDepth 40000 in
lemma row501 : test (encode 501) 501 = true := by decide +kernel
set_option maxHeartbeats 1500000000 in
set_option maxRecDepth 40000 in
lemma row502 : test (encode 502) 502 = true := by decide +kernel
set_option maxHeartbeats 1500000000 in
set_option maxRecDepth 40000 in
lemma row503 : test (encode 503) 503 = true := by decide +kernel
set_option maxHeartbeats 1500000000 in
set_option maxRecDepth 40000 in
lemma row504 : test (encode 504) 504 = true := by decide +kernel
set_option maxHeartbeats 1500000000 in
set_option maxRecDepth 40000 in
lemma row505 : test (encode 505) 505 = true := by decide +kernel
set_option maxHeartbeats 1500000000 in
set_option maxRecDepth 40000 in
lemma row506 : test (encode 506) 506 = true := by decide +kernel
set_option maxHeartbeats 1500000000 in
set_option maxRecDepth 40000 in
lemma row507 : test (encode 507) 507 = true := by decide +kernel
set_option maxHeartbeats 1500000000 in
set_option maxRecDepth 40000 in
lemma row508 : test (encode 508) 508 = true := by decide +kernel
set_option maxHeartbeats 1500000000 in
set_option maxRecDepth 40000 in
lemma row509 : test (encode 509) 509 = true := by decide +kernel
set_option maxHeartbeats 1500000000 in
set_option maxRecDepth 40000 in
lemma row510 : test (encode 510) 510 = true := by decide +kernel
set_option maxHeartbeats 1500000000 in
set_option maxRecDepth 40000 in
lemma row511 : test (encode 511) 511 = true := by decide +kernel
set_option maxHeartbeats 1500000000 in
set_option maxRecDepth 40000 in
lemma row512 : test (encode 512) 512 = true := by decide +kernel
set_option maxHeartbeats 1500000000 in
set_option maxRecDepth 40000 in
lemma row513 : test (encode 513) 513 = true := by decide +kernel
set_option maxHeartbeats 1500000000 in
set_option maxRecDepth 40000 in
lemma row514 : test (encode 514) 514 = true := by decide +kernel
set_option maxHeartbeats 1500000000 in
set_option maxRecDepth 40000 in
lemma row515 : test (encode 515) 515 = true := by decide +kernel
set_option maxHeartbeats 1500000000 in
set_option maxRecDepth 40000 in
lemma row516 : test (encode 516) 516 = true := by decide +kernel
set_option maxHeartbeats 1500000000 in
set_option maxRecDepth 40000 in
lemma row517 : test (encode 517) 517 = true := by decide +kernel
set_option maxHeartbeats 1500000000 in
set_option maxRecDepth 40000 in
lemma row518 : test (encode 518) 518 = true := by decide +kernel
set_option maxHeartbeats 1500000000 in
set_option maxRecDepth 40000 in
lemma row519 : test (encode 519) 519 = true := by decide +kernel
set_option maxHeartbeats 1500000000 in
set_option maxRecDepth 40000 in
lemma row520 : test (encode 520) 520 = true := by decide +kernel
set_option maxHeartbeats 1500000000 in
set_option maxRecDepth 40000 in
lemma row521 : test (encode 521) 521 = true := by decide +kernel
set_option maxHeartbeats 1500000000 in
set_option maxRecDepth 40000 in
lemma row522 : test (encode 522) 522 = true := by decide +kernel
set_option maxHeartbeats 1500000000 in
set_option maxRecDepth 40000 in
lemma row523 : test (encode 523) 523 = true := by decide +kernel
set_option maxHeartbeats 1500000000 in
set_option maxRecDepth 40000 in
lemma row524 : test (encode 524) 524 = true := by decide +kernel
set_option maxHeartbeats 1500000000 in
set_option maxRecDepth 40000 in
lemma row525 : test (encode 525) 525 = true := by decide +kernel
set_option maxHeartbeats 1500000000 in
set_option maxRecDepth 40000 in
lemma row526 : test (encode 526) 526 = true := by decide +kernel
set_option maxHeartbeats 1500000000 in
set_option maxRecDepth 40000 in
lemma row527 : test (encode 527) 527 = true := by decide +kernel
set_option maxHeartbeats 1500000000 in
set_option maxRecDepth 40000 in
lemma row528 : test (encode 528) 528 = true := by decide +kernel
set_option maxHeartbeats 1500000000 in
set_option maxRecDepth 40000 in
lemma row529 : test (encode 529) 529 = true := by decide +kernel
set_option maxHeartbeats 1500000000 in
set_option maxRecDepth 40000 in
lemma row530 : test (encode 530) 530 = true := by decide +kernel
set_option maxHeartbeats 1500000000 in
set_option maxRecDepth 40000 in
lemma row531 : test (encode 531) 531 = true := by decide +kernel
set_option maxHeartbeats 1500000000 in
set_option maxRecDepth 40000 in
lemma row532 : test (encode 532) 532 = true := by decide +kernel
set_option maxHeartbeats 1500000000 in
set_option maxRecDepth 40000 in
lemma row533 : test (encode 533) 533 = true := by decide +kernel
set_option maxHeartbeats 1500000000 in
set_option maxRecDepth 40000 in
lemma row534 : test (encode 534) 534 = true := by decide +kernel
set_option maxHeartbeats 1500000000 in
set_option maxRecDepth 40000 in
lemma row535 : test (encode 535) 535 = true := by decide +kernel
set_option maxHeartbeats 1500000000 in
set_option maxRecDepth 40000 in
lemma row536 : test (encode 536) 536 = true := by decide +kernel
set_option maxHeartbeats 1500000000 in
set_option maxRecDepth 40000 in
lemma row537 : test (encode 537) 537 = true := by decide +kernel
set_option maxHeartbeats 1500000000 in
set_option maxRecDepth 40000 in
lemma row538 : test (encode 538) 538 = true := by decide +kernel
set_option maxHeartbeats 1500000000 in
set_option maxRecDepth 40000 in
lemma row539 : test (encode 539) 539 = true := by decide +kernel
set_option maxHeartbeats 1500000000 in
set_option maxRecDepth 40000 in
lemma row540 : test (encode 540) 540 = true := by decide +kernel
set_option maxHeartbeats 1500000000 in
set_option maxRecDepth 40000 in
lemma row541 : test (encode 541) 541 = true := by decide +kernel
set_option maxHeartbeats 1500000000 in
set_option maxRecDepth 40000 in
lemma row542 : test (encode 542) 542 = true := by decide +kernel
set_option maxHeartbeats 1500000000 in
set_option maxRecDepth 40000 in
lemma row543 : test (encode 543) 543 = true := by decide +kernel
set_option maxHeartbeats 1500000000 in
set_option maxRecDepth 40000 in
lemma row544 : test (encode 544) 544 = true := by decide +kernel
set_option maxHeartbeats 1500000000 in
set_option maxRecDepth 40000 in
lemma row545 : test (encode 545) 545 = true := by decide +kernel
set_option maxHeartbeats 1500000000 in
set_option maxRecDepth 40000 in
lemma row546 : test (encode 546) 546 = true := by decide +kernel
set_option maxHeartbeats 1500000000 in
set_option maxRecDepth 40000 in
lemma row547 : test (encode 547) 547 = true := by decide +kernel
set_option maxHeartbeats 1500000000 in
set_option maxRecDepth 40000 in
lemma row548 : test (encode 548) 548 = true := by decide +kernel
set_option maxHeartbeats 1500000000 in
set_option maxRecDepth 40000 in
lemma row549 : test (encode 549) 549 = true := by decide +kernel
set_option maxHeartbeats 1500000000 in
set_option maxRecDepth 40000 in
lemma row550 : test (encode 550) 550 = true := by decide +kernel
set_option maxHeartbeats 1500000000 in
set_option maxRecDepth 40000 in
lemma row551 : test (encode 551) 551 = true := by decide +kernel
set_option maxHeartbeats 1500000000 in
set_option maxRecDepth 40000 in
lemma row552 : test (encode 552) 552 = true := by decide +kernel
set_option maxHeartbeats 1500000000 in
set_option maxRecDepth 40000 in
lemma row553 : test (encode 553) 553 = true := by decide +kernel
set_option maxHeartbeats 1500000000 in
set_option maxRecDepth 40000 in
lemma row554 : test (encode 554) 554 = true := by decide +kernel
set_option maxHeartbeats 1500000000 in
set_option maxRecDepth 40000 in
lemma row555 : test (encode 555) 555 = true := by decide +kernel
set_option maxHeartbeats 1500000000 in
set_option maxRecDepth 40000 in
lemma row556 : test (encode 556) 556 = true := by decide +kernel
set_option maxHeartbeats 1500000000 in
set_option maxRecDepth 40000 in
lemma row557 : test (encode 557) 557 = true := by decide +kernel
set_option maxHeartbeats 1500000000 in
set_option maxRecDepth 40000 in
lemma row558 : test (encode 558) 558 = true := by decide +kernel
set_option maxHeartbeats 1500000000 in
set_option maxRecDepth 40000 in
lemma row559 : test (encode 559) 559 = true := by decide +kernel
set_option maxHeartbeats 1500000000 in
set_option maxRecDepth 40000 in
lemma row560 : test (encode 560) 560 = true := by decide +kernel
set_option maxHeartbeats 1500000000 in
set_option maxRecDepth 40000 in
lemma row561 : test (encode 561) 561 = true := by decide +kernel
set_option maxHeartbeats 1500000000 in
set_option maxRecDepth 40000 in
lemma row562 : test (encode 562) 562 = true := by decide +kernel
set_option maxHeartbeats 1500000000 in
set_option maxRecDepth 40000 in
lemma row563 : test (encode 563) 563 = true := by decide +kernel
set_option maxHeartbeats 1500000000 in
set_option maxRecDepth 40000 in
lemma row564 : test (encode 564) 564 = true := by decide +kernel
set_option maxHeartbeats 1500000000 in
set_option maxRecDepth 40000 in
lemma row565 : test (encode 565) 565 = true := by decide +kernel
set_option maxHeartbeats 1500000000 in
set_option maxRecDepth 40000 in
lemma row566 : test (encode 566) 566 = true := by decide +kernel
set_option maxHeartbeats 1500000000 in
set_option maxRecDepth 40000 in
lemma row567 : test (encode 567) 567 = true := by decide +kernel
set_option maxHeartbeats 1500000000 in
set_option maxRecDepth 40000 in
lemma row568 : test (encode 568) 568 = true := by decide +kernel
set_option maxHeartbeats 1500000000 in
set_option maxRecDepth 40000 in
lemma row569 : test (encode 569) 569 = true := by decide +kernel
set_option maxHeartbeats 1500000000 in
set_option maxRecDepth 40000 in
lemma row570 : test (encode 570) 570 = true := by decide +kernel
set_option maxHeartbeats 1500000000 in
set_option maxRecDepth 40000 in
lemma row571 : test (encode 571) 571 = true := by decide +kernel
set_option maxHeartbeats 1500000000 in
set_option maxRecDepth 40000 in
lemma row572 : test (encode 572) 572 = true := by decide +kernel
set_option maxHeartbeats 1500000000 in
set_option maxRecDepth 40000 in
lemma row573 : test (encode 573) 573 = true := by decide +kernel
set_option maxHeartbeats 1500000000 in
set_option maxRecDepth 40000 in
lemma row574 : test (encode 574) 574 = true := by decide +kernel
set_option maxHeartbeats 1500000000 in
set_option maxRecDepth 40000 in
lemma row575 : test (encode 575) 575 = true := by decide +kernel
set_option maxHeartbeats 1500000000 in
set_option maxRecDepth 40000 in
lemma row576 : test (encode 576) 576 = true := by decide +kernel
set_option maxHeartbeats 1500000000 in
set_option maxRecDepth 40000 in
lemma row577 : test (encode 577) 577 = true := by decide +kernel
set_option maxHeartbeats 1500000000 in
set_option maxRecDepth 40000 in
lemma row578 : test (encode 578) 578 = true := by decide +kernel
set_option maxHeartbeats 1500000000 in
set_option maxRecDepth 40000 in
lemma row579 : test (encode 579) 579 = true := by decide +kernel
set_option maxHeartbeats 1500000000 in
set_option maxRecDepth 40000 in
lemma row580 : test (encode 580) 580 = true := by decide +kernel
set_option maxHeartbeats 1500000000 in
set_option maxRecDepth 40000 in
lemma row581 : test (encode 581) 581 = true := by decide +kernel
set_option maxHeartbeats 1500000000 in
set_option maxRecDepth 40000 in
lemma row582 : test (encode 582) 582 = true := by decide +kernel
set_option maxHeartbeats 1500000000 in
set_option maxRecDepth 40000 in
lemma row583 : test (encode 583) 583 = true := by decide +kernel
set_option maxHeartbeats 1500000000 in
set_option maxRecDepth 40000 in
lemma row584 : test (encode 584) 584 = true := by decide +kernel
set_option maxHeartbeats 1500000000 in
set_option maxRecDepth 40000 in
lemma row585 : test (encode 585) 585 = true := by decide +kernel
set_option maxHeartbeats 1500000000 in
set_option maxRecDepth 40000 in
lemma row586 : test (encode 586) 586 = true := by decide +kernel
set_option maxHeartbeats 1500000000 in
set_option maxRecDepth 40000 in
lemma row587 : test (encode 587) 587 = true := by decide +kernel
set_option maxHeartbeats 1500000000 in
set_option maxRecDepth 40000 in
lemma row588 : test (encode 588) 588 = true := by decide +kernel
set_option maxHeartbeats 1500000000 in
set_option maxRecDepth 40000 in
lemma row589 : test (encode 589) 589 = true := by decide +kernel
set_option maxHeartbeats 1500000000 in
set_option maxRecDepth 40000 in
lemma row590 : test (encode 590) 590 = true := by decide +kernel
set_option maxHeartbeats 1500000000 in
set_option maxRecDepth 40000 in
lemma row591 : test (encode 591) 591 = true := by decide +kernel
set_option maxHeartbeats 1500000000 in
set_option maxRecDepth 40000 in
lemma row592 : test (encode 592) 592 = true := by decide +kernel
set_option maxHeartbeats 1500000000 in
set_option maxRecDepth 40000 in
lemma row593 : test (encode 593) 593 = true := by decide +kernel
set_option maxHeartbeats 1500000000 in
set_option maxRecDepth 40000 in
lemma row594 : test (encode 594) 594 = true := by decide +kernel
set_option maxHeartbeats 1500000000 in
set_option maxRecDepth 40000 in
lemma row595 : test (encode 595) 595 = true := by decide +kernel
set_option maxHeartbeats 1500000000 in
set_option maxRecDepth 40000 in
lemma row596 : test (encode 596) 596 = true := by decide +kernel
set_option maxHeartbeats 1500000000 in
set_option maxRecDepth 40000 in
lemma row597 : test (encode 597) 597 = true := by decide +kernel
set_option maxHeartbeats 1500000000 in
set_option maxRecDepth 40000 in
lemma row598 : test (encode 598) 598 = true := by decide +kernel
set_option maxHeartbeats 1500000000 in
set_option maxRecDepth 40000 in
lemma row599 : test (encode 599) 599 = true := by decide +kernel
set_option maxHeartbeats 1500000000 in
set_option maxRecDepth 40000 in
lemma row600 : test (encode 600) 600 = true := by decide +kernel

set_option maxHeartbeats 1500000000 in
set_option maxRecDepth 40000 in
lemma all_rows : Tested 301 601 := by
  exact (chain (chain (chain (chain (chain (chain (chain (chain (single row301)
    (single row302))
    (chain (single row303)
    (single row304)))
    (chain (chain (single row305)
    (single row306))
    (chain (single row307)
    (chain (single row308)
    (single row309)))))
    (chain (chain (chain (single row310)
    (single row311))
    (chain (single row312)
    (single row313)))
    (chain (chain (single row314)
    (single row315))
    (chain (single row316)
    (chain (single row317)
    (single row318))))))
    (chain (chain (chain (chain (single row319)
    (single row320))
    (chain (single row321)
    (single row322)))
    (chain (chain (single row323)
    (single row324))
    (chain (single row325)
    (chain (single row326)
    (single row327)))))
    (chain (chain (chain (single row328)
    (single row329))
    (chain (single row330)
    (chain (single row331)
    (single row332))))
    (chain (chain (single row333)
    (single row334))
    (chain (single row335)
    (chain (single row336)
    (single row337)))))))
    (chain (chain (chain (chain (chain (single row338)
    (single row339))
    (chain (single row340)
    (single row341)))
    (chain (chain (single row342)
    (single row343))
    (chain (single row344)
    (chain (single row345)
    (single row346)))))
    (chain (chain (chain (single row347)
    (single row348))
    (chain (single row349)
    (chain (single row350)
    (single row351))))
    (chain (chain (single row352)
    (single row353))
    (chain (single row354)
    (chain (single row355)
    (single row356))))))
    (chain (chain (chain (chain (single row357)
    (single row358))
    (chain (single row359)
    (single row360)))
    (chain (chain (single row361)
    (single row362))
    (chain (single row363)
    (chain (single row364)
    (single row365)))))
    (chain (chain (chain (single row366)
    (single row367))
    (chain (single row368)
    (chain (single row369)
    (single row370))))
    (chain (chain (single row371)
    (single row372))
    (chain (single row373)
    (chain (single row374)
    (single row375))))))))
    (chain (chain (chain (chain (chain (chain (single row376)
    (single row377))
    (chain (single row378)
    (single row379)))
    (chain (chain (single row380)
    (single row381))
    (chain (single row382)
    (chain (single row383)
    (single row384)))))
    (chain (chain (chain (single row385)
    (single row386))
    (chain (single row387)
    (single row388)))
    (chain (chain (single row389)
    (single row390))
    (chain (single row391)
    (chain (single row392)
    (single row393))))))
    (chain (chain (chain (chain (single row394)
    (single row395))
    (chain (single row396)
    (single row397)))
    (chain (chain (single row398)
    (single row399))
    (chain (single row400)
    (chain (single row401)
    (single row402)))))
    (chain (chain (chain (single row403)
    (single row404))
    (chain (single row405)
    (chain (single row406)
    (single row407))))
    (chain (chain (single row408)
    (single row409))
    (chain (single row410)
    (chain (single row411)
    (single row412)))))))
    (chain (chain (chain (chain (chain (single row413)
    (single row414))
    (chain (single row415)
    (single row416)))
    (chain (chain (single row417)
    (single row418))
    (chain (single row419)
    (chain (single row420)
    (single row421)))))
    (chain (chain (chain (single row422)
    (single row423))
    (chain (single row424)
    (chain (single row425)
    (single row426))))
    (chain (chain (single row427)
    (single row428))
    (chain (single row429)
    (chain (single row430)
    (single row431))))))
    (chain (chain (chain (chain (single row432)
    (single row433))
    (chain (single row434)
    (single row435)))
    (chain (chain (single row436)
    (single row437))
    (chain (single row438)
    (chain (single row439)
    (single row440)))))
    (chain (chain (chain (single row441)
    (single row442))
    (chain (single row443)
    (chain (single row444)
    (single row445))))
    (chain (chain (single row446)
    (single row447))
    (chain (single row448)
    (chain (single row449)
    (single row450)))))))))
    (chain (chain (chain (chain (chain (chain (chain (single row451)
    (single row452))
    (chain (single row453)
    (single row454)))
    (chain (chain (single row455)
    (single row456))
    (chain (single row457)
    (chain (single row458)
    (single row459)))))
    (chain (chain (chain (single row460)
    (single row461))
    (chain (single row462)
    (single row463)))
    (chain (chain (single row464)
    (single row465))
    (chain (single row466)
    (chain (single row467)
    (single row468))))))
    (chain (chain (chain (chain (single row469)
    (single row470))
    (chain (single row471)
    (single row472)))
    (chain (chain (single row473)
    (single row474))
    (chain (single row475)
    (chain (single row476)
    (single row477)))))
    (chain (chain (chain (single row478)
    (single row479))
    (chain (single row480)
    (chain (single row481)
    (single row482))))
    (chain (chain (single row483)
    (single row484))
    (chain (single row485)
    (chain (single row486)
    (single row487)))))))
    (chain (chain (chain (chain (chain (single row488)
    (single row489))
    (chain (single row490)
    (single row491)))
    (chain (chain (single row492)
    (single row493))
    (chain (single row494)
    (chain (single row495)
    (single row496)))))
    (chain (chain (chain (single row497)
    (single row498))
    (chain (single row499)
    (chain (single row500)
    (single row501))))
    (chain (chain (single row502)
    (single row503))
    (chain (single row504)
    (chain (single row505)
    (single row506))))))
    (chain (chain (chain (chain (single row507)
    (single row508))
    (chain (single row509)
    (single row510)))
    (chain (chain (single row511)
    (single row512))
    (chain (single row513)
    (chain (single row514)
    (single row515)))))
    (chain (chain (chain (single row516)
    (single row517))
    (chain (single row518)
    (chain (single row519)
    (single row520))))
    (chain (chain (single row521)
    (single row522))
    (chain (single row523)
    (chain (single row524)
    (single row525))))))))
    (chain (chain (chain (chain (chain (chain (single row526)
    (single row527))
    (chain (single row528)
    (single row529)))
    (chain (chain (single row530)
    (single row531))
    (chain (single row532)
    (chain (single row533)
    (single row534)))))
    (chain (chain (chain (single row535)
    (single row536))
    (chain (single row537)
    (single row538)))
    (chain (chain (single row539)
    (single row540))
    (chain (single row541)
    (chain (single row542)
    (single row543))))))
    (chain (chain (chain (chain (single row544)
    (single row545))
    (chain (single row546)
    (single row547)))
    (chain (chain (single row548)
    (single row549))
    (chain (single row550)
    (chain (single row551)
    (single row552)))))
    (chain (chain (chain (single row553)
    (single row554))
    (chain (single row555)
    (chain (single row556)
    (single row557))))
    (chain (chain (single row558)
    (single row559))
    (chain (single row560)
    (chain (single row561)
    (single row562)))))))
    (chain (chain (chain (chain (chain (single row563)
    (single row564))
    (chain (single row565)
    (single row566)))
    (chain (chain (single row567)
    (single row568))
    (chain (single row569)
    (chain (single row570)
    (single row571)))))
    (chain (chain (chain (single row572)
    (single row573))
    (chain (single row574)
    (chain (single row575)
    (single row576))))
    (chain (chain (single row577)
    (single row578))
    (chain (single row579)
    (chain (single row580)
    (single row581))))))
    (chain (chain (chain (chain (single row582)
    (single row583))
    (chain (single row584)
    (single row585)))
    (chain (chain (single row586)
    (single row587))
    (chain (single row588)
    (chain (single row589)
    (single row590)))))
    (chain (chain (chain (single row591)
    (single row592))
    (chain (single row593)
    (chain (single row594)
    (single row595))))
    (chain (chain (single row596)
    (single row597))
    (chain (single row598)
    (chain (single row599)
    (single row600))))))))))
end Windows

theorem OMA.solution : OMA.R_oeis_a039824_R1_H2_R1_H1_R1_H2_R1.H1 := by
  intro n i m j lo hn hl _ _ a b c _ _ _ _ e
  have h := Windows.test_ok hn (Windows.all_rows n (by omega) (by omega))
    (i := i) (j := j) (by rw [← sq]; omega) (by rw [← sq]; omega) e
  omega
