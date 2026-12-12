import OMAStatements.S_mo_99947
import Mathlib

open OMA.S_mo_99947 Finset Filter Topology
noncomputable section
namespace FoldSum

variable (m x u : ℂ)

lemma fact_ne (k : ℕ) : (k.factorial : ℂ) ≠ 0 := by exact_mod_cast (Nat.factorial_pos k).ne'

lemma rs (w : ℂ) (n : ℕ) : rise w (n+1) = rise w n * (w+n) := rfl

lemma join (w : ℂ) (a b : ℕ) :
    rise w (a+b) = rise w a * rise (w+a) b := by
  induction b with
  | zero => simp [rise]
  | succ b ih =>
    rw [← Nat.add_assoc, rise, ih, rs (w+a) b]
    push_cast
    ring

lemma rev (w : ℂ) (j : ℕ) :
    rise w j = (-1 : ℂ)^j * rise (1-w-j) j := by
  induction j generalizing w with
  | zero => simp [rise]
  | succ j ih =>
    rw [rs w j, ih w, Nat.cast_succ, pow_succ]
    rw [show rise (1-w-((j:ℂ)+1)) (j+1) =
        (1-w-((j:ℂ)+1)) * rise (1-w-j) j by
          rw [Nat.add_comm j 1,join]
          simp only [rise, Nat.cast_zero, Nat.cast_one,add_zero,one_mul]
          rw [show 1-w-((j:ℂ)+1)+1 = 1-w-j by ring]]
    ring

lemma duplication (w : ℂ) (j : ℕ) :
    rise w (2*j) = 4^j * rise (w/2) j * rise ((1+w)/2) j := by
  induction j with
  | zero => simp [rise]
  | succ j ih =>
    rw [Nat.mul_succ,rs w (2*j+1),rs w (2*j),ih,rs (w/2) j,
      rs ((1+w)/2) j, pow_succ]
    push_cast
    ring

lemma factorial_rise (a j : ℕ) : rise ((a:ℂ)+1) j * a.factorial = ((a+j).factorial : ℂ) := by
  induction j with
  | zero => simp [rise]
  | succ j ih =>
    rw [← Nat.add_assoc,Nat.factorial_succ,rise]
    push_cast
    rw [← ih]; ring

lemma choose_rise (a j : ℕ) :
    rise ((a:ℂ)+1) j = ((a+j).choose j : ℂ) * j.factorial := by
  apply mul_right_cancel₀ (fact_ne a)
  rw [factorial_rise]
  have h := Nat.choose_mul_factorial_mul_factorial (show j ≤ a+j by omega)
  rw [Nat.add_sub_cancel] at h
  exact_mod_cast h.symm

set_option maxHeartbeats 1200000 in
lemma cancel (m y z : ℂ) (hz : z ≠ 0) (k j : ℕ) (hj : 2*j ≤ k) :
    num m y z k j = den m k j * coeff m (2*y/z) (y*z/2) k j := by
  let a := k-2*j
  have hk : k = a + 2*j := by unfold a; omega
  have km : (k:ℂ) = a + 2*(j:ℂ) := by exact_mod_cast hk
  have h₁ : rise m k = rise m j * rise (m+j) a * rise (m+j+a) j := by
    rw [show k = j+a+j by omega,join,join]
    rw [show m + ((j+a : ℕ):ℂ) = m+j+a by push_cast; ring]
  have h₂ : rise (1-m-k) j = (-1:ℂ)^j * rise (m+j+a) j := by
    rw [rev (1-m-k),km]
    congr 2
    ring
  have h₃ : rise (-(k:ℂ)+j) j = (-1:ℂ)^j * ((a+j).choose j : ℂ) * j.factorial := by
    rw [rev (-(k:ℂ)+j),km,
      show 1 - (-(a+2*(j:ℂ))+j) - j = (a:ℂ)+1 by ring,choose_rise]
    ring
  have h₄ : 4^j * rise (-(k:ℂ)/2) j * rise ((1-k)/2) j =
      rise (-(k:ℂ)) j * rise (-(k:ℂ)+j) j := by
    have h := (duplication (-(k:ℂ)) j).symm
    rw [two_mul,join] at h
    simpa only [sub_eq_add_neg] using h
  have hr : (2*y/z)^k * (z^2)^j = (2*y/z)^(a+j) * (y*z/2)^j * (4:ℂ)^j := by
    rw [show k = (a+j)+j by omega,pow_add,mul_assoc,← mul_pow,
      mul_assoc,← mul_pow]
    congr 2
    field_simp
    ring
  unfold num den coeff
  rw [if_pos hj, show k-2*j = a from rfl, show k-j = a+j by omega, h₁,h₂]
  calc
    _ = ((2*y/z)^k * (z^2)^j) * (rise m j * rise (m+j) a * rise (m+j+a) j) *
        rise (-(k:ℂ)/2) j * rise ((1-k)/2) j := by ring
    _ = ((2*y/z)^(a+j) * (y*z/2)^j) * (rise m j * rise (m+j) a * rise (m+j+a) j) *
        (4^j * rise (-(k:ℂ)/2) j * rise ((1-k)/2) j) := by rw [hr]; ring
    _ = _ := by rw [h₄,h₃]; field_simp [fact_ne k]

lemma ch (n j : ℕ) (hj : j ≤ n) :
    ((n+1).choose j : ℂ) * ((n:ℂ)+1-j) = (n.choose j : ℂ) * (n+1:ℂ) := by
  have e := congrArg (Nat.cast : ℕ → ℂ) (Nat.choose_mul_succ_eq n j).symm
  rw [Nat.cast_mul,Nat.cast_sub (show j ≤ n+1 by omega),Nat.cast_mul,Nat.cast_add,Nat.cast_one] at e
  exact e

lemma ch' (n j : ℕ) (_hj : j ≤ n) :
    (n.choose (j+1) : ℂ) * ((j:ℂ)+1) = (n.choose j : ℂ) * (n-j:ℂ) := by
  have s := Nat.add_one_mul_choose_eq n j
  have v := congrArg (Nat.cast : ℕ → ℂ) s
  rw [Nat.choose_succ_succ] at v
  push_cast at v
  linear_combination -v

set_option maxHeartbeats 800000 in
lemma row (k j : ℕ) :
    ((k:ℂ)+1)*(k+1-2*(j:ℂ))*coeff m x u (k+1) j =
    x*(k+1-(j:ℂ))*(m+k-j)*coeff m x u k j := by
  by_cases e : 2*j ≤ k
  · have c := ch (k-j) j (by omega)
    rw [Nat.cast_sub (by omega : j ≤ k)] at c
    unfold coeff
    rw [if_pos (by omega),if_pos e,show k+1-j=k-j+1 by omega,
      show k+1-2*j=k-2*j+1 by omega,rs,pow_succ,Nat.factorial_succ]
    rw [Nat.cast_sub e]
    push_cast
    have hn : (k:ℂ)+1 ≠ 0 := by exact_mod_cast (Nat.succ_ne_zero k)
    field_simp [fact_ne k,hn]
    linear_combination x * (m+k-j) * rise (m+j) (k-2*j) * x^(k-j) * u^j * c
  · have ez : coeff m x u k j = 0 := by simp [coeff,e]
    rw [ez,mul_zero]
    by_cases b : 2*j ≤ k+1
    · have eq : (k:ℂ)+1 = 2*j := by exact_mod_cast (show k+1 = 2*j by omega)
      rw [eq,sub_self,mul_zero,zero_mul]
    · simp [coeff,b]

set_option maxHeartbeats 800000 in
lemma diag (k j : ℕ) :
    ((k:ℂ)+1)*((j:ℂ)+1)*(m+j)*coeff m x u (k+1) (j+1) =
    u*(k-2*(j:ℂ))*coeff m x u k j := by
  by_cases e : 2*j < k
  · have c := ch' (k-j) j (by omega)
    rw [Nat.cast_sub (by omega : j ≤ k)] at c
    let a := k+1-2*(j+1)
    have er : rise (m+j) (k-2*j) = (m+j)*rise (m+(↑(j+1:ℕ):ℂ)) a := by
      rw [show k-2*j=1+a by unfold a; omega,join]
      simp only [rise,Nat.cast_zero,Nat.cast_one,add_zero,one_mul]
      push_cast
      rw [add_assoc]
    unfold coeff
    rw [if_pos (by omega),if_pos e.le,er,Nat.succ_sub_succ_eq_sub,
      pow_succ u,Nat.factorial_succ]
    change _ * (_ * rise _ a * _ * _ / _) = _
    push_cast
    have hn : (k:ℂ)+1 ≠ 0 := by exact_mod_cast (Nat.succ_ne_zero k)
    field_simp [fact_ne k,hn]
    linear_combination u * (m+j) * rise (m+((j:ℂ)+1)) a * x^(k-j) * u^j * c
  · have hz : coeff m x u (k+1) (j+1) = 0 := by simp [coeff,show ¬2*(j+1)≤k+1 by omega]
    rw [hz,mul_zero]
    by_cases h : 2*j ≤ k
    · have he : (k:ℂ) = 2*j := by exact_mod_cast (show k = 2*j by omega)
      rw [he,sub_self,mul_zero,zero_mul]
    · simp [coeff,h]

def M (k d : ℕ) : ℂ := ∑ j ∈ range (k+1), (j:ℂ)^d * coeff m x u k j

lemma moments (k d : ℕ) :
    ((k:ℂ)+1)*(((k:ℂ)+1)*M m x u (k+1) d - 2*M m x u (k+1) (d+1)) =
    x*(((k:ℂ)+1)*(m+k)*M m x u k d -
      (2*(k:ℂ)+m+1)*M m x u k (d+1) + M m x u k (d+2)) := by
  have hz : coeff m x u (k+1) (k+1) = 0 := by
    simp [coeff,show ¬2*(k+1) ≤ k+1 by omega]
  simp only [M,mul_sum,← sum_sub_distrib,← sum_add_distrib]
  rw [sum_range_succ _ (k+1)]
  simp only [hz,mul_zero,sub_zero,add_zero]
  apply sum_congr rfl
  intro j _
  linear_combination (j:ℂ)^d * row m x u k j

lemma mixed (k : ℕ) :
    ((k:ℂ)+1)*(M m x u (k+1) 2 + (m-1)*M m x u (k+1) 1) =
    u*((k:ℂ)*M m x u k 0 - 2*M m x u k 1) := by
  simp only [M,mul_sum,← sum_sub_distrib,← sum_add_distrib]
  rw [sum_range_succ' _ (k+1)]
  simp only [Nat.cast_zero,zero_pow (by decide : (2:ℕ) ≠ 0),pow_one,zero_mul,mul_zero,add_zero,
    Nat.cast_succ,pow_zero,one_mul]
  apply sum_congr rfl
  intro j _
  linear_combination diag m x u k j

lemma mixed' (k : ℕ) :
    ((k:ℂ)+1)*(M m x u (k+1) 3 + (m-1)*M m x u (k+1) 2) =
    u*((k:ℂ)*M m x u k 1 - 2*M m x u k 2) +
    u*((k:ℂ)*M m x u k 0 - 2*M m x u k 1) := by
  simp only [M,mul_sum,← sum_sub_distrib,← sum_add_distrib]
  rw [sum_range_succ' _ (k+1)]
  simp only [Nat.cast_zero,zero_pow (by decide : (2:ℕ) ≠ 0),
    zero_pow (by decide : (3:ℕ) ≠ 0),zero_mul,mul_zero,add_zero,Nat.cast_succ]
  apply sum_congr rfl
  intro j _
  linear_combination ((j:ℂ)+1) * diag m x u k j

lemma rise_zero (a b : ℕ) (lt : a < b) : rise (-(a:ℂ)) b = 0 := by
  obtain ⟨c,hc⟩ := Nat.exists_eq_add_of_le (show a+1 ≤ b by omega)
  rw [hc,join,rs]
  ring

lemma reset (j d : ℕ) (mj : m + (j:ℂ) = 1) :
    M m x u (2*j) d = (j:ℂ)^d * ((x*u)^j / (2*j).factorial) := by
  unfold M
  rw [sum_eq_single j]
  · simp only [coeff,le_refl,if_true,Nat.sub_self,
      show 2*j-j=j by omega,Nat.choose_self,Nat.cast_one,rise,one_mul,mul_pow]
  · intro i _ hi
    by_cases h : 2*i ≤ 2*j
    · have gi : i < j := by omega
      have e : m+i = -((j-i-1:ℕ):ℂ) := by
        rw [Nat.cast_sub (by omega : 1 ≤ j-i),Nat.cast_sub gi.le]
        push_cast
        linear_combination mj
      simp [coeff,h,e,rise_zero (j-i-1) (2*j-2*i) (by omega)]
    · simp [coeff,h]
  · intro h
    exact False.elim (h (mem_range.mpr (by omega)))

lemma resonate (n a k : ℕ) (e : (k:ℂ)+1+2*((n:ℂ)-a)-2 = 0) :
    k+1=2*((k+1)/2) ∧ ((n:ℂ)-a)+ ((↑((k+1)/2 : ℕ)):ℂ) = 1 := by
  have eq : (k:ℂ) + 1 + 2*n = 2*(a:ℂ)+2 := by linear_combination e
  have eq' : k+1+2*n=2*a+2 := by exact_mod_cast eq
  have e₂ : n + (k+1)/2 = a+1 := by omega
  refine ⟨by omega,?_⟩
  have e₃ : (n:ℂ) + (↑((k+1)/2 : ℕ) : ℂ) = a+1 := by exact_mod_cast e₂
  linear_combination e₃

def exactState (k : ℕ) : State :=
  ⟨M m x u k 0, M m x u k 1, M m x u k 2, M m x u k 3,
    ∑ i ∈ range (k+1), M m x u i 0⟩

set_option maxHeartbeats 1600000 in
lemma step (n a k : ℕ) (hm : m = (n:ℂ)-a) :
    advance m x u k (exactState m x u k) = exactState m x u (k+1) := by
  have hn : (k:ℂ)+1 ≠ 0 := by exact_mod_cast (Nat.succ_ne_zero k)
  have mix := mixed m x u k
  have mix' := mixed' m x u k
  have r : u*((k:ℂ)*M m x u k 0 - 2*M m x u k 1)/((k:ℂ)+1) =
      M m x u (k+1) 2 + (m-1)*M m x u (k+1) 1 := by
    rw [div_eq_iff hn]; linear_combination -mix
  have w : u*((k:ℂ)*M m x u k 1 - 2*M m x u k 2)/((k:ℂ)+1) =
      M m x u (k+1) 3 + (m-1)*M m x u (k+1) 2 -
      (M m x u (k+1) 2 + (m-1)*M m x u (k+1) 1) := by
    rw [div_eq_iff hn]; linear_combination mix - mix'
  unfold exactState
  rw [sum_range_succ _ (k+1)]
  by_cases e : (k:ℂ)+1+2*m-2 = 0
  · obtain ⟨hk,hj⟩ := resonate n a k (by rw [← hm]; exact e)
    rw [← hm] at hj
    have h (d : ℕ) : M m x u (k+1) d =
        (↑((k+1)/2:ℕ):ℂ)^d * ((x*u)^((k+1)/2) / (k+1).factorial) := by
      have t := reset m x u ((k+1)/2) d hj
      rw [← hk] at t
      exact t
    simp only [advance, if_pos e, h, pow_zero, one_mul, pow_one]
  · have q :
        (x*(((k:ℂ)+1)*(m+k)*M m x u k 1 -
          (2*(k:ℂ)+m+1)*M m x u k 2 + M m x u k 3) +
          2*((k:ℂ)+1)*(M m x u (k+1) 2 + (m-1)*M m x u (k+1) 1)) /
          (((k:ℂ)+1)*(k+1+2*m-2)) = M m x u (k+1) 1 := by
      rw [div_eq_iff (mul_ne_zero hn e)]
      linear_combination -moments m x u k 1
    have p :
        (x*(((k:ℂ)+1)*(m+k)*M m x u k 0 -
          (2*(k:ℂ)+m+1)*M m x u k 1 + M m x u k 2)/((k:ℂ)+1) +
          2*M m x u (k+1) 1) / ((k:ℂ)+1) = M m x u (k+1) 0 := by
      rw [div_eq_iff hn,← eq_sub_iff_add_eq,div_eq_iff hn]
      linear_combination -moments m x u k 0
    simp only [advance,if_neg e,r,w,q,p,add_sub_cancel_right,sub_add_cancel]

lemma prod (n a k : ℕ) (hm : m = (n:ℂ)-a) :
    transfer m x u k = exactState m x u k := by
  induction k with
  | zero => simp [transfer,exactState,M,coeff,rise]
  | succ k ih => rw [transfer,ih,step m x u n a k hm]

lemma recover (y z : ℂ) (hz : z ≠ 0) (k : ℕ) :
    term m y z k = M m (2*y/z) (y*z/2) k 0 := by
  unfold term M
  simp only [pow_zero,one_mul]
  calc
    _ = ∑ j ∈ range (k/2+1), coeff m (2*y/z) (y*z/2) k j := by
      apply sum_congr rfl
      intro j hj
      have le := mem_range.mp hj
      split
      · rfl
      · rename_i ne
        rw [cancel m y z hz k j (by omega),mul_div_cancel_left₀ _ ne]
    _ = _ := by
      refine sum_subset (range_mono (by omega)) ?_
      intro j hj h
      rw [mem_range] at h
      simp [coeff,show ¬2*j≤k by omega]


/-- Coefficient of X^d in (1-X)^n (1-X)^(-n-1). -/
lemma one (n d : ℕ) : factor n d = 1 := by
  induction n with
  | zero =>
    unfold factor
    rw [sum_eq_single 0]
    · simp
    · intro i _ hi
      simp [Nat.choose_eq_zero_of_lt (Nat.pos_of_ne_zero hi)]
    · simp
  | succ n ih =>
    let b (i : ℕ) := (-1:ℂ)^i * n.choose i *
      ((n+1+(d-i)).choose (d-i):ℂ)
    let c (i : ℕ) := (-1:ℂ)^i * n.choose i *
      ((n+1+(d-(i+1))).choose (d-(i+1)):ℂ)
    have left : factor (n+1) d = ∑ i ∈ range (d+1), b i - ∑ i ∈ range d, c i := by
      unfold factor
      rw [sum_range_succ',sum_range_succ' b]
      have z : (-1:ℂ)^0 * (n+1).choose 0 * (n+1+(d-0)).choose (d-0) = b 0 := by simp [b]
      rw [z,add_sub_right_comm,← sum_sub_distrib]
      congr 1
      apply sum_congr rfl
      intro i _
      unfold b c
      rw [Nat.choose_succ_succ,Nat.cast_add,pow_succ]
      ring
    rw [left,← ih]
    unfold factor
    rw [sum_range_succ b,sum_range_succ _ d,add_sub_right_comm,← sum_sub_distrib]
    congr 1
    · apply sum_congr rfl
      intro i hi
      have hi' := mem_range.mp hi
      unfold b c
      have h : d-i = d-(i+1)+1 := by omega
      rw [h,← Nat.add_assoc, Nat.choose_succ_succ, Nat.cast_add]
      rw [show n+1+(d-(i+1))=n+(d-(i+1))+1 by omega]
      rw [show n+(d-(i+1)+1)=n+(d-(i+1))+1 by omega]
      ring
    · simp [b]

lemma rectangular (n : ℕ) :
    ∑ k ∈ range (n+1), M m x u k 0 =
      ∑ j ∈ range (n/2+1), ∑ k ∈ range (n+1), coeff m x u k j := by
  unfold M
  simp only [pow_zero,one_mul]
  rw [sum_comm (s := range (n/2+1)) (t := range (n+1))]
  apply sum_congr rfl
  intro k hk
  have h := mem_range.mp hk
  rcases le_total (k+1) (n/2+1) with e|e
  · apply sum_subset (range_mono e)
    intro j _ hj
    rw [mem_range] at hj
    simp [coeff,show ¬2*j≤k by omega]
  · symm
    apply sum_subset (range_mono e)
    intro j _ hj
    rw [mem_range] at hj
    simp [coeff,show ¬2*j≤k by omega]

lemma closed (n : ℕ) :
    ∑ k ∈ range (n+1), M m x u k 0 = hyper m x (x*u) n := by
  rw [rectangular]
  unfold hyper
  apply sum_congr rfl
  intro j hj
  have h := mem_range.mp hj
  conv_lhs => rw [show n+1 = 2*j+(n-2*j+1) by omega, sum_range_add]
  have z : ∑ k ∈ range (2*j), coeff m x u k j = 0 := by
    apply sum_eq_zero
    intro k hk
    simp [coeff,not_le.mpr (mem_range.mp hk)]
  rw [z,zero_add]
  apply sum_congr rfl
  intro r _
  rw [one,mul_one,Nat.add_comm (2*j) r]
  unfold coeff
  rw [if_pos (by omega),show r+2*j-j=r+j by omega,Nat.add_sub_cancel,
    pow_add,mul_pow]
  ring


def triangle (n : ℕ) :=
  ((range (n/2+1)) ×ˢ (range (n+1))).filter (fun p => p.2+2*p.1 ≤ n)

lemma tri_mem (p : ℕ × ℕ) (n : ℕ) : p ∈ triangle n ↔ p.2+2*p.1 ≤ n := by
  simp only [triangle,mem_filter,mem_product,mem_range]
  omega

lemma limit (v B : ℂ) (h : HasSum (bi m x v) B) :
    Tendsto (hyper m x v) atTop (𝓝 B) := by
  have tt : Tendsto triangle atTop atTop := by
    apply tendsto_atTop_finset_of_monotone
    · intro i j ij p hp
      rw [tri_mem] at hp ⊢
      exact hp.trans ij
    · exact fun p => ⟨_, (tri_mem p _).mpr le_rfl⟩
  have ht : Tendsto (fun n => ∑ p ∈ triangle n, bi m x v p) atTop (𝓝 B) :=
    (show Tendsto (fun s : Finset (ℕ × ℕ) => ∑ p ∈ s, bi m x v p) atTop (𝓝 B) from h).comp tt
  apply ht.congr'
  filter_upwards with n
  simp only [triangle,sum_filter,sum_product,hyper,one,mul_one]
  apply sum_congr rfl
  intro j hj
  rw [mem_range] at hj
  change (∑ r ∈ range (n+1), if r + 2*j ≤ n then bi m x v (j,r) else 0) = _
  rw [← sum_filter]
  have he : (range (n+1)).filter (fun r => r+2*j ≤ n) = range (n-2*j+1) := by
    ext i
    simp only [mem_filter,mem_range]
    omega
  rw [he]
  rfl

end FoldSum
open FoldSum

theorem OMA.solution : type_of% @OMA.S_mo_99947.main := by
  refine ⟨FoldSum.cancel,?_⟩
  intro n a y z hz K m S
  have hz' : (z:ℂ) ≠ 0 := by exact_mod_cast hz.ne'
  have h (N : ℕ) : K * (∑ k ∈ range (N+1), term m y z k) = S N := by
    unfold S
    rw [FoldSum.prod m _ _ n a N rfl]
    simp only [exactState,recover m y z hz']
  have hf (N : ℕ) : S N = K * hyper m (2*y/z) (y^2) N := by
    unfold S
    rw [FoldSum.prod m _ _ n a N rfl]
    simp only [exactState]
    rw [closed, show (2*y/(z:ℂ))*(y*z/2) = y^2 by field_simp]
  refine ⟨h n,hf n,?_,fun L => by simp_rw [h]⟩
  intro B hb
  simp_rw [h,hf]
  exact tendsto_const_nhds.mul (FoldSum.limit _ _ _ _ hb)

