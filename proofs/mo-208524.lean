import OMAStatements.S_mo_208524
import Mathlib

open Finset
namespace Harmonics

/-- Positive partial sums are bounded by comparing the convolution triangle
    with the entire square. This works at the radius of convergence too. -/
theorem catGF (z : ℝ) (hz : 0 ≤ z) (hl : z ≤ 1/4) :
    HasSum (fun p : ℕ => (catalan p : ℝ) * z^p) (2 / (1 + Real.sqrt (1-4*z))) := by
  let f := fun n : ℕ => (catalan n : ℝ) * z^n
  have hf : ∀ n, 0 ≤ f n := fun n => by dsimp [f]; positivity
  have h0 : f 0 = 1 := by simp [f]
  have hstep (n : ℕ) : f (n+1) = z * ∑ k ∈ range (n+1), f k * f (n-k) := by
    dsimp [f]
    rw [catalan_succ, Fin.sum_univ_eq_sum_range (fun i => catalan i * catalan (n-i))]
    push_cast
    rw [sum_mul, mul_sum]
    apply sum_congr rfl
    intro k hk
    have ha : z^k * z^(n-k) = z^n := by
      rw [← pow_add, Nat.add_sub_of_le (Nat.le_of_lt_succ (mem_range.mp hk))]
    rw [pow_succ, ← ha]
    ring
  have hbd (n : ℕ) : ∑ k ∈ range n, f k ≤ 2 := by
    induction n with
    | zero => simp
    | succ n ih =>
      have htri : ∑ j ∈ range n, ∑ k ∈ range (j+1), f k * f (j-k)
          ≤ (∑ k ∈ range n, f k)^2 := by
        rw [sum_range_diag_flip n (fun j k => f j * f k), sq, sum_mul_sum]
        apply sum_le_sum
        intro j _
        exact sum_le_sum_of_subset_of_nonneg (range_mono (Nat.sub_le n j))
          (fun k _ _ => mul_nonneg (hf j) (hf k))
      have hsq := pow_le_pow_left₀ (sum_nonneg (fun i _ => hf i)) ih 2
      rw [sum_range_succ', h0]
      simp_rw [hstep]
      rw [← mul_sum]
      linarith [mul_le_mul_of_nonneg_left (htri.trans hsq) hz]
  have hs : Summable f := summable_of_sum_range_le hf hbd
  let c := ∑' n, f n
  have hc : c ≤ 2 := Real.tsum_le_of_sum_range_le hf hbd
  have hrec : c = 1 + z * (c*c) := by
    have hm := hs.tsum_mul_tsum_eq_tsum_sum_range hs (hs.mul_of_nonneg hs hf hf)
    change c*c = _ at hm
    rw [hm, ← tsum_mul_left]
    exact hs.tsum_eq_zero_add.trans (congrArg₂ (· + ·) h0 (tsum_congr hstep))
  have hroot : Real.sqrt (1-4*z) = 1 - 2*z*c := by
    have hp : 0 ≤ 1 - 2*z*c := by linarith [mul_le_mul_of_nonneg_left hc hz]
    apply (Real.sqrt_eq_iff_eq_sq (by linarith) hp).mpr
    linear_combination 4*z*hrec
  have hval : c = 2 / (1 + Real.sqrt (1-4*z)) := by
    apply (eq_div_iff (by positivity : 1 + Real.sqrt (1-4*z) ≠ 0)).mpr
    rw [hroot]
    linear_combination 2*hrec
  rw [← hval]
  exact hs.hasSum

theorem catBound (n : ℕ) : (catalan n : ℝ) * (4⁻¹ : ℝ)^n ≤ 2 := by
  have hb := catGF (4⁻¹) (by norm_num) (by norm_num)
  have h := hb.summable.le_tsum n (fun i _ => by positivity)
  rw [hb.tsum_eq] at h
  norm_num at h ⊢
  exact h

end Harmonics

namespace Harmonics

/-- On the closed unit disk the positive Catalan majorant determines
    the square-root branch, even at the branch point. -/
theorem catComplex (w u : ℂ) (hw : ‖w‖ ≤ 1) (hu : u^2 = 1-w) (hr : 0 ≤ u.re) :
    HasSum (fun p : ℕ => (catalan p : ℂ) * (4⁻¹ : ℂ)^p * (1-w^(p+1))) (2*u) := by
  have hbase : HasSum (fun n : ℕ => (catalan n : ℝ) * (4⁻¹ : ℝ)^n) 2 := by
    have h := catGF (4⁻¹) (by norm_num) (by norm_num)
    norm_num at h ⊢
    exact h
  let z := (4⁻¹ : ℂ) * w
  have hz : ‖z‖ ≤ (4⁻¹ : ℝ) := by
    dsimp [z]
    rw [norm_mul, norm_inv, Complex.norm_ofNat]
    simpa only [mul_one] using mul_le_mul_of_nonneg_left hw (by positivity : 0 ≤ (4⁻¹ : ℝ))
  let f := fun n : ℕ => (catalan n : ℂ) * z^n
  have hf (n : ℕ) : ‖f n‖ ≤ (catalan n : ℝ) * (4⁻¹ : ℝ)^n := by
    dsimp [f]
    rw [norm_mul, Complex.norm_natCast, norm_pow]
    exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg z) hz n) (by positivity)
  have hs : Summable f := hbase.summable.of_norm_bounded hf
  let c := ∑' n, f n
  have hc : ‖c‖ ≤ 2 := by
    exact (norm_tsum_le_tsum_norm hs.norm).trans
      ((hs.norm.tsum_le_tsum hf hbase.summable).trans_eq hbase.tsum_eq)
  have h0 : f 0 = 1 := by simp [f]
  have hstep (n : ℕ) : f (n+1) = z * ∑ k ∈ range (n+1), f k * f (n-k) := by
    dsimp [f]
    rw [catalan_succ, Fin.sum_univ_eq_sum_range (fun i => catalan i * catalan (n-i))]
    push_cast
    rw [sum_mul, mul_sum]
    apply sum_congr rfl
    intro k hk
    have ha : z^k * z^(n-k) = z^n := by
      rw [← pow_add, Nat.add_sub_of_le (Nat.le_of_lt_succ (mem_range.mp hk))]
    rw [pow_succ, ← ha]
    ring
  have hrec : c = 1 + z * (c*c) := by
    have hm := tsum_mul_tsum_eq_tsum_sum_range_of_summable_norm hs.norm hs.norm
    change c*c = _ at hm
    rw [hm, ← tsum_mul_left]
    exact hs.tsum_eq_zero_add.trans (congrArg₂ (· + ·) h0 (tsum_congr hstep))
  have hwz : w = 4*z := by dsimp [z]; ring
  have hsq : (1-2*z*c)^2 = u^2 := by
    rw [hu, hwz]
    linear_combination -4*z*hrec
  have hroot : 1-2*z*c = u := by
    rcases sq_eq_sq_iff_eq_or_eq_neg.mp hsq with h|h
    · exact h
    have hb : ‖1+u‖ ≤ 1 := by
      rw [show 1+u = 2*z*c by linear_combination h, norm_mul, norm_mul, Complex.norm_ofNat]
      nlinarith [mul_le_mul hz hc (norm_nonneg c) (by positivity)]
    have he := pow_le_pow_left₀ (norm_nonneg _) hb 2
    rw [Complex.sq_norm, Complex.normSq_add] at he
    simp only [map_one, one_mul, Complex.conj_re] at he
    have hu0 : u = 0 := Complex.normSq_eq_zero.mp (by linarith [Complex.normSq_nonneg u])
    rw [h, hu0, neg_zero]
  have hbaseC : HasSum (fun n : ℕ => (catalan n : ℂ) * (4⁻¹ : ℂ)^n) 2 := by
    simpa only [Complex.ofReal_mul, Complex.ofReal_natCast, Complex.ofReal_inv,
      Complex.ofReal_ofNat, Complex.ofReal_pow] using (Complex.hasSum_ofReal.mpr hbase)
  have hval : 2*u = 2 - w*c := by rw [← hroot, hwz]; ring
  rw [hval]
  apply (hbaseC.sub (hs.hasSum.mul_left w)).congr_fun
  intro n
  dsimp [f,z]
  rw [mul_pow, pow_succ]
  ring

end Harmonics

open OMA.S_mo_208524
namespace Harmonics

theorem weight_bound (n : ℕ) : |weight n| ≤ 2*(2:ℝ)^(n+1) := by
  unfold weight
  rw [abs_of_nonneg (by positivity), show (2⁻¹ : ℝ) = 4⁻¹ * 2 by norm_num,
    mul_pow, ← mul_assoc]
  exact mul_le_mul_of_nonneg_right (catBound (n+1)) (by positivity)

private theorem realFrozenScale (t : ℝ) (ht : 0 < t) (p : ℕ) :
    Real.sqrt (t + (4⁻¹ : ℝ)^p) - Real.sqrt t =
    (4⁻¹ : ℝ)^p * (1/(2*Real.sqrt t)) + (2⁻¹ : ℝ)^p * g (4^p*t) := by
  have hpow : ((2:ℝ)^p)^2 = 4^p := by
    rw [← pow_mul, mul_comm, pow_mul]
    norm_num
  have h1 : Real.sqrt (1+4^p*t) = 2^p * Real.sqrt (t+(4⁻¹ : ℝ)^p) := by
    apply (Real.sqrt_eq_iff_eq_sq (by positivity) (by positivity)).mpr
    rw [mul_pow, Real.sq_sqrt (by positivity), hpow, mul_add, inv_pow,
      mul_inv_cancel₀ (by positivity)]
    ring
  have h2 : Real.sqrt (4^p*t) = 2^p * Real.sqrt t := by
    rw [Real.sqrt_mul (by positivity), ← hpow, Real.sqrt_sq (by positivity)]
  unfold g
  rw [h1, h2, inv_pow, inv_pow, ← hpow]
  field_simp
  ring

open scoped ComplexOrder in
private theorem frozenReal (t : ℝ) (ht : 0 < t) (n : ℕ) :
    frozen (t : ℂ) n = ↑((catalan n : ℝ) *
      (Real.sqrt (t + (4⁻¹ : ℝ)^n) - Real.sqrt t)) := by
  have hroot (x : ℝ) (hx : 0 ≤ x) : Complex.sqrt (x : ℂ) = ↑(Real.sqrt x) := by
    simpa only [Complex.ofReal_re] using Complex.sqrt_of_nonneg (by simpa using hx : 0 ≤ (x : ℂ))
  unfold frozen
  rw [Complex.ofReal_mul, Complex.ofReal_natCast, Complex.ofReal_sub,
    ← hroot (t + (4⁻¹ : ℝ)^n) (by positivity), ← hroot t ht.le]
  push_cast
  rfl

theorem frozen_split (t : ℝ) (ht : 0 < t) :
    HasSum (fun n : ℕ => frozen (t : ℂ) (n+1)) ((1/(2*Real.sqrt t) : ℝ) + harmonic t) := by
  have hb : HasSum (fun n : ℕ => (catalan (n+1) : ℝ) * (4⁻¹ : ℝ)^(n+1)) 1 := by
    apply (hasSum_nat_add_iff (f := fun n : ℕ => (catalan n : ℝ) * (4⁻¹ : ℝ)^n) 1).mpr
    have h := catGF (4⁻¹) (by norm_num) (by norm_num)
    norm_num at h ⊢
    exact h
  let a := fun n : ℕ => (catalan (n+1) : ℝ) * (4⁻¹ : ℝ)^(n+1) * (1/(2*Real.sqrt t))
  let b := fun n : ℕ => (catalan (n+1) : ℝ) *
    (Real.sqrt (t + (4⁻¹ : ℝ)^(n+1)) - Real.sqrt t)
  let d := fun n : ℕ => weight n * g (4^(n+1)*t)
  have ha : HasSum a (1/(2*Real.sqrt t)) := by
    simpa only [one_mul] using hb.mul_right (1/(2*Real.sqrt t))
  have hs : Summable b := by
    apply ha.summable.of_nonneg_of_le
    · intro n
      exact mul_nonneg (by positivity)
        (sub_nonneg.mpr (Real.sqrt_le_sqrt (le_add_of_nonneg_right (by positivity))))
    · intro n
      dsimp [a,b]
      rw [mul_assoc]
      apply mul_le_mul_of_nonneg_left _ (by positivity)
      rw [← mul_div_assoc, mul_one, le_div_iff₀ (by positivity)]
      nlinarith [Real.sq_sqrt ht.le,
        Real.sq_sqrt (by positivity : 0 ≤ t + (4⁻¹ : ℝ)^(n+1)),
        sq_nonneg (Real.sqrt (t + (4⁻¹ : ℝ)^(n+1)) - Real.sqrt t)]
  have he (n : ℕ) : b n = a n + d n := by
    dsimp [a,b,d,weight]
    rw [realFrozenScale t ht]
    ring
  have hd : Summable d := (hs.sub ha.summable).congr (fun n => by
    change b n - a n = d n
    rw [he, add_sub_cancel_left])
  have hr : HasSum b (1/(2*Real.sqrt t) + ∑' n : ℕ, d n) :=
    (ha.add hd.hasSum).congr_fun he
  have hc := Complex.hasSum_ofReal.mpr hr
  rw [Complex.ofReal_add, Complex.ofReal_tsum] at hc
  have hsum : (∑' n : ℕ, (d n : ℂ)) = harmonic t := by
    unfold OMA.S_mo_208524.harmonic
    apply tsum_congr
    intro n
    exact Complex.ofReal_mul _ _
  rw [hsum] at hc
  exact hc.congr_fun (fun n => frozenReal t ht (n+1))

end Harmonics


open Filter Topology OMA.S_mo_208524
noncomputable section
namespace Harmonics

theorem sqroot (s : ℂ) : Complex.sqrt s ^ 2 = s := by
  simpa only [Nat.cast_ofNat, Complex.sqrt] using Complex.cpow_nat_inv_pow s (show (2:ℕ) ≠ 0 by decide)

theorem positive_re (s : ℂ) : 0 ≤ (Complex.sqrt s).re := by
  by_cases h : s = 0
  · subst s
    simp [Complex.sqrt]
  rw [Complex.sqrt, Complex.cpow_def_of_ne_zero h, Complex.exp_re]
  apply mul_nonneg (Real.exp_pos _).le
  apply Real.cos_nonneg_of_mem_Icc
  rw [show (2:ℂ)⁻¹ = ((2:ℝ)⁻¹ : ℝ) by push_cast; rfl]
  simp only [Complex.mul_im, Complex.ofReal_im, Complex.ofReal_re,
    mul_zero, zero_add, Complex.log_im]
  constructor <;> linarith [Complex.neg_pi_lt_arg s, Complex.arg_le_pi s]

theorem re_twice (s : ℂ) :
    2 * (Complex.sqrt s).re^2 = ‖s‖ + s.re := by
  have h1 := congrArg norm (sqroot s)
  rw [norm_pow, Complex.sq_norm, Complex.normSq_apply] at h1
  have h2 := congrArg Complex.re (sqroot s)
  rw [pow_two, Complex.mul_re] at h2
  linarith

theorem rv (s : ℂ) : ‖Complex.sqrt s‖ ^ 2 = ‖s‖ := (norm_pow _ _).symm.trans
  (congrArg norm (sqroot s))

theorem denom (s : ℂ) (hs : 0 ≤ s.re) (b : ℝ) (hb : 0 ≤ b) :
    ‖Complex.sqrt s‖ ≤ 2 * (Complex.sqrt (s + b)).re := by
  have h1 := re_twice (s+b)
  rw [Complex.add_re, Complex.ofReal_re] at h1
  have h2 := norm_sub_le (s+(b:ℂ)) b
  rw [add_sub_cancel_right, Complex.norm_of_nonneg hb] at h2
  nlinarith [positive_re (s+b), rv s, norm_nonneg (Complex.sqrt s)]

theorem denom0 (s : ℂ) (hs : 0 ≤ s.re) :
    ‖Complex.sqrt s‖ ≤ 2 * (Complex.sqrt s).re := by
  simpa using denom s hs 0 le_rfl

theorem diffRoot (s d : ℂ) :
    (Complex.sqrt (s+d)-Complex.sqrt s) * (Complex.sqrt (s+d)+Complex.sqrt s) = d := by
  rw [mul_comm, ← sq_sub_sq, sqroot, sqroot, add_sub_cancel_left]

theorem closeRoot {s d : ℂ} (hs : 0 ≤ s.re) {b : ℝ} (hb : 0 ≤ b)
    (hd : ‖d‖ ≤ b^2) : ‖Complex.sqrt (s+d) - Complex.sqrt s‖ ≤ 3*b := by
  let x := Complex.sqrt (s+d)
  let y := Complex.sqrt s
  have hu : ‖y‖ ≤ 2 * ‖x+y‖ := by
    have h := Complex.re_le_norm (x+y)
    rw [Complex.add_re] at h
    have hx : 0 ≤ x.re := positive_re _
    have hy : ‖y‖ ≤ 2*y.re := denom0 _ hs
    linarith
  have hxy : ‖x-y‖ ≤ 5 * ‖x+y‖ := by
    have hw := norm_sub_le (x+y) (y+y)
    rw [show x+y-(y+y) = x-y by abel] at hw
    linarith [norm_add_le y y]
  have he : ‖x-y‖ * ‖x+y‖ ≤ b^2 := by
    rw [← norm_mul]
    exact (congrArg norm (diffRoot s d)).le.trans hd
  change ‖x-y‖ ≤ _
  nlinarith [mul_le_mul_of_nonneg_left hxy (norm_nonneg (x-y)), norm_nonneg (x-y)]

theorem geom_est {w : ℂ} (hw : ‖w‖ ≤ 1) (p : ℕ) :
    ‖1-w^(p+1)‖ ≤ (p+1:ℝ) * ‖1-w‖ := by
  rw [norm_sub_rev, ← geom_sum_mul, norm_mul, norm_sub_rev 1]
  apply mul_le_mul_of_nonneg_right _ (norm_nonneg _)
  refine (norm_sum_le _ _).trans ?_
  calc
    _ ≤ ∑ _ ∈ Finset.range (p+1), (1:ℝ) := by
      apply Finset.sum_le_sum
      intro i _
      rw [norm_pow]
      exact pow_le_one₀ (norm_nonneg _) hw
    _ = _ := by simp

theorem qnorm (p : ℕ) :
    ‖(4⁻¹ : ℂ)^p‖ = (4⁻¹ : ℝ)^p := by
  rw [norm_pow, norm_inv, show ‖(4:ℂ)‖ = 4 by norm_num]

theorem qsq (p : ℕ) :
    (4⁻¹ : ℝ)^p = ((2⁻¹ : ℝ)^p)^2 := by rw [← pow_mul, mul_comm, pow_mul]; norm_num

end Harmonics
end

open Filter Topology OMA.S_mo_208524
noncomputable section
namespace Harmonics

def delta (w : ℂ) (p : ℕ) := frozen (1-w) p - original w p
def linear (w : ℂ) (p : ℕ) := (catalan p : ℂ) * (4⁻¹ : ℂ)^p * (1-w^(p+1)) /
  (2 * Complex.sqrt (1-w))

variable {w : ℂ}

theorem halfplane (hw : ‖w‖ ≤ 1) : 0 ≤ (1-w).re := by
  rw [Complex.sub_re, Complex.one_re]
  linarith [Complex.re_le_norm w]

theorem strong (hn : w ≠ 1) : 0 < ‖Complex.sqrt (1-w)‖ := by
  apply norm_pos_iff.mpr
  intro h
  have he := sqroot (1-w)
  rw [h, zero_pow (by decide : 2 ≠ 0)] at he
  exact hn (sub_eq_zero.mp he.symm).symm

theorem perturb (hw : ‖w‖ ≤ 1) (p : ℕ) :
    ‖(4⁻¹:ℂ)^p * w^(p+1)‖ ≤ (4⁻¹:ℝ)^p := by
  rw [norm_mul,qnorm,norm_pow]
  exact mul_le_of_le_one_right (by positivity) (pow_le_one₀ (norm_nonneg _) hw)

theorem summand (s d : ℂ) (hs : 0 ≤ s.re) (hu : 0 < ‖Complex.sqrt s‖)
    (p : ℕ) (hd : ‖d‖ ≤ (4⁻¹:ℝ)^p) :
    ‖(catalan p : ℂ) * (Complex.sqrt (s+d) - Complex.sqrt s)‖ ≤
      (catalan p : ℝ) * (4⁻¹:ℝ)^p * (2 / ‖Complex.sqrt s‖) := by
  have hv : ‖Complex.sqrt s‖ ≤ 2 * ‖Complex.sqrt (s+d) + Complex.sqrt s‖ := by
    have h := Complex.re_le_norm (Complex.sqrt (s+d) + Complex.sqrt s)
    rw [Complex.add_re] at h
    linarith [positive_re (s+d), denom0 s hs]
  rw [norm_mul, Complex.norm_natCast, mul_assoc]
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  rw [← mul_div_assoc, le_div_iff₀ hu]
  have hh := mul_le_mul_of_nonneg_left hv (norm_nonneg (Complex.sqrt (s+d) - Complex.sqrt s))
  rw [mul_left_comm, ← norm_mul _ (_ + _), diffRoot] at hh
  linarith

theorem converge (hw : ‖w‖ ≤ 1) (hn : w ≠ 1) :
    Summable (original w) ∧ Summable (frozen (1-w)) := by
  have hs := (catGF (4⁻¹) (by norm_num) (by norm_num)).summable.mul_right
    (2 / ‖Complex.sqrt (1-w)‖)
  exact ⟨hs.of_norm_bounded fun n => summand _ _ (halfplane hw) (strong hn) n (perturb hw n),
    hs.of_norm_bounded fun n => summand _ _ (halfplane hw) (strong hn) n (qnorm n).le⟩

theorem linearSum (hw : ‖w‖ ≤ 1) (hn : w ≠ 1) : HasSum (linear w) 1 := by
  have h := (catComplex w _ hw (sqroot _) (positive_re _)).div_const (2 * Complex.sqrt (1-w))
  rw [div_self (mul_ne_zero two_ne_zero (norm_pos_iff.mp (strong hn)))] at h
  exact h

theorem quadDen (w : ℂ) (p : ℕ) :
    delta w p * (Complex.sqrt (1-w + (4⁻¹ : ℂ)^p) +
      Complex.sqrt (1-w + (4⁻¹ : ℂ)^p * w^(p+1))) =
      (catalan p : ℂ) * (4⁻¹ : ℂ)^p * (1-w^(p+1)) := by
  unfold delta frozen original
  rw [← mul_sub, sub_sub_sub_cancel_right, mul_assoc, mul_comm (_ - _) (_ + _),
    ← sq_sub_sq, sqroot, sqroot]
  ring

theorem numEstimate (hw : ‖w‖ ≤ 1) (p : ℕ) :
    ‖(catalan p : ℂ) * (4⁻¹ : ℂ)^p * (1-w^(p+1))‖ ≤
      2 * ((p:ℝ)+1) * ‖Complex.sqrt (1-w)‖^2 := by
  rw [norm_mul, norm_mul, Complex.norm_natCast, qnorm, rv, mul_assoc (2:ℝ)]
  exact mul_le_mul (catBound p) (geom_est hw p) (norm_nonneg _) (by norm_num)

theorem delta_estimate (hw : ‖w‖ ≤ 1) (hn : w ≠ 1) (p : ℕ) :
    ‖delta w p‖ ≤ 4 * ((p:ℝ)+1) * ‖Complex.sqrt (1-w)‖ := by
  let x := Complex.sqrt (1-w + (4⁻¹ : ℂ)^p)
  let y := Complex.sqrt (1-w + (4⁻¹ : ℂ)^p * w^(p+1))
  have hv : ‖Complex.sqrt (1-w)‖ ≤ 2 * ‖x+y‖ := by
    have h := Complex.re_le_norm (x+y)
    rw [Complex.add_re] at h
    have h1 := denom (1-w) (halfplane hw) ((4⁻¹:ℝ)^p) (by positivity)
    push_cast at h1
    have h2 : 0 ≤ y.re := positive_re _
    change _ ≤ 2 * x.re at h1
    linarith
  apply le_of_mul_le_mul_right _ (strong hn)
  have hh := mul_le_mul_of_nonneg_left hv (norm_nonneg (delta w p))
  dsimp only [x,y] at hh
  rw [mul_left_comm, ← norm_mul _ (_ + _), quadDen] at hh
  linarith [numEstimate hw p]

theorem linear_estimate (hw : ‖w‖ ≤ 1) (hn : w ≠ 1) (p : ℕ) :
    ‖linear w p‖ ≤ ((p:ℝ)+1) * ‖Complex.sqrt (1-w)‖ := by
  have h := strong hn
  rw [linear, norm_div, norm_mul (2:ℂ), Complex.norm_ofNat,
    div_le_iff₀ (by positivity)]
  linarith [numEstimate hw p]

theorem gap (hw : ‖w‖ ≤ 1) (hn : w ≠ 1) (p : ℕ) :
    ‖delta w p - linear w p‖ ≤ 12 * ((p:ℝ)+1) * (2⁻¹:ℝ)^p := by
  let x := Complex.sqrt (1-w + (4⁻¹ : ℂ)^p)
  let y := Complex.sqrt (1-w + (4⁻¹ : ℂ)^p * w^(p+1))
  let u := Complex.sqrt (1-w)
  have hu : 0 < ‖u‖ := strong hn
  have ht : 0 < 2 * ‖u‖ := by positivity
  apply le_of_mul_le_mul_right _ ht
  have eq : (delta w p - linear w p) * (2 * u) = delta w p * ((u-x)+(u-y)) := by
    have h1 : delta w p * (x+y) = _ := quadDen w p
    have h2 : linear w p * (2*u) = delta w p * (x+y) := by
      rw [h1,linear]
      exact div_mul_cancel₀ _ (mul_ne_zero two_ne_zero (norm_pos_iff.mp hu))
    linear_combination -h2
  have h1 : ‖u-x‖ ≤ 3*(2⁻¹:ℝ)^p := by
    rw [norm_sub_rev]
    exact closeRoot (halfplane hw) (by positivity) ((qnorm p).trans (qsq p)).le
  have h2 : ‖u-y‖ ≤ 3*(2⁻¹:ℝ)^p := by
    rw [norm_sub_rev]
    exact closeRoot (halfplane hw) (by positivity) ((perturb hw p).trans_eq (qsq p))
  have h3 : ‖(u-x)+(u-y)‖ ≤ 6*(2⁻¹:ℝ)^p := by linarith [norm_add_le (u-x) (u-y)]
  rw [show 2 * ‖u‖ = ‖(2:ℂ)*u‖ by rw [norm_mul,Complex.norm_ofNat], ← norm_mul, eq,
    norm_mul, norm_mul (2:ℂ), Complex.norm_ofNat]
  refine (mul_le_mul (delta_estimate hw hn p) h3 (norm_nonneg _) (by positivity)).trans ?_
  dsimp [u]
  exact le_of_eq (by ring)

def region := {w : ℂ | ‖w‖ ≤ 1 ∧ w ≠ 1}

theorem almost : ∀ᶠ w in 𝓝[region] (1 : ℂ), ‖w‖ ≤ 1 ∧ w ≠ 1 := self_mem_nhdsWithin

theorem small_root :
    Tendsto (fun w : ℂ => ‖Complex.sqrt (1-w)‖) (𝓝[region] 1) (𝓝 0) := by
  have e : (fun w : ℂ => ‖Complex.sqrt (1-w)‖) =
      fun w : ℂ => Real.sqrt ‖1-w‖ := by
    funext w
    rw [←rv (1-w), Real.sqrt_sq (norm_nonneg _)]
  rw [e]
  have h : Continuous (fun w : ℂ => Real.sqrt ‖1-w‖) := by fun_prop
  simpa only [sub_self,norm_zero,Real.sqrt_zero] using
    ((h.continuousAt (x := 1)).continuousWithinAt (s := region)).tendsto

theorem delta_zero (p : ℕ) :
    Tendsto (fun w : ℂ => delta w p) (𝓝[region] 1) (𝓝 0) := by
  refine squeeze_zero_norm' ?_ (show Tendsto (fun w : ℂ =>
    4*((p:ℝ)+1)*‖Complex.sqrt (1-w)‖) (𝓝[region] 1) (𝓝 0) by
    simpa using small_root.const_mul (4*((p:ℝ)+1)))
  filter_upwards [almost] with w hw
  exact delta_estimate hw.1 hw.2 p

theorem gap_vanishes :
    Tendsto (fun w : ℂ => ∑' p : ℕ, (delta w p - linear w p)) (𝓝[region] 1) (𝓝 0) := by
  have hgeo : Summable (fun p : ℕ => 12 * ((p:ℝ)+1) * (2⁻¹:ℝ)^p) := by
    have h : ‖(2⁻¹:ℝ)‖ < 1 := by norm_num
    refine ((((summable_pow_mul_geometric_of_norm_lt_one 1 h).add
      (summable_geometric_of_norm_lt_one h)).mul_left (12:ℝ))).congr ?_
    intro p
    ring
  have hlin (p : ℕ) : Tendsto (fun w : ℂ => linear w p) (𝓝[region] 1) (𝓝 0) := by
    refine squeeze_zero_norm' ?_ (show Tendsto (fun w : ℂ =>
        ((p:ℝ)+1)*‖Complex.sqrt (1-w)‖) (𝓝[region] 1) (𝓝 0) by
      simpa using small_root.const_mul ((p:ℝ)+1))
    filter_upwards [almost] with w hw
    exact linear_estimate hw.1 hw.2 p
  have h := tendsto_tsum_of_dominated_convergence (𝓕 := 𝓝[region] (1:ℂ))
    (f := fun w p => delta w p - linear w p) (g := fun _ => (0:ℂ)) hgeo
    (fun p => by simpa using (delta_zero p).sub (hlin p))
    (almost.mono fun _ hw p => gap hw.1 hw.2 p)
  simpa using h

theorem endpoint : Tendsto OMA.S_mo_208524.error (𝓝[region] 1) (𝓝 2) := by
  have h : Tendsto (fun w : ℂ => (∑' p, (delta w p - linear w p)) + 1 - delta w 0)
      (𝓝[region] 1) (𝓝 1) := by
    simpa using (gap_vanishes.add_const 1).sub (delta_zero 0)
  have h0 : Tendsto (fun w : ℂ => 2/w) (𝓝[region] 1) (𝓝 2) := by
    simpa using! (tendsto_const_nhds (x := (2:ℂ))).div
      (show Tendsto (fun w : ℂ => w) (𝓝[region] 1) (𝓝 1) from nhdsWithin_le_nhds) one_ne_zero
  rw [← mul_one (2:ℂ)]
  apply (h0.mul h).congr'
  filter_upwards [almost] with w hw
  obtain ⟨ho,hf⟩ := converge hw.1 hw.2
  have hd : Summable (delta w) := hf.sub ho
  have hl := linearSum hw.1 hw.2
  rw [hd.tsum_sub hl.summable, hl.tsum_eq, sub_add_cancel, hd.tsum_eq_zero_add,
    add_sub_cancel_left, OMA.S_mo_208524.error]
  congr 1
  exact ((summable_nat_add_iff 1).mpr hf).tsum_sub ((summable_nat_add_iff 1).mpr ho)

end Harmonics
end


open MeasureTheory Filter Set Topology
namespace Harmonics
noncomputable section

def base (t : ℝ) : ℝ := Real.sqrt (1+t) - Real.sqrt t - 1/(2*Real.sqrt t)

private theorem kernel_est {t : ℝ} (ht : 0 < t) :
    ‖(base t : ℂ)‖ ≤ t ^ (-(3/2 : ℝ)) ∧ ‖(base t : ℂ)‖ ≤ t ^ (-(1/2 : ℝ)) := by
  let a := Real.sqrt (1+t)
  let b := Real.sqrt t
  have h₁ : a^2 = 1+t := Real.sq_sqrt (by linarith)
  have h₂ : b^2 = t := Real.sq_sqrt ht.le
  have ha : 0 < a := Real.sqrt_pos.mpr (by linarith)
  have hb : 0 < b := Real.sqrt_pos.mpr ht
  have hab : 0 < a+b := by positivity
  have hid : a-b = 1/(a+b) := by
    rw [eq_div_iff hab.ne']
    nlinarith
  have hval : base t = -(1/(2*b*(a+b)^2)) := by
    change a-b-1/(2*b) = _
    rw [hid]
    field_simp
    nlinarith
  have hbig : 1+t ≤ (a+b)^2 := by nlinarith
  have hpow : t ^ (3/2 : ℝ) = b*t := by
    rw [show (3/2 : ℝ) = 1/2+1 by norm_num, Real.rpow_add ht, Real.rpow_one, ← Real.sqrt_eq_rpow]
  rw [hval, Complex.norm_real, Real.norm_eq_abs, abs_neg, abs_of_pos (by positivity),
    Real.rpow_neg ht.le, Real.rpow_neg ht.le, hpow, ← Real.sqrt_eq_rpow, ← one_div, ← one_div]
  constructor
  · apply one_div_le_one_div_of_le (by positivity)
    nlinarith [mul_le_mul_of_nonneg_left hbig hb.le]
  · apply one_div_le_one_div_of_le (by positivity)
    change b ≤ _
    nlinarith [mul_le_mul_of_nonneg_left hbig hb.le]

private theorem kernel_converges (z : ℂ) (hl : 1/2 < z.re) (hu : z.re < 3/2) :
    MellinConvergent (fun t => (base t : ℂ)) z := by
  apply mellinConvergent_of_isBigO_rpow _ _ hu _ hl
  · apply ContinuousOn.locallyIntegrableOn _ measurableSet_Ioi
    intro t ht
    have ht' : 0 < t := ht
    unfold base
    fun_prop (disch := positivity)
  · refine Asymptotics.IsBigO.of_bound 1 ?_
    filter_upwards [eventually_gt_atTop (0:ℝ)] with t ht
    rw [one_mul, Real.norm_of_nonneg (by positivity)]
    exact (kernel_est ht).1
  · refine Asymptotics.IsBigO.of_bound 1 ?_
    filter_upwards [eventually_mem_nhdsWithin] with t ht
    have ht' : 0 < t := ht
    rw [one_mul, Real.norm_of_nonneg (by positivity)]
    exact (kernel_est ht').2

private theorem coeff_summable (c : ℕ → ℝ) (hc : ∀ n, |c n| ≤ 2*(2:ℝ)^(n+1))
    (z : ℂ) (hl : 1/2 < z.re) :
    Summable (fun n : ℕ => (c n : ℂ) * ((4:ℂ)^(n+1) : ℂ)^(-z)) := by
  let q := 2 * (4:ℝ)^(-z.re)
  have hq : q < 1 := by
    have hh : (4:ℝ)^(1/2 : ℝ) = 2 := by rw [← Real.sqrt_eq_rpow]; norm_num
    have hp := Real.rpow_lt_rpow_of_exponent_lt (show (1:ℝ) < 4 by norm_num) hl
    rw [hh] at hp
    unfold q
    rw [Real.rpow_neg (by norm_num), ← div_eq_mul_inv]
    exact (div_lt_one (by positivity)).2 hp
  have hs : Summable (fun n : ℕ => 2*q^(n+1)) :=
    ((summable_nat_add_iff 1).mpr (summable_geometric_of_lt_one (by unfold q; positivity) hq)).mul_left _
  refine hs.of_norm_bounded fun n => ?_
  have hp : 0 < (4:ℝ)^(n+1) := by positivity
  rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, ← Complex.ofReal_ofNat 4, ← Complex.ofReal_pow,
    Complex.norm_cpow_eq_rpow_re_of_pos hp, Complex.neg_re, ← Real.rpow_natCast_mul (by norm_num),
    mul_comm (↑(n+1) : ℝ), Real.rpow_mul_natCast (by norm_num)]
  unfold q
  rw [mul_pow, ← mul_assoc]
  exact mul_le_mul_of_nonneg_right (hc n) (by positivity)

private theorem sum_integrable {μ : Measure ℝ} {F : ℕ → ℝ → ℂ}
    (hi : ∀ n, Integrable (F n) μ) (hs : Summable fun n => ∫ t, ‖F n t‖ ∂μ) :
    Integrable (fun t => ∑' n, F n t) μ := by
  refine ⟨AEStronglyMeasurable.tsum (fun n => (hi n).1), ?_⟩
  rw [hasFiniteIntegral_def]
  calc
    _ ≤ ∫⁻ t, ∑' n, ‖F n t‖ₑ ∂μ := lintegral_mono fun _ => enorm_tsum_le_tsum_enorm
    _ = ∑' n, ∫⁻ t, ‖F n t‖ₑ ∂μ := lintegral_tsum (fun n => (hi n).1.aemeasurable.enorm)
    _ = ∑' n, ENNReal.ofReal (∫ t, ‖F n t‖ ∂μ) :=
      tsum_congr fun n => (ofReal_integral_norm_eq_lintegral_enorm (hi n)).symm
    _ < ⊤ := by
      rw [← ENNReal.ofReal_tsum_of_nonneg (fun n => integral_nonneg fun t => norm_nonneg (F n t)) hs]
      exact ENNReal.ofReal_lt_top

private theorem scaled_mass (f : ℝ → ℂ) (z c : ℂ) {a : ℝ} (ha : 0 < a) :
    (∫ t in Ioi (0:ℝ), ‖(t:ℂ)^(z-1) * (c * f (a*t))‖) =
      ‖c * (a:ℂ)^(-z)‖ * ∫ t in Ioi (0:ℝ), ‖(t:ℂ)^(z-1) * f t‖ := by
  let W := fun t : ℝ => ‖(t:ℂ)^(z-1) * f t‖
  calc
    _ = ∫ t in Ioi (0:ℝ), (‖c * (a:ℂ)^(-z)‖ * a) * W (a*t) := by
      apply setIntegral_congr_fun measurableSet_Ioi
      intro t ht
      have ht' : 0 < t := ht
      unfold W
      simp only [norm_mul, Complex.norm_cpow_eq_rpow_re_of_pos ht',
        Complex.norm_cpow_eq_rpow_re_of_pos ha, Complex.norm_cpow_eq_rpow_re_of_pos (mul_pos ha ht'),
        Complex.sub_re, Complex.one_re, Complex.neg_re]
      rw [Real.mul_rpow ha.le ht'.le, Real.rpow_sub_one ha.ne', Real.rpow_neg ha.le]
      have hap : 0 < a^z.re := by positivity
      field_simp
    _ = _ := by
      rw [integral_const_mul, integral_comp_mul_left_Ioi W 0 ha, mul_zero, smul_eq_mul]
      unfold W
      field_simp

/-- On the open strip the sum over dilations is absolutely Mellin integrable
and its transform splits as a series of coefficients times the kernel transform. -/
theorem factor (c : ℕ → ℝ) (hc : ∀ n, |c n| ≤ 2*(2:ℝ)^(n+1))
    (z : ℂ) (hl : 1/2 < z.re) (hu : z.re < 3/2) :
    MellinConvergent (fun t => (base t : ℂ)) z ∧
    MellinConvergent (fun t => ∑' n : ℕ, (c n : ℂ) * (base (4^(n+1)*t) : ℂ)) z ∧
    Summable (fun n : ℕ => (c n : ℂ) * ((4:ℂ)^(n+1) : ℂ)^(-z)) ∧
    mellin (fun t => ∑' n : ℕ, (c n : ℂ) * (base (4^(n+1)*t) : ℂ)) z =
      (∑' n : ℕ, (c n : ℂ) * ((4:ℂ)^(n+1) : ℂ)^(-z)) * mellin (fun t => (base t : ℂ)) z := by
  let f := fun t => (base t : ℂ)
  let a := fun n : ℕ => (4:ℝ)^(n+1)
  let A := fun n : ℕ => (c n : ℂ) * ((4:ℂ)^(n+1) : ℂ)^(-z)
  let F := fun (n : ℕ) (t : ℝ) => (t:ℂ)^(z-1) * ((c n : ℂ) * f (a n*t))
  have ha : ∀ n, 0 < a n := by intro n; unfold a; positivity
  have hf : MellinConvergent f z := kernel_converges z hl hu
  have hA : Summable A := coeff_summable c hc z hl
  have hi : ∀ n, Integrable (F n) (volume.restrict (Ioi 0)) := by
    intro n
    exact ((MellinConvergent.comp_mul_left (ha n)).mpr hf).const_smul (c n : ℂ)
  have hs : Summable fun n => ∫ t in Ioi (0:ℝ), ‖F n t‖ := by
    refine (hA.norm.mul_right (∫ t in Ioi (0:ℝ), ‖(t:ℂ)^(z-1) * f t‖)).congr ?_
    intro n
    simpa only [F, A, a, Complex.ofReal_pow, Complex.ofReal_ofNat] using
      (scaled_mass f z (c n) (ha n)).symm
  have hv : ∀ n, (∫ t in Ioi (0:ℝ), F n t) = A n * mellin f z := by
    intro n
    change mellin (fun t => (c n : ℂ) • f (a n*t)) z = _
    rw [mellin_const_smul (fun t => f (a n*t)) z (c n : ℂ), mellin_comp_mul_left f z (ha n)]
    simp only [smul_eq_mul, A, a, Complex.ofReal_pow, Complex.ofReal_ofNat, mul_assoc]
  have he : (fun t : ℝ => (t:ℂ)^(z-1) • (∑' n, (c n : ℂ) * f (a n*t))) =
      (fun t : ℝ => ∑' n, F n t) := by
    funext t
    exact tsum_mul_left.symm
  refine ⟨hf, ?_, hA, ?_⟩
  · unfold MellinConvergent
    rw [he]
    exact sum_integrable hi hs
  · change (∫ t in Ioi (0:ℝ), (t:ℂ)^(z-1) • (∑' n, (c n : ℂ) * f (a n*t))) =
      (∑' n, A n) * mellin f z
    rw [he, ← integral_tsum_of_summable_integral_norm hi hs, ← tsum_mul_right]
    exact tsum_congr hv

end
end Harmonics

open Harmonics OMA.S_mo_208524

theorem OMA.solution : type_of% @OMA.S_mo_208524.main := by
  refine ⟨?_,endpoint,frozen_split,fun s hl hu => factor weight weight_bound s hl hu⟩
  intro w hw hn
  obtain ⟨ho,hf⟩ := converge hw hn
  exact ⟨(summable_nat_add_iff 1).mpr ho,(summable_nat_add_iff 1).mpr hf⟩

