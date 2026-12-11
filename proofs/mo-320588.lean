import OMAStatements.S_mo_320588
import Mathlib

/-!
The three-term identity is derived from coefficients, not assumed.
In the large-parameter region the defining series has geometric tails.
Its enclosure also controls the growth of the transported weights.
-/

open Real Filter Topology OMA.S_mo_320588
noncomputable section
namespace MillerCheck

variable {a b z : ℝ}

lemma scaleNN (a z : ℝ) : 0 ≤ scale a z := by unfold scale; positivity

lemma factor (a b z : ℝ) (k : ℕ) (hk : 0 < b+k) :
    |(a+k)*z / ((b+k)*(k+1 : ℝ))| ≤ scale a z / (b+k) / 2 := by
  have h : |a+k| ≤ (|a|+1) * (k+1 : ℝ) := by
    have h' := abs_add_le a (k : ℝ)
    rw [Nat.abs_cast] at h'
    nlinarith [abs_nonneg a, Nat.cast_nonneg (α := ℝ) k]
  rw [abs_div, abs_mul, abs_of_pos (by positivity : 0 < (b+k)*(k+1 : ℝ))]
  unfold scale
  field_simp
  nlinarith [mul_le_mul_of_nonneg_right h (abs_nonneg z)]

lemma up (b : ℝ) : Tendsto (fun n : ℕ => b+n) atTop atTop :=
  tendsto_atTop_add_const_left _ b tendsto_natCast_atTop_atTop

lemma convergence (a b z : ℝ) : HasSum (coeff a b z) (M a b z) := by
  apply Summable.hasSum
  apply summable_of_ratio_norm_eventually_le (r := 1/2) (by norm_num)
  filter_upwards [(up b).eventually (eventually_gt_atTop (scale a z))] with k hk
  have h : 0 < b+k := (scaleNN a z).trans_lt hk
  have hu := factor a b z k h
  have he : scale a z / (b+k) ≤ 1 := (div_le_one h).mpr hk.le
  rw [Real.norm_eq_abs, Real.norm_eq_abs, coeff, abs_mul, mul_comm (1/2 : ℝ)]
  exact mul_le_mul_of_nonneg_left (by linarith) (abs_nonneg _)

lemma tail (a b z : ℝ) (hb : 0 < b) (hs : scale a z ≤ b) :
    |M a b z - 1| ≤ scale a z / b := by
  have h : HasSum (fun n => coeff a b z (n+1)) (M a b z - 1) := by
    rw [hasSum_nat_add_iff 1]
    simpa [coeff] using convergence a b z
  have hgeom := (hasSum_geometric_of_lt_one (by norm_num : (0 : ℝ) ≤ 1/2)
    (by norm_num)).mul_left (scale a z / b / 2)
  have hbnd (n : ℕ) : ‖coeff a b z (n+1)‖ ≤ (scale a z / b / 2)*(1/2 : ℝ)^n := by
    simp only [Real.norm_eq_abs]
    induction n with
    | zero =>
      simpa [coeff] using factor a b z 0 (by simp [hb])
    | succ n ih =>
      rw [coeff, abs_mul, pow_succ, ← mul_assoc]
      apply mul_le_mul ih _ (abs_nonneg _) (by have := scaleNN a z; positivity)
      have ht : 0 < b + ((n+1 : ℕ) : ℝ) := by positivity
      exact (factor a b z _ ht).trans (div_le_div_of_nonneg_right
        ((div_le_one ht).mpr (by push_cast; linarith [Nat.cast_nonneg (α := ℝ) n]))
        (by norm_num))
  have bound := h.norm_le_of_bounded hgeom hbnd
  rw [Real.norm_eq_abs] at bound
  exact bound.trans (by norm_num)

def regular (b : ℝ) := ∀ k : ℕ, b+k ≠ 0

lemma shift (hb : regular b) : regular (b+1) := by
  intro k
  rw [show b + 1 + (k : ℝ) = b + ((k+1 : ℕ) : ℝ) by push_cast; ring]
  exact hb _

lemma coeffShift (a z : ℝ) (hb : regular b) (k : ℕ) :
    coeff a b z k = ((b+k)/b) * coeff a (b+1) z k := by
  have hb0 : b ≠ 0 := by simpa using hb 0
  induction k with
  | zero => simp [coeff, hb0]
  | succ k ih =>
    rw [coeff, coeff, ih]
    push_cast
    have h1 := hb k
    have h2 := shift hb k
    rw [show b + (k + 1 : ℝ) = b+1+k by ring]
    field_simp

lemma contiguous (a z : ℝ) (hb : regular b) :
    M a b z - M a (b+1) z =
      z/b * (M a (b+1) z - ((b+1-a)/(b+1))*M a (b+1+1) z) := by
  have h : HasSum (fun n => coeff a b z (n+1) - coeff a (b+1) z (n+1))
      (M a b z - M a (b+1) z) := by
    rw [hasSum_nat_add_iff (f := fun k => coeff a b z k - coeff a (b+1) z k) 1]
    simpa [coeff] using (convergence a b z).sub (convergence a (b+1) z)
  apply h.unique
  have ht := ((convergence a (b+1) z).sub ((convergence a (b+1+1) z).mul_left
    ((b+1-a)/(b+1)))).mul_left (z/b)
  convert ht using 1 <;> try rfl
  funext k
  rw [coeff, coeff, coeffShift a z hb k, coeffShift a z (shift hb) k]
  have h0 : b ≠ 0 := by simpa using hb 0
  have h1 : b+1 ≠ 0 := by simpa using hb 1
  have h2 := hb k
  have h3 := shift hb k
  field_simp
  ring


lemma transport (a z r : ℝ) (hb : regular b) (n : ℕ) :
    M a (b+1) z - r * M a b z =
      (weights a b z r n).1 * M a (b+n+1) z + (weights a b z r n).2 * M a (b+n) z := by
  induction n with
  | zero => simp [weights, sub_eq_add_neg]
  | succ n ih =>
    have bn : regular (b+n) := by
      intro k
      rw [add_assoc, ← Nat.cast_add]
      exact hb _
    have hc := contiguous a z bn
    rw [ih, weights]
    simp only [Nat.cast_add, Nat.cast_one, ← add_assoc b (n : ℝ) 1]
    linear_combination (weights a b z r n).2 * hc

lemma enclosure (a z r : ℝ) (hb : regular b) (n : ℕ) (hr : ready a b z n) :
    |M a (b+1) z - r * M a b z - center a b z r n| ≤ radius a b z r n := by
  have h1 := tail a (b+n) z hr.1 hr.2
  have h2 := (tail a (b+n+1) z (by linarith [hr.1]) (by linarith [hr.2])).trans
    (div_le_div_of_nonneg_left (scaleNN a z) hr.1 (by linarith))
  rw [transport a z r hb n, center, radius, add_mul]
  set A := (weights a b z r n).1
  set B := (weights a b z r n).2
  rw [show A*M a (b+n+1) z + B*M a (b+n) z - (A+B) =
    A*(M a (b+n+1) z - 1) + B*(M a (b+n) z - 1) by ring]
  refine (abs_add_le _ _).trans ?_
  rw [abs_mul, abs_mul]
  exact add_le_add (mul_le_mul_of_nonneg_left h2 (abs_nonneg _))
    (mul_le_mul_of_nonneg_left h1 (abs_nonneg _))

lemma nextSmall (a b z r : ℝ) (n : ℕ) (ht : 0 < b+n) (hs : 4*scale a z ≤ b+n) :
    |(weights a b z r (n+1)).1| ≤ |(weights a b z r n).2| / 4 := by
  set t := b + (n : ℝ)
  have h1 : |t+1-a| ≤ (t+1)*(|a|+1) := by
    have h := abs_sub (t+1) a
    nlinarith [abs_nonneg a, abs_of_pos (by linarith : 0 < t+1)]
  have hk : |z| / t * (|t+1-a| / (t+1)) ≤ 1/4 := by
    have h2 := (div_le_iff₀ (by linarith : 0 < t+1)).mpr
      (by rw [mul_comm]; exact h1 : |t+1-a| ≤ (|a|+1)*(t+1))
    refine (mul_le_mul_of_nonneg_left h2 (by positivity : 0 ≤ |z|/t)).trans ?_
    rw [div_mul_eq_mul_div, div_le_iff₀ ht]
    unfold scale at hs
    nlinarith [mul_nonneg (abs_nonneg z) (abs_nonneg a), abs_nonneg z]
  rw [weights]
  dsimp only
  rw [abs_mul, abs_mul, abs_neg, abs_div, abs_div, abs_of_pos ht,
      abs_of_pos (by linarith : 0 < t+1), mul_assoc]
  simpa only [mul_one_div] using mul_le_mul_of_nonneg_left hk
    (abs_nonneg (weights a b z r n).2)


lemma vanishes (a z r : ℝ) (hb : regular b) :
    Tendsto (radius a b z r) atTop (𝓝 0) := by
  let R := M a (b+1) z - r * M a b z
  let A := fun n => (weights a b z r n).1
  let B := fun n => (weights a b z r n).2
  obtain ⟨N, hN⟩ := eventually_atTop.1
    ((up b).eventually (eventually_gt_atTop (4 * scale a z)))
  have small (n : ℕ) (hn : N ≤ n) : 0 < b+n ∧ 4*scale a z ≤ b+n := by
    have t : 4*scale a z < b+n := hN n hn
    exact ⟨by linarith [scaleNN a z], t.le⟩
  have ctrl (n : ℕ) (hn : N ≤ n) : |B n| ≤ 2*|R| + 2*|A n| := by
    obtain ⟨ht, hs⟩ := small n hn
    have he := enclosure a z r hb n ⟨ht, by linarith [scaleNN a z]⟩
    have hrat : scale a z / (b+n) ≤ 1/4 := (div_le_iff₀ ht).mpr (by linarith)
    have hc : |R - (A n + B n)| ≤ (|A n| + |B n|) * (1/4) :=
      he.trans (mul_le_mul_of_nonneg_left hrat (by positivity))
    have aux : |B n| ≤ |R| + |A n| + |R - (A n + B n)| := by
      have h := (abs_sub (R - A n) (R - (A n + B n))).trans
        (add_le_add_left (abs_sub R (A n)) _)
      rwa [show R - A n - (R - (A n + B n)) = B n by ring] at h
    linarith [abs_nonneg R, abs_nonneg (A n)]
  let K := |A N| + |R|
  have hK : |R| ≤ K := le_add_of_nonneg_left (abs_nonneg _)
  have hA (n : ℕ) (hn : N ≤ n) : |A n| ≤ K := by
    induction n, hn using Nat.le_induction with
    | base => exact le_add_of_nonneg_right (abs_nonneg _)
    | succ n hn ih =>
      obtain ⟨ht, hs⟩ := small n hn
      have h : |A (n+1)| ≤ |B n| / 4 := nextSmall a b z r n ht hs
      linarith [ctrl n hn]
  have ht := (up b).const_div_atTop (scale a z)
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds
    (show Tendsto (fun n : ℕ => 5*K * (scale a z / (b+n))) atTop (𝓝 0) by
      simpa using ht.const_mul (5*K))
  · filter_upwards [eventually_ge_atTop N] with n hn
    exact mul_nonneg (by positivity) (div_nonneg (scaleNN a z) (small n hn).1.le)
  filter_upwards [eventually_ge_atTop N] with n hn
  have h : |A n| + |B n| ≤ 5*K := by linarith [hA n hn, ctrl n hn]
  exact mul_le_mul_of_nonneg_right h (div_nonneg (scaleNN a z) (small n hn).1.le)

end MillerCheck

open MillerCheck

theorem OMA.solution : type_of% @OMA.S_mo_320588.main := by
  intro a b z r hb
  have he := enclosure a z r hb
  have ht := vanishes a z r hb
  refine ⟨he, ht, ?_⟩
  intro hM
  constructor
  · intro hwrong
    have hr : M a (b+1) z - r * M a b z ≠ 0 := by
      intro eq
      exact hwrong ((eq_div_iff hM).mpr (sub_eq_zero.mp eq).symm)
    obtain ⟨n, hn, hn'⟩ := ((ht.eventually_lt_const (show 0 <
      |M a (b+1) z - r * M a b z| / 2 by positivity)).and
      ((up b).eventually (eventually_gt_atTop (scale a z)))).exists
    have hready : ready a b z n := ⟨(scaleNN a z).trans_lt hn', hn'.le⟩
    refine ⟨n,hready,?_⟩
    have h := abs_add_le (M a (b+1) z - r * M a b z - center a b z r n) (center a b z r n)
    rw [sub_add_cancel] at h
    linarith [he n hready]
  rintro ⟨n,hr,hn⟩ eq
  have h := he n hr
  rw [← (eq_div_iff hM).mp eq, sub_self, zero_sub, abs_neg] at h
  exact hn.not_ge h
