import OMAStatements.S_mo_107779
import Mathlib

/-!
Splitting the half-integer kernel gives two absolutely convergent Bernoulli
series. Translation by one cancels the cubic. A further half-shift cancels
the quadratic term. The remaining linear function changes orientation on
alternate unit intervals.
-/

open Real OMA.S_mo_107779
noncomputable section
namespace FloorBessel

lemma kernel {z : ℝ} (hz : z ≠ 0) :
    √(π * |z| / 2) * bessel |z| = sin z / z - cos z := by
  have he : π * |z| ≠ 0 := by positivity
  unfold bessel
  rw [← mul_assoc, ← Real.sqrt_mul (by positivity)]
  rw [show π * |z| / 2 * (2 / (π * |z|)) = 1 by field_simp, Real.sqrt_one, one_mul]
  rcases le_total 0 z with h | h
  · rw [abs_of_nonneg h]
  rw [abs_of_nonpos h, sin_neg, cos_neg, neg_div_neg_eq]

lemma splitTerm (t : ℝ) (n : ℕ) :
    term t n = (1 / (2 * π)) * (1 / (n : ℝ)^3 * sin (2 * π * n * t)) -
      t * (1 / (n : ℝ)^2 * cos (2 * π * n * t)) := by
  by_cases hn : n = 0
  · simp [hn, term]
  by_cases ht : t = 0
  · simp [ht, term]
  unfold term
  dsimp only
  rw [kernel (by positivity)]
  field_simp

lemma raw (t : ℝ) : HasSum (term t)
    (π ^ 2 * (bernoulliFun 3 (Int.fract t) / 3 - t * bernoulliFun 2 (Int.fract t))) := by
  have hx : Int.fract t ∈ Set.Icc (0 : ℝ) 1 :=
    ⟨Int.fract_nonneg _, (Int.fract_lt_one _).le⟩
  have hs := hasSum_one_div_nat_pow_mul_sin (k := 1) one_ne_zero hx
  have hc := hasSum_one_div_nat_pow_mul_cos (k := 1) one_ne_zero hx
  have h := (hs.mul_left (1 / (2 * π))).sub (hc.mul_left t)
  have eq (n : ℕ) : 2 * π * n * t =
      2 * π * n * Int.fract t + (↑((n : ℤ) * ⌊t⌋) : ℝ) * (2 * π) := by
    rw [Int.fract]
    push_cast
    ring
  convert h using 1 <;> try rfl
  · funext n
    rw [splitTerm, eq n, sin_add_int_mul_two_pi, cos_add_int_mul_two_pi]
  unfold bernoulliFun
  norm_num [Nat.factorial]
  field_simp
  ring

lemma shift (t : ℝ) : HasSum (fun n => term t n - term (t+1) n)
    (π ^ 2 * bernoulliFun 2 (Int.fract t)) := by
  convert (raw t).sub (raw (t+1)) using 1 <;> try rfl
  rw [Int.fract_add_one]
  ring

lemma pairSum (x : ℝ) : HasSum (paired x)
    (π ^ 2 * (bernoulliFun 2 (Int.fract (x/2)) -
      bernoulliFun 2 (Int.fract ((x+1)/2)))) := by
  rw [mul_sub]
  exact (shift (x/2)).sub (shift ((x+1)/2))


lemma signRule (x : ℝ) (hx : sin (π * x) ≠ 0) :
    (if 0 < sin (π * x) then (2 : ℝ) else -2) *
        (bernoulliFun 2 (Int.fract (x/2)) - bernoulliFun 2 (Int.fract ((x+1)/2))) =
      (⌊x⌋ : ℝ) - x + 1/2 := by
  set p := Int.fract x
  have hp : 0 < p := by
    refine lt_of_le_of_ne (Int.fract_nonneg x) ?_
    intro h
    apply hx
    have e : x = (⌊x⌋ : ℝ) := by unfold p Int.fract at h; linarith
    rw [mul_comm, e, sin_int_mul_pi]
  have hu : p < 1 := Int.fract_lt_one _
  have hp' : x = p + (⌊x⌋ : ℝ) := by unfold p Int.fract; ring
  have hs : 0 < sin (π * p) :=
    sin_pos_of_pos_of_lt_pi (by positivity) (by nlinarith [Real.pi_pos])
  have h1 := Int.fract_eq_self.mpr (show 0 ≤ p/2 ∧ p/2 < 1 by constructor <;> linarith)
  have h2 := Int.fract_eq_self.mpr (show 0 ≤ (p+1)/2 ∧ (p+1)/2 < 1 by constructor <;> linarith)
  rw [bernoulliFun_two, bernoulliFun_two]
  rcases Int.even_or_odd ⌊x⌋ with ⟨m,hm⟩ | ⟨m,hm⟩
  · rw [hm] at hp' ⊢
    push_cast at hp' ⊢
    have he : π * x = π * p + (m : ℝ) * (2 * π) := by rw [hp']; ring
    rw [he, sin_add_int_mul_two_pi, if_pos hs,
      show x / 2 = p/2 + (m : ℝ) by linarith,
      show (x+1)/2 = (p+1)/2 + (m : ℝ) by linarith,
      Int.fract_add_intCast, Int.fract_add_intCast, h1, h2]
    linarith
  · rw [hm] at hp' ⊢
    push_cast at hp' ⊢
    have he : π * x = (π * p + π) + (m : ℝ) * (2 * π) := by rw [hp']; ring
    rw [he, sin_add_int_mul_two_pi, sin_add_pi, if_neg (by linarith : ¬ 0 < -sin (π * p)),
      show x / 2 = (p+1)/2 + (m : ℝ) by linarith,
      show (x+1)/2 = p/2 + ((m + 1 : ℤ) : ℝ) by push_cast; linarith,
      Int.fract_add_intCast, Int.fract_add_intCast, h1, h2]
    linarith

end FloorBessel

open FloorBessel

theorem OMA.solution : type_of% @OMA.S_mo_107779.main := by
  refine ⟨raw, ?_⟩
  intro x
  unfold floorTerm
  by_cases hx : sin (π * x) = 0
  · obtain ⟨k, hk⟩ := Real.sin_eq_zero_iff.mp hx
    have he : x = (k : ℝ) := by
      apply mul_left_cancel₀ Real.pi_ne_zero
      linarith
    simp only [hx, if_true]
    rw [he, Int.floor_intCast, sub_self, add_zero]
    simp
  simp only [if_neg hx]
  rw [← signRule x hx]
  convert (pairSum x).mul_left ((if 0 < sin (π * x) then (2 : ℝ) else -2) / π^2)
    using 1 <;> try rfl
  field_simp
