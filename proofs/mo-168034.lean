import OMAStatements.S_mo_168034
import Mathlib

/-! The quadratic potential pays exactly the squared step at every sphere.
Summing the residual bound therefore costs a bounded amount plus an
arbitrarily small multiple of the number of averages. -/
noncomputable section
open OMA.S_mo_168034 Set Filter MeasureTheory
namespace ShellProof

scoped instance : IsFiniteMeasure surface := by unfold surface; infer_instance

scoped instance : IsProbabilityMeasure law := by
  constructor
  have hn : surface univ ≠ 0 := Measure.measure_univ_ne_zero.mpr
    (Measure.toSphere_ne_zero (volume : Measure E))
  rw [law, Measure.smul_apply, smul_eq_mul, ENNReal.inv_mul_cancel hn (measure_ne_top _ _)]

lemma split_norm (x : E) : ‖x‖ ^ 2 = ‖radial x‖ ^ 2 + |x 2| ^ 2 := by
  simp [EuclideanSpace.norm_sq_eq, Fin.sum_univ_succ, radial, Real.norm_eq_abs]
  ring

lemma lower (x : E) : gauge x ≤ ‖x‖ := by
  have h := split_norm x
  unfold OMA.S_mo_168034.gauge
  apply max_le <;> nlinarith [norm_nonneg x, sq_nonneg ‖radial x‖, sq_nonneg |x 2|]

lemma sub (x y : E) : gauge x - gauge y ≤ ‖x - y‖ := by
  have h := lower (x-y)
  have he : radial (x-y) = radial x - radial y := by
    ext i
    fin_cases i <;> rfl
  unfold OMA.S_mo_168034.gauge at *
  rw [he] at h
  have hh := (le_max_right _ _).trans h
  change |x 2 - y 2| ≤ ‖x-y‖ at hh
  rw [sub_le_iff_le_add]
  apply max_le
  · linarith [norm_sub_norm_le (radial x) (radial y), (le_max_left _ _).trans h,
      le_max_left ‖radial y‖ |y 2|]
  · linarith [(abs_le.mp (abs_abs_sub_abs_le_abs_sub (x 2) (y 2))).2,
      le_max_right ‖radial y‖ |y 2|]

lemma gc : Continuous gauge := by
  suffices LipschitzWith 1 gauge from this.continuous
  apply LipschitzWith.of_dist_le_mul
  intro x y
  simp only [NNReal.coe_one, one_mul, dist_eq_norm, Real.norm_eq_abs]
  rw [abs_sub_le_iff]
  exact ⟨sub x y, by rw [norm_sub_rev]; exact sub y x⟩

lemma sc : Continuous step := by
  unfold step
  have := gc
  fun_prop

lemma bd {x : E} (hx : x ∈ shell) : ‖x‖ ^ 2 ≤ 8 := by
  have h := max_le_iff.mp (show max ‖radial x‖ |x 2| ≤ 2 from hx.2)
  nlinarith [split_norm x, norm_nonneg (radial x), abs_nonneg (x 2), h.1, h.2]

lemma compact : IsCompact shell := by
  refine (isCompact_closedBall (0 : E) 3).of_isClosed_subset
    (isClosed_Icc.preimage gc) ?_
  intro x hx
  rw [Metric.mem_closedBall, dist_zero_right]
  nlinarith [bd hx]

lemma fc {a b : ℝ → ℝ} (ha : Continuous a) (hb : Continuous b) :
    Continuous (liftData a b) := by
  have h : ∀ x, max 1 (gauge x) ≠ 0 := fun x => by linarith [le_max_left (1:ℝ) (gauge x)]
  have := gc
  unfold liftData
  dsimp only
  fun_prop (disch := first | exact h | exact h _)

lemma serC {F : E → ℝ} (h : Continuous F) (n : ℕ) : Continuous (series F n) := by
  induction n with
  | zero => exact h
  | succ n ih =>
    rw [series]
    apply h.add
    let g := fun (x : E) (v : S) =>
      (series F n (x + step x • (v : E)) + series F n (x - step x • (v : E))) / 2
    have hs := sc
    have hg : Continuous (Function.uncurry g) := by unfold g Function.uncurry; fun_prop
    simpa only [Measure.restrict_univ, mean, g] using
      continuous_parametric_integral_of_continuous (μ := law) hg isCompact_univ


lemma sp {x : E} (hx : x ∈ shell) : 0 ≤ step x :=
  div_nonneg (le_min (sub_nonneg.mpr hx.1) (sub_nonneg.mpr hx.2)) (by norm_num)

lemma inside {x : E} (hp : 0 < step x) :
    ∀ y ∈ Metric.closedBall x (step x), gauge y ∈ Ioo 1 2 := by
  intro y hy
  rw [Metric.mem_closedBall, dist_eq_norm] at hy
  have h := sub x y
  rw [norm_sub_rev] at h
  have h1 : 2 * step x ≤ gauge x - 1 := by
    unfold step
    linarith [min_le_left (gauge x - 1) (2 - gauge x)]
  have h2 : 2 * step x ≤ 2 - gauge x := by
    unfold step
    linarith [min_le_right (gauge x - 1) (2 - gauge x)]
  constructor <;> linarith [sub y x]

lemma sphere_norm (v : S) : ‖(v : E)‖ = 1 := by
  simpa only [Metric.mem_sphere, dist_zero_right] using v.property

lemma onShell {x : E} (hx : x ∈ shell) (v : S) :
    x + step x • (v : E) ∈ shell ∧ x - step x • (v : E) ∈ shell := by
  rcases (sp hx).eq_or_lt with hz|hp
  · simpa [← hz] using And.intro hx hx
  have hb : ‖step x • (v : E)‖ ≤ step x := by
    rw [norm_smul, sphere_norm, mul_one, Real.norm_of_nonneg hp.le]
  constructor
  · refine Ioo_subset_Icc_self (inside hp _ ?_)
    rwa [Metric.mem_closedBall, dist_eq_norm, add_sub_cancel_left]
  · refine Ioo_subset_Icc_self (inside hp _ ?_)
    rwa [Metric.mem_closedBall, dist_eq_norm, sub_right_comm, sub_self, zero_sub, norm_neg]

lemma residual {u F : E → ℝ} (hf : Continuous F) (hu : ContinuousOn u shell)
    (hz : ∀ x ∈ shell, step x = 0 → F x = u x) {ε : ℝ} (he : 0 < ε) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ x ∈ shell, |F x - u x| ≤ ε + C * step x ^ 2 := by
  let K := {x | x ∈ shell ∧ ε ≤ |F x - u x|}
  have kc : IsCompact K :=
    compact.of_isClosed_subset (compact.isClosed.isClosed_le continuousOn_const
      (hf.continuousOn.sub hu).abs) (fun _ h => h.1)
  have hp : ∀ x ∈ K, 0 < step x := by
    intro x hx
    refine (sp hx.1).lt_of_ne ?_
    intro H
    have hh := hx.2
    rw [hz x hx.1 H.symm, sub_self, abs_zero] at hh
    exact he.not_ge hh
  obtain ⟨c,hc⟩ := kc.bddAbove_image (f := fun x => |F x - u x| / step x ^ 2)
    (((hf.continuousOn.sub hu).abs.mono (show K ⊆ shell from fun _ h => h.1)).div
      (sc.pow 2).continuousOn (fun x hx => (sq_pos_of_pos (hp x hx)).ne'))
  refine ⟨max c 0, le_max_right _ _, fun x hx => ?_⟩
  rcases le_total ε |F x - u x| with h|h
  · have hk : x ∈ K := ⟨hx,h⟩
    have H : |F x - u x| / step x ^ 2 ≤ c := hc ⟨x,hk,rfl⟩
    linarith [(div_le_iff₀ (sq_pos_of_pos (hp x hk))).mp (H.trans (le_max_left c 0))]
  · exact h.trans (le_add_of_nonneg_right (mul_nonneg (le_max_right _ _) (sq_nonneg _)))

def pair (g : E → ℝ) (x : E) (v : S) : ℝ :=
  (g (x + step x • (v : E)) + g (x - step x • (v : E))) / 2

lemma intPair {g : E → ℝ} (hg : ContinuousOn g shell) {x : E} (hx : x ∈ shell) :
    Integrable (pair g x) law := by
  have h : Continuous (pair g x) := by
    unfold pair
    apply Continuous.div_const
    apply Continuous.add
    · exact hg.comp_continuous (by fun_prop) fun v => (onShell hx v).1
    · exact hg.comp_continuous (by fun_prop) fun v => (onShell hx v).2
  exact h.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)

lemma transfer {g u : E → ℝ} {m d C : ℝ} (hg : Continuous g)
    (hu : ContinuousOn u shell) {x : E} (hx : x ∈ shell)
    (hu' : mean u x (step x) = u x)
    (ih : ∀ y ∈ shell, |g y - m * u y| ≤ d + C * (9 - ‖y‖^2)) :
    |mean g x (step x) - m * u x| ≤ d + C * (9 - ‖x‖^2 - step x ^ 2) := by
  rw [← hu']
  change |(∫ v, pair g x v ∂law) - m * (∫ v, pair u x v ∂law)| ≤ _
  rw [← integral_const_mul, ← integral_sub (intPair hg.continuousOn hx)
    ((intPair hu hx).const_mul m)]
  let B := d + C * (9 - ‖x‖^2 - step x ^ 2)
  have hbg : ∀ v : S, |pair g x v - m * pair u x v| ≤ B := by
    intro v
    obtain ⟨h1,h2⟩ := abs_le.mp (ih _ (onShell hx v).1)
    obtain ⟨h3,h4⟩ := abs_le.mp (ih _ (onShell hx v).2)
    have pa := parallelogram_law_with_norm ℝ x (step x • (v : E))
    rw [norm_smul, sphere_norm, mul_one, Real.norm_of_nonneg (sp hx)] at pa
    have hh := congrArg (C * ·) pa
    unfold B pair
    rw [abs_le]
    constructor <;> linarith only [hh,h1,h2,h3,h4]
  have hi := (intPair hg.continuousOn hx).sub ((intPair hu hx).const_mul m)
  rw [abs_le]
  constructor
  · simpa [B] using integral_mono (integrable_const (-B)) hi
      (fun v => (abs_le.mp (hbg v)).1)
  · simpa [B] using integral_mono hi (integrable_const B)
      (fun v => (abs_le.mp (hbg v)).2)

lemma sumEst {F u : E → ℝ} {ε C : ℝ} (hC : 0 ≤ C) (hf : Continuous F)
    (hu : ContinuousOn u shell)
    (hm : ∀ x ∈ shell, mean u x (step x) = u x)
    (he : ∀ x ∈ shell, |F x - u x| ≤ ε + C * step x ^ 2)
    (n : ℕ) : ∀ x ∈ shell,
    |series F n x - (n + 1 : ℝ) * u x| ≤ (n + 1 : ℝ) * ε + C * (9 - ‖x‖^2) := by
  induction n with
  | zero =>
    intro x hx
    simp only [series, Nat.cast_zero, zero_add, one_mul]
    have h1 : step x ≤ 1 := by
      unfold step
      linarith [min_le_left (gauge x - 1) (2 - gauge x), hx.2]
    exact (he x hx).trans (add_le_add_right (mul_le_mul_of_nonneg_left
      (by nlinarith [bd hx, sp hx]) hC) _)
  | succ n ih =>
    intro x hx
    have h := abs_le.mp (transfer (serC hf n) hu hx (hm x hx) ih)
    have ht := abs_le.mp (he x hx)
    rw [series, Nat.cast_succ, abs_le]
    constructor <;> linarith only [ht.1,ht.2,h.1,h.2]

end ShellProof
open ShellProof

theorem OMA.solution : type_of% @OMA.S_mo_168034.main := by
  intro a b ha hb _ _ _ _ u hu h1 h2 hm
  have hz : ∀ x ∈ shell, step x = 0 → liftData a b x = u x := by
    intro x hx hs
    rcases hx.1.eq_or_lt with hx1|hx1
    · rw [h1 x hx1.symm]
      norm_num [liftData, hx1.symm]
    rcases hx.2.eq_or_lt with hx2|hx2
    · rw [h2 x hx2]
      norm_num [liftData, hx2]
    have hpos : 0 < step x := div_pos (lt_min (sub_pos.mpr hx1) (sub_pos.mpr hx2)) (by norm_num)
    exact (hpos.ne' hs).elim
  have hh : ∀ x ∈ shell, mean u x (step x) = u x := by
    intro x hx
    rcases (sp hx).eq_or_lt with h|h
    · simp [mean, ← h, ← two_mul]
    exact hm x _ h (inside h)
  apply Metric.tendstoUniformlyOn_iff.mpr
  intro ε he
  obtain ⟨C,hc,hr⟩ := residual (fc ha hb) hu hz (half_pos he)
  filter_upwards [tendsto_natCast_atTop_atTop.eventually (eventually_gt_atTop (18*C/ε))]
    with n hn
  intro x hx
  have h := sumEst hc (fc ha hb) hu hh hr n x hx
  have ht : 18*C < (n:ℝ) * ε := (div_lt_iff₀ he).mp hn
  have hp : 0 < (n:ℝ)+1 := by positivity
  rw [dist_comm, Real.dist_eq, formula, div_sub' hp.ne', abs_div, abs_of_pos hp,
    div_lt_iff₀ hp]
  linarith [mul_nonneg hc (sq_nonneg ‖x‖)]

