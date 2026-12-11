import OMAStatements.S_mo_446163
import Mathlib

/-!
The logarithmic map puts the entire evaluation ray inside a Taylor disk.
Cauchy estimates on a circle halfway to its edge bound the omitted tail.
The two limits and compactness give one bound for all small scales.
-/

open Filter Topology Metric OMA.S_mo_446163
noncomputable section
namespace LogTransport

def phi (s : ℝ) (w : ℂ) := -(s : ℂ) * Complex.log (1 - w)

lemma slit {w : ℂ} (hw : w ∈ ball (0 : ℂ) 1) : 1 - w ∈ Complex.slitPlane := by
  have hl : w.re < 1 := lt_of_le_of_lt
    ((le_abs_self _).trans (Complex.abs_re_le_norm w)) (by simpa using hw)
  left
  simpa using sub_pos.mpr hl

lemma analyticPhi (s : ℝ) {w : ℂ} (hw : w ∈ ball (0 : ℂ) 1) :
    AnalyticAt ℂ (phi s) w := by
  exact analyticAt_const.mul ((analyticAt_const.sub analyticAt_id).clog (slit hw))

lemma iter {f : ℂ → ℂ} {z : ℂ} (h : AnalyticAt ℂ f z) (n : ℕ) :
    AnalyticAt ℂ (iteratedDeriv n f) z := by
  induction n with
  | zero => simpa
  | succ n ih => rw [iteratedDeriv_succ]; exact ih.deriv

variable {s : ℝ} {f : ℂ → ℂ}

lemma transport (hf : ∀ w ∈ ball (0 : ℂ) 1, AnalyticAt ℂ f (phi s w)) (n : ℕ) :
    ∀ w ∈ ball (0 : ℂ) 1,
    (1 - w) * iteratedDeriv (n + 1) (f ∘ phi s) w =
      s * iteratedDeriv n (deriv f ∘ phi s) w + n * iteratedDeriv n (f ∘ phi s) w := by
  induction n with
  | zero =>
    intro w hw
    have hd : HasDerivAt (phi s) (-(s : ℂ) * (-1 / (1 - w))) w :=
      (((hasDerivAt_id' w).const_sub 1).clog (slit hw)).const_mul _
    have he := ((hf w hw).differentiableAt.hasDerivAt.comp w hd).deriv
    have hne := Complex.slitPlane_ne_zero (slit hw)
    rw [iteratedDeriv_succ, iteratedDeriv_zero, he]
    simp
    field_simp
  | succ n ih =>
    intro w hw
    have hg := (hf w hw).comp (analyticPhi s hw)
    have hh := (hf w hw).deriv.comp (analyticPhi s hw)
    have eq : (fun z => (1 - z) * iteratedDeriv (n + 1) (f ∘ phi s) z) =ᶠ[𝓝 w]
        (fun z => s * iteratedDeriv n (deriv f ∘ phi s) z +
          n * iteratedDeriv n (f ∘ phi s) z) :=
      (isOpen_ball.eventually_mem hw).mono ih
    have left := ((hasDerivAt_id' w).const_sub 1).mul
      (iter hg (n + 1)).differentiableAt.hasDerivAt
    have right := ((iter hh n).differentiableAt.hasDerivAt.const_mul (s : ℂ)).add
      ((iter hg n).differentiableAt.hasDerivAt.const_mul (n : ℂ))
    have he := left.deriv.symm.trans (eq.deriv_eq.trans right.deriv)
    simp only [← iteratedDeriv_succ] at he
    push_cast
    linear_combination he

lemma rows (hf : ∀ w ∈ ball (0 : ℂ) 1, AnalyticAt ℂ f (phi s w)) (n k : ℕ) :
    row (fun j => iteratedDeriv j f 0) s n k =
      iteratedDeriv n (iteratedDeriv k f ∘ phi s) 0 := by
  induction n generalizing k with
  | zero => simp [row, phi]
  | succ n ih =>
    have he := transport (s := s) (f := iteratedDeriv k f)
      (fun w hw => iter (hf w hw) k) n 0 (by simp)
    rw [row, ih, ih, iteratedDeriv_succ (n := k)]
    simpa using he.symm

lemma strip (a : ℝ) (L M : ℂ)
    (ha : ∀ z : ℂ, z.re ≠ a → AnalyticAt ℂ f z) (hr : AnalyticAt ℂ f (a : ℂ))
    (hp : Tendsto f (comap Complex.re atTop) (𝓝 L))
    (hm : Tendsto f (comap Complex.re atBot) (𝓝 M)) :
    ∃ δ C : ℝ, 0 < δ ∧ 0 < C ∧ ∀ s : ℝ, 0 < s → s < δ →
      ∀ w ∈ ball (0 : ℂ) 1, AnalyticAt ℂ f (phi s w) ∧ ‖f (phi s w)‖ ≤ C := by
  obtain ⟨d, hd, h⟩ := Metric.eventually_nhds_iff.mp hr.eventually_analyticAt
  have ana : ∀ z : ℂ, |z.im| ≤ d / 2 → AnalyticAt ℂ f z := by
    intro z hz
    by_cases he : z.re = a
    · apply h
      rw [dist_eq_norm]
      apply lt_of_le_of_lt (Complex.norm_le_abs_re_add_abs_im _)
      simp [he]
      linarith
    exact ha z he
  obtain ⟨b, hb⟩ := eventually_atTop.1 (eventually_comap.1
    (hp.eventually (Metric.ball_mem_nhds L zero_lt_one)))
  obtain ⟨c, hc⟩ := eventually_atBot.1 (eventually_comap.1
    (hm.eventually (Metric.ball_mem_nhds M zero_lt_one)))
  let K := {z : ℂ | |z.im| ≤ d / 2} ∩ closedBall (0 : ℂ) (|b| + |c| + d)
  have compact : IsCompact K :=
    (isCompact_closedBall _ _).inter_left
      (isClosed_le Complex.continuous_im.abs continuous_const)
  obtain ⟨B, hB⟩ := compact.exists_bound_of_continuousOn
    (f := f) (fun z hz => (ana z hz.1).continuousAt.continuousWithinAt)
  refine ⟨d / 2 / Real.pi, |B| + ‖L‖ + ‖M‖ + 1, by positivity, by positivity, ?_⟩
  intro s hs hsd w _
  set z := phi s w
  have hi : |z.im| ≤ d / 2 := by
    simp only [z, phi, neg_mul, Complex.neg_im, Complex.mul_im, Complex.ofReal_im,
      Complex.ofReal_re, zero_mul, add_zero, Complex.log_im, abs_neg, abs_mul, abs_of_pos hs]
    exact (mul_le_mul_of_nonneg_left (Complex.abs_arg_le_pi _) hs.le).trans
      ((lt_div_iff₀ Real.pi_pos).mp hsd).le
  refine ⟨ana z hi, ?_⟩
  by_cases hpz : b ≤ z.re
  · have he := Metric.mem_ball.mp (hb _ hpz z rfl)
    rw [dist_eq_norm] at he
    linarith [norm_le_norm_sub_add (f z) L, abs_nonneg B, norm_nonneg M]
  by_cases hmz : z.re ≤ c
  · have he := Metric.mem_ball.mp (hc _ hmz z rfl)
    rw [dist_eq_norm] at he
    linarith [norm_le_norm_sub_add (f z) M, abs_nonneg B, norm_nonneg L]
  have hk : z ∈ K := by
    refine ⟨hi, ?_⟩
    rw [mem_closedBall, dist_zero_right]
    apply (Complex.norm_le_abs_re_add_abs_im z).trans
    rcases le_total 0 z.re with hz | hz
    · rw [abs_of_nonneg hz]
      linarith [le_abs_self b, abs_nonneg c]
    rw [abs_of_nonpos hz]
    linarith [neg_le_abs c, abs_nonneg b]
  linarith [hB z hk, le_abs_self B, norm_nonneg L, norm_nonneg M]


lemma tailBound {g : ℂ → ℂ} {C w R : ℝ}
    (hg : DifferentiableOn ℂ g (ball (0 : ℂ) 1))
    (hC : ∀ z ∈ ball (0 : ℂ) 1, ‖g z‖ ≤ C)
    (hw : 0 ≤ w) (hwr : w < R) (hr : R < 1) (N : ℕ) :
    ‖(∑ n ∈ Finset.range N, (n.factorial : ℂ)⁻¹ *
      ((w : ℂ) ^ n * iteratedDeriv n g 0)) - g w‖ ≤
      C * (w / R) ^ N * (1 - w / R)⁻¹ := by
  have hR := hw.trans_lt hwr
  have hq : w / R < 1 := (div_lt_one hR).mpr hwr
  have sub : closedBall (0 : ℂ) R ⊆ ball 0 1 := closedBall_subset_ball hr
  have hw' : (w : ℂ) ∈ ball (0 : ℂ) 1 := by
    simpa [Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg hw] using hwr.trans hr
  let term := fun n : ℕ => (n.factorial : ℂ)⁻¹ * ((w : ℂ) ^ n * iteratedDeriv n g 0)
  have ht : HasSum term (g w) := by
    simpa [term, smul_eq_mul] using Complex.hasSum_taylorSeries_on_ball hg hw'
  have htail : HasSum (fun n => term (n + N)) (g w - ∑ n ∈ Finset.range N, term n) :=
    (hasSum_nat_add_iff N).mpr (by simpa using ht)
  rw [norm_sub_rev]
  apply htail.norm_le_of_bounded
    ((hasSum_geometric_of_lt_one (div_nonneg hw hR.le) hq).mul_left (C * (w / R) ^ N))
  intro i
  have bound := Complex.norm_iteratedDeriv_le_of_forall_mem_sphere_norm_le
    (i + N) hR (hg.diffContOnCl_ball sub)
    (fun z hz => hC z (sub (sphere_subset_closedBall hz)))
  simp only [term, norm_mul, norm_inv, Complex.norm_natCast, norm_pow, Complex.norm_real,
    Real.norm_eq_abs, abs_of_nonneg hw]
  apply le_trans (mul_le_mul_of_nonneg_left
    (mul_le_mul_of_nonneg_left bound (pow_nonneg hw _)) (by positivity))
  rw [div_pow, div_pow, pow_add, pow_add]
  have fac : (0 : ℝ) < ((i + N).factorial : ℝ) := by positivity
  apply le_of_eq
  field_simp


lemma control {C t : ℝ} (hC : 0 < C) (hs : 0 < s) (ht : 0 ≤ t)
    (h : ∀ w ∈ ball (0 : ℂ) 1, AnalyticAt ℂ f (phi s w) ∧ ‖f (phi s w)‖ ≤ C)
    (N : ℕ) (hN : OMA.S_mo_446163.order s t ≤ N) :
    ‖estimate (fun k => iteratedDeriv k f 0) s t N - f t‖ ≤ C * s := by
  have ha := fun w hw => (h w hw).1
  have hg : DifferentiableOn ℂ (f ∘ phi s) (ball (0 : ℂ) 1) :=
    fun w hw => ((ha w hw).comp (analyticPhi s hw)).differentiableAt.differentiableWithinAt
  have hw : 0 ≤ point s t := sub_nonneg.mpr
    (Real.exp_le_one_iff.mpr (div_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr ht) hs.le))
  have hu : point s t < 1 := sub_lt_self _ (Real.exp_pos _)
  let R := (1 + point s t) / 2
  have hl : point s t < R := by unfold R; linarith
  have hr : R < 1 := by unfold R; linarith
  have hn := hw.trans_lt hl
  have hq : ratio s t < 1 := (div_lt_one hn).mpr hl
  have hq0 : 0 ≤ ratio s t := div_nonneg hw hn.le
  have hc : 0 < 1 - ratio s t := sub_pos.mpr hq
  have hx : {j : ℕ | ratio s t ^ j < s * (1 - ratio s t)}.Nonempty :=
    exists_pow_lt_of_lt_one (mul_pos hs hc) hq
  have hsinf : ratio s t ^ OMA.S_mo_446163.order s t < s * (1 - ratio s t) :=
    Nat.sInf_mem hx
  have hp := (pow_le_pow_of_le_one hq0 hq.le hN).trans hsinf.le
  have hz : phi s (point s t : ℂ) = (t : ℂ) := by
    unfold phi point
    rw [Complex.ofReal_sub, Complex.ofReal_one, sub_sub_cancel,
      ← Complex.ofReal_log (Real.exp_pos _).le, Real.log_exp]
    norm_cast
    field_simp
  have he := tailBound hg (fun z hz => (h z hz).2) hw hl hr N
  rw [Function.comp_apply, hz] at he
  unfold estimate
  simp only [rows ha, iteratedDeriv_zero]
  refine he.trans ?_
  change C * ratio s t ^ N * (1 - ratio s t)⁻¹ ≤ C * s
  rw [← div_eq_mul_inv, div_le_iff₀ hc, mul_assoc C s]
  exact mul_le_mul_of_nonneg_left hp hC.le

end LogTransport

open LogTransport

theorem OMA.solution : type_of% @OMA.S_mo_446163.main := by
  intro f a L M ha hr hp hm jet
  obtain ⟨δ, C, hd, hC, hall⟩ := strip a L M ha hr hp hm
  have uniform := fun (s : ℝ) (hs : 0 < s) (hsd : s < δ) (t : ℝ) (ht : 0 ≤ t) =>
    control hC hs ht (hall s hs hsd)
  refine ⟨⟨δ, C, hd, hC, uniform⟩, ?_⟩
  have ht : Tendsto (fun n : ℕ => f (n : ℂ)) atTop (𝓝 L) := by
    apply hp.comp
    rw [tendsto_comap_iff]
    simpa [Function.comp_def] using
      (tendsto_natCast_atTop_atTop : Tendsto (fun n : ℕ => (n : ℝ)) atTop atTop)
  have hs : Tendsto (fun n : ℕ => 1 / (n + 1 : ℝ)) atTop (𝓝 0) :=
    tendsto_one_div_add_atTop_nhds_zero_nat
  have he : Tendsto (fun n : ℕ => predict jet n - f (n : ℂ)) atTop (𝓝 0) := by
    rw [tendsto_zero_iff_norm_tendsto_zero]
    apply tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds
      (show Tendsto (fun n : ℕ => C * (1 / (n + 1 : ℝ))) atTop (𝓝 0) by
        simpa using hs.const_mul C)
    · exact Eventually.of_forall (fun n => norm_nonneg _)
    filter_upwards [hs.eventually (gt_mem_nhds hd)] with n h
    simpa only [predict, jet, Complex.ofReal_natCast] using
      uniform _ (by positivity) h (n : ℝ) (by positivity) _ le_rfl
  simpa only [sub_add_cancel, zero_add] using he.add ht
