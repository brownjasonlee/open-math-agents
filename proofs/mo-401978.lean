import OMAStatements.S_mo_401978
import Mathlib

/-! A rational time change makes the vector field bounded and Lipschitz.
A two-sided exponential weight controls Picard iteration on the whole line. -/
open OMA.S_mo_401978 Filter Topology Set Real MeasureTheory
noncomputable section
namespace Sundman

def R (x : ℝ) := 1 / (1+x^2)
def U (x : ℝ) := x / (1+x^2)
def V (x : ℝ) := 1 - R x

lemma rb (x : ℝ) : |R x| ≤ 1 := by
  unfold R
  rw [abs_of_pos (by positivity), div_le_iff₀ (by positivity)]
  nlinarith [sq_nonneg x]

lemma ub (x : ℝ) : |U x| ≤ 1 := by
  unfold U
  rw [abs_div, abs_of_pos (show 0 < 1+x^2 by positivity), div_le_iff₀ (by positivity)]
  exact abs_le.mpr (by constructor <;> nlinarith [sq_nonneg (x+1), sq_nonneg (x-1)])

lemma vb (x : ℝ) : |V x| ≤ 1 := by
  have h := (abs_le.mp (rb x)).2
  have : 0 < R x := by unfold R; positivity
  unfold V
  exact abs_le.mpr (by constructor <;> linarith)

lemma prod1 {a b : ℝ} (ha : |a| ≤ 1) (hb : |b| ≤ 1) : |a*b| ≤ 1 := by
  rw [abs_mul]
  exact (mul_le_of_le_one_right (abs_nonneg _) hb).trans ha

lemma rl (x y : ℝ) : |R x - R y| ≤ 2*|x-y| := by
  rw [show R x - R y = (y-x)*(U x*R y+R x*U y) by
        unfold R U; field_simp; ring, abs_mul, abs_sub_comm y, mul_comm 2]
  apply mul_le_mul_of_nonneg_left _ (abs_nonneg _)
  exact (abs_add_le _ _).trans (by linarith [prod1 (ub x) (rb y), prod1 (rb x) (ub y)])

lemma ul (x y : ℝ) : |U x - U y| ≤ 2*|x-y| := by
  rw [show U x - U y = (x-y)*(R x*R y-U x*U y) by
        unfold R U; field_simp; ring, abs_mul, mul_comm 2]
  apply mul_le_mul_of_nonneg_left _ (abs_nonneg _)
  exact (abs_sub _ _).trans (by linarith [prod1 (rb x) (rb y), prod1 (ub x) (ub y)])

lemma vl (x y : ℝ) : |V x - V y| ≤ 2*|x-y| := by
  unfold V
  rw [sub_sub_sub_cancel_left, abs_sub_comm (R y)]
  exact rl x y

lemma pl {f g : ℝ → ℝ} (hf : ∀ x, |f x| ≤ 1) (hg : ∀ x, |g x| ≤ 1)
    (lf : ∀ x y, |f x-f y| ≤ 2*|x-y|) (lg : ∀ x y, |g x-g y| ≤ 2*|x-y|)
    (p q : Phase) : |f p.1*g p.2-f q.1*g q.2| ≤ 4*dist p q := by
  rw [show f p.1*g p.2-f q.1*g q.2 =
    (f p.1-f q.1)*g p.2 + f q.1*(g p.2-g q.2) by ring]
  apply (abs_add_le _ _).trans
  rw [abs_mul, abs_mul, Prod.dist_eq, Real.dist_eq, Real.dist_eq]
  generalize hm : max |p.1-q.1| |p.2-q.2| = m
  have h := max_le_iff.mp hm.le
  linarith [mul_le_of_le_one_right (abs_nonneg (f p.1-f q.1)) (hg p.2),
    mul_le_of_le_one_left (abs_nonneg (g p.2-g q.2)) (hf q.1),
    lf p.1 q.1, lg p.2 q.2]

def mix (a b c x y z : ℝ) : Phase := (x, -a*x + -b*y + -c*z)

lemma splitF (a b c : ℝ) (p : Phase) : field a b c p =
    mix a b c (R p.1*U p.2) (V p.1*U p.2) (U p.1*R p.2) := by
  ext <;> simp only [field, slow, mix, V, U, R] <;> field_simp; ring

lemma mixB (a b c x y z d : ℝ) (hx : |x| ≤ d) (hy : |y| ≤ d) (hz : |z| ≤ d) :
    ‖mix a b c x y z‖ ≤ rate a b c / 2 * (d/4) := by
  have hd := (abs_nonneg x).trans hx
  simp only [mix, Prod.norm_def, Real.norm_eq_abs, rate]
  have ha := mul_le_mul_of_nonneg_left hx (abs_nonneg a)
  have hb := mul_le_mul_of_nonneg_left hy (abs_nonneg b)
  have hc := mul_le_mul_of_nonneg_left hz (abs_nonneg c)
  apply max_le
  · nlinarith [mul_nonneg (abs_nonneg a) hd, mul_nonneg (abs_nonneg b) hd,
      mul_nonneg (abs_nonneg c) hd]
  · refine (abs_add_le _ _).trans ((add_le_add_left (abs_add_le _ _) _).trans ?_)
    simp only [abs_mul, abs_neg]
    linarith

lemma pos (a b c : ℝ) : 0 < rate a b c := by unfold rate; positivity

lemma bounded (a b c : ℝ) (p : Phase) : ‖field a b c p‖ ≤ rate a b c / 2 := by
  rw [splitF]
  exact (mixB a b c _ _ _ 1 (prod1 (rb _) (ub _)) (prod1 (vb _) (ub _))
    (prod1 (ub _) (rb _))).trans (by linarith [pos a b c])

lemma lip (a b c : ℝ) (p q : Phase) :
    ‖field a b c p - field a b c q‖ ≤ rate a b c / 2 * dist p q := by
  rw [splitF, splitF]
  have h := mixB a b c _ _ _ _ (pl rb ub rl ul p q) (pl vb ub vl ul p q) (pl ub rb ul rl p q)
  rw [show 4*dist p q/4 = dist p q by ring] at h
  convert h using 2
  ext <;> simp [mix]; ring

lemma fc (a b c : ℝ) : Continuous (field a b c) := by
  unfold field slow
  fun_prop (disch := intros; positivity)

def W (k s : ℝ) := exp (k*s) + exp (-(k*s))

lemma w1 (k s : ℝ) : 1 ≤ W k s := by
  unfold W
  rcases le_total 0 (k*s) with h|h
  · linarith [Real.one_le_exp_iff.mpr h, Real.exp_pos (-(k*s))]
  · linarith [Real.one_le_exp_iff.mpr (neg_nonneg.mpr h), Real.exp_pos (k*s)]

lemma weighted {f : ℝ → Phase} (s k C : ℝ) (hC : 0 ≤ C)
    (h : ∀ t, ‖f t‖ ≤ k/2 * W k t * C) :
    ‖∫ t in (0:ℝ)..s, f t‖ ≤ W k s * (C/2) := by
  let B := fun t => (exp (k*t) - exp (-(k*t))) * (C/2)
  have hb (t : ℝ) : HasDerivAt B (k/2 * W k t * C) t := by
    have ht := (hasDerivAt_id' t).const_mul k
    unfold B W
    convert! (ht.exp.sub ht.neg.exp).mul_const (C/2) using 1
    simp only [Pi.neg_apply]
    ring
  have hi (a b : ℝ) (hab : a ≤ b) : ‖∫ t in a..b, f t‖ ≤ B b - B a := by
    have hc : Continuous (fun t => k/2 * W k t * C) := by unfold W; fun_prop
    rw [← intervalIntegral.integral_eq_sub_of_hasDerivAt (fun x _ => hb x)
      (hc.intervalIntegrable a b)]
    exact intervalIntegral.norm_integral_le_of_norm_le hab
      (Eventually.of_forall fun t _ => h t) (hc.intervalIntegrable a b)
  have hz : B 0 = 0 := by simp [B]
  rcases le_total 0 s with hs|hs
  · apply (hi 0 s hs).trans
    rw [hz, sub_zero]
    unfold B W
    nlinarith [mul_nonneg (Real.exp_pos (-(k*s))).le hC]
  · rw [intervalIntegral.integral_symm, norm_neg]
    apply (hi s 0 hs).trans
    rw [hz]
    unfold B W
    nlinarith [mul_nonneg (Real.exp_pos (k*s)).le hC]

variable (a b c : ℝ) (p : Phase)

def step (u : ℝ → Phase) (s : ℝ) := p + ∫ t in (0:ℝ)..s, field a b c (u t)

lemma step_deriv {u : ℝ → Phase} (hu : Continuous u) (s : ℝ) :
    HasDerivAt (step a b c p u) (field a b c (u s)) s := by
  have h := (fc a b c).comp hu
  exact (intervalIntegral.integral_hasDerivAt_right (h.intervalIntegrable 0 s)
    (h.stronglyMeasurableAtFilter volume _) h.continuousAt).const_add p

lemma next_iter (n : ℕ) : iter a b c p (n+1) = step a b c p (iter a b c p n) := by
  rw [iter]; rfl

lemma ic (n : ℕ) : Continuous (iter a b c p n) := by
  induction n with
  | zero => rw [iter]; exact continuous_const
  | succ n ih =>
    rw [next_iter]
    exact continuous_iff_continuousAt.mpr fun t => (step_deriv a b c p ih t).continuousAt

lemma contract {u v : ℝ → Phase} (hu : Continuous u) (hv : Continuous v)
    (C : ℝ) (hC : 0 ≤ C) (h : ∀ t, dist (u t) (v t) ≤ W (rate a b c) t * C) (s : ℝ) :
    dist (step a b c p u s) (step a b c p v s) ≤ W (rate a b c) s * (C/2) := by
  unfold step
  rw [dist_add_left, dist_eq_norm, ← intervalIntegral.integral_sub (f := fun x => field a b c (u x)) (g := fun x => field a b c (v x))
    ((fc a b c).comp hu |>.intervalIntegrable 0 s) ((fc a b c).comp hv |>.intervalIntegrable 0 s)]
  apply weighted s _ C hC
  intro t
  rw [mul_assoc]
  exact (lip a b c (u t) (v t)).trans
    (mul_le_mul_of_nonneg_left (h t) (half_pos (pos a b c)).le)

lemma gaps (n : ℕ) (s : ℝ) : dist (iter a b c p n s) (iter a b c p (n+1) s) ≤
    W (rate a b c) s * (1/2:ℝ)^n := by
  induction n generalizing s with
  | zero =>
    rw [next_iter, iter, pow_zero, mul_one]
    unfold step
    rw [dist_comm, dist_eq_norm, add_sub_cancel_left]
    refine (weighted s (rate a b c) 1 zero_le_one ?_).trans ?_
    · intro t
      rw [mul_one]
      exact (bounded a b c p).trans (le_mul_of_one_le_right
        (half_pos (pos a b c)).le (w1 _ _))
    · linarith [w1 (rate a b c) s]
  | succ n ih =>
    rw [next_iter a b c p (n+1), next_iter a b c p n, pow_succ, ← div_eq_mul_one_div]
    exact contract a b c p (ic a b c p n) (ic a b c p (n+1)) _ (by positivity) ih s

lemma space (n : ℕ) (s t : ℝ) : dist (iter a b c p n s) (iter a b c p n t) ≤
    rate a b c / 2 * dist s t := by
  cases n with
  | zero =>
    rw [iter, dist_self]
    exact mul_nonneg (half_pos (pos a b c)).le dist_nonneg
  | succ n =>
    rw [next_iter]
    unfold step
    have hc : Continuous (fun x => field a b c (iter a b c p n x)) :=
      (fc a b c).comp (ic a b c p n)
    rw [dist_add_left, dist_eq_norm, intervalIntegral.integral_interval_sub_left
      (hc.intervalIntegrable 0 s) (hc.intervalIntegrable 0 t), Real.dist_eq]
    exact intervalIntegral.norm_integral_le_of_norm_le_const (fun _ _ => bounded _ _ _ _)

lemma construct : ∃ q : ℝ → Phase,
    (∀ s, Tendsto (fun n => iter a b c p n s) atTop (𝓝 (q s))) ∧
    (∀ s n, dist (iter a b c p n s) (q s) ≤
      2 * W (rate a b c) s * (1/2:ℝ)^n) ∧ Continuous q ∧ q = step a b c p q := by
  have hc (s : ℝ) : CauchySeq (fun n => iter a b c p n s) :=
    cauchySeq_of_le_geometric (1/2) (W (rate a b c) s) (by norm_num)
      (fun n => gaps a b c p n s)
  choose q hq using fun s => cauchySeq_tendsto_of_complete (hc s)
  have he (s : ℝ) (n : ℕ) : dist (iter a b c p n s) (q s) ≤
      2 * W (rate a b c) s * (1/2:ℝ)^n := by
    have h := dist_le_of_le_geometric_of_tendsto (1/2) (W (rate a b c) s)
      (by norm_num) (fun n => gaps a b c p n s) (hq s) n
    exact h.trans_eq (by ring)
  have hcont : Continuous q := by
    have h (s t : ℝ) : dist (q s) (q t) ≤ rate a b c / 2 * dist s t :=
      le_of_tendsto ((hq s).dist (hq t)) (Eventually.of_forall fun n => space a b c p n s t)
    exact (LipschitzWith.of_dist_le_mul (K := ⟨_, (half_pos (pos a b c)).le⟩) h).continuous
  refine ⟨q, hq, he, hcont, ?_⟩
  funext s
  have ht : Tendsto (fun n : ℕ => iter a b c p (n+1) s) atTop
      (𝓝 (step a b c p q s)) := by
    apply tendsto_iff_dist_tendsto_zero.mpr
    have hz := (tendsto_pow_atTop_nhds_zero_of_lt_one
      (show (0:ℝ) ≤ 1/2 by norm_num) (by norm_num)).const_mul (W (rate a b c) s)
    rw [mul_zero] at hz
    refine squeeze_zero (fun _ => dist_nonneg) (fun n => ?_) hz
    rw [next_iter]
    have h := contract a b c p (ic a b c p n) hcont (2*(1/2:ℝ)^n)
      (by positivity) (fun t => by linarith [he t n]) s
    linarith
  exact tendsto_nhds_unique ((hq s).comp (tendsto_add_atTop_nat 1)) ht

lemma slowpos (p : Phase) : 0 < slow p := by unfold slow; positivity

lemma cd {q : ℝ → Phase} (hc : Continuous q) (s : ℝ) :
    HasDerivAt (clock q) (slow (q s)) s := by
  have h : Continuous (fun t => slow (q t)) := by
    unfold slow
    fun_prop (disch := intros; positivity)
  exact intervalIntegral.integral_hasDerivAt_right (h.intervalIntegrable 0 s)
    (h.stronglyMeasurableAtFilter volume _) h.continuousAt

lemma ro {T : ℝ → ℝ} (hc : Continuous T) (hm : StrictMono T) : IsOpen (range T) := by
  apply isOpen_iff_mem_nhds.mpr
  rintro _ ⟨s, rfl⟩
  apply mem_of_superset (Ioo_mem_nhds (hm (show s - 1 < s by linarith))
    (hm (show s < s + 1 by linarith)))
  intro u hu
  obtain ⟨x, _, h⟩ := intermediate_value_Icc (show s-1 ≤ s+1 by linarith)
    hc.continuousOn (show u ∈ Icc (T (s-1)) (T (s+1)) from ⟨hu.1.le, hu.2.le⟩)
  exact ⟨x,h⟩

lemma invC {T : ℝ → ℝ} (hm : StrictMono T) (ho : IsOpen (range T))
    {t : ℝ} (ht : t ∈ range T) : ContinuousAt (Function.invFun T) t := by
  apply Metric.tendsto_nhds.mpr
  intro ε hε
  let s := Function.invFun T t
  have he : T s = t := Function.invFun_eq ht
  have hlo : T (s-ε) < t := (hm (sub_lt_self s hε)).trans_eq he
  have hhi : t < T (s+ε) := he.symm.trans_lt (hm (lt_add_of_pos_right s hε))
  filter_upwards [Ioo_mem_nhds hlo hhi, ho.mem_nhds ht] with u hu hu'
  have h := Function.invFun_eq (f := T) hu'
  have hl := hm.lt_iff_lt.mp (hu.1.trans_eq h.symm)
  have hr := hm.lt_iff_lt.mp (h.trans_lt hu.2)
  rw [Real.dist_eq, abs_lt]
  change -ε < Function.invFun T u - s ∧ Function.invFun T u - s < ε
  constructor <;> linarith

end Sundman
open Sundman

theorem OMA.solution : type_of% @OMA.S_mo_401978.main := by
  intro a b c p
  obtain ⟨q, hq, he, hc, fix⟩ := construct a b c p
  have hder (s : ℝ) : HasDerivAt q (field a b c (q s)) s := by
    exact (congrArg (fun u => HasDerivAt u (field a b c (q s)) s) fix).mpr (step_deriv a b c p hc s)
  have h0 : q 0 = p := by simpa [step] using congrFun fix 0
  have c0 : clock q 0 = 0 := by simp [clock]
  have cc : Continuous (clock q) := continuous_iff_continuousAt.mpr
    fun s => (cd hc s).continuousAt
  have cm : StrictMono (clock q) := strictMono_of_deriv_pos fun s => by
    rw [(cd hc s).deriv]
    exact slowpos _
  have op := ro cc cm
  refine ⟨q, hq, he, hc, cm, c0, op, isPreconnected_range cc, ?_, ?_⟩
  · have hi : Function.invFun (clock q) 0 = 0 :=
      cm.injective ((Function.invFun_eq (f := clock q) ⟨0,c0⟩).trans c0.symm)
    exact (congrArg q hi).trans h0
  · intro t ht
    let s := Function.invFun (clock q) t
    have hi : HasDerivAt (Function.invFun (clock q)) (slow (q s))⁻¹ t :=
      HasDerivAt.of_local_left_inverse (invC cm op ht) (cd hc s) (slowpos _).ne'
        (by filter_upwards [op.mem_nhds ht] with u hu using Function.invFun_eq hu)
    have hd := (hder s).scomp t hi
    have hf := (ContinuousLinearMap.fst ℝ ℝ ℝ).hasFDerivAt.comp_hasDerivAt t hd
    have hg := (ContinuousLinearMap.snd ℝ ℝ ℝ).hasFDerivAt.comp_hasDerivAt t hd
    have hn := (slowpos (q s)).ne'
    change HasDerivAt _ ((slow (q s))⁻¹ * (slow (q s) * (q s).2)) t at hf
    change HasDerivAt _ ((slow (q s))⁻¹ * (slow (q s) *
      (-(a + b*(q s).1^2)*(q s).2 - c*(q s).1))) t at hg
    rw [inv_mul_cancel_left₀ hn] at hf hg
    exact ⟨hf, hg⟩

