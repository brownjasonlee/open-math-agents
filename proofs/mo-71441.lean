import OMAStatements.S_mo_71441
import Mathlib

/-!
A classical obstruction and a contraction for a monotone grid.
For the obstruction u is the difference of the two unknowns less the lower
switching cost. If the residual difference is nonzero, one obstacle binds
locally. C² regularity forces the choice on the negative half-line. Two
integrating factors then contradict the lower obstacle on the right.
-/

open Real Set Filter Topology OMA.S_mo_71441
noncomputable section
namespace Switching

lemma bend (u : ℝ → ℝ) (hu : Differentiable ℝ u) (hd : Differentiable ℝ (deriv u))
    (hb : ∀ x, 0 ≤ u x ∧ u x ≤ exp x)
    (h : ∀ x : ℝ, x < -1 → 1 ≤ deriv (deriv u) x) : False := by
  have box (x : ℝ) (hx : x ≤ 0) : 0 ≤ u x ∧ u x ≤ 1 :=
    ⟨(hb x).1, (hb x).2.trans (exp_le_one_iff.mpr hx)⟩
  obtain ⟨a, ⟨ha, ha'⟩, ea⟩ := exists_deriv_eq_slope u (a := -8) (b := -7)
    (by norm_num) hu.continuous.continuousOn hu.differentiableOn
  obtain ⟨b, ⟨hb, hb'⟩, eb⟩ := exists_deriv_eq_slope u (a := -3) (b := -2)
    (by norm_num) hu.continuous.continuousOn hu.differentiableOn
  obtain ⟨c, ⟨_, hc⟩, ec⟩ := exists_deriv_eq_slope (deriv u) (a := a) (b := b)
    (by linarith) hd.continuous.continuousOn hd.differentiableOn
  have he := h c (by linarith)
  rw [ec, le_div_iff₀ (by linarith : 0 < b - a)] at he
  norm_num at ea eb
  linarith [(box (-8) (by norm_num)).2, (box (-7) (by norm_num)).1,
    (box (-2) (by norm_num)).2, (box (-3) (by norm_num)).1]

lemma rightSide (u : ℝ → ℝ) (hu : Differentiable ℝ u) (hd : Differentiable ℝ (deriv u))
    (hb : ∀ x, 0 ≤ u x ∧ u x ≤ exp x)
    (hz : ∀ x : ℝ, x < 0 → u x = 0)
    (h : ∀ x : ℝ, 0 < x → deriv (deriv u) x < 4 * u x) : False := by
  have atZero (v : ℝ → ℝ) (hv : Continuous v) (he : ∀ x, x < 0 → v x = 0) :
      v 0 = 0 := by
    have eq : EqOn v (fun _ => 0) (Iio 0) := fun x hx => he x hx
    exact eq.closure hv continuous_const (show (0 : ℝ) ∈ closure (Iio 0) by simp [closure_Iio])
  have u0 := atZero u hu.continuous hz
  have d0 : deriv u 0 = 0 := by
    apply atZero _ hd.continuous
    intro x hx
    have he : u =ᶠ[𝓝 x] (fun _ => 0) := (gt_mem_nhds hx).mono hz
    rw [he.deriv_eq, deriv_const]
  let w := fun x => exp (2*x) * (deriv u x - 2*u x)
  have dw (x : ℝ) : HasDerivAt w
      (exp (2*x) * (deriv (deriv u) x - 4*u x)) x := by
    convert (((hasDerivAt_id' x).const_mul (2 : ℝ)).exp.mul
      ((hd x).hasDerivAt.sub ((hu x).hasDerivAt.const_mul 2))) using 1 <;> first | rfl | (simp only [Pi.sub_apply]; ring)
  have hw : StrictAntiOn w (Ici 0) := by
    apply strictAntiOn_of_deriv_neg (convex_Ici _)
      (fun x _ => (dw x).continuousAt.continuousWithinAt)
    rw [interior_Ici]
    intro x hx
    rw [(dw x).deriv]
    exact mul_neg_of_pos_of_neg (exp_pos _) (sub_neg.mpr (h x hx))
  have hn (x : ℝ) (hx : 0 < x) : deriv u x - 2*u x < 0 := by
    have he := hw ((mem_Ici.mpr le_rfl)) (mem_Ici.mpr hx.le) hx
    simp only [w, u0, d0, mul_zero, sub_zero] at he
    exact neg_of_mul_neg_right he (exp_pos _).le
  let v := fun x => exp (-2*x) * u x
  have dv (x : ℝ) : HasDerivAt v (exp (-2*x) * (deriv u x - 2*u x)) x := by
    convert (((hasDerivAt_id' x).const_mul (-2 : ℝ)).exp.mul (hu x).hasDerivAt) using 1 <;> first | rfl | ring
  have hv : StrictAntiOn v (Ici 0) := by
    apply strictAntiOn_of_deriv_neg (convex_Ici _)
      (fun x _ => (dv x).continuousAt.continuousWithinAt)
    rw [interior_Ici]
    intro x hx
    rw [(dv x).deriv]
    exact mul_neg_of_pos_of_neg (exp_pos _) (hn x hx)
  have he := hv (mem_Ici.mpr le_rfl) (mem_Ici.mpr zero_le_one) zero_lt_one
  simp only [v, u0, mul_zero] at he
  exact (not_lt.mpr (mul_nonneg (exp_pos _).le (hb 1).1)) he


lemma obstruction (u R : ℝ → ℝ) (hu : Differentiable ℝ u)
    (hd : Differentiable ℝ (deriv u)) (hR : Continuous R)
    (hb : ∀ x, 0 ≤ u x ∧ u x ≤ exp x)
    (eq : ∀ x, R x = 2*u x - deriv (deriv u) x/2 + 1 - exp x)
    (hi : ∀ x, R x < 0 → u x = exp x) (lo : ∀ x, 0 < R x → u x = 0) : False := by
  have nn (x : ℝ) : 0 ≤ R x := by
    by_contra! hn
    have he : u =ᶠ[𝓝 x] exp := (hR.continuousAt.eventually (gt_mem_nhds hn)).mono hi
    have he' := he.deriv.deriv_eq
    rw [Real.deriv_exp, Real.deriv_exp] at he'
    linarith [eq x, hi x hn, exp_pos x]
  have pos (x : ℝ) (hx : 0 < R x) : R x = 1 - exp x := by
    have he : u =ᶠ[𝓝 x] (fun _ => 0) :=
      (hR.continuousAt.eventually (lt_mem_nhds hx)).mono lo
    have he' := he.deriv.deriv_eq
    simp only [deriv_const'] at he'
    linarith [eq x, lo x hx]
  have hex : ∃ x : ℝ, x < 0 ∧ 0 < R x := by
    by_contra! himp
    apply bend u hu hd hb
    intro x hx
    have he : exp x ≤ 1/2 := by
      rw [← neg_neg x, exp_neg, inv_eq_one_div]
      exact one_div_le_one_div_of_le (by norm_num) (by linarith [Real.add_one_le_exp (-x)])
    linarith [eq x, (hb x).1, himp x (by linarith)]
  obtain ⟨y, hy, hy'⟩ := hex
  apply rightSide u hu hd hb
  · intro x hx
    apply lo
    by_contra! hn
    have he : R x = 0 := le_antisymm hn (nn x)
    let q := fun z => R z / (1 - exp z)
    have gap (z : ℝ) (hz : z < 0) : 0 < 1 - exp z :=
      sub_pos.mpr (exp_lt_one_iff.mpr hz)
    have hq : ContinuousOn q (Iio 0) :=
      hR.continuousOn.div (continuous_const.sub Real.continuous_exp).continuousOn
        (fun z hz => (gap z hz).ne')
    have hqx : q x = 0 := by simp [q, he]
    have hqy : q y = 1 := by unfold q; rw [pos y hy', div_self (gap y hy).ne']
    obtain ⟨z, hz, h⟩ := isPreconnected_Iio.intermediate_value
      (mem_Iio.mpr hx) (mem_Iio.mpr hy) hq
      (show (1/2 : ℝ) ∈ Icc (q x) (q y) by rw [hqx, hqy]; constructor <;> norm_num)
    have hg := gap z hz
    have heq := (div_eq_iff hg.ne').mp h
    have hpos : 0 < R z := by linarith
    linarith [pos z hpos]
  intro x hx
  linarith [eq x, nn x, Real.one_lt_exp_iff.mpr hx]

lemma noSolution : ¬ classical (1/2) 1 1 1 (5/4) (1/4) (fun _ => 1)
    (fun x => 11/8 * exp x) := by
  rintro ⟨f, g, hf, hg, h⟩
  let u := fun x => g x - f x - 1/4 * exp x
  have cu : ContDiff ℝ 2 u := (hg.sub hf).sub (contDiff_const.mul Real.contDiff_exp)
  have du := cu.differentiable (by norm_num)
  have ddu : Differentiable ℝ (deriv u) := by
    simpa [iteratedDeriv_succ] using cu.differentiable_iteratedDeriv 1 (by norm_num)
  have d (v : ℝ → ℝ) (hv : ContDiff ℝ 2 v) : Differentiable ℝ (deriv v) := by
    simpa [iteratedDeriv_succ] using hv.differentiable_iteratedDeriv 1 (by norm_num)
  have d1 : deriv u = fun x => deriv g x - deriv f x - 1/4 * exp x := by
    funext x
    exact ((((hg.differentiable (by norm_num)) x).hasDerivAt.sub
      ((hf.differentiable (by norm_num)) x).hasDerivAt).sub
      ((Real.hasDerivAt_exp x).const_mul (1/4))).deriv
  have d2 (x : ℝ) : deriv (deriv u) x =
      deriv (deriv g) x - deriv (deriv f) x - 1/4 * exp x := by
    rw [d1]
    exact ((((d g hg) x).hasDerivAt.sub ((d f hf) x).hasDerivAt).sub
      ((Real.hasDerivAt_exp x).const_mul (1/4))).deriv
  let R := fun x => 2*u x - deriv (deriv u) x/2 + 1 - exp x
  have cr : Continuous R := by
    have hu2 : Continuous (deriv (deriv u)) := by
      simpa [iteratedDeriv_succ] using cu.continuous_iteratedDeriv 2 (by norm_num)
    unfold R
    fun_prop
  have both (x : ℝ) := h x
  simp only [OMA.S_mo_71441.residual] at both
  apply obstruction u R du ddu cr _ (fun _ => rfl)
  all_goals
    intro x
    obtain ⟨a,b⟩ := both x
    simp only [min_def] at a b
    try intro hx
    try simp only [R, d2, u] at hx
    simp only [u]
    split_ifs at a b <;> first | (constructor <;> linarith) | linarith


lemma maxDist {x y z w e : ℝ} (h : dist x z ≤ e) (k : dist y w ≤ e) :
    dist (max x y) (max z w) ≤ e := by
  rw [Real.dist_eq, abs_le] at *
  simp only [max_def]
  split_ifs <;> constructor <;> linarith

lemma weighted {l r d a b a' b' e : ℝ} (hl : 0 ≤ l) (hr : 0 ≤ r) (hd : 0 < d)
    (ha : dist a a' ≤ e) (hb : dist b b' ≤ e) (g : ℝ) :
    dist ((l*a + r*b + g)/d) ((l*a' + r*b' + g)/d) ≤ (l+r)/d * e := by
  rw [Real.dist_eq, abs_le] at ha hb
  rw [Real.dist_eq, ← sub_div, abs_div, abs_of_pos hd, div_mul_eq_mul_div,
    div_le_div_iff_of_pos_right hd, abs_le]
  constructor <;> linarith [mul_le_mul_of_nonneg_left ha.1 hl,
    mul_le_mul_of_nonneg_left ha.2 hl, mul_le_mul_of_nonneg_left hb.1 hr,
    mul_le_mul_of_nonneg_left hb.2 hr]

lemma localEq (a b L H : ℝ) (hlt : L < H) :
    min (max a (b-H) - a) (max a (b-H) - max b (a+L) + H) = 0 ∧
    min (max b (a+L) - b) (max b (a+L) - max a (b-H) - L) = 0 := by
  simp only [min_def, max_def]
  split_ifs <;> constructor <;> linarith


end Switching

open Switching

theorem OMA.solution : type_of% @OMA.S_mo_71441.main := by
  constructor
  · refine ⟨1/2, 1, 1, 1, 5/4, 1/4, 1, 11/8, fun _ => 1, fun x => 11/8 * exp x,
      by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num,
      by norm_num, by norm_num, contDiff_const, contDiff_const.mul Real.contDiff_exp,
      ?_, noSolution⟩
    intro x
    exact ⟨zero_le_one, le_rfl, by positivity, by rw [mul_comm]⟩
  intro n μ σ ρ lam D₁ D₂ h x₀ g₁ g₂ lo hi _ hσ hρ hlam _ hD hh c
  let l := σ^2 / (2*h^2) + max (σ^2/2 - μ) 0 / h
  let r := σ^2 / (2*h^2) + max (μ - σ^2/2) 0 / h
  have hl : 0 ≤ l := by unfold l; positivity
  have hr : 0 ≤ r := by unfold r; positivity
  let d := ρ + lam + l + r
  have hd : 0 < d := by unfold d; positivity
  let K : NNReal := ⟨(l+r)/d, by positivity⟩
  let F := step c x₀ h D₁ D₂
  have hc : ContractingWith K F := by
    constructor
    · change (l+r)/d < 1
      rw [div_lt_one hd]
      unfold d
      linarith
    apply LipschitzWith.of_dist_le_mul
    intro v w
    apply (dist_pi_le_iff (by positivity)).mpr
    intro i
    have contBound : dist (c v i) (c w i) ≤ (l+r)/d * dist v w := by
      let A := fun y : Grid n => if i.val = 0 then lo else y ⟨i.val - 1, by omega⟩
      let B := fun y : Grid n => if hj : i.val + 1 < n then y ⟨i.val + 1, hj⟩ else hi
      have ha : dist (A v) (A w) ≤ dist v w := by
        unfold A
        split
        · simp
        exact dist_le_pi_dist _ _ _
      have hb : dist (B v) (B w) ≤ dist v w := by
        unfold B
        split
        · exact dist_le_pi_dist _ _ _
        simp
      rw [Prod.dist_eq, max_le_iff] at ha hb
      rw [Prod.dist_eq]
      exact max_le (weighted hl hr hd ha.1 hb.1 (lam * g₁ (x₀ + i.val * h)))
        (weighted hl hr hd ha.2 hb.2 (lam * g₂ (x₀ + i.val * h)))
    rw [Prod.dist_eq, max_le_iff] at contBound
    change dist (step c x₀ h D₁ D₂ v i) (step c x₀ h D₁ D₂ w i) ≤ (l+r)/d * dist v w
    simp only [step, Prod.dist_eq, max_le_iff]
    exact ⟨maxDist contBound.1 (by simpa only [sub_eq_add_neg, dist_add_right] using contBound.2),
      maxDist contBound.2 (by simpa only [dist_add_right] using contBound.1)⟩
  let u := ContractingWith.fixedPoint F hc
  refine ⟨u, hc.tendsto_iterate_fixedPoint, ?_⟩
  intro i
  have e : F u i = u i := congrFun hc.fixedPoint_isFixedPt i
  dsimp only
  rw [← e]
  exact localEq _ _ _ _ (mul_lt_mul_of_pos_left hD (exp_pos _))

