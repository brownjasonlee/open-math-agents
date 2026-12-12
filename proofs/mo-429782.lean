import OMAStatements.S_mo_429782
import Mathlib

/-! ## The weighted estimate and the fixed point predicates -/

section
noncomputable section
namespace Loom
open OMA.S_mo_429782
abbrev Surf := OMA.S_mo_429782.Field

def contracts (A B : ℝ) (T : Surf → Surf) (W : Surf) : Prop :=
  ∀ (f g : Surf), Continuous f → Continuous g → ∀ R : ℝ, 0 ≤ R →
    (∀ z ∈ rect A B, |f z - g z| ≤ R * W z) →
    ∀ z ∈ rect A B, |T f z - T g z| ≤ (R/2) * W z

def fixed (A B : ℝ) (T : Surf → Surf) (h : Surf) : Prop :=
  Continuous h ∧ Set.EqOn (T h) h (rect A B)

end Loom
end
end

/-! ## Continuity of the reconstruction and of the update -/

section
noncomputable section
namespace Loom
open OMA.S_mo_429782 Real MeasureTheory

theorem cU (D : Data) {h : Surf} (hh : Continuous h) : Continuous (U D h) := by
  unfold U
  apply (D.ca.comp continuous_fst).add
  exact intervalIntegral.continuous_parametric_primitive_of_continuous
    (f:=fun x t => h (x,t)) hh

theorem cV (D : Data) {h : Surf} (hh : Continuous h) : Continuous (V D h) := by
  unfold V
  apply (D.cb.comp continuous_snd).add
  exact (intervalIntegral.continuous_parametric_primitive_of_continuous
    (μ:=volume) (a₀:=(0:ℝ)) (f:=fun y t => h (t,y)) (hh.comp continuous_swap)).comp continuous_swap

theorem cG (D : Data) {h : Surf} (hh : Continuous h) : Continuous (G D h) := by
  unfold G
  have hc := intervalIntegral.continuous_primitive (μ:=volume) (D.cb.intervalIntegrable) 0
  apply (continuous_const.add (hc.comp continuous_snd)).add
  exact (intervalIntegral.continuous_parametric_primitive_of_continuous
    (μ:=volume) (a₀:=(0:ℝ)) (f:=fun y t => U D h (t,y)) ((cU D hh).comp continuous_swap)).comp continuous_swap

theorem trim_ok {δ : ℝ} (hd : δ ∈ Set.Ioo 0 (π/2)) (x : ℝ) :
    trim δ (π-δ) x ∈ Set.Ioo 0 π := by
  unfold trim
  exact ⟨hd.1.trans_le (le_max_left _ _),
    max_lt (by linarith [hd.2,pi_pos]) ((min_le_left _ _).trans_lt (by linarith [hd.1]))⟩

theorem cT (D : Data) {δ : ℝ} (M : ℝ) (hd : δ ∈ Set.Ioo 0 (π/2)) (h : Surf)
    (hh : Continuous h) : Continuous (update D δ M h) := by
  have hu := cU D hh
  have hv := cV D hh
  have hg := cG D hh
  have hp := D.cp
  have hq := D.cq
  have hr := D.cr
  have he (x : P) : sin (max δ (min (π-δ) (G D h x))) ≠ 0 := by
    have h0 := trim_ok hd (G D h x)
    exact (sin_pos_of_pos_of_lt_pi h0.1 h0.2).ne'
  have cont {F : Surf} (a b : ℝ) (h : Continuous F) : Continuous (fun z => trim a b (F z)) :=
    continuous_const.max (continuous_const.min h)
  have co := continuous_cos.comp (cont δ (π-δ) hg)
  have si := continuous_sin.comp (cont δ (π-δ) hg)
  exact (((continuous_const.mul co).mul hr).div si he).sub
    ((((hq.sub (co.mul hp)).mul (cont (-M) M hu)).add
      ((hp.sub (co.mul hq)).mul (cont (-M) M hv))).div (si.pow 2)
        (fun x => pow_ne_zero _ (he x)))

end Loom
end
end

/-! ## The two mixed derivatives and locality -/

section
noncomputable section
namespace Loom
open OMA.S_mo_429782 Real MeasureTheory Set
open scoped Interval
variable {h g : Surf} {A B δ M : ℝ}

theorem onX {f : Surf} (hf : Continuous f) (y : ℝ) :
    Continuous (fun x => f (x,y)) := hf.comp (continuous_id.prodMk continuous_const)

theorem onY {f : Surf} (hf : Continuous f) (x : ℝ) :
    Continuous (fun y => f (x,y)) := hf.comp (continuous_const.prodMk continuous_id)

theorem swap_rect_ordered (hh : Continuous h) {a b c d : ℝ} (ha : a ≤ b) (hc : c ≤ d) :
    (∫ x in a..b, ∫ y in c..d, h (x,y)) = ∫ y in c..d, ∫ x in a..b, h (x,y) := by
  simp_rw [intervalIntegral.integral_of_le ha,intervalIntegral.integral_of_le hc]
  apply integral_integral_swap
  rw [Measure.prod_restrict]
  apply (hh.integrableOn_Icc (a:=(a,c)) (b:=(b,d))).mono_set
  rintro ⟨x,y⟩ ⟨⟨hx,hu⟩,⟨hy,hv⟩⟩
  exact ⟨⟨hx.le,hy.le⟩,hu,hv⟩

theorem swap_rect_half (hh : Continuous h) (a b : ℝ) {c d : ℝ} (hc : c ≤ d) :
    (∫ x in a..b, ∫ y in c..d, h (x,y)) = ∫ y in c..d, ∫ x in a..b, h (x,y) := by
  rcases le_total a b with ha|ha
  · exact swap_rect_ordered hh ha hc
  · simp_rw [intervalIntegral.integral_symm b a, intervalIntegral.integral_neg]
    rw [swap_rect_ordered hh ha hc]

theorem swap_rect (hh : Continuous h) (a b c d : ℝ) :
    (∫ x in a..b, ∫ y in c..d, h (x,y)) = ∫ y in c..d, ∫ x in a..b, h (x,y) := by
  rcases le_total c d with hc|hc
  · exact swap_rect_half hh a b hc
  · simp_rw [intervalIntegral.integral_symm d c, intervalIntegral.integral_neg]
    rw [swap_rect_half hh a b hc]

theorem G_other (D : Data) (hh : Continuous h) (x y : ℝ) :
    G D h (x,y) = D.c + (∫ s in (0:ℝ)..x, D.a s) + ∫ t in (0:ℝ)..y, V D h (x,t) := by
  have hs : Continuous (fun s => ∫ t in (0:ℝ)..y, h (s,t)) :=
    intervalIntegral.continuous_parametric_intervalIntegral_of_continuous'
      (f:=fun s t => h (s,t)) hh _ _
  have ht : Continuous (fun t => ∫ s in (0:ℝ)..x, h (s,t)) :=
    intervalIntegral.continuous_parametric_intervalIntegral_of_continuous'
      (f:=fun t s => h (s,t)) (hh.comp continuous_swap) _ _
  simp only [G,U,V]
  rw [intervalIntegral.integral_add (D.ca.intervalIntegrable _ _) (hs.intervalIntegrable _ _),
      intervalIntegral.integral_add (D.cb.intervalIntegrable _ _) (ht.intervalIntegrable _ _),
      swap_rect hh]
  ring

theorem primitive {f : ℝ → ℝ} (hf : Continuous f) (y b : ℝ) :
    HasDerivAt (fun t => b + ∫ s in (0:ℝ)..t, f s) (f y) y :=
  (intervalIntegral.integral_hasDerivAt_right (hf.intervalIntegrable 0 y)
    (hf.stronglyMeasurableAtFilter _ _) hf.continuousAt).const_add b

theorem G_jet (D : Data) (hh : Continuous h) (z : P) :
    jet (G D h) (U D h) (V D h) h z := by
  refine ⟨primitive (onX (cU D hh) z.2) z.1 (D.c + ∫ t in (0:ℝ)..z.2, D.b t),?_,
    primitive (onY hh z.1) z.2 (D.a z.1),primitive (onX hh z.2) z.1 (D.b z.2)⟩
  simp_rw [G_other D hh]
  exact primitive (onY (cV D hh) z.1) z.2 (D.c + ∫ t in (0:ℝ)..z.1, D.a t)

theorem restrictX {z : P} (hz : z ∈ rect A B) {x : ℝ} (hx : x ∈ [[0,z.1]]) :
    (x,z.2) ∈ rect A B := by
  rw [uIcc_of_le (show 0 ≤ z.1 from hz.1.1)] at hx
  exact ⟨⟨hx.1,hz.1.2⟩,hx.2.trans hz.2.1,hz.2.2⟩

theorem restrictY {z : P} (hz : z ∈ rect A B) {y : ℝ} (hy : y ∈ [[0,z.2]]) :
    (z.1,y) ∈ rect A B := by
  rw [uIcc_of_le (show 0 ≤ z.2 from hz.1.2)] at hy
  exact ⟨⟨hz.1.1,hy.1⟩,hz.2.1,hy.2.trans hz.2.2⟩

theorem same_data (D : Data) (he : EqOn g h (rect A B)) :
    EqOn (U D g) (U D h) (rect A B) ∧ EqOn (V D g) (V D h) (rect A B) ∧
      EqOn (G D g) (G D h) (rect A B) := by
  have hu : EqOn (U D g) (U D h) (rect A B) := by
    intro z hz
    unfold U
    exact congrArg (_ + ·) (intervalIntegral.integral_congr (fun _ hy => he (restrictY hz hy)))
  refine ⟨hu,?_,?_⟩
  · intro z hz
    unfold V
    exact congrArg (_ + ·) (intervalIntegral.integral_congr (fun _ hx => he (restrictX hz hx)))
  · intro z hz
    unfold G
    exact congrArg (_ + ·) (intervalIntegral.integral_congr (fun _ hx => hu (restrictX hz hx)))

end Loom
end
end

/-! ## Recovering every solution and removing the cutoffs -/

section
noncomputable section
namespace Loom
open OMA.S_mo_429782 Set Real
open scoped Interval
variable {D : Data} {θ u v h : Surf} {A B δ M : ℝ}

theorem recover (hs : solves D A B θ u v h) :
    EqOn u (U D h) (rect A B) ∧ EqOn v (V D h) (rect A B) ∧ EqOn θ (G D h) (rect A B) := by
  obtain ⟨ht,hu,hv,hh,h0,ha,hb,hp⟩ := hs
  have rx : EqOn u (U D h) (rect A B) := by
    intro z hz
    have h1 (t) (ht : t ∈ [[0,z.2]]) : HasDerivAt (fun y => u (z.1,y)) (h (z.1,t)) t :=
      (hp _ (restrictY hz ht)).1.2.2.1
    unfold U
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt h1 ((onY hh _).intervalIntegrable _ _),
      ha z.1 ⟨hz.1.1,hz.2.1⟩]
    simp
  have ry : EqOn v (V D h) (rect A B) := by
    intro z hz
    have h1 (t) (ht : t ∈ [[0,z.1]]) : HasDerivAt (fun x => v (x,z.2)) (h (t,z.2)) t :=
      (hp _ (restrictX hz ht)).1.2.2.2
    unfold V
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt h1 ((onX hh _).intervalIntegrable _ _),
      hb z.2 ⟨hz.1.2,hz.2.2⟩]
    simp
  refine ⟨rx,ry,?_⟩
  intro z hz
  have h1 (t) (ht : t ∈ [[0,z.1]]) : HasDerivAt (fun x => θ (x,z.2)) (U D h (t,z.2)) t := by
    rw [←rx (restrictX hz ht)]
    exact (hp _ (restrictX hz ht)).1.1
  have h2 (t) (ht : t ∈ [[0,z.2]]) : HasDerivAt (fun y => θ (0,y)) (D.b t) t := by
    have hz' : (0,z.2) ∈ rect A B :=
      ⟨⟨le_rfl,hz.1.2⟩,le_trans hz.1.1 hz.2.1,hz.2.2⟩
    have hs := restrictY hz' ht
    rw [← hb t ⟨hs.1.2,hs.2.2⟩]
    exact (hp _ hs).1.2.1
  unfold G
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt h1 ((onX (cU D hh) _).intervalIntegrable _ _),
    intervalIntegral.integral_eq_sub_of_hasDerivAt h2 (D.cb.intervalIntegrable _ _),h0]
  simp

theorem trim_id {a b t : ℝ} (ht : t ∈ Icc a b) : trim a b t = t := by
  rw [trim,min_eq_right ht.2,max_eq_right ht.1]

theorem update_inside {z : P} (hz : inside D δ M h z) :
    update D δ M h z = rhs (D.p z) (D.q z) (D.r z) (G D h z) (U D h z) (V D h z) := by
  rw [update,trim_id hz.1,trim_id hz.2.1,trim_id hz.2.2]

theorem solution_fixed (hs : solves D A B θ u v h)
    (hi : ∀ z ∈ rect A B, inside D δ M h z) : fixed A B (update D δ M) h := by
  obtain ⟨rx,ry,rg⟩ := recover hs
  obtain ⟨_,_,_,hh,_,_,_,hp⟩ := hs
  refine ⟨hh,fun z hz => ?_⟩
  rw [update_inside (hi z hz),←rg hz,←rx hz,←ry hz]
  exact (hp z hz).2.2.symm

theorem from_fixed (hd : 0 < δ) (hf : fixed A B (update D δ M) h)
    (hi : ∀ z ∈ rect A B, inside D δ M h z) : solves D A B (G D h) (U D h) (V D h) h := by
  refine ⟨cG D hf.1,cU D hf.1,cV D hf.1,hf.1,by simp [G],by simp [U],by simp [V],?_⟩
  intro z hz
  have he := hi z hz
  exact ⟨G_jet D hf.1 z,⟨hd.trans_le he.1.1,he.1.2.trans_lt (sub_lt_self _ hd)⟩,
    (hf.2 hz).symm.trans (update_inside he)⟩

theorem box_bound (hs : solves D A B θ u v h) (hA : 0 < A) (hB : 0 < B) :
    ∃ δ M, δ ∈ Ioo 0 (π/2) ∧ 0 < M ∧ ∀ z ∈ rect A B, inside D δ M h z := by
  obtain ⟨rx,ry,rg⟩ := recover hs
  obtain ⟨ht,hu,hv,_,_,_,_,hp⟩ := hs
  have hc : IsCompact (rect A B) := isCompact_Icc
  have hn : (rect A B).Nonempty := ⟨(0,0),le_rfl,hA.le,hB.le⟩
  let f : Surf := fun z => min (θ z) (π-θ z)
  have hfc : Continuous f := ht.min (continuous_const.sub ht)
  obtain ⟨z,hz,hmin⟩ := hc.exists_isMinOn hn hfc.continuousOn
  obtain ⟨C,hC⟩ := hc.exists_bound_of_continuousOn hu.continuousOn
  obtain ⟨K,hK⟩ := hc.exists_bound_of_continuousOn hv.continuousOn
  have h0 : 0 < f z := lt_min (hp z hz).2.1.1 (sub_pos.mpr (hp z hz).2.1.2)
  let M := max (max C K) 1
  refine ⟨min (f z) (π/4),M,⟨lt_min h0 (by positivity),
    (min_le_right _ _).trans_lt (by linarith [pi_pos])⟩,lt_of_lt_of_le zero_lt_one (le_max_right _ _),?_⟩
  intro w hw
  have hδ := le_trans (min_le_left (f z) (π/4)) (show f z ≤ f w from hmin hw)
  have ht := le_min_iff.mp hδ
  have h1 : |u w| ≤ M := by
    rw [←Real.norm_eq_abs]
    exact (hC w hw).trans ((le_max_left C K).trans (le_max_left _ 1))
  have h2 : |v w| ≤ M := by
    rw [←Real.norm_eq_abs]
    exact (hK w hw).trans ((le_max_right C K).trans (le_max_left _ 1))
  rw [inside,←rg hw,←rx hw,←ry hw]
  exact ⟨⟨ht.1,le_sub_comm.mp ht.2⟩,abs_le.mp h1,abs_le.mp h2⟩

end Loom
end
end

/-! ## Uniform convergence of the iterates and uniqueness -/

section
open Set Filter Topology
open OMA.S_mo_429782
namespace Loom
namespace Iter
noncomputable section

lemma rectCompact (A B : ℝ) : IsCompact (rect A B) := isCompact_Icc

lemma retract {A B : ℝ} (hA : 0 < A) (hB : 0 < B) :
    ∃ ρ : P → rect A B, Continuous ρ ∧ ∀ z : rect A B, ρ z = z := by
  let r : P → P := fun z => (max 0 (min A z.1), max 0 (min B z.2))
  have hr : Continuous r := by unfold r; fun_prop
  have hm (z : P) : r z ∈ rect A B :=
    ⟨⟨le_max_left _ _, le_max_left _ _⟩,
     ⟨max_le hA.le (min_le_left _ _), max_le hB.le (min_le_left _ _)⟩⟩
  refine ⟨fun z => ⟨r z, hm z⟩, hr.subtype_mk hm, ?_⟩
  intro z
  apply Subtype.ext
  change r z.val = z.val
  unfold r
  rw [min_eq_right z.property.2.1, min_eq_right z.property.2.2,
    max_eq_right z.property.1.1, max_eq_right z.property.1.2]

lemma findFixed {A B : ℝ} (hA : 0 < A) (hB : 0 < B) (T : Surf → Surf)
    (ht : ∀ f, Continuous f → Continuous (T f)) (W : Surf) (hc : Continuous W)
    (hw : ∀ z ∈ rect A B, 1 ≤ W z) (hk : contracts A B T W) :
    ∃ h, fixed A B T h := by
  let _ : CompactSpace (rect A B) := isCompact_iff_compactSpace.mp (rectCompact A B)
  obtain ⟨ρ, hρ, hr⟩ := retract hA hB
  have hp (z : rect A B) : 0 < W z := lt_of_lt_of_le zero_lt_one (hw z z.property)
  let E (f : C(rect A B, ℝ)) : Surf := fun z => f (ρ z) * W z
  have he (f : C(rect A B, ℝ)) : Continuous (E f) := (f.continuous.comp hρ).mul hc
  have heq (f : C(rect A B, ℝ)) (z : rect A B) : E f z = f z * W z := by
    unfold E
    rw [hr]
  let S : C(rect A B, ℝ) → C(rect A B, ℝ) := fun f =>
    ⟨fun z => T (E f) z / W z, ((ht _ (he f)).comp continuous_subtype_val).div
      (hc.comp continuous_subtype_val) (fun z => (hp z).ne')⟩
  have hS : ContractingWith (1/2) S := by
    refine ⟨by norm_num, LipschitzWith.of_dist_le_mul ?_⟩
    intro f g
    have hi (z : P) (hz : z ∈ rect A B) : |E f z - E g z| ≤ dist f g * W z := by
      let t : rect A B := ⟨z, hz⟩
      change |E f t - E g t| ≤ dist f g * W t
      rw [heq, heq, ← sub_mul, abs_mul, abs_of_pos (hp t), ← Real.dist_eq]
      exact mul_le_mul_of_nonneg_right (ContinuousMap.dist_apply_le_dist t) (hp t).le
    apply (ContinuousMap.dist_le (by positivity)).mpr
    intro z
    change dist (T (E f) z / W z) (T (E g) z / W z) ≤ _
    rw [Real.dist_eq, ← sub_div, abs_div, abs_of_pos (hp z), div_le_iff₀ (hp z),
      NNReal.coe_div, NNReal.coe_one, NNReal.coe_ofNat, one_div, inv_mul_eq_div]
    exact hk _ _ (he f) (he g) _ dist_nonneg hi z z.property
  let f := ContractingWith.fixedPoint S hS
  have hf : S f = f := hS.fixedPoint_isFixedPt
  refine ⟨E f, he f, ?_⟩
  intro z hz
  let t : rect A B := ⟨z, hz⟩
  have hh : T (E f) t / W t = f t :=
    congrArg (fun g : C(rect A B, ℝ) => g t) hf
  change T (E f) t = E f t
  rw [heq]
  exact (div_eq_iff (hp t).ne').mp hh

lemma surfaceBound {A B : ℝ} (f : Surf) (hf : Continuous f) :
    ∃ K : ℝ, 0 < K ∧ ∀ z ∈ rect A B, |f z| ≤ K := by
  obtain ⟨k, hk⟩ := (rectCompact A B).bddAbove_image hf.abs.continuousOn
  exact ⟨max 1 k, lt_of_lt_of_le zero_lt_one (le_max_left _ _),
    fun z hz => le_trans (hk ⟨z, hz, rfl⟩) (le_max_right 1 k)⟩

lemma fixedLimit {A B : ℝ} {D : Data} {δ M : ℝ}
    (ht : ∀ f : Surf, Continuous f → Continuous (update D δ M f))
    {W : Surf} (hc : Continuous W) (hw : ∀ z ∈ rect A B, 1 ≤ W z)
    (hk : contracts A B (update D δ M) W)
    {h : Surf} (hf : fixed A B (update D δ M) h) : limitOn D A B δ M h := by
  obtain ⟨K, hK, hK'⟩ := surfaceBound (A := A) (B := B) h hf.1
  obtain ⟨R, hR, hR'⟩ := surfaceBound (A := A) (B := B) W hc
  let T := update D δ M
  have hn (n : ℕ) : Continuous (T^[n] (0 : Surf)) ∧
      ∀ z ∈ rect A B, |T^[n] (0 : Surf) z - h z| ≤ K * (1/2)^n * W z := by
    induction n with
    | zero =>
      refine ⟨continuous_const, ?_⟩
      intro z hz
      simp only [Function.iterate_zero_apply, Pi.zero_apply, zero_sub, abs_neg, pow_zero, mul_one]
      exact (hK' z hz).trans (le_mul_of_one_le_right hK.le (hw z hz))
    | succ n ih =>
      rw [Function.iterate_succ_apply']
      refine ⟨ht _ ih.1, ?_⟩
      intro z hz
      have hstep := hk _ _ ih.1 hf.1 _ (by positivity) ih.2 z hz
      rw [hf.2 hz] at hstep
      rw [pow_succ]
      convert hstep using 1
      ring
  refine ⟨hf.1, K * R, mul_pos hK hR, ?_⟩
  intro n z hz
  refine (hn n).2 z hz |>.trans ?_
  calc
    _ ≤ K * (1/2)^n * R :=
      mul_le_mul_of_nonneg_left ((le_abs_self _).trans (hR' z hz)) (by positivity)
    _ = _ := by ring

lemma limitUnique {A B : ℝ} {D : Data} {δ M : ℝ} {f g : Surf}
    (hf : limitOn D A B δ M f) (hg : limitOn D A B δ M g) :
    Set.EqOn f g (rect A B) := by
  intro z hz
  have ht {h : Surf} (hh : limitOn D A B δ M h) :
      Tendsto (fun n : ℕ => (update D δ M)^[n] (0 : Surf) z) atTop (𝓝 (h z)) := by
    obtain ⟨_, C, _, hC⟩ := hh
    apply tendsto_iff_dist_tendsto_zero.mpr
    simp only [Real.dist_eq]
    refine squeeze_zero (fun _ => abs_nonneg _) (fun n => hC n z hz) ?_
    simpa only [mul_zero] using
      (tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num : (0:ℝ) ≤ 1/2)
        (by norm_num)).const_mul C
  exact tendsto_nhds_unique (ht hf) (ht hg)

end
end Iter
open Iter
noncomputable section

theorem iterate_result (D : Data) (A B δ M : ℝ) (hA : 0 < A) (hB : 0 < B)
    (ht : ∀ f : Surf, Continuous f → Continuous (update D δ M f))
    (hw : ∃ W : Surf, Continuous W ∧ (∀ z ∈ rect A B, 1 ≤ W z) ∧
      contracts A B (update D δ M) W) :
    (∃ h, limitOn D A B δ M h) ∧
    (∀ h, limitOn D A B δ M h ↔ fixed A B (update D δ M) h) ∧
    (∀ f g, fixed A B (update D δ M) f → fixed A B (update D δ M) g →
      Set.EqOn f g (rect A B)) := by
  obtain ⟨W, hc, hw', hk⟩ := hw
  obtain ⟨g, hg⟩ := findFixed hA hB _ ht W hc hw' hk
  have hfix {f : Surf} (hf : fixed A B (update D δ M) f) := fixedLimit ht hc hw' hk hf
  have hlim := hfix hg
  refine ⟨⟨g, hlim⟩, ?_, fun f g hf hg => limitUnique (hfix hf) (hfix hg)⟩
  intro h
  refine ⟨fun hh => ⟨hh.1, ?_⟩, fun hf => hfix hf⟩
  have heq := limitUnique hh hlim
  have he (z : P) (hz : z ∈ rect A B) : |h z - g z| ≤ 0 * W z := by simp [heq hz]
  intro z hz
  have hstep := hk h g hh.1 hg.1 0 le_rfl he z hz
  rw [hg.2 hz, ← heq hz] at hstep
  simpa [sub_eq_zero] using hstep

end
end Loom
end

/-! ## Lipschitz estimate on the clipped nonlinearity -/

section
noncomputable section
namespace Loom.Weight
open OMA.S_mo_429782 Real Set

abbrev Triple := ℝ × ℝ × ℝ
def coeff (D : Data) (z : P) : Triple := (D.p z,D.q z,D.r z)
def jets (D : Data) (δ M : ℝ) (f : Surf) (z : P) : Triple :=
  (trim δ (π-δ) (G D f z), trim (-M) M (U D f z), trim (-M) M (V D f z))
def rangeJ (δ M : ℝ) : Set Triple := Icc (δ,-M,-M) (π-δ,M,M)
def F (w : Triple × Triple) :=
  rhs w.1.1 w.1.2.1 w.1.2.2 w.2.1 w.2.2.1 w.2.2.2

lemma clipped {a b : ℝ} (h : a ≤ b) (t : ℝ) : trim a b t ∈ Icc a b :=
  ⟨le_max_left _ _, max_le h (min_le_left _ _)⟩

lemma jets_in (D : Data) {δ M : ℝ} (hd : δ ∈ Ioo 0 (π/2)) (hm : 0 < M)
    (f : Surf) (z : P) : jets D δ M f z ∈ rangeJ δ M := by
  have ht := clipped (a := δ) (b := π-δ) (by linarith [hd.2]) (G D f z)
  have hu := clipped (a := -M) (b := M) (by linarith) (U D f z)
  have hv := clipped (a := -M) (b := M) (by linarith) (V D f z)
  exact ⟨⟨ht.1,hu.1,hv.1⟩,ht.2,hu.2,hv.2⟩

lemma trim_bound (a b : ℝ) {x y m : ℝ} (h : |x-y| ≤ m) :
    dist (trim a b x) (trim a b y) ≤ m := by
  have hm : 0 ≤ m := (abs_nonneg _).trans h
  rw [Real.dist_eq, trim, trim]
  refine (abs_max_sub_max_le_max ..).trans (max_le (by simpa using hm) ?_)
  exact (abs_min_sub_min_le_max ..).trans (max_le (by simpa using hm) h)

lemma smooth {δ M : ℝ} (hd : δ ∈ Ioo 0 (π/2)) (w : Triple × Triple)
    (hw : w.2 ∈ rangeJ δ M) : ContDiffAt ℝ 1 F w := by
  have h : sin w.2.1 ≠ 0 :=
    (Real.sin_pos_of_pos_of_lt_pi (hd.1.trans_le hw.1.1)
      (hw.2.1.trans_lt (sub_lt_self _ hd.1))).ne'
  unfold F rhs
  fun_prop (disch := first | exact h | exact pow_ne_zero _ h)

lemma lip (D : Data) (A B δ M : ℝ) (hd : δ ∈ Ioo 0 (π/2)) (hm : 0 < M) :
    ∃ K : ℝ, 1 ≤ K ∧
      ∀ (f g : Surf) (z : P), z ∈ rect A B → ∀ m : ℝ,
      |G D f z - G D g z| ≤ m → |U D f z - U D g z| ≤ m → |V D f z - V D g z| ≤ m →
      |update D δ M f z - update D δ M g z| ≤ K * m := by
  let C := (coeff D '' rect A B) ×ˢ rangeJ δ M
  have hC : IsCompact C :=
    (isCompact_Icc.image (D.cp.prodMk (D.cq.prodMk D.cr))).prod isCompact_Icc
  have hc : ContinuousOn (fderiv ℝ F) C := fun w hw =>
    ((smooth hd w hw.2).continuousAt_fderiv (by decide)).continuousWithinAt
  obtain ⟨K,hK⟩ := hC.exists_bound_of_continuousOn hc
  refine ⟨max 1 K, le_max_left _ _, ?_⟩
  intro f g z hz m hG hU hV
  let S := ({coeff D z} : Set Triple) ×ˢ rangeJ δ M
  have hS : Convex ℝ S := (convex_singleton _).prod (convex_Icc _ _)
  have hs : S ⊆ C := fun w hw => ⟨⟨z, hz, (mem_singleton_iff.mp hw.1).symm⟩, hw.2⟩
  let J (f : Surf) := (coeff D z,jets D δ M f z)
  have hJ (f : Surf) : J f ∈ S := ⟨rfl,jets_in D hd hm f z⟩
  have he := hS.norm_image_sub_le_of_norm_fderiv_le (𝕜 := ℝ) (f := F)
    (fun w hw => (smooth hd w hw.2).differentiableAt (by decide))
    (fun w hw => (hK _ (hs hw)).trans (le_max_right 1 K)) (hJ g) (hJ f)
  rw [Real.norm_eq_abs, ← dist_eq_norm_sub] at he
  refine he.trans (mul_le_mul_of_nonneg_left ?_ ((zero_le_one' ℝ).trans (le_max_left _ _)))
  have h0 := (abs_nonneg _).trans hG
  unfold J jets
  rw [Prod.dist_eq, dist_self, Prod.dist_eq, Prod.dist_eq]
  exact max_le h0 (max_le (trim_bound _ _ hG) (max_le (trim_bound _ _ hU) (trim_bound _ _ hV)))

end Loom.Weight
end
end

/-! ## The exponential weight for simultaneous contraction -/

section
noncomputable section
namespace Loom
open OMA.S_mo_429782 Real Set MeasureTheory
namespace Weight

lemma primitive {L R : ℝ} (hL : 0 < L) (hR : 0 ≤ R) (x y : ℝ) :
    (∫ t in (0:ℝ)..y, R * exp (L*(x+t))) ≤ (R/L) * exp (L*(x+y)) := by
  have hi : Continuous (fun t : ℝ => R * exp (L*(x+t))) := by fun_prop
  have hd (t : ℝ) : HasDerivAt (fun u : ℝ => (R/L) * exp (L*(x+u)))
      (R * exp (L*(x+t))) t := by
    convert! ((((hasDerivAt_id' t).const_add x).const_mul L).exp.const_mul (R/L)) using 1
    field_simp
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun t _ => hd t)
    (hi.intervalIntegrable 0 y)]
  exact sub_le_self _ (by positivity)

lemma gain {L R : ℝ} (hL : 0 < L) (hR : 0 ≤ R) (x y c : ℝ) (hy : 0 ≤ y)
    {f g : ℝ → ℝ} (hf : Continuous f) (hg : Continuous g)
    (h : ∀ t ∈ Icc 0 y, |f t - g t| ≤ R * exp (L*(x+t))) :
    |(c + ∫ t in (0:ℝ)..y, f t) - (c + ∫ t in (0:ℝ)..y, g t)| ≤
      (R/L) * exp (L*(x+y)) := by
  rw [add_sub_add_left_eq_sub, ← intervalIntegral.integral_sub
    (hf.intervalIntegrable _ _) (hg.intervalIntegrable _ _)]
  have hi : Continuous (fun t : ℝ => R * exp (L*(x+t))) := by fun_prop
  exact (intervalIntegral.abs_integral_le_integral_abs hy).trans
    ((intervalIntegral.integral_mono_on hy ((hf.sub hg).abs.intervalIntegrable _ _)
      (hi.intervalIntegrable _ _) h).trans (primitive hL hR x y))

def W (L : ℝ) (z : P) := exp (L*(z.1+z.2))

lemma gain_x {L R A B : ℝ} (hL : 0 < L) (hR : 0 ≤ R) {f g : Surf}
    (hf : Continuous f) (hg : Continuous g) (h : ∀ z ∈ rect A B, |f z - g z| ≤ R * W L z)
    {z : P} (hz : z ∈ rect A B) (c : ℝ) :
    |(c + ∫ t in (0:ℝ)..z.1, f (t,z.2)) - (c + ∫ t in (0:ℝ)..z.1, g (t,z.2))| ≤
      (R/L) * W L z := by
  rw [W, add_comm z.1 z.2]
  refine gain hL hR z.2 z.1 c hz.1.1 (hf.comp (continuous_id.prodMk continuous_const))
    (hg.comp (continuous_id.prodMk continuous_const)) ?_
  intro t ht
  rw [add_comm z.2 t]
  exact h (t,z.2) ⟨⟨ht.1,hz.1.2⟩,ht.2.trans hz.2.1,hz.2.2⟩

lemma gain_U (D : Data) {L R A B : ℝ} (hL : 0 < L) (hR : 0 ≤ R) {f g : Surf}
    (hf : Continuous f) (hg : Continuous g) (h : ∀ z ∈ rect A B, |f z - g z| ≤ R * W L z)
    {z : P} (hz : z ∈ rect A B) :
    |U D f z - U D g z| ≤ (R/L) * W L z := by
  unfold U W
  refine gain hL hR z.1 z.2 (D.a z.1) hz.1.2 (hf.comp (continuous_const.prodMk continuous_id))
    (hg.comp (continuous_const.prodMk continuous_id)) ?_
  exact fun t ht => h (z.1,t) ⟨⟨hz.1.1,ht.1⟩,hz.2.1,ht.2.trans hz.2.2⟩

end Weight

open Weight in
theorem weight (D : Data) (A B δ M : ℝ) (_hA : 0<A) (_hB : 0<B)
    (hd : δ ∈ Set.Ioo 0 (Real.pi/2)) (hm : 0<M) :
    ∃ W : Surf, Continuous W ∧ (∀ z ∈ rect A B, 1 ≤ W z) ∧ contracts A B (update D δ M) W := by
  obtain ⟨K,hK,hLip⟩ := lip D A B δ M hd hm
  let L := 2*K
  have hL : 0 < L := by dsimp [L]; linarith
  have hK' : 0 < K := by linarith
  refine ⟨W L, continuous_exp.comp (continuous_const.mul (continuous_fst.add continuous_snd)),
    (fun z hz => Real.one_le_exp (mul_nonneg hL.le (add_nonneg hz.1.1 hz.1.2))), ?_⟩
  intro f g hf hg R hR h z hz
  have hu : ∀ y ∈ rect A B, |U D f y - U D g y| ≤ R * W L y := by
    intro y hy
    refine (gain_U D hL hR hf hg h hy).trans (mul_le_mul_of_nonneg_right ?_ (exp_pos _).le)
    exact div_le_self hR (by dsimp [L]; linarith)
  have e : K * (R/L * W L z) = (R/2) * W L z := by
    unfold L
    field_simp
  rw [← e]
  exact hLip f g z hz _ (gain_x hL hR (cU D hf) (cU D hg) hu hz
    (D.c + ∫ t in (0:ℝ)..z.2, D.b t)) (gain_U D hL hR hf hg h hz)
    (gain_x hL hR hf hg h hz (D.b z.2))

end Loom
end
end

/-! ## A nonconstant exact solution on the disk -/

section
noncomputable section
namespace Loom
open OMA.S_mo_429782 Real Set
namespace Pole

def shift (x : ℝ) := x-2
def R (x y : ℝ) := shift x ^ 2 + shift y ^ 2
def p (x y : ℝ) := -2 * shift x / R x y
def mixed (x y : ℝ) := 4 * shift x * shift y / R x y ^ 2
def pure (x y : ℝ) := 2 * (shift x ^ 2 - shift y ^ 2) / R x y ^ 2

/-- Prescribe the cosine, with a small coefficient so no angle degenerates. -/
def C (x y : ℝ) := R x y ^ 2 / (400 * shift x ^ 2 * shift y ^ 2)
def angle (x y : ℝ) := arccos (C x y)
def slope (x y : ℝ) := -2 * p x y - 2 / shift x
def first (x y : ℝ) := -C x y * slope x y / sin (angle x y)
def second (x y : ℝ) :=
  rhs (p x y) (p y x) (mixed x y) (angle x y) (first x y) (first y x)

variable {x y : ℝ}

theorem R_swap (x y : ℝ) : R x y = R y x := add_comm _ _
theorem C_swap (x y : ℝ) : C x y = C y x := by
  unfold C
  rw [R_swap x y,mul_right_comm (400:ℝ)]
theorem A_swap (x y : ℝ) : angle x y = angle y x := congrArg arccos (C_swap x y)
theorem m_swap (x y : ℝ) : mixed x y = mixed y x := by
  unfold mixed
  rw [R_swap x y,mul_right_comm (4:ℝ)]
theorem pure_swap (x y : ℝ) : pure y x = -pure x y := by
  unfold pure
  rw [R_swap y x]
  ring
theorem second_swap (x y : ℝ) : second y x = second x y := by
  unfold second rhs
  rw [m_swap y x,A_swap y x]
  ring

theorem posR (hx : shift x ≠ 0) (y : ℝ) : 0 < R x y :=
  add_pos_of_pos_of_nonneg (sq_pos_of_ne_zero hx) (sq_nonneg _)

theorem bounds (hx : x ^ 2 < 1) : shift x ≠ 0 ∧ 1 ≤ shift x ^ 2 ∧ shift x ^ 2 ≤ 9 := by
  unfold shift
  have h : -1 < x ∧ x < 1 := by constructor <;> nlinarith
  refine ⟨by linarith,by nlinarith [h.2], by nlinarith [h.1]⟩

theorem C_bound (hx : x ^ 2 < 1) (hy : y ^ 2 < 1) : C x y ∈ Ioo (-1:ℝ) 1 := by
  obtain ⟨hx0,hx1,hx2⟩ := bounds hx
  obtain ⟨hy0,hy1,hy2⟩ := bounds hy
  have hr : R x y ≤ 18 := by unfold R; linarith
  have hh := posR hx0 y
  unfold C
  refine ⟨by have : 0 < R x y ^ 2 / (400 * shift x ^ 2 * shift y ^ 2) := by positivity
             linarith, ?_⟩
  rw [div_lt_iff₀ (by positivity)]
  linarith [pow_le_pow_left₀ hh.le hr 2,mul_le_mul hx1 hy1 zero_le_one (sq_nonneg _)]

theorem angle_bound (hx : x ^ 2 < 1) (hy : y ^ 2 < 1) : angle x y ∈ Ioo (0:ℝ) π :=
  ⟨arccos_pos.mpr (C_bound hx hy).2, arccos_lt_pi.mpr (C_bound hx hy).1⟩

theorem ds (x : ℝ) : HasDerivAt shift 1 x := (hasDerivAt_id' x).sub_const 2

theorem dR (x y : ℝ) : HasDerivAt (fun t => R t y) (2*shift x) x := by
  apply (((ds x).fun_pow 2).add_const (shift y ^ 2)).congr_deriv
  norm_num

theorem dR' (x y : ℝ) : HasDerivAt (fun t => R x t) (2*shift y) y := by
  simp_rw [R_swap x]
  exact dR y x

theorem dM (hx : shift x ≠ 0) (y : ℝ) :
    HasDerivAt (fun t => mobius (t,y)) (p x y) x := by
  have hh := posR hx y
  apply ((((dR x y).div_const 8).log (by dsimp; positivity)).neg).congr_deriv
  unfold p
  field_simp

theorem dP (hx : shift x ≠ 0) (y : ℝ) :
    HasDerivAt (fun t => p t y) (pure x y) x := by
  have hh := posR hx y
  apply (((ds x).const_mul (-2)).fun_div (dR x y) hh.ne').congr_deriv
  unfold pure
  field_simp
  unfold R
  ring

theorem dP' (hx : shift x ≠ 0) (y : ℝ) :
    HasDerivAt (fun t => p x t) (mixed x y) y := by
  have hh := posR hx y
  apply ((hasDerivAt_const y (-2 * shift x)).fun_div (dR' x y) hh.ne').congr_deriv
  unfold mixed
  ring

theorem dSlope (hx : shift x ≠ 0) (y : ℝ) :
    HasDerivAt (fun t => slope x t) (-2 * mixed x y) y :=
  ((dP' hx y).const_mul (-2)).sub_const (2 / shift x)

theorem dC (hx : shift x ≠ 0) (hy : shift y ≠ 0) :
    HasDerivAt (fun t => C t y) (C x y * slope x y) x := by
  have hh := posR hx y
  apply (((dR x y).fun_pow 2).fun_div
    ((((ds x).fun_pow 2).const_mul 400).mul_const (shift y ^ 2)) (by dsimp; positivity)).congr_deriv
  unfold C slope p
  push_cast
  norm_num
  field_simp

theorem dA (hx : x ^ 2 < 1) (hy : y ^ 2 < 1) :
    HasDerivAt (fun t => angle t y) (first x y) x := by
  have ha := C_bound hx hy
  apply ((hasDerivAt_arccos ha.1.ne' ha.2.ne).comp x (dC (bounds hx).1 (bounds hy).1)).congr_deriv
  unfold first angle
  rw [sin_arccos]
  ring

theorem slope_rel (hx : shift x ≠ 0) (hy : shift y ≠ 0) :
    slope x y * p x y + slope y x * p y x = 0 ∧
    slope x y * slope y x + slope x y * p y x + slope y x * p x y = 0 := by
  have hh := posR hx y
  unfold slope p
  rw [R_swap y x]
  constructor <;> field_simp <;> unfold R <;> ring

theorem cancel {c w a b p q r : ℝ} (hw : w ≠ 0) (hu : w^2+c^2=1)
    (h1 : a*p+b*q=0) (h2 : a*b+a*q+b*p=0) :
    ((-(c*b)*a + -c*(-2*r))*w - (-c*a)*(c*(-c*b/w))) / w^2 =
      2*c*r/w - ((q-c*p)*(-c*a/w) + (p-c*q)*(-c*b/w))/w^2 := by
  field_simp
  linear_combination -c*a*b*hu + c^2*h1 - c*h2

theorem dA' (hx : x ^ 2 < 1) (hy : y ^ 2 < 1) :
    HasDerivAt (fun t => angle x t) (first y x) y := by
  rw [show (fun t => angle x t) = (fun t => angle t x) from funext (A_swap x)]
  exact dA hy hx

theorem dC' (hx : shift x ≠ 0) (hy : shift y ≠ 0) :
    HasDerivAt (fun t => C x t) (C x y * slope y x) y := by
  rw [show (fun t => C x t) = (fun t => C t x) from funext (C_swap x), C_swap x y]
  exact dC hy hx

theorem dFirst (hx : x ^ 2 < 1) (hy : y ^ 2 < 1) :
    HasDerivAt (fun t => first x t) (second x y) y := by
  have hx0 := (bounds hx).1
  have hy0 := (bounds hy).1
  have hh := angle_bound hx hy
  have hs := sin_pos_of_pos_of_lt_pi hh.1 hh.2
  have hc : cos (angle x y) = C x y := cos_arccos (C_bound hx hy).1.le (C_bound hx hy).2.le
  have hu := sin_sq_add_cos_sq (angle x y)
  rw [hc] at hu
  apply ((((dC' hx0 hy0).neg.fun_mul (dSlope hx0 y)).fun_div
    (dA' hx hy).sin hs.ne')).congr_deriv
  unfold second rhs first
  simp only [Pi.neg_apply, C_swap y x, A_swap y x, hc]
  obtain ⟨h1,h2⟩ := slope_rel hx0 hy0
  exact cancel hs.ne' hu h1 h2

theorem not_constant : angle 0 0 ≠ angle (1/2) 0 := by
  intro he
  have hk := arccos_injOn (show C 0 0 ∈ Icc (-1:ℝ) 1 by norm_num [C,R,shift])
    (show C (1/2) 0 ∈ Icc (-1:ℝ) 1 by norm_num [C,R,shift]) he
  norm_num [C,R,shift] at hk

end Pole

open Pole in
theorem mobius_angle : exampleAngle := by
  refine ⟨fun z => p z.1 z.2, fun z => p z.2 z.1, fun z => mixed z.1 z.2,
    fun z => angle z.1 z.2, fun z => first z.1 z.2, fun z => first z.2 z.1,
    fun z => second z.1 z.2, not_constant, ?_⟩
  rintro ⟨x,y⟩ h
  change x^2+y^2 < 1 at h
  have hx : x^2 < 1 := by linarith [sq_nonneg y]
  have hy : y^2 < 1 := by linarith [sq_nonneg x]
  have hx0 := (bounds hx).1
  have hy0 := (bounds hy).1
  have hm : HasDerivAt (fun t => mobius (x,t)) (p y x) y := by
    rw [show (fun t => mobius (x,t)) = (fun t => mobius (t,x)) by
      funext t; unfold mobius; rw [add_comm]]
    exact dM hy0 x
  refine ⟨⟨dM hx0 y,hm,dP' hx0 y,?_⟩, ⟨pure x y,dP hx0 y,?_⟩,
    ⟨dA hx hy,dA' hx hy,dFirst hx hy,?_⟩, angle_bound hx hy, rfl⟩
  · simpa only [m_swap y x] using dP' hy0 x
  · simpa only [pure_swap x y] using dP hy0 x
  · simpa only [second_swap x y] using dFirst hy hx

end Loom
end
end

/-! ## Local existence and classification on rectangles -/

section
noncomputable section
namespace Loom
open OMA.S_mo_429782 Set Real Filter Topology

variable {D : Data} {θ u v h : Surf} {A B δ M : ℝ}

theorem its (D : Data) (hA : 0 < A) (hB : 0 < B)
    (hd : δ ∈ Ioo 0 (π/2)) (hm : 0 < M) :
    (∃ h, limitOn D A B δ M h) ∧
    (∀ h, limitOn D A B δ M h ↔ fixed A B (update D δ M) h) ∧
    (∀ f g, fixed A B (update D δ M) f → fixed A B (update D δ M) g →
      EqOn f g (rect A B)) :=
  iterate_result D A B δ M hA hB (cT D M hd) (weight D A B δ M hA hB hd hm)

theorem larger {d m : ℝ} (hd : d ≤ δ) (hm : M ≤ m) {z : P}
    (hz : inside D δ M h z) : inside D d m h z :=
  ⟨⟨hd.trans hz.1.1,hz.1.2.trans (sub_le_sub_left hd _)⟩,
    ⟨(neg_le_neg hm).trans hz.2.1.1,hz.2.1.2.trans hm⟩,
    ⟨(neg_le_neg hm).trans hz.2.2.1,hz.2.2.2.trans hm⟩⟩

theorem unique_angle {θ' u' v' h' : Surf} (hA : 0 < A) (hB : 0 < B)
    (hs : solves D A B θ u v h) (ht : solves D A B θ' u' v' h') :
    EqOn θ θ' (rect A B) := by
  obtain ⟨d,m,hd,hm,hi⟩ := box_bound hs hA hB
  obtain ⟨e,n,he,hn,hj⟩ := box_bound ht hA hB
  have hd' : min d e ∈ Ioo 0 (π/2) :=
    ⟨lt_min hd.1 he.1,(min_le_left d e).trans_lt hd.2⟩
  have hm' : 0 < max m n := hm.trans_le (le_max_left _ _)
  have eq := (its D hA hB hd' hm').2.2 h h'
    (solution_fixed hs fun z hz => larger (min_le_left _ _) (le_max_left _ _) (hi z hz))
    (solution_fixed ht fun z hz => larger (min_le_right _ _) (le_max_right _ _) (hj z hz))
  exact (recover hs).2.2.trans (((same_data D eq).2.2).trans (recover ht).2.2.symm)

theorem small (D : Data) (hc : D.c ∈ Ioo 0 π) :
    ∃ l : ℝ, 0 < l ∧ ∃ θ u v h, solves D l l θ u v h := by
  let d := min D.c (π - D.c) / 2
  let m := max |D.a 0| |D.b 0| + 1
  have hd0 : 0 < min D.c (π-D.c) := lt_min hc.1 (sub_pos.mpr hc.2)
  have hd : d ∈ Ioo 0 (π/2) :=
    ⟨half_pos hd0,div_lt_div_of_pos_right ((min_le_left _ _).trans_lt hc.2) (by norm_num)⟩
  have hm0 : |D.a 0| < m := (le_max_left _ _).trans_lt (lt_add_one _)
  have hm1 : |D.b 0| < m := (le_max_right _ _).trans_lt (lt_add_one _)
  have it := its D zero_lt_one zero_lt_one hd ((abs_nonneg _).trans_lt hm0)
  obtain ⟨h,hl⟩ := it.1
  have hf := (it.2.1 h).mp hl
  have hg : G D h (0,0) ∈ Ioo d (π-d) := by
    simp only [G,intervalIntegral.integral_same,add_zero,mem_Ioo]
    dsimp [d]
    constructor <;> linarith [min_le_left D.c (π-D.c),min_le_right D.c (π-D.c)]
  have hu : U D h (0,0) ∈ Ioo (-m) m := by simpa [U] using abs_lt.mp hm0
  have hv : V D h (0,0) ∈ Ioo (-m) m := by simpa [V] using abs_lt.mp hm1
  have he : ∀ᶠ z in 𝓝 ((0,0) : P), inside D d m h z := by
    filter_upwards [(cG D hf.1).continuousAt.eventually (isOpen_Ioo.mem_nhds hg),
      (cU D hf.1).continuousAt.eventually (isOpen_Ioo.mem_nhds hu),
      (cV D hf.1).continuousAt.eventually (isOpen_Ioo.mem_nhds hv)] with z hz hu' hv'
    exact ⟨Ioo_subset_Icc_self hz,Ioo_subset_Icc_self hu',Ioo_subset_Icc_self hv'⟩
  obtain ⟨r,hr,hr'⟩ := Metric.mem_nhds_iff.mp he
  let l := min 1 (r/2)
  have hl1 : l ≤ 1 := min_le_left _ _
  have hlr : l < r := (min_le_right _ _).trans_lt (half_lt_self hr)
  have hs : rect l l ⊆ rect 1 1 := Icc_subset_Icc le_rfl ⟨hl1,hl1⟩
  refine ⟨l,lt_min zero_lt_one (half_pos hr),G D h,U D h,V D h,h,from_fixed hd.1
    (M:=m) ⟨hf.1,hf.2.mono hs⟩ ?_⟩
  intro z hz
  apply hr'
  rw [Metric.mem_ball, Prod.dist_eq,Real.dist_eq,Real.dist_eq]
  change max |z.1 - 0| |z.2 - 0| < r
  rw [sub_zero,sub_zero,abs_of_nonneg hz.1.1,abs_of_nonneg hz.1.2]
  exact (max_le hz.2.1 hz.2.2).trans_lt hlr
end Loom
end

open Loom OMA.S_mo_429782
theorem OMA.solution : type_of% @OMA.S_mo_429782.main := by
  refine ⟨?_,mobius_angle⟩
  intro D hc
  refine ⟨small D hc,?_⟩
  intro A B hA hB
  refine ⟨fun _ _ hd hm => (its D hA hB hd hm).1,
    fun _ _ _ _ _ _ _ _ => unique_angle hA hB,?_,?_⟩
  · rintro θ ⟨u,v,h,hs⟩
    obtain ⟨d,m,hd,hm,hi⟩ := box_bound hs hA hB
    exact ⟨d,m,h,hd,hm,((its D hA hB hd hm).2.1 h).mpr (solution_fixed hs hi),hi,(recover hs).2.2⟩
  · intro d m h hd hm hl hi
    exact from_fixed hd.1 (((its D hA hB hd hm).2.1 h).mp hl) hi
end
