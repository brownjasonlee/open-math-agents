import OMAStatements.S_mo_485404

-- Credit: @yuka30240

/-!
# Sharp derivative envelope for the integer Bessel functions

The complex reduction, up to the first namespace end, is adapted from
https://github.com/lefttosolve2/open-math-agents/pull/188871
(reductions/mo-485404.R1.lean at 1728109170be49023468f95d6d39f22c1adc9c71,
Apache-2.0). Its two boundary inequalities are proved below in this file.

The real normalization uses Gaussian averaging of the squared pair J₀,J₁,
a Vandermonde convolution and elementary trigonometric moments. A monotone
quadratic energy and the equation at an interior maximum give the sharp
real boundary estimate even through the turning region. The imaginary
estimate uses Wallis and Cauchy-Schwarz, retaining a strict saving at zero.
-/

namespace OMA.Bessel485404

open OMA.S_mo_485404

private noncomputable def term (m k : ℕ) (z : ℂ) : ℂ :=
  (-1:ℂ)^k * (z/2)^(2*k+m) / ((k.factorial:ℂ)*(k+m).factorial)
private noncomputable def maj (m : ℕ) (R : ℝ) (k : ℕ) : ℝ :=
  R^(2*k+m) / k.factorial

private theorem summMaj (m : ℕ) (R : ℝ) : Summable (maj m R) := by
  unfold maj
  simpa [pow_add, pow_mul, div_mul_eq_mul_div] using
    (Real.summable_pow_div_factorial (R^2)).mul_right (R^m)

private theorem termBound (m k : ℕ) {z : ℂ} {R : ℝ} (hz : ‖z‖ ≤ R) :
    ‖term m k z‖ ≤ maj m R k := by
  have hd : 1 ≤ ((k+m).factorial : ℝ) := by exact_mod_cast Nat.factorial_pos (k+m)
  have hR : ‖z‖/2 ≤ R := by linarith [norm_nonneg z]
  have hR₀ : 0 ≤ R := (norm_nonneg z).trans hz
  simp only [term, maj, norm_div, norm_mul, norm_pow, norm_neg, norm_one, one_pow, one_mul,
    Complex.norm_ofNat, Complex.norm_natCast]
  exact div_le_div₀ (by positivity) (pow_le_pow_left₀ (by positivity) hR _) (by positivity)
    (le_mul_of_one_le_right (by positivity) hd)

private theorem summTerm (m : ℕ) (z : ℂ) : Summable (fun k => term m k z) :=
  Summable.of_norm_bounded (summMaj m ‖z‖) (fun k => termBound m k le_rfl)

private theorem rawDeriv (m k : ℕ) (z : ℂ) : HasDerivAt (term m k)
    ((-1:ℂ)^k * ((2*k+m : ℕ):ℂ) * (z/2)^(2*k+m-1) * (1/2) /
      ((k.factorial:ℂ)*(k+m).factorial)) z := by
  have h := (((((hasDerivAt_id z).div_const (2:ℂ)).pow (2*k+m)).const_mul ((-1:ℂ)^k)).div_const
    ((k.factorial:ℂ)*(k+m).factorial))
  convert h using 1 <;> try rfl
  simp only [id_eq]; ring

private theorem dTermZero (k : ℕ) (z : ℂ) : HasDerivAt (term 0 (k+1)) (-term 1 k z) z := by
  convert rawDeriv 0 (k+1) z using 1
  simp only [term, Nat.add_zero]
  rw [show 2*(k+1)-1=2*k+1 by omega]
  field_simp [Nat.factorial_ne_zero]
  simp [Nat.factorial_succ, pow_succ]; ring

private theorem dTermStart (m : ℕ) (z : ℂ) : HasDerivAt (term (m+1) 0)
    ((1/2:ℂ)*term m 0 z) z := by
  convert rawDeriv (m+1) 0 z using 1
  simp [term, Nat.factorial_succ]; field_simp

private theorem dTermNext (m k : ℕ) (z : ℂ) : HasDerivAt (term (m+1) (k+1))
    ((1/2:ℂ)*(term m (k+1) z - term (m+2) k z)) z := by
  convert rawDeriv (m+1) (k+1) z using 1
  simp only [term]
  rw [show 2*(k+1)+(m+1)-1=2*k+m+2 by omega,
    show 2*(k+1)+m=2*k+m+2 by omega, show 2*k+(m+2)=2*k+m+2 by omega,
    show k+1+m=k+m+1 by omega, show k+1+(m+1)=k+m+2 by omega,
    show k+(m+2)=k+m+2 by omega]
  field_simp [Nat.factorial_ne_zero]
  simp [Nat.factorial_succ, pow_succ]; ring

private theorem splitTerm (m : ℕ) : besselJNat m = fun z =>
    term m 0 z + ∑' k, term m (k+1) z :=
  funext fun z => (summTerm m z).tsum_eq_zero_add

private theorem deriveTail (m : ℕ) (z : ℂ) (D : ℕ → ℂ → ℂ)
    (hd : ∀ k y, HasDerivAt (term m (k+1)) (D k y) y)
    (u : ℕ → ℝ) (hu : Summable u) (hb : ∀ k y, ‖y‖ ≤ ‖z‖+1 → ‖D k y‖ ≤ u k) :
    HasDerivAt (fun y => ∑' k, term m (k+1) y) (∑' k, D k z) z := by
  have hz : z ∈ Metric.ball (0:ℂ) (‖z‖+1) := by simp
  apply hasDerivAt_tsum_of_isPreconnected (y₀ := z) hu Metric.isOpen_ball
    (convex_ball (0:ℂ) (‖z‖+1)).isPreconnected (fun k y _ => hd k y) _ hz
    ((summable_nat_add_iff 1).2 (summTerm m z)) hz
  intro k y hy
  exact hb k y (le_of_lt (by simpa [Metric.mem_ball] using hy))

private theorem derivZero (z : ℂ) : HasDerivAt (besselJNat 0) (-besselJNat 1 z) z := by
  have ht := deriveTail 0 z (fun k y => -term 1 k y) dTermZero
    (maj 1 (‖z‖+1)) (summMaj _ _) (fun k y hy => by simpa using termBound 1 k hy)
  have hs : HasDerivAt (term 0 0) 0 z := by
    unfold term; simpa using hasDerivAt_const z (1:ℂ)
  rw [splitTerm]
  apply (hs.add ht).congr_deriv
  simp [besselJNat, term, tsum_neg]

private theorem derivNext (m : ℕ) (z : ℂ) : HasDerivAt (besselJNat (m+1))
    ((1/2:ℂ) * (besselJNat m z - besselJNat (m+2) z)) z := by
  let R := ‖z‖+1
  have u := ((summable_nat_add_iff 1).2 (summMaj m R)).add (summMaj (m+2) R)
  have ht := deriveTail (m+1) z (fun k y => (1/2:ℂ)*(term m (k+1) y - term (m+2) k y))
    (dTermNext m) _ u (fun k y hy => by
      rw [norm_mul]; norm_num
      have h₁ := termBound m (k+1) hy
      have h₂ := termBound (m+2) k hy
      change _ ≤ maj m R (k+1) + maj (m+2) R k
      dsimp [R]
      linarith [norm_sub_le (term m (k+1) y) (term (m+2) k y), norm_nonneg (term m (k+1) y),
        norm_nonneg (term (m+2) k y)])
  rw [splitTerm (m+1)]
  apply ((dTermStart m z).add ht).congr_deriv
  rw [tsum_mul_left, ((summable_nat_add_iff 1).2 (summTerm m z)).tsum_sub (summTerm (m+2) z)]
  rw [congrFun (splitTerm m) z]
  change (1 / 2 : ℂ) * term m 0 z + (1 / 2) * (_ - besselJNat (m+2) z) = _
  ring

private theorem witnessValue : (83/144 : ℝ) ≤ ‖besselJNat 1 2‖ := by
  let a (k : ℕ) : ℝ := 1 / ((k.factorial:ℝ)*(k+1).factorial)
  have ha : Antitone a := by
    intro i j hij
    dsimp [a]; gcongr
  have hs : Summable a := by
    apply Summable.of_norm_bounded (Real.summable_pow_div_factorial 1)
    intro k
    simp only [a, one_pow, Real.norm_eq_abs, abs_of_nonneg (by positivity : 0 ≤ 1 / ((k.factorial:ℝ)*(k+1).factorial))]
    gcongr
    exact le_mul_of_one_le_right (by positivity) (by exact_mod_cast Nat.factorial_pos (k+1))
  have h := ha.alternating_series_le_tendsto hs.tendsto_alternating_series_tsum 2
  have hl : (83/144:ℝ) ≤ ∑' k, (-1:ℝ)^k*a k := by
    refine le_trans ?_ h
    norm_num [Finset.sum_range_succ, a, Nat.factorial]
  have eq : besselJNat 1 2 = (((∑' k, (-1:ℝ)^k*a k):ℝ):ℂ) := by
    rw [Complex.ofReal_tsum]; unfold besselJNat; congr 1; funext k; simp [a, div_eq_mul_inv]
  rw [eq, Complex.norm_real, Real.norm_eq_abs]
  exact hl.trans (le_abs_self _)


private theorem step (f g : ℂ → ℂ) (d : ℕ) (z : ℂ)
    (hf : Differentiable ℂ f) (hg : Differentiable ℂ g) :
    iteratedDeriv d (fun w => (1/2:ℂ) * (f w - g w)) z =
      (1/2:ℂ) * (iteratedDeriv d f z - iteratedDeriv d g z) := by
  rw [iteratedDeriv_const_mul_field, iteratedDeriv_fun_sub
    (hf.contDiff.contDiffAt) (hg.contDiff.contDiffAt)]

/-- The first-derivative envelope at positive orders. -/
private def BaseH1 : Prop := ∀ n : ℕ, ∀ z : ℂ, z ≠ 0 →
  ‖deriv (besselJNat (n+1)) z‖ ≤ envelope z

/-- The one second derivative not obtained from two positive first-derivative orders. -/
private def BaseH2 : Prop := ∀ z : ℂ, z ≠ 0 → ‖iteratedDeriv 2 (besselJNat 1) z‖ ≤ envelope z


private theorem fromSeeds : BaseH1 → BaseH2 → type_of% @OMA.S_mo_485404.main := by
  intro first second
  have rzero := derivZero
  have rsucc := derivNext
  have lower := witnessValue
  have diff (n : ℕ) : Differentiable ℂ (besselJNat n) := by
    cases n with
    | zero => exact fun z => (rzero z).differentiableAt
    | succ n => exact fun z => (rsucc n z).differentiableAt
  have rz : deriv (besselJNat 0) = fun z => -besselJNat 1 z := funext fun z => (rzero z).deriv
  have rs (n : ℕ) : deriv (besselJNat (n+1)) = fun z =>
      (1/2:ℂ) * (besselJNat n z - besselJNat (n+2) z) := funext fun z => (rsucc n z).deriv
  have avg {a b : ℂ} {e : ℝ} (ha : ‖a‖ ≤ e) (hb : ‖b‖ ≤ e) :
      ‖(1/2:ℂ)*(a-b)‖ ≤ e := by
    rw [norm_mul]; norm_num
    linarith [norm_sub_le a b]
  have zero_step (d : ℕ) (z : ℂ) : ‖iteratedDeriv (d+1) (besselJNat 0) z‖ =
      ‖iteratedDeriv d (besselJNat 1) z‖ := by simp [iteratedDeriv_succ', rz]
  have next_step (n d : ℕ) (z : ℂ) (h₁ : ‖iteratedDeriv d (besselJNat n) z‖ ≤ envelope z)
      (h₂ : ‖iteratedDeriv d (besselJNat (n+2)) z‖ ≤ envelope z) :
      ‖iteratedDeriv (d+1) (besselJNat (n+1)) z‖ ≤ envelope z := by
    rw [iteratedDeriv_succ', rs, step _ _ _ _ (diff _) (diff _)]
    exact avg h₁ h₂
  have first' (n : ℕ) (z : ℂ) (hz : z ≠ 0) :
      ‖iteratedDeriv 1 (besselJNat (n+1)) z‖ ≤ envelope z := by simpa using first n z hz
  have higher (d n : ℕ) (z : ℂ) (hz : z ≠ 0) :
      ‖iteratedDeriv (d+2) (besselJNat n) z‖ ≤ envelope z := by
    induction d generalizing n with
    | zero =>
      cases n with
      | zero => rw [show 0+2=1+1 by rfl, zero_step]; exact first' 0 z hz
      | succ n =>
        cases n with
        | zero => exact second z hz
        | succ n => exact next_step (n+1) 1 z (first' n z hz) (first' (n+2) z hz)
    | succ d ih =>
      cases n with
      | zero => rw [show d+1+2=d+2+1 by omega, zero_step]; exact ih 1
      | succ n => exact next_step n (d+2) z (ih n) (ih (n+2))
  have parity (n : ℤ) (d : ℕ) (z : ℂ) :
      ‖iteratedDeriv d (besselJ n) z‖ = ‖iteratedDeriv d (besselJNat n.natAbs) z‖ := by
    unfold besselJ; rw [iteratedDeriv_const_mul_field, norm_mul]; split <;> simp
  constructor
  · intro n d hd hn z hz
    rw [parity]
    cases d with
    | zero => omega
    | succ d =>
      cases d with
      | zero =>
        have : n.natAbs ≠ 0 := by simpa using hn.resolve_right (by simp)
        obtain ⟨m,hm⟩ := Nat.exists_eq_succ_of_ne_zero this
        rw [hm]; exact first' m z hz
      | succ d => exact higher d n.natAbs z hz
  · refine ⟨2, by norm_num, ?_⟩
    rw [parity]; simp only [Int.natAbs_zero, iteratedDeriv_one, rz, norm_neg]
    refine lt_of_lt_of_le ?_ lower
    simp only [envelope, Complex.norm_ofNat, Complex.im_ofNat, Real.cosh_zero, mul_one]
    apply (Real.sqrt_lt' (by norm_num)).2
    apply (div_lt_iff₀ (by positivity)).2
    linarith [Real.pi_gt_d2]


open Set Filter Topology Complex
open scoped ComplexConjugate

private def Exterior (z : ℂ) : Prop := 0 ≤ z.re ∧ 0 ≤ z.im ∧ 1 ≤ ‖z‖
private def Edge (z : ℂ) : Prop := z.re = 0 ∨ z.im = 0 ∨ ‖z‖ = 1

private theorem maxTrunc {f : ℂ → ℂ} (hf : Differentiable ℂ f) (R : ℝ)
    (hb : ∀ z, Exterior z → Edge z ∨ ‖z‖ = R → ‖f z‖ ≤ 1)
    (z : ℂ) (hz : Exterior z) (hR : ‖z‖ ≤ R) : ‖f z‖ ≤ 1 := by
  let D : Set ℂ := {z | 0 ≤ z.re ∧ 0 ≤ z.im ∧ 1 ≤ ‖z‖ ∧ ‖z‖ ≤ R}
  let U : Set ℂ := {z | 0 < z.re ∧ 0 < z.im ∧ 1 < ‖z‖ ∧ ‖z‖ < R}
  have hD : IsClosed D := (isClosed_le continuous_const continuous_re).inter <|
    (isClosed_le continuous_const continuous_im).inter <|
    (isClosed_le continuous_const continuous_norm).inter (isClosed_le continuous_norm continuous_const)
  have hU : IsOpen U := (isOpen_lt continuous_const continuous_re).inter <|
    (isOpen_lt continuous_const continuous_im).inter <|
    (isOpen_lt continuous_const continuous_norm).inter (isOpen_lt continuous_norm continuous_const)
  have incl : U ⊆ D := fun _ h => ⟨h.1.le,h.2.1.le,h.2.2.1.le,h.2.2.2.le⟩
  apply Complex.norm_le_of_forall_mem_frontier_norm_le (U := D)
    (Metric.isBounded_closedBall (x := (0:ℂ)) (r := R) |>.subset (fun w hw => by
      simpa [Metric.mem_closedBall] using hw.2.2.2)) hf.diffContOnCl _ (subset_closure ⟨hz.1,hz.2.1,hz.2.2,hR⟩)
  intro w hw
  obtain ⟨h₁,h₂,h₃,h₄⟩ := hD.closure_eq ▸ frontier_subset_closure hw
  apply hb w ⟨h₁,h₂,h₃⟩
  by_contra! h
  apply hw.2
  apply interior_maximal incl hU
  exact ⟨lt_of_le_of_ne h₁ (Ne.symm (fun a => h.1 (Or.inl a))),
    lt_of_le_of_ne h₂ (Ne.symm (fun a => h.1 (Or.inr (Or.inl a)))),
    lt_of_le_of_ne h₃ (Ne.symm (fun a => h.1 (Or.inr (Or.inr a)))),lt_of_le_of_ne h₄ h.2⟩

/-- Polynomial-growth maximum principle on the exterior quadrant. -/
private theorem quadrantMax {f : ℂ → ℂ} (hf : Differentiable ℂ f)
    (hb : ∀ z, Exterior z → Edge z → ‖f z‖ ≤ 1)
    (hp : ∃ (C : ℝ) (n : ℕ), 0 ≤ C ∧ ∀ z, Exterior z → ‖f z‖ ≤ C*‖z‖^n)
    (z : ℂ) (hz : Exterior z) : ‖f z‖ ≤ 1 := by
  obtain ⟨C,n,hC,hn⟩ := hp
  let damp (e : ℝ) (w : ℂ) := Complex.exp (-((e:ℂ)*(1-Complex.I)*w))
  have hd (e : ℝ) : Differentiable ℂ (fun w => f w * damp e w) := hf.mul (by dsimp [damp]; fun_prop)
  have hnorm (e : ℝ) (w : ℂ) : ‖damp e w‖ = Real.exp (-e*(w.re+w.im)) := by
    dsimp [damp]; rw [Complex.norm_exp]; congr 1; simp [Complex.mul_re,Complex.mul_im];ring
  have hall (e : ℝ) (he : 0 < e) : ‖f z‖ * Real.exp (-e*(z.re+z.im)) ≤ 1 := by
    have ht : Tendsto (fun x : ℝ => C*(x^n * Real.exp (-e*x))) atTop (𝓝 0) := by
      simpa using (tendsto_rpow_mul_exp_neg_mul_atTop_nhds_zero (n:ℝ) e he).const_mul C
    obtain ⟨r,hr⟩ := eventually_atTop.1 (ht.eventually_le_const zero_lt_one)
    let R := max r ‖z‖
    rw [← hnorm, ← norm_mul]
    apply maxTrunc (hd e) R _ z hz (le_max_right _ _)
    intro w hw hedge
    rw [norm_mul, hnorm]
    have hsum : ‖w‖ ≤ w.re + w.im := by
      simpa [abs_of_nonneg hw.1, abs_of_nonneg hw.2.1] using Complex.norm_le_abs_re_add_abs_im w
    rcases hedge with he' | he'
    · exact mul_le_one₀ (hb _ hw he') (by positivity) (Real.exp_le_one_iff.mpr (by nlinarith [norm_nonneg w]))
    · calc
        _ ≤ (C*‖w‖^n)*Real.exp (-e*‖w‖) := mul_le_mul (hn _ hw)
          (Real.exp_le_exp.mpr (by nlinarith)) (by positivity) (by positivity)
        _ = C*(R^n*Real.exp (-e*R)) := by rw [he']; ring
        _ ≤ 1 := hr R (le_max_left _ _)
  have hlim : Continuous (fun e : ℝ => ‖f z‖ * Real.exp (-e*(z.re+z.im))) := by fun_prop
  have hh := le_of_tendsto (hlim.continuousAt.continuousWithinAt (x := (0:ℝ)) (s := Ioi 0))
    (eventually_nhdsWithin_iff.mpr (Filter.Eventually.of_forall (fun e => hall e)))
  simpa using hh

private theorem normCosUpper (z : ℂ) : ‖Complex.cos z‖ ≤ Real.cosh z.im := by
  rw [Complex.cos,norm_div, Complex.norm_ofNat,Real.cosh_eq]
  apply div_le_div_of_nonneg_right _ (by norm_num)
  simpa [Complex.norm_exp,Complex.mul_re,add_comm] using
    norm_add_le (Complex.exp (z*I)) (Complex.exp (-z*I))

private theorem expImLower (z : ℂ) : Real.exp |z.im| ≤ 2*‖Complex.cos z‖+1 := by
  have hn : ‖Complex.exp (z*I) + Complex.exp (-z*I)‖ = 2*‖Complex.cos z‖ := by
    rw [Complex.cos,norm_div,Complex.norm_ofNat]; ring
  have h₃ := norm_sub_le (Complex.exp (z*I) + Complex.exp (-z*I)) (Complex.exp (z*I))
  have h₄ := norm_sub_le (Complex.exp (z*I) + Complex.exp (-z*I)) (Complex.exp (-z*I))
  rw [hn] at h₃ h₄
  simp [Complex.norm_exp,Complex.mul_re] at h₃ h₄
  rcases le_total 0 z.im with hz|hz
  · rw [abs_of_nonneg hz]; linarith [Real.exp_le_one_iff.mpr (neg_nonpos.mpr hz)]
  · rw [abs_of_nonpos hz]; linarith [Real.exp_le_one_iff.mpr hz]

private noncomputable def wave (m : ℕ) (z : ℂ) := Complex.exp ((m:ℂ)*z*I)
private theorem waveNorm (m : ℕ) (z : ℂ) : ‖wave m z‖ = Real.exp (-(m:ℝ)*z.im) := by
  simp [wave,Complex.norm_exp,Complex.mul_re,Complex.mul_im]
private theorem waveDouble (m : ℕ) (z : ℂ) : wave (2*m) z = (wave m z)^2 := by
  simp only [wave, Nat.cast_mul, Nat.cast_ofNat]; rw [← Complex.exp_nat_mul]; congr 1; push_cast; ring

private noncomputable def W (b : ℂ → ℂ) (z : ℂ) := (Real.pi:ℂ)*z*(b z)^2-1
private noncomputable def amplified (b : ℂ → ℂ) : ℕ → ℂ → ℂ
  | 0,z => W b z * wave 2 z
  | k+1,z => 2*(amplified b k z)^2-wave (2*(2^(k+1))) z

private theorem amplifiedDiff {b : ℂ → ℂ} (hb : Differentiable ℂ b) (k : ℕ) :
    Differentiable ℂ (amplified b k) := by
  induction k with
  | zero => dsimp [amplified,W,wave]; fun_prop
  | succ k ih => dsimp [amplified,wave]; fun_prop

private theorem amplifiedCos {b : ℂ → ℂ} {z s : ℂ} (hs : W b z = Complex.cos s) (k : ℕ) :
    amplified b k z = Complex.cos ((2:ℂ)^k*s)*wave (2*(2^k)) z := by
  induction k with
  | zero => simp [amplified,hs]
  | succ k ih =>
    have ww : wave (2*2^(k+1)) z = (wave (2*2^k) z)^2 := by
      rw [show (2:ℕ)*2^(k+1)=2*(2*2^k) by ring]; exact waveDouble _ _
    rw [amplified,ih,ww,
      show (2:ℂ)^(k+1)*s=2*((2:ℂ)^k*s) by ring,Complex.cos_two_mul]
    ring

/-- Squaring the normalized seed removes the branch at the origin. This is the
Joukowski ellipse: W=cos(s), |Im(s)|≤2y, equivalently sqrt(pi*z/2)*b in K_y. -/
private def OnEllipse (b : ℂ → ℂ) (z : ℂ) := ∃ s : ℂ, W b z = Complex.cos s ∧ |s.im| ≤ 2*z.im

private theorem cosFoci (s : ℂ) : ‖Complex.cos s+1‖+‖Complex.cos s-1‖ = 2*Real.cosh s.im := by
  let a := Complex.exp (s*I)
  have ha : a ≠ 0 := Complex.exp_ne_zero _
  have c : Complex.cos s = (a+a⁻¹)/2 := by simp [Complex.cos,a,neg_mul,Complex.exp_neg]
  have h₁ : (a+a⁻¹)/2+1 = (a+1)^2/(2*a) := by field_simp;ring
  have h₂ : (a+a⁻¹)/2-1 = (a-1)^2/(2*a) := by field_simp;ring
  rw [c,h₁,h₂,norm_div,norm_div,norm_pow,norm_pow,←add_div,parallelogram_law_with_norm ℝ,norm_one,norm_mul,Complex.norm_ofNat]
  have aa : ‖a‖ = Real.exp (-s.im) := by simp [a,Complex.norm_exp,Complex.mul_re]
  rw [aa,Real.cosh_eq,Real.exp_neg];field_simp;ring

/-- The sum of distances to the foci after replacing the normalized value F by
2F²−1. This algebraic form has no square-root branch or zero semiaxis. -/
private def Focal (b : ℂ → ℂ) (z : ℂ) : Prop :=
  Real.pi*‖z‖*‖b z‖^2 + ‖(Real.pi:ℂ)*z*(b z)^2-2‖ ≤ 2*Real.cosh (2*z.im)

private theorem ellipseOfFocal {b : ℂ → ℂ} {z : ℂ} (hy : 0≤z.im) (h : Focal b z) : OnEllipse b z := by
  obtain ⟨s,hs⟩ := Complex.cos_surjective (W b z)
  have a : ‖W b z+1‖ = Real.pi*‖z‖*‖b z‖^2 := by rw [W,sub_add_cancel,norm_mul,norm_mul,norm_pow,Complex.norm_real,Real.norm_eq_abs,abs_of_pos Real.pi_pos]
  have e : W b z - 1 = (Real.pi:ℂ)*z*(b z)^2-2 := by unfold W;ring
  have f := cosFoci s
  rw [hs,a,e] at f
  refine ⟨s,hs.symm,?_⟩
  have hh : Real.cosh s.im ≤ Real.cosh (2*z.im) := by unfold Focal at h;linarith
  simpa [abs_of_nonneg (by linarith : 0≤2*z.im)] using Real.cosh_le_cosh.mp hh

private theorem amplifiedOnEdge {b : ℂ → ℂ} {z : ℂ} (h : OnEllipse b z) (k : ℕ) :
    ‖amplified b k z‖ ≤ 1 := by
  obtain ⟨s,hs,hsi⟩ := h
  rw [amplifiedCos hs,norm_mul,waveNorm]
  have him : (((2:ℂ)^k * s).im) = (2:ℝ)^k*s.im := by
    rw [show (2:ℂ)^k=(((2:ℝ)^k:ℝ):ℂ) by push_cast; rfl]; simp only [Complex.mul_im,Complex.ofReal_re,Complex.ofReal_im,zero_mul,add_zero]
  have hcos := normCosUpper ((2:ℂ)^k*s)
  rw [him,← Real.cosh_abs] at hcos
  have he : Real.cosh |(2:ℝ)^k*s.im| ≤ Real.exp |(2:ℝ)^k*s.im| := by
    rw [Real.cosh_eq]; linarith [Real.exp_le_exp.mpr (neg_le_self (abs_nonneg ((2:ℝ)^k*s.im)))]
  calc
    _ ≤ Real.exp |(2:ℝ)^k*s.im| * Real.exp (-(2*(2^k):ℕ)*z.im) := by gcongr; exact hcos.trans he
    _ ≤ 1 := by rw [←Real.exp_add,Real.exp_le_one_iff,abs_mul,abs_of_nonneg (by positivity : 0≤(2:ℝ)^k)]; push_cast; nlinarith [mul_nonneg (show 0≤(2:ℝ)^k by positivity) (sub_nonneg.mpr hsi)]

private theorem amplifiedGrowth {b : ℂ → ℂ}
    (rough : ∀ z, Exterior z → ‖b z‖ ≤ Real.exp z.im) (k : ℕ) :
    ∃ (C : ℝ) (n : ℕ), 0 ≤ C ∧ ∀ z, Exterior z → ‖amplified b k z‖ ≤ C*‖z‖^n := by
  induction k with
  | zero =>
    refine ⟨Real.pi+1,1,by positivity,?_⟩
    intro z hz
    have e : ‖wave 2 z‖ ≤ 1 := by rw [waveNorm,Real.exp_le_one_iff]; push_cast; linarith [hz.2.1]
    have be : ‖b z‖^2*‖wave 2 z‖ ≤ 1 := by
      calc _ ≤ (Real.exp z.im)^2*‖wave 2 z‖ := by gcongr; exact rough _ hz
           _ = 1 := by rw [waveNorm,←Real.exp_nat_mul,←Real.exp_add]; norm_num
    have aw : ‖W b z‖ ≤ Real.pi*‖z‖*‖b z‖^2 + 1 := by
      calc _ ≤ ‖(Real.pi:ℂ)*z*(b z)^2‖ + ‖(1:ℂ)‖ := norm_sub_le _ _
           _ = _ := by rw [norm_mul,norm_mul,norm_pow,norm_one,Complex.norm_real,Real.norm_eq_abs,abs_of_pos Real.pi_pos]
    calc
      ‖amplified b 0 z‖ = ‖W b z‖*‖wave 2 z‖ := norm_mul _ _
      _ ≤ (Real.pi*‖z‖*‖b z‖^2+1)*‖wave 2 z‖ := by gcongr
      _ = Real.pi*‖z‖*(‖b z‖^2*‖wave 2 z‖)+‖wave 2 z‖ := by ring
      _ ≤ (Real.pi+1)*‖z‖^1 := by nlinarith [mul_nonneg (show 0≤Real.pi*‖z‖ by positivity) (sub_nonneg.mpr be),hz.2.2]
  | succ k ih =>
    obtain ⟨C,n,hC,hh⟩ := ih
    refine ⟨2*C^2+1,2*n,by positivity,?_⟩
    intro z hz
    have ew : ‖wave (2*2^(k+1)) z‖ ≤ 1 := by
      rw [waveNorm,Real.exp_le_one_iff]; exact mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr (Nat.cast_nonneg _)) hz.2.1
    calc
      _ ≤ 2*‖amplified b k z‖^2 + ‖wave (2*2^(k+1)) z‖ := by
        calc _ ≤ ‖(2:ℂ)*(amplified b k z)^2‖+‖wave (2*2^(k+1)) z‖ := norm_sub_le _ _
             _ = _ := by rw [norm_mul,norm_pow,Complex.norm_ofNat]
      _ ≤ 2*(C*‖z‖^n)^2+‖z‖^(2*n) := by
        gcongr; exact hh _ hz; exact ew.trans (one_le_pow₀ hz.2.2)
      _ = _ := by ring

private theorem quadrantEllipse {b : ℂ → ℂ} (hb : Differentiable ℂ b)
    (rough : ∀ z, Exterior z → ‖b z‖ ≤ Real.exp z.im)
    (boundary : ∀ z, Exterior z → Edge z → OnEllipse b z)
    (z : ℂ) (hz : Exterior z) : OnEllipse b z := by
  obtain ⟨s,h⟩ := Complex.cos_surjective (W b z)
  refine ⟨s,h.symm,?_⟩
  by_contra! bad
  have pos : 0 < |s.im|-2*z.im := by linarith
  obtain ⟨k,hk⟩ := pow_unbounded_of_one_lt (Real.log 3 / (|s.im|-2*z.im)) (by norm_num : (1:ℝ)<2)
  rw [div_lt_iff₀ pos] at hk
  have ha := quadrantMax (amplifiedDiff hb k) (fun w hw he => amplifiedOnEdge (boundary w hw he) k)
    (amplifiedGrowth rough k) z hz
  rw [amplifiedCos h.symm,norm_mul,waveNorm] at ha
  let M := (2:ℝ)^k
  have hM : 0 ≤ M := by dsimp [M]; positivity
  have eq₁ : (-(↑(2*2^k:ℕ):ℝ)*z.im) = -(2*M*z.im) := by dsimp [M];push_cast;ring
  rw [eq₁, Real.exp_neg,←div_eq_mul_inv,div_le_iff₀ (Real.exp_pos _),one_mul] at ha
  have hr := expImLower ((2:ℂ)^k*s)
  have him : (((2:ℂ)^k*s).im) = M*s.im := by
    rw [show (2:ℂ)^k=(M:ℂ) by dsimp [M];push_cast;rfl];simp [Complex.mul_im]
  rw [him,abs_mul,abs_of_nonneg hM] at hr
  have e : 1 ≤ Real.exp (2*M*z.im) := Real.one_le_exp_iff.mpr (by nlinarith [hz.2.1,mul_nonneg hM hz.2.1])
  have hq : Real.exp (M*|s.im|) ≤ Real.exp (Real.log 3+2*M*z.im) := by
    rw [Real.exp_add,Real.exp_log (by norm_num : (0:ℝ)<3)];linarith
  have := Real.exp_le_exp.mp hq
  dsimp [M] at this
  nlinarith

private theorem ellipseEnvelope {b : ℂ → ℂ} {z : ℂ} (hz : Exterior z) (h : OnEllipse b z) :
    ‖b z‖ ≤ Real.sqrt (2/(Real.pi*‖z‖))*Real.cosh z.im := by
  obtain ⟨s,hs,hsi⟩ := h
  have hcos := normCosUpper s
  rw [←Real.cosh_abs] at hcos
  have hc : ‖cos s‖ ≤ Real.cosh (2*z.im) := hcos.trans (Real.cosh_le_cosh.mpr (by simpa [abs_of_nonneg (show 0≤2*z.im by linarith [hz.2.1])] using hsi))
  have eq : ‖W b z + 1‖ = Real.pi*‖z‖*‖b z‖^2 := by rw [W,sub_add_cancel,norm_mul,norm_mul,norm_pow,Complex.norm_real,Real.norm_eq_abs,abs_of_pos Real.pi_pos]
  have hh := norm_add_le (W b z) 1
  rw [eq,hs,norm_one] at hh
  rw [Real.cosh_two_mul] at hc
  have den : 0 < Real.pi*‖z‖ := mul_pos Real.pi_pos (by linarith [hz.2.2])
  have hh' : ‖b z‖^2 ≤ (2/(Real.pi*‖z‖))*(Real.cosh z.im)^2 := by
    rw [div_mul_eq_mul_div,le_div_iff₀ den]; nlinarith [Real.cosh_sq_sub_sinh_sq z.im]
  have hsqrt := Real.sq_sqrt (show 0≤2/(Real.pi*‖z‖) by positivity)
  have bound : ‖b z‖^2 ≤ (Real.sqrt (2/(Real.pi*‖z‖))*Real.cosh z.im)^2 := by
    rwa [mul_pow,hsqrt]
  exact le_of_sq_le_sq bound (by positivity)


/-- Seed zero is the order-one second derivative. Seed n+1 is the
first derivative at order n+1, written using only values. -/
private noncomputable def seed : ℕ → ℂ → ℂ
  | 0,z => (besselJNat 3 z - 3*besselJNat 1 z)/4
  | n+1,z => (besselJNat n z - besselJNat (n+2) z)/2

private theorem natDiff (m : ℕ) : Differentiable ℂ (besselJNat m) := by
  cases m with
  | zero => exact fun z => (derivZero z).differentiableAt
  | succ m => exact fun z => (derivNext m z).differentiableAt

private theorem seedDiff (j : ℕ) : Differentiable ℂ (seed j) := by
  cases j with
  | zero => exact ((natDiff 3).sub ((natDiff 1).const_mul 3)).div_const 4
  | succ n => exact ((natDiff n).sub (natDiff (n+2))).div_const 2

private theorem natNeg (m : ℕ) (z : ℂ) : besselJNat m (-z) = (-1:ℂ)^m*besselJNat m z := by
  unfold besselJNat; rw [←tsum_mul_left]; congr 1; funext k
  rw [show -z/2=(-1:ℂ)*(z/2) by ring,mul_pow,pow_add (-1:ℂ),pow_mul (-1:ℂ)]
  norm_num;ring

private theorem natConj (m : ℕ) (z : ℂ) : besselJNat m (conj z) = conj (besselJNat m z) := by
  unfold besselJNat;rw [Complex.conj_tsum];congr 1;funext k;simp [map_ofNat]

private theorem seedNeg (j : ℕ) (z : ℂ) : ‖seed j (-z)‖ = ‖seed j z‖ := by
  cases j with
  | zero => simp [seed,natNeg];rw [show (-1:ℂ)^3*besselJNat 3 z + 3*besselJNat 1 z = -(besselJNat 3 z-3*besselJNat 1 z) by ring,norm_neg]
  | succ n =>
    simp only [seed,natNeg,pow_add (-1:ℂ) n 2];norm_num
    rw [←mul_sub, norm_mul];simp

private theorem seedConj (j : ℕ) (z : ℂ) : seed j (conj z) = conj (seed j z) := by
  cases j <;> simp [seed,natConj,map_ofNat]

private theorem seedCoef (m : ℕ) (z : ℂ) :
    ‖besselJNat m z‖ ≤ Real.exp ‖z‖ := by
  let r := ‖z‖/2
  have hr : 0≤r := by dsimp [r]; positivity
  have sm := (Real.summable_pow_div_factorial r).mul_right (Real.exp r)
  change ‖∑' k, term m k z‖ ≤ _
  calc
    _ ≤ ∑' k, ‖term m k z‖ := norm_tsum_le_tsum_norm (summable_norm_iff.mpr (summTerm _ _))
    _ ≤ ∑' k : ℕ, (r^k/k.factorial)*Real.exp r := by
      apply (summable_norm_iff.mpr (summTerm _ _)).tsum_le_tsum _ sm
      intro k
      simp only [term,norm_div,norm_mul,norm_pow,norm_neg,norm_one,one_pow,one_mul,Complex.norm_ofNat,Complex.norm_natCast]
      change r^(2*k+m)/_ ≤ _
      rw [show 2*k+m=k+(k+m) by omega,pow_add,mul_div_mul_comm]
      gcongr; exact Real.pow_div_factorial_le_exp r hr _
    _ = _ := by
      have eh : (∑' k:ℕ,r^k/k.factorial) = Real.exp r := by rw [Real.exp_eq_exp_ℝ,NormedSpace.exp_eq_tsum_div]
      rw [tsum_mul_right,eh,←Real.exp_add];congr 1;dsimp [r];ring

private theorem natSmall (m : ℕ) {z : ℂ} (hz : ‖z‖ ≤ 1) :
    ‖besselJNat m z‖ ≤ (4/3:ℝ)*(1/2)^m/m.factorial := by
  let a : ℝ := (1/2)^m/m.factorial
  have sm := (summable_geometric_of_lt_one (by norm_num : (0:ℝ)≤1/4) (by norm_num)).mul_right a
  change ‖∑' k, term m k z‖ ≤ _
  calc
    _ ≤ ∑' k, ‖term m k z‖ := norm_tsum_le_tsum_norm (summable_norm_iff.mpr (summTerm _ _))
    _ ≤ ∑' k : ℕ,(1/4:ℝ)^k*a := by
      apply (summable_norm_iff.mpr (summTerm _ _)).tsum_le_tsum _ sm
      intro k
      simp only [term,norm_div,norm_mul,norm_pow,norm_neg,norm_one,one_pow,one_mul,Complex.norm_ofNat,Complex.norm_natCast]
      calc _ ≤ (1/2:ℝ)^(2*k+m)/m.factorial := by
             apply div_le_div₀ (by positivity) (pow_le_pow_left₀ (by positivity) (by linarith) _) (by positivity)
             have h₁ : 1 ≤ (k.factorial:ℝ) := by exact_mod_cast Nat.factorial_pos k
             have h₂ : (m.factorial:ℝ) ≤ (k+m).factorial := by exact_mod_cast Nat.factorial_le (by omega : m≤k+m)
             nlinarith [mul_nonneg (sub_nonneg.mpr h₁) (show 0≤((k+m).factorial:ℝ) by positivity)]
           _ = _ := by dsimp [a];rw [pow_add,pow_mul];norm_num;ring
    _ = _ := by rw [tsum_mul_right,tsum_geometric_of_lt_one (by norm_num) (by norm_num)];dsimp [a];ring

private theorem seedSmall (j : ℕ) {z : ℂ} (hz : ‖z‖ ≤ 1) : ‖seed j z‖ ≤ 3/4 := by
  have h0 (n : ℕ) : ‖besselJNat n z‖ ≤ 4/3 := by
    refine (natSmall n hz).trans ?_
    have hf : 1 ≤ (n.factorial:ℝ) := by exact_mod_cast Nat.factorial_pos n
    rw [div_le_iff₀ (by positivity)];nlinarith [pow_le_one₀ (by norm_num : (0:ℝ)≤1/2) (by norm_num : (1/2:ℝ)≤1) (n:=n)]
  have h2 (n : ℕ) : ‖besselJNat (n+2) z‖ ≤ 1/6 := by
    refine (natSmall (n+2) hz).trans ?_
    have hf : 2 ≤ ((n+2).factorial:ℝ) := by exact_mod_cast (show 2≤(n+2).factorial from Nat.factorial_le (by omega : 2≤n+2))
    rw [div_le_iff₀ (by positivity),pow_add];nlinarith [pow_le_one₀ (by norm_num : (0:ℝ)≤1/2) (by norm_num : (1/2:ℝ)≤1) (n:=n)]
  cases j with
  | zero =>
    have h1 := natSmall 1 hz;norm_num at h1
    have hh := norm_sub_le (besselJNat 3 z) (3*besselJNat 1 z)
    rw [norm_mul,Complex.norm_ofNat] at hh
    simp only [seed,norm_div,Complex.norm_ofNat];linarith [h2 1]
  | succ n =>
    simp only [seed,norm_div,Complex.norm_ofNat];linarith [norm_sub_le (besselJNat n z) (besselJNat (n+2) z),h0 n,h2 n]

private theorem seedExp (j : ℕ) (z : ℂ) : ‖seed j z‖ ≤ Real.exp ‖z‖ := by
  cases j with
  | zero =>
    have hh := norm_sub_le (besselJNat 3 z) (3*besselJNat 1 z)
    rw [norm_mul,Complex.norm_ofNat] at hh
    simp only [seed,norm_div,Complex.norm_ofNat];linarith [seedCoef 1 z,seedCoef 3 z]
  | succ n =>
    simp only [seed,norm_div,Complex.norm_ofNat];linarith [norm_sub_le (besselJNat n z) (besselJNat (n+2) z),seedCoef n z,seedCoef (n+2) z]

private theorem diskEnv (j : ℕ) {z : ℂ} (hz : ‖z‖ ≤ 1) (hne : z ≠ 0) : ‖seed j z‖ ≤ envelope z := by
  have d : 0 < Real.pi * ‖z‖ := mul_pos Real.pi_pos (norm_pos_iff.mpr hne)
  have hs : 3/4 ≤ Real.sqrt (2/(Real.pi*‖z‖)) := by
    apply (Real.le_sqrt (by norm_num) (by positivity)).2
    rw [le_div_iff₀ d];nlinarith [mul_nonneg (sub_nonneg.mpr hz) Real.pi_pos.le,Real.pi_lt_d2]
  exact (seedSmall j hz).trans (hs.trans (le_mul_of_one_le_right (by positivity) (Real.one_le_cosh _)))

private theorem seedRough (j : ℕ) (boundary : ∀ z, Exterior z → Edge z → OnEllipse (seed j) z)
    (z : ℂ) (hz : Exterior z) : ‖seed j z‖ ≤ Real.exp z.im := by
  let f := fun z => seed j z * wave 1 z
  have df : Differentiable ℂ f := (seedDiff j).mul (by unfold wave;fun_prop)
  have fn (w : ℂ) : ‖f w‖ = ‖seed j w‖ * Real.exp (-w.im) := by simp [f,waveNorm]
  have sublinear (w : ℂ) : ‖f w‖ ≤ Real.exp (2*‖w‖) := by
    rw [fn, two_mul,Real.exp_add]
    exact mul_le_mul (seedExp _ _) (Real.exp_le_exp.mpr <| (neg_le_abs _).trans (Complex.abs_im_le_norm _)) (by positivity) (by positivity)
  have ax (w : ℂ) (x : 0≤w.re) (y : 0≤w.im) (hg : Edge w) : ‖f w‖ ≤ 1 := by
    rw [fn,Real.exp_neg,←div_eq_mul_inv,div_le_one (Real.exp_pos _)]
    rcases le_total ‖w‖ 1 with small|big
    · exact (seedSmall _ small).trans ((by norm_num : (3/4:ℝ)≤1).trans (Real.one_le_exp_iff.mpr y))
    · have hw : Exterior w := ⟨x,y,big⟩
      have he := ellipseEnvelope hw (boundary w hw hg)
      have hs : Real.sqrt (2/(Real.pi*‖w‖)) ≤ 1 := by
        apply (Real.sqrt_le_iff).2 ⟨zero_le_one,?_⟩
        rw [div_le_iff₀ (mul_pos Real.pi_pos (by linarith))]
        nlinarith [Real.pi_gt_three,mul_nonneg Real.pi_pos.le (sub_nonneg.mpr big)]
      have hc : Real.cosh w.im ≤ Real.exp w.im := by rw [Real.cosh_eq];linarith [Real.exp_le_exp.mpr (neg_le_self y)]
      exact he.trans ((mul_le_of_le_one_left (Real.cosh_pos _).le hs).trans hc)
  have hp : ‖f z‖ ≤ 1 := by
    apply PhragmenLindelof.quadrant_I df.diffContOnCl _
      (fun x hx => ax _ (by simpa) (by simp) (Or.inr (Or.inl (by simp))))
      (fun x hx => ax _ (by simp) (by simpa) (Or.inl (by simp))) hz.1 hz.2.1
    refine ⟨1,by norm_num,2,Asymptotics.isBigO_of_le _ (fun w => ?_)⟩
    simpa [Real.norm_eq_abs,abs_of_pos (Real.exp_pos _)] using sublinear w
  rw [fn,Real.exp_neg,←div_eq_mul_inv,div_le_one (Real.exp_pos _)] at hp
  exact hp

private theorem realEllipse (j : ℕ) (x : ℝ) (hx : 1≤x)
    (h : Real.pi*x*‖seed j x‖^2 ≤ 2) : OnEllipse (seed j) (x:ℂ) := by
  have hi : (seed j x).im = 0 := Complex.conj_eq_iff_im.mp (by simpa using (seedConj j (x:ℂ)).symm)
  let v := (seed j x).re
  have eq : seed j x = (v:ℂ) := Complex.ext (by rfl) (by simpa using hi)
  rw [eq,Complex.norm_real,Real.norm_eq_abs,sq_abs] at h
  let t := Real.pi*x*v^2-1
  have hl : -1 ≤ t := by dsimp [t];nlinarith [mul_nonneg (mul_nonneg Real.pi_pos.le (by linarith : 0≤x)) (sq_nonneg v)]
  have hu : t ≤ 1 := by dsimp [t];linarith
  refine ⟨(Real.arccos t:ℂ),?_,by simp⟩
  rw [←Complex.ofReal_cos,Real.cos_arccos hl hu,W,eq];dsimp [t];push_cast;rfl

private theorem seedBound (j : ℕ) (boundary : ∀ z, Exterior z → Edge z → OnEllipse (seed j) z)
    (z : ℂ) (hne : z ≠ 0) : ‖seed j z‖ ≤ envelope z := by
  have Q (w : ℂ) (x : 0≤w.re) (y : 0≤w.im) (hn : w ≠ 0) : ‖seed j w‖ ≤ envelope w := by
    rcases le_total ‖w‖ 1 with hs|hb
    · exact diskEnv j hs hn
    · have hw : Exterior w := ⟨x,y,hb⟩
      exact ellipseEnvelope hw (quadrantEllipse (seedDiff j) (seedRough j boundary) boundary w hw)
  have right (w : ℂ) (x : 0≤w.re) (hn : w≠0) : ‖seed j w‖ ≤ envelope w := by
    rcases le_total 0 w.im with y|y
    · exact Q w x y hn
    · simpa [seedConj,envelope] using Q (conj w) (by simpa using x) (by simpa using y) (by simpa using hn)
  rcases le_total 0 z.re with x|x
  · exact right _ x hne
  · simpa [seedNeg,envelope] using right (-z) (by simpa using x) (neg_ne_zero.mpr hne)

private noncomputable def iTerm (m k : ℕ) (y : ℝ) := (y/2)^(2*k+m)/((k.factorial:ℝ)*(k+m).factorial)
private noncomputable def iVal (m : ℕ) (y : ℝ) := ∑' k, iTerm m k y

private theorem termImag (m k : ℕ) (y : ℝ) : term m k ((y:ℂ)*I) = Complex.I^m*(iTerm m k y:ℂ) := by
  simp only [term,iTerm]; push_cast
  rw [show (y:ℂ)*I/2=(y/2)*I by ring,mul_pow,pow_add I,pow_mul I,Complex.I_sq]
  rw [show (-1:ℂ)^k*((y/2)^(2*k+m)*((-1)^k*Complex.I^m)) = ((-1:ℂ)*(-1))^k*((y/2)^(2*k+m)*Complex.I^m) by rw [mul_pow];ring]
  norm_num;ring

private theorem natImag (m : ℕ) (y : ℝ) : besselJNat m ((y:ℂ)*I) = Complex.I^m*(iVal m y:ℂ) := by
  change (∑' k,term m k ((y:ℂ)*I)) = _
  simp only [termImag,iVal,Complex.ofReal_tsum,tsum_mul_left]

private theorem iPos (m : ℕ) {y : ℝ} (hy : 0≤y) : 0≤ iVal m y := by unfold iVal;apply tsum_nonneg;intro k;unfold iTerm;positivity

private theorem sumI (m : ℕ) (y : ℝ) : Summable (fun k => iTerm m k y) := by
  apply Summable.of_norm_bounded (summable_norm_iff.mpr (summTerm m ((y:ℂ)*I)))
  intro k;rw [termImag,norm_mul,norm_pow,Complex.norm_I,one_pow,one_mul,Complex.norm_real]

private theorem iStep (m : ℕ) {y : ℝ} (hy : 0≤y) : iVal (m+2) y ≤ iVal m y := by
  unfold iVal;rw [(sumI m y).tsum_eq_zero_add]
  apply le_add_of_nonneg_of_le (by dsimp [iTerm];positivity)
  apply (sumI _ _).tsum_le_tsum _ ((summable_nat_add_iff 1).2 (sumI m y))
  intro k
  unfold iTerm
  rw [show 2*(k+1)+m=2*k+(m+2) by omega]
  apply div_le_div_of_nonneg_left (by positivity) (by positivity)
  rw [show k+(m+2)=(k+1+m)+1 by omega,Nat.factorial_succ (k+1+m),Nat.factorial_succ k]
  push_cast;nlinarith [mul_nonneg (by positivity : 0≤(m:ℝ)) (show 0≤(k.factorial:ℝ)*(k+1+m).factorial by positivity)]

private noncomputable def iSeed : ℕ → ℝ → ℝ
  | 0,y => (iVal 3 y+3*iVal 1 y)/4
  | n+1,y => (iVal n y+iVal (n+2) y)/2

private theorem seedImag (j : ℕ) (y : ℝ) : ∃ m : ℕ, seed j ((y:ℂ)*I) = Complex.I^m*(iSeed j y:ℂ) := by
  cases j with
  | zero => refine ⟨3,?_⟩; simp only [iSeed,seed,natImag];push_cast;rw [show Complex.I^3=-I by rw [pow_succ,Complex.I_sq];ring];ring
  | succ n => refine ⟨n,?_⟩; simp only [iSeed,seed,natImag,pow_add I n 2,Complex.I_sq];push_cast;ring

private theorem iSeedBounds (j : ℕ) {y : ℝ} (hy : 0≤y) :
    0≤ iSeed j y ∧ iSeed j y ≤ max (iVal 1 y) (iSeed 1 y) := by
  have npos (m : ℕ) := iPos m hy
  cases j with
  | zero => constructor
            · dsimp [iSeed];linarith [npos 1,npos 3]
            · apply le_trans _ (le_max_left _ _);dsimp [iSeed];linarith [iStep 1 hy]
  | succ n =>
    constructor
    · dsimp [iSeed];linarith [npos n,npos (n+2)]
    · induction n using Nat.twoStepInduction with
      | zero => apply le_max_right
      | one => apply le_trans _ (le_max_left _ _);dsimp [iSeed];linarith [iStep 1 hy]
      | more n ih _ => apply le_trans _ ih;dsimp [iSeed];linarith [iStep n hy,iStep (n+2) hy]

/-- Only the modified order-one value and its first derivative are needed on the
imaginary axis. Both are given here by the original series at an imaginary argument. -/
private noncomputable def imagMajorant (y : ℝ) : ℝ :=
  max ‖besselJNat 1 ((y:ℂ)*I)‖ ‖seed 1 ((y:ℂ)*I)‖

private theorem majorantEq {y : ℝ} (hy : 0≤y) : imagMajorant y = max (iVal 1 y) (iSeed 1 y) := by
  obtain ⟨m,hm⟩ := seedImag 1 y
  simp only [imagMajorant,natImag,hm,norm_mul,norm_pow,Complex.norm_I,one_pow,one_mul,Complex.norm_real,Real.norm_eq_abs]
  rw [abs_of_nonneg (iPos 1 hy),abs_of_nonneg (iSeedBounds 1 hy).1]

private theorem imagEllipse (j : ℕ) (y : ℝ) (hy : 1≤y)
    (h : Real.pi*y*(imagMajorant y)^2*Real.cosh (2*y) ≤ (Real.sinh (2*y))^2) :
    OnEllipse (seed j) ((y:ℂ)*I) := by
  have y0 : 0≤y := by linarith
  obtain ⟨m,hm⟩ := seedImag j y
  let p := Real.pi*y*(iSeed j y)^2
  have p0 : 0≤p := by dsimp [p]; positivity
  have hb := iSeedBounds j y0
  rw [←majorantEq y0] at hb
  have hh : p*Real.cosh (2*y) ≤ (Real.sinh (2*y))^2 := by
    refine le_trans ?_ h;dsimp [p];gcongr;exact hb.1;exact hb.2
  let v := (Real.pi:ℂ)*((y:ℂ)*I)*(seed j ((y:ℂ)*I))^2
  have vi : v.re = 0 := by
    have ih : (Complex.I^m)^2 = (((-1:ℝ)^m:ℝ):ℂ) := by
      rw [←pow_mul,Nat.mul_comm,pow_mul,Complex.I_sq];push_cast;rfl
    dsimp [v];rw [hm,mul_pow,ih]
    simp only [←Complex.ofReal_pow,Complex.mul_re,Complex.mul_im,Complex.ofReal_im,Complex.ofReal_re,Complex.I_re,Complex.I_im];ring
  have vn : ‖v‖ = p := by simp [v,p,hm,norm_pow,abs_of_nonneg y0,abs_of_nonneg hb.1,abs_of_pos Real.pi_pos]
  have vv : ‖v-2‖^2 = p^2+4 := by
    rw [←vn,Complex.sq_norm,Complex.sq_norm];simp [Complex.normSq_apply,vi];ring
  have cs := Real.cosh_sq_sub_sinh_sq (2*y)
  have cp := Real.cosh_pos (2*y)
  have hpc : p ≤ Real.cosh (2*y) := by
    by_contra! hh';nlinarith [mul_pos (sub_pos.mpr hh') cp]
  have tt : ‖v-2‖ ≤ 2*Real.cosh (2*y)-p := by
    apply le_of_sq_le_sq _ (by linarith);nlinarith
  apply ellipseOfFocal (by simpa using y0)
  change Real.pi*‖(y:ℂ)*I‖*‖seed j ((y:ℂ)*I)‖^2 + ‖v-2‖ ≤ _
  simpa [p,hm,norm_mul,norm_pow,abs_of_nonneg y0,abs_of_nonneg hb.1] using (show p+‖v-2‖ ≤ 2*Real.cosh (2*y) by linarith)


private theorem natSmallShift (k m : ℕ) {z : ℂ} (hz : ‖z‖ ≤ 1) :
    ‖besselJNat (k+m) z‖ ≤ (4/3:ℝ)*(1/2)^m/m.factorial := by
  apply (natSmall (k+m) hz).trans
  rw [pow_add]
  apply div_le_div₀ (by positivity) _ (by positivity) (by exact_mod_cast Nat.factorial_le (by omega : m≤k+m))
  have h := pow_le_one₀ (by norm_num : (0:ℝ)≤1/2) (by norm_num : (1/2:ℝ)≤1) (n:=k)
  nlinarith [mul_nonneg (sub_nonneg.mpr h) (show 0≤(1/2:ℝ)^m by positivity)]

private theorem seedSmallHigh (n : ℕ) {z : ℂ} (hz : ‖z‖ ≤ 1) :
    ‖seed (n+2) z‖ ≤ 3/8 ∧ ‖deriv (seed (n+2)) z‖ ≤ 7/16 := by
  have a0 := natSmallShift n 0 hz;have a1 := natSmallShift n 1 hz;have a2 := natSmallShift n 2 hz
  have a3 := natSmallShift n 3 hz;have a4 := natSmallShift n 4 hz
  norm_num [Nat.factorial] at a0 a1 a2 a3 a4
  constructor
  · change ‖(besselJNat (n+1) z - besselJNat (n+3) z)/2‖ ≤ _
    rw [norm_div,Complex.norm_ofNat];linarith [norm_sub_le (besselJNat (n+1) z) (besselJNat (n+3) z)]
  · have hd : HasDerivAt (seed (n+2)) ((1/2:ℂ)*(besselJNat n z-besselJNat (n+2) z)/2 - (1/2:ℂ)*(besselJNat (n+2) z-besselJNat (n+4) z)/2) z := by
      apply (((derivNext n z).sub (derivNext (n+2) z)).div_const 2).congr_deriv;ring
    rw [hd.deriv]
    have h1 := norm_sub_le (besselJNat n z) (besselJNat (n+2) z)
    have h2 := norm_sub_le (besselJNat (n+2) z) (besselJNat (n+4) z)
    apply (norm_sub_le _ _).trans
    rw [norm_div,norm_div,norm_mul,norm_mul]; norm_num;linarith

private theorem normSubConj (w : ℂ) : ‖w-conj w‖ = 2*|w.im| := by
  have hh : w-conj w = (2:ℂ)*(w.im:ℂ)*I := by apply Complex.ext <;> simp [Complex.mul_re,Complex.mul_im];ring
  rw [hh,norm_mul,norm_mul,Complex.norm_ofNat,Complex.norm_I,Complex.norm_real,Real.norm_eq_abs,mul_one]

private theorem seedImHigh (n : ℕ) {z : ℂ} (hz : ‖z‖ ≤ 1) : |(seed (n+2) z).im| ≤ (7/16)*|z.im| := by
  have h := (convex_closedBall (0:ℂ) (1:ℝ)).norm_image_sub_le_of_norm_deriv_le (𝕜 := ℂ)
    (f := seed (n+2)) (fun w _ => seedDiff _ w)
    (fun w hw => (seedSmallHigh n (by simpa [Metric.mem_closedBall] using hw)).2)
    (x := conj z) (y := z) (by simpa [Metric.mem_closedBall]) (by simpa [Metric.mem_closedBall])
  rw [seedConj,normSubConj,normSubConj] at h;linarith

private theorem focalHigh (n : ℕ) (z : ℂ) (hx : 0≤z.re) (hy : 0≤z.im) (hu : ‖z‖=1) : Focal (seed (n+2)) z := by
  let b := seed (n+2) z
  let c : ℝ := 3/8
  let d : ℝ := 7/16
  let v := (Real.pi:ℂ)*z*b^2
  have br : ‖b‖ ≤ c := (seedSmallHigh n hu.le).1
  have bim : |b.im| ≤ d*z.im := by simpa [b,d,abs_of_nonneg hy] using seedImHigh n hu.le
  have bre : |b.re| ≤ c := (Complex.abs_re_le_norm _).trans br
  have cc : 0≤c := by norm_num [c]
  have dd : 0≤d := by norm_num [d]
  have hrc : b.re^2 ≤ c^2 := by simpa [sq_abs] using pow_le_pow_left₀ (abs_nonneg _) bre 2
  have hic : b.im^2 ≤ (d*z.im)^2 := by simpa [sq_abs] using pow_le_pow_left₀ (abs_nonneg _) bim 2
  have bnc := pow_le_pow_left₀ (norm_nonneg b) br 2
  have zu : z.re^2+z.im^2=1 := by have ht := Complex.sq_norm z; rw [hu] at ht; simpa [Complex.normSq_apply,sq] using ht.symm
  have x1 : z.re ≤ 1 := by nlinarith [sq_nonneg z.im]
  have x2 : 1-z.re ≤ z.im^2 := by nlinarith [mul_nonneg hx (sub_nonneg.mpr x1)]
  have t1 : (1-z.re)*b.re^2 ≤ z.im^2*c^2 := mul_le_mul x2 hrc (sq_nonneg _) (sq_nonneg _)
  have t2 : (1+z.re)*b.im^2 ≤ 2*(d*z.im)^2 := mul_le_mul (by linarith) hic (sq_nonneg _) (by norm_num)
  have t3 : b.re*b.im ≤ c*(d*z.im) := (le_abs_self _).trans (by rw [abs_mul]; exact mul_le_mul bre bim (abs_nonneg _) cc)
  let K := c^2+2*d^2+2*c*d
  have k0 : 0≤K := by dsimp [K];positivity
  have dif : ‖b‖^2-(z*b^2).re ≤ K*z.im^2 := by
    rw [Complex.sq_norm,Complex.normSq_apply,pow_two,Complex.mul_re,Complex.mul_re,Complex.mul_im]
    dsimp [K];nlinarith [mul_nonneg hy (sub_nonneg.mpr t3)]
  let C := Real.cosh (2*z.im)
  let S := Real.sinh (2*z.im)
  have sc : C^2-S^2=1 := Real.cosh_sq_sub_sinh_sq _
  have c1 : 1 ≤ C := Real.one_le_cosh _
  have sh : 2*z.im ≤ S := Real.self_le_sinh_iff.mpr (by linarith)
  have s4 : z.im^2 ≤ S^2/4 := by nlinarith [mul_nonneg (by linarith : 0≤S-2*z.im) (by linarith : 0≤S+2*z.im)]
  have c2 : C-1≤S^2/2 := by nlinarith [sq_nonneg (C-1)]
  have t4 := mul_le_mul bnc c2 (sub_nonneg.mpr c1) (sq_nonneg c)
  have t5 := mul_le_mul_of_nonneg_left s4 k0
  have coeff : Real.pi*(c^2/2+K/4)≤1 := by dsimp [K,c,d];linarith [Real.pi_lt_d2]
  have key : Real.pi*(‖b‖^2*C-(z*b^2).re) ≤ S^2 := by
    calc _ ≤ Real.pi*((c^2/2+K/4)*S^2) := by
           apply mul_le_mul_of_nonneg_left _ Real.pi_pos.le
           calc _ = ‖b‖^2*(C-1)+(‖b‖^2-(z*b^2).re) := by ring
                _ ≤ _ := (add_le_add t4 (dif.trans t5)).trans_eq (by ring)
         _ ≤ S^2 := by nlinarith [mul_nonneg (sub_nonneg.mpr coeff) (sq_nonneg S)]
  have vr : v.re = Real.pi*(z*b^2).re := by dsimp [v];rw [mul_assoc];simp only [Complex.mul_re,Complex.ofReal_re,Complex.ofReal_im,zero_mul,sub_zero]
  have vn : ‖v‖ = Real.pi*‖b‖^2 := by dsimp [v]; rw [norm_mul,norm_mul,hu,mul_one,norm_pow,Complex.norm_real,Real.norm_eq_abs,abs_of_pos Real.pi_pos]
  have vv : ‖v-2‖^2 = ‖v‖^2-4*v.re+4 := by rw [Complex.sq_norm,Complex.sq_norm];simp [Complex.normSq_apply];ring
  have pc : ‖v‖≤1 := by rw [vn];dsimp [c] at bnc;nlinarith [mul_nonneg Real.pi_pos.le (sub_nonneg.mpr bnc),Real.pi_lt_d2]
  have tt : ‖v-2‖ ≤ 2*C-‖v‖ := by
    apply le_of_sq_le_sq _ (by linarith);rw [vv,vr,vn];nlinarith only [key,sc]
  unfold Focal;rw [hu,mul_one];change _+‖v-2‖≤2*C;rw [vn] at tt;linarith

private noncomputable def absTerm (m k : ℕ) : ℝ := (1/2:ℝ)^(2*k+m)/(k.factorial*(k+m).factorial)
private theorem boundTermSmall (m k : ℕ) {z:ℂ} (hz : ‖z‖ ≤ 1) : ‖term m k z‖ ≤ absTerm m k := by
  simp only [term,absTerm,norm_div,norm_mul,norm_pow,norm_neg,norm_one,one_pow,one_mul,Complex.norm_ofNat,Complex.norm_natCast]
  gcongr

private theorem besselRem (m N : ℕ) {z:ℂ} (hz : ‖z‖ ≤ 1) :
    ‖besselJNat m z-∑ k ∈ Finset.range N,term m k z‖ ≤
    absTerm m N / (1-1/(4*((N:ℝ)+1)*(N+m+1))) := by
  let q : ℝ := 1/(4*((N:ℝ)+1)*(N+m+1))
  have qp : 0 ≤ q := by dsimp [q];positivity
  have ql : q < 1 := by dsimp [q];rw [div_lt_one (by positivity)];nlinarith only [Nat.cast_nonneg (α:=ℝ) N,Nat.cast_nonneg (α:=ℝ) m,mul_nonneg (Nat.cast_nonneg (α:=ℝ) N) (Nat.cast_nonneg (α:=ℝ) m),sq_nonneg (N:ℝ)]
  have hrec (k : ℕ) : absTerm m (k+1) = absTerm m k * (1/(4*((k:ℝ)+1)*(k+m+1))) := by
    unfold absTerm;rw [show 2*(k+1)+m=2*k+m+2 by omega,show k+1+m=k+m+1 by omega,pow_add, Nat.factorial_succ,Nat.factorial_succ (k+m)];push_cast;field_simp;ring
  have hseq (k : ℕ) : absTerm m (k+N) ≤ q^k*absTerm m N := by
    induction k with
    | zero => simp
    | succ k ih =>
      rw [show k+1+N=(k+N)+1 by omega,hrec,pow_succ]
      calc _ ≤ (q^k*absTerm m N)*q := by
               apply mul_le_mul ih _ (by positivity) (by dsimp [absTerm];positivity)
               dsimp [q];gcongr <;> linarith [Nat.cast_nonneg (α:=ℝ) k]
           _ = _ := by ring
  have sm := (summable_geometric_of_lt_one qp ql).mul_right (absTerm m N)
  have eq : besselJNat m z = (∑ k ∈ Finset.range N, term m k z) + ∑' k, term m (k+N) z :=
    ((summTerm m z).sum_add_tsum_nat_add N).symm
  rw [eq,add_sub_cancel_left]
  calc _ ≤ ∑' k, ‖term m (k+N) z‖ := norm_tsum_le_tsum_norm (summable_norm_iff.mpr ((summable_nat_add_iff N).2 (summTerm m z)))
       _ ≤ ∑' k, q^k * absTerm m N := by apply (summable_norm_iff.mpr ((summable_nat_add_iff N).2 (summTerm m z))).tsum_le_tsum _ sm; intro k;exact (boundTermSmall _ _ hz).trans (hseq k)
       _ = _ := by rw [tsum_mul_right,tsum_geometric_of_lt_one qp ql];dsimp [q];ring

private noncomputable def P0 (z : ℂ) := -(3/8:ℂ)*z+(5/96:ℂ)*z^3
private noncomputable def P1 (z : ℂ) := (1/2:ℂ)-(3/16:ℂ)*z^2
private theorem approxSeeds {z : ℂ} (hz : ‖z‖≤1) :
    ‖seed 0 z-P0 z‖ ≤ 1/400 ∧ ‖seed 1 z-P1 z‖ ≤ 1/72 ∧
    ‖deriv (fun w => seed 0 w-P0 w) z‖ ≤ 1/80 ∧
    ‖deriv (fun w => seed 1 w-P1 w) z‖ ≤ 1/18 := by
  let r0 := besselJNat 0 z-((1:ℂ)-z^2/4)
  let r1 := besselJNat 1 z-(z/2-z^3/16)
  let r2 := besselJNat 2 z-z^2/8
  let r3 := besselJNat 3 z-z^3/48
  have h0 : ‖r0‖ ≤ 9/560 := by
    convert besselRem 0 2 hz using 1 <;> norm_num [r0,Finset.sum_range_succ,term,absTerm,Nat.factorial] <;>ring
  have h1 : ‖r1‖ ≤ 1/376 := by
    convert besselRem 1 2 hz using 1 <;> norm_num [r1,Finset.sum_range_succ,term,absTerm,Nat.factorial] <;>ring
  have h2 : ‖r2‖ ≤ 1/93 := by
    convert besselRem 2 1 hz using 1 <;> norm_num [r2,Finset.sum_range_succ,term,absTerm,Nat.factorial] <;>ring
  have h3 : ‖r3‖ ≤ 5/3744 := by
    convert besselRem 3 1 hz using 1 <;> norm_num [r3,Finset.sum_range_succ,term,absTerm,Nat.factorial] <;>ring
  have h4 := natSmall 4 hz;norm_num [Nat.factorial] at h4
  have e0 : seed 0 z-P0 z=(r3-3*r1)/4 := by dsimp [seed,P0,r1,r3];ring
  have e1 : seed 1 z-P1 z=(r0-r2)/2 := by dsimp [seed,P1,r0,r2];ring
  have b0 : ‖seed 0 z-P0 z‖ ≤ 1/400 := by
    have ht := norm_sub_le r3 (3*r1);rw [norm_mul,Complex.norm_ofNat] at ht
    rw [e0,norm_div,Complex.norm_ofNat];linarith
  have b1 : ‖seed 1 z-P1 z‖ ≤ 1/72 := by
    rw [e1,norm_div,Complex.norm_ofNat];linarith [norm_sub_le r0 r2]
  refine ⟨b0,b1,?_,?_⟩
  · have hd : HasDerivAt (fun w => seed 0 w-P0 w) ((4*r2-3*r0-besselJNat 4 z)/8) z := by
      have hp : HasDerivAt P0 (-(3/8:ℂ)+(5/32:ℂ)*z^2) z := by
        apply (((hasDerivAt_id z).const_mul (-(3/8:ℂ))).add (((hasDerivAt_id z).pow 3).const_mul (5/96:ℂ))).congr_deriv;simp;ring
      apply (((((derivNext 2 z).sub ((derivNext 0 z).const_mul 3)).div_const 4).sub hp)).congr_deriv
      dsimp [r0,r2];ring
    rw [hd.deriv,norm_div,Complex.norm_ofNat]
    have a := norm_sub_le (4*r2-3*r0) (besselJNat 4 z);have b := norm_sub_le (4*r2) (3*r0)
    rw [norm_mul,norm_mul,Complex.norm_ofNat,Complex.norm_ofNat] at b;linarith
  · have hd : HasDerivAt (fun w => seed 1 w-P1 w) (seed 0 z-P0 z + (5/96:ℂ)*z^3) z := by
      have hp : HasDerivAt P1 (-(3/8:ℂ)*z) z := by
        apply ((hasDerivAt_const z (1/2:ℂ)).sub (((hasDerivAt_id z).pow 2).const_mul (3/16:ℂ))).congr_deriv;simp;ring
      apply (((((derivZero z).sub (derivNext 1 z)).div_const 2).sub hp)).congr_deriv
      dsimp [P0,seed];ring
    rw [hd.deriv];apply (norm_add_le _ _).trans
    rw [norm_mul,norm_pow];norm_num;nlinarith [pow_le_one₀ (norm_nonneg z) hz (n:=3)]

private def axisLin (z b : ℂ) : ℝ := z.im*b.re+(1+z.re)*b.im

private theorem focalOfLin {b : ℂ → ℂ} {z : ℂ} (hu : ‖z‖=1) (hx : 1/3≤z.re) (hy : 0≤z.im)
    {c k : ℝ} (hc : ‖b z‖ ≤ c) (hk : |axisLin z (b z)| ≤ k*z.im)
    (coef : Real.pi*(c^2/2+3*k^2/16) ≤ 1) (small : Real.pi*c^2≤2) : Focal b z := by
  let C := Real.cosh (2*z.im);let S := Real.sinh (2*z.im)
  let v := (Real.pi:ℂ)*z*(b z)^2
  have cs : C^2-S^2=1 := Real.cosh_sq_sub_sinh_sq _
  have c1 : 1 ≤ C := Real.one_le_cosh _
  have sh : 2*z.im ≤ S := Real.self_le_sinh_iff.mpr (by linarith)
  have s4 : z.im^2 ≤ S^2/4 := by nlinarith [mul_nonneg (by linarith : 0≤S-2*z.im) (by linarith : 0≤S+2*z.im)]
  have c2 : C-1≤S^2/2 := by nlinarith [sq_nonneg (C-1)]
  have zu : z.re^2+z.im^2=1 := by have h:=Complex.sq_norm z;rw [hu] at h;simpa [Complex.normSq_apply,sq] using h.symm
  have id : (1+z.re)*(‖b z‖^2-(z*(b z)^2).re)=(axisLin z (b z))^2 := by
    rw [Complex.sq_norm,Complex.normSq_apply,pow_two,Complex.mul_re,Complex.mul_re,Complex.mul_im];unfold axisLin
    linear_combination -(b z).re^2 * zu
  have k2 := pow_le_pow_left₀ (abs_nonneg _) hk 2
  rw [sq_abs] at k2
  have dif : ‖b z‖^2-(z*(b z)^2).re ≤ 3*k^2*z.im^2/4 := by
    apply (mul_le_mul_iff_right₀ (by linarith : 0<1+z.re)).mp
    rw [id]; nlinarith [mul_nonneg (by linarith : 0≤3*z.re-1) (sq_nonneg (k*z.im))]
  have hb2 := pow_le_pow_left₀ (norm_nonneg _) hc 2
  have t := mul_le_mul hb2 c2 (sub_nonneg.mpr c1) (sq_nonneg c)
  have tt := mul_le_mul_of_nonneg_left s4 (by positivity : 0≤3*k^2/4)
  have key : Real.pi*(‖b z‖^2*C-(z*(b z)^2).re) ≤ S^2 := by
    calc _ ≤ Real.pi*((c^2/2+3*k^2/16)*S^2) := by
           apply mul_le_mul_of_nonneg_left _ Real.pi_pos.le;nlinarith only [t,tt,dif]
         _ ≤ S^2 := by nlinarith only [mul_nonneg (sub_nonneg.mpr coef) (sq_nonneg S)]
  have vr : v.re = Real.pi*(z*(b z)^2).re := by dsimp [v];rw [mul_assoc];simp [Complex.mul_re]
  have vn : ‖v‖ = Real.pi*‖b z‖^2 := by dsimp [v];rw [norm_mul,norm_mul,hu,mul_one,norm_pow,Complex.norm_real,Real.norm_eq_abs,abs_of_pos Real.pi_pos]
  have vv : ‖v-2‖^2 = ‖v‖^2-4*v.re+4 := by rw [Complex.sq_norm,Complex.sq_norm];simp [Complex.normSq_apply];ring
  have pc : ‖v‖≤2 := by rw [vn]; exact (mul_le_mul_of_nonneg_left hb2 Real.pi_pos.le).trans small
  have vt : ‖v-2‖ ≤ 2*C-‖v‖ := by
    apply le_of_sq_le_sq _ (by linarith);rw [vv,vr,vn];nlinarith only [key,cs]
  unfold Focal;rw [hu,mul_one];change _+‖v-2‖≤2*C;rw [vn] at vt;linarith

private theorem focalSmallRe (j : ℕ) (z : ℂ) (hu : ‖z‖=1) (hx : 0≤z.re) (hx' : z.re≤1/3) (hy : 0≤z.im) : Focal (seed j) z := by
  have zu : z.re^2+z.im^2=1 := by have h:=Complex.sq_norm z;rw [hu] at h;simpa [Complex.normSq_apply,sq] using h.symm
  have y2 : 8/9 ≤ z.im^2 := by nlinarith [mul_nonneg (by linarith : 0≤1/3-z.re) (by linarith : 0≤1/3+z.re)]
  have sh := Real.self_le_sinh_iff.mpr hy
  have cs := Real.cosh_sq_sub_sinh_sq z.im
  have bn := pow_le_pow_left₀ (norm_nonneg _) (seedSmall j hu.le) 2
  have pc : Real.pi*‖seed j z‖^2 ≤ 2*z.im^2 := by nlinarith [mul_nonneg (sub_nonneg.mpr bn) Real.pi_pos.le, Real.pi_lt_d2]
  have h := norm_sub_le ((Real.pi:ℂ)*z*(seed j z)^2) 2
  rw [norm_mul,norm_mul,hu,mul_one,Complex.norm_real,Real.norm_eq_abs,abs_of_pos Real.pi_pos,norm_pow,Complex.norm_ofNat] at h
  unfold Focal;rw [hu,mul_one,Real.cosh_two_mul];nlinarith [mul_nonneg (sub_nonneg.mpr sh) (by linarith : 0≤Real.sinh z.im+z.im)]

private theorem residualLin {f : ℂ → ℂ} (df : Differentiable ℂ f) (sym : ∀ w, f (conj w)=conj (f w))
    {a d : ℝ} (hf : ∀ w, ‖w‖ ≤ 1 → ‖f w‖ ≤ a) (hd : ∀ w, ‖w‖≤1 → ‖deriv f w‖ ≤ d)
    (z : ℂ) (hz : ‖z‖=1) (hx : 0≤z.re) (hy : 0≤z.im) : |axisLin z (f z)| ≤ (a+2*d)*z.im := by
  have h := (convex_closedBall (0:ℂ) (1:ℝ)).norm_image_sub_le_of_norm_deriv_le (𝕜:=ℂ) (f:=f)
    (fun w _ => df w) (fun w hw => hd w (by simpa [Metric.mem_closedBall] using hw))
    (x:=conj z) (y:=z) (by simpa [Metric.mem_closedBall] using hz.le) (by simpa [Metric.mem_closedBall] using hz.le)
  rw [sym,normSubConj,normSubConj,abs_of_nonneg hy] at h
  have re := (Complex.abs_re_le_norm (f z)).trans (hf z hz.le)
  have rx := (Complex.abs_re_le_norm z).trans_eq hz
  rw [abs_of_nonneg hx] at rx
  unfold axisLin
  calc _ ≤ |z.im*(f z).re|+|(1+z.re)*(f z).im| := abs_add_le _ _
       _ ≤ z.im*a+2*(d*z.im) := by rw [abs_mul,abs_mul,abs_of_nonneg hy,abs_of_nonneg (by linarith : 0≤1+z.re)];gcongr <;> linarith
       _ = _ := by ring

private theorem focalLow (j : ℕ) (hj : j≤1) (z : ℂ) (hx : 0≤z.re) (hy : 0≤z.im) (hu : ‖z‖=1) : Focal (seed j) z := by
  rcases le_total z.re (1/3) with hs|hs
  · exact focalSmallRe _ _ hu hx hs hy
  have zu : z.re^2+z.im^2=1 := by have h:=Complex.sq_norm z;rw [hu] at h;simpa [Complex.normSq_apply,sq] using h.symm
  have x1 : z.re ≤ 1 := by nlinarith [sq_nonneg z.im]
  have x2 : z.re^2 ≤ 1 := by linarith [sq_nonneg z.im]
  have x3 : z.re^3 ≤ z.re := by nlinarith [mul_nonneg hx (sub_nonneg.mpr x2)]
  have hh := approxSeeds hu.le
  have axAdd (t w : ℂ) : axisLin z t = axisLin z w + axisLin z (t-w) := by simp [axisLin]; ring
  interval_cases j
  · apply focalOfLin hu hs hy (c:=7/16) (k:=33/32)
    · have h := norm_add_le (-(3/8:ℂ)*z) ((5/96:ℂ)*z^3)
      rw [norm_mul,norm_mul,norm_pow,hu] at h;norm_num at h
      have t := norm_sub_norm_le (seed 0 z) (P0 z)
      have hp : ‖P0 z‖≤41/96 := by simpa [P0,neg_mul] using h
      linarith [hh.1]
    · have hr := residualLin (f:=fun w => seed 0 w-P0 w) (a:=1/400) (d:=1/80)
        ((seedDiff 0).sub (by unfold P0;fun_prop)) (fun w=>by simp [P0,seedConj,map_ofNat])
        (fun _ hw=>(approxSeeds hw).1) (fun _ hw=>(approxSeeds hw).2.2.1) z hu hx hy
      have eq : axisLin z (P0 z) = z.im*((40*z.re^3+20*z.re^2-92*z.re-41)/96) := by
        norm_num [axisLin,P0,pow_succ,Complex.mul_re,Complex.mul_im,Complex.div_re,Complex.div_im,Complex.normSq_apply]
        linear_combination -(5/96)*z.im*(4*z.re+1)*zu
      have bp : |(40*z.re^3+20*z.re^2-92*z.re-41)/96| ≤ 1 := by
        rw [abs_le];constructor
        · nlinarith [mul_nonneg (sq_nonneg (z.re-3/4)) (by linarith : 0≤z.re+3/2),sq_nonneg (z.re-49/80)]
        · nlinarith
      rw [axAdd _ (P0 z),eq];apply (abs_add_le _ _).trans;rw [abs_mul,abs_of_nonneg hy]
      nlinarith only [mul_nonneg hy (sub_nonneg.mpr bp),hr,hy]
    · linarith [Real.pi_lt_d2]
    · linarith [Real.pi_lt_d2]
  · apply focalOfLin hu hs hy (c:=45/64) (k:=29/48)
    · have h := norm_sub_le (1/2:ℂ) ((3/16:ℂ)*z^2)
      rw [norm_mul,norm_pow,hu] at h;norm_num at h
      have t := norm_sub_norm_le (seed 1 z) (P1 z);change ‖P1 z‖≤ _ at h
      linarith [hh.2.1]
    · have hr := residualLin (f:=fun w => seed 1 w-P1 w) (a:=1/72) (d:=1/18)
        ((seedDiff 1).sub (by unfold P1;fun_prop)) (fun w=>by simp [P1,seedConj,map_ofNat])
        (fun _ hw=>(approxSeeds hw).2.1) (fun _ hw=>(approxSeeds hw).2.2.2) z hu hx hy
      have eq : axisLin z (P1 z) = z.im*((11-6*z.re-12*z.re^2)/16) := by
        norm_num [axisLin,P1,pow_succ,Complex.mul_re,Complex.mul_im,Complex.div_re,Complex.div_im,Complex.normSq_apply]
        linear_combination (3/16)*z.im*zu
      have bp : |(11-6*z.re-12*z.re^2)/16| ≤ 23/48 := by
        rw [abs_le];constructor <;> nlinarith [mul_nonneg (sub_nonneg.mpr hs) (by linarith : 0≤z.re+1/3)]
      rw [axAdd _ (P1 z),eq];apply (abs_add_le _ _).trans;rw [abs_mul,abs_of_nonneg hy]
      nlinarith only [mul_nonneg hy (sub_nonneg.mpr bp),hr,hy]
    · linarith [Real.pi_lt_d2]
    · linarith [Real.pi_lt_d2]
/-- The normalized seed on the positive real exterior ray has modulus at most one. -/
def H1 : Prop := ∀ (j : ℕ) (x : ℝ), 1 ≤ x → Real.pi*x*(match j with
    | 0 => ‖(besselJNat 3 x - 3*besselJNat 1 x)/4‖
    | n+1 => ‖(besselJNat n x - besselJNat (n+2) x)/2‖)^2 ≤ 2

/-- One real-variable inequality for the maximum of just two modified Bessel profiles. -/
def H2 : Prop := ∀ y : ℝ, 1 ≤ y →
  let z : ℂ := (y:ℂ)*Complex.I
  Real.pi*y*(max ‖besselJNat 1 z‖ ‖(besselJNat 0 z-besselJNat 2 z)/2‖)^2*Real.cosh (2*y) ≤ (Real.sinh (2*y))^2

theorem fromBoundaries : H1 → H2 → type_of% @OMA.S_mo_485404.main := by
  intro h₁ h₂
  have boundary (j : ℕ) (w : ℂ) (hw : Exterior w) (edge : Edge w) : OnEllipse (seed j) w := by
    obtain ⟨x,y,r⟩ := hw
    rcases edge with hi|hr|hu
    · have ew : w = (w.im:ℂ)*I := by rw [←w.re_add_im];simp [hi]
      have yy : 1≤w.im := by
        rw [ew] at r
        simpa [abs_of_nonneg y] using r
      simpa only [←ew] using imagEllipse j w.im yy (h₂ w.im yy)
    · have ew : w = (w.re:ℂ) := Complex.ext (by simp) (by simpa using hr)
      have xx : 1≤w.re := by
        rw [ew] at r
        simpa [abs_of_nonneg x] using r
      simpa only [←ew] using realEllipse j w.re xx (by
        cases j with
        | zero => exact h₁ 0 w.re xx
        | succ n => exact h₁ (n+1) w.re xx)
    · apply ellipseOfFocal y
      rcases j with _|_|n
      · exact focalLow 0 (by decide) w x y hu
      · exact focalLow 1 (by decide) w x y hu
      · exact focalHigh n w x y hu
  apply fromSeeds
  · intro n z hz
    rw [(derivNext n z).deriv]
    simpa [seed,div_eq_mul_inv,mul_comm] using seedBound (n+1) (boundary _) z hz
  · intro z hz
    have e : deriv (besselJNat 1) = fun w => (1/2:ℂ)*(besselJNat 0 w-besselJNat 2 w) := funext fun w => (derivNext 0 w).deriv
    have hd : HasDerivAt (fun w => (1/2:ℂ)*(besselJNat 0 w-besselJNat 2 w)) (seed 0 z) z := by
      apply (((derivZero z).sub (derivNext 1 z)).const_mul (1/2:ℂ)).congr_deriv
      dsimp [seed];ring
    rw [show 2=1+1 by rfl,iteratedDeriv_succ',iteratedDeriv_one,e,hd.deriv]
    exact seedBound 0 (boundary 0) z hz

end OMA.Bessel485404

/- Real recurrences and the convolution of two factorial series. -/
namespace OMA.Bessel485404
open OMA.S_mo_485404

noncomputable def rJ (n : ℕ) (x : ℝ) : ℝ := (besselJNat n x).re

theorem ofReal_rJ (n : ℕ) (x : ℝ) : (rJ n x : ℂ) = besselJNat n x := by
  apply Complex.conj_eq_iff_re.mp
  simpa using (natConj n (x : ℂ)).symm

theorem rJder (n : ℕ) (x : ℝ) :
    HasDerivAt (rJ (n+1)) ((rJ n x-rJ (n+2) x)/2) x := by
  apply (derivNext n (x : ℂ)).real_of_complex.congr_deriv
  rw [← ofReal_rJ, ← ofReal_rJ]
  simp
  ring

theorem rJder0 (x : ℝ) : HasDerivAt (rJ 0) (-rJ 1 x) x := by
  apply (derivZero (x : ℂ)).real_of_complex.congr_deriv
  rw [Complex.neg_re]
  rfl

noncomputable def rJT (m : ℕ) (x : ℝ) (k : ℕ) : ℝ :=
  (-1:ℝ)^k * (x/2)^(2*k+m) / ((k.factorial:ℝ)*(k+m).factorial)

theorem rJTsum (m : ℕ) (x : ℝ) : HasSum (rJT m x) (rJ m x) := by
  rw [← Complex.hasSum_ofReal, ofReal_rJ]
  exact ((summTerm m x).hasSum).congr_fun (fun k => by simp [term, rJT])

theorem rJTnext (m k : ℕ) (x : ℝ) :
    x * (rJT m x (k+1) + rJT (m+2) x k) = 2 * ((m:ℝ)+1) * rJT (m+1) x (k+1) := by
  unfold rJT
  rw [show 2*(k+1)+m=2*k+m+2 by omega, show 2*k+(m+2)=2*k+m+2 by omega,
    show 2*(k+1)+(m+1)=2*k+m+3 by omega, show k+1+m=k+m+1 by omega,
    show k+1+(m+1)=k+m+2 by omega, show k+(m+2)=k+m+2 by omega]
  field_simp [Nat.factorial_ne_zero]
  simp [Nat.factorial_succ, pow_succ]
  ring

theorem rJrec (n : ℕ) (x : ℝ) :
    x*(rJ n x+rJ (n+2) x) = 2*((n:ℝ)+1)*rJ (n+1) x := by
  have hn := (hasSum_nat_add_iff' 1).2 (rJTsum n x)
  have hm := (hasSum_nat_add_iff' 1).2 (rJTsum (n+1) x)
  have h := (((hn.add (rJTsum (n+2) x)).mul_left x).congr_fun
    (g := fun k => 2*((n:ℝ)+1)*rJT (n+1) x (k+1)) (fun k => (rJTnext n k x).symm)).unique
      (hm.mul_left (2*((n:ℝ)+1)))
  simp only [Finset.sum_range_one] at h
  have h0 : x * rJT n x 0 = 2*((n:ℝ)+1)*rJT (n+1) x 0 := by
    simp [rJT, pow_succ, Nat.factorial_succ]
    field_simp
  linarith

noncomputable def sqBase (m : ℕ) (x : ℝ) (k : ℕ) : ℝ :=
  (-1:ℝ)^k * (x/2)^(2*(k+m)) / ((k+m).factorial:ℝ)^2

theorem rJTmul (m : ℕ) (x : ℝ) (i j : ℕ) :
    rJT m x i * rJT m x j =
    sqBase m x (i+j) * (((i+j+m).choose i : ℝ) * ((i+j+m).choose j : ℝ)) := by
  have h₁ : (((i+j+m).choose i : ℝ) * i.factorial * (j+m).factorial) =
      ((i+j+m).factorial : ℝ) := by
    exact_mod_cast (show (i+j+m).choose i * i.factorial * (j+m).factorial =
      (i+j+m).factorial by simpa [show i+j+m-i=j+m by omega] using
        (Nat.choose_mul_factorial_mul_factorial (show i ≤ i+j+m by omega)))
  have h₂ : (((i+j+m).choose j : ℝ) * j.factorial * (i+m).factorial) =
      ((i+j+m).factorial : ℝ) := by
    exact_mod_cast (show (i+j+m).choose j * j.factorial * (i+m).factorial =
      (i+j+m).factorial by simpa [show i+j+m-j=i+m by omega] using
        (Nat.choose_mul_factorial_mul_factorial (show j ≤ i+j+m by omega)))
  unfold rJT sqBase
  rw [show 2*(i+j+m)=2*i+m+(2*j+m) by omega, pow_add (x/2), pow_add (-1:ℝ)]
  field_simp [Nat.factorial_ne_zero]
  have h := congrArg₂ (· * ·) h₁ h₂
  rw [← sq] at h
  rw [← h]
  ring

theorem rJSqSum (m : ℕ) (x : ℝ) :
    HasSum (fun k => sqBase m x k * ((2*(k+m)).choose k : ℝ)) (rJ m x ^ 2) := by
  have ht := rJTsum m x
  have hs := hasSum_sum_range_mul_of_summable_norm ht.summable.norm ht.summable.norm
  rw [ht.tsum_eq, ← sq] at hs
  apply hs.congr_fun
  intro k
  rw [two_mul, Nat.add_choose_eq,
    Finset.Nat.sum_antidiagonal_eq_sum_range_succ (fun i j => (k+m).choose i * (k+m).choose j)]
  simp only [Nat.cast_sum, Nat.cast_mul, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro i hi
  have hi' : i ≤ k := Nat.le_of_lt_succ (Finset.mem_range.mp hi)
  simpa [Nat.add_sub_of_le hi'] using (rJTmul m x i (k-i)).symm

theorem rJSqAdd (x : ℝ) (k : ℕ) :
    (-1:ℝ)^(k+1) * (↑(Nat.choose (2*(k+1)) (k+1)) : ℝ) /
      (4^(k+1) * (((k+1).factorial:ℝ)^2) * ((k:ℝ)+1+1)) * x^(2*(k+1)) =
    sqBase 0 x (k+1) * ((2*(k+1+0)).choose (k+1) : ℝ) +
      sqBase 1 x k * ((2*(k+1)).choose k : ℝ) := by
  have h : (((2*(k+1)).choose (k+1):ℝ) * ((k:ℝ)+1)) =
      ((2*(k+1)).choose k:ℝ) * ((k:ℝ)+1+1) := by
    exact_mod_cast (show (2*(k+1)).choose (k+1) * (k+1) =
      (2*(k+1)).choose k * (k+1+1) by
      rw [Nat.choose_succ_right_eq, show 2*(k+1)-k=k+1+1 by omega])
  simp only [sqBase, Nat.add_zero, div_pow, pow_mul (2:ℝ),
    show (2:ℝ)^2 = 4 by norm_num, pow_succ (-1:ℝ)]
  field_simp [Nat.factorial_ne_zero]
  linear_combination x^(2*(k+1))*h

theorem rJsum (x : ℝ) :
    HasSum (fun k : ℕ => (-1:ℝ)^k * (↑(Nat.choose (2*k) k) : ℝ) /
      (4^k * ((k.factorial:ℝ)^2) * ((k:ℝ)+1)) * x^(2*k)) (rJ 0 x ^2 + rJ 1 x ^2) := by
  have h₀ := (hasSum_nat_add_iff' 1).2 (rJSqSum 0 x)
  apply (hasSum_nat_add_iff' 1).mp
  rw [Finset.sum_range_one] at h₀ ⊢
  have h := h₀.add (rJSqSum 1 x)
  have hb : sqBase 0 x 0 * ((2*(0+0)).choose 0 : ℝ) = 1 := by norm_num [sqBase]
  rw [hb, sub_add_eq_add_sub] at h
  norm_num
  apply h.congr_fun
  intro k
  simpa only [Nat.cast_add, Nat.cast_one] using rJSqAdd x k

noncomputable def rU (n : ℕ) (x : ℝ) : ℝ := (rJ n x - rJ (n+2) x) / 2

theorem rUcont (n : ℕ) : Continuous (rU n) := by
  have hj (m : ℕ) : Continuous (rJ m) :=
    Complex.continuous_re.comp ((natDiff m).continuous.comp Complex.continuous_ofReal)
  exact ((hj n).sub (hj (n+2))).div_const 2

theorem rUeq (n : ℕ) (x : ℝ) (hx : 0 < x) :
    rU n x = ((n:ℝ)+1) * rJ (n+1) x / x - rJ (n+2) x := by
  unfold rU
  field_simp
  linear_combination rJrec n x

theorem rUder (n : ℕ) (x : ℝ) (hx : 0 < x) :
    HasDerivAt (rU n) (-rU n x / x - (1 - ((n:ℝ)+1)^2 / x^2) * rJ (n+1) x) x := by
  have hi : HasDerivAt (fun y : ℝ => y) 1 x := hasDerivAt_id x
  have h₁ : HasDerivAt (rJ (n+1)) (rU n x) x := rJder n x
  have h₂ : HasDerivAt (rJ (n+2))
      (rJ (n+1) x - (((n:ℝ)+1)+1) * rJ (n+2) x / x) x := by
    apply (rJder (n+1) x).congr_deriv
    have h := rJrec (n+1) x
    push_cast at h
    field_simp
    linear_combination -h
  have hd := (((h₁.const_mul ((n:ℝ)+1)).div hi hx.ne').sub h₂)
  apply (hd.congr_deriv _).congr_of_eventuallyEq
  · filter_upwards [lt_mem_nhds hx] with y hy using rUeq n y hy
  · rw [rUeq n x hx]
    field_simp
    ring

end OMA.Bessel485404

/- Gaussian averaging and the sharp bound along an unbounded sequence. -/
namespace OMA.Bessel485404
open MeasureTheory Real Set Filter Topology
noncomputable section
def binGauss (k : ℕ) : ℝ := ((2*k).choose k : ℝ) / 4^k

theorem wallMoment (k : ℕ) :
    ∫ t in (0:ℝ)..π/2, sin t ^ (2*k) = π/2 * binGauss k := by
  induction k with
  | zero => simp [binGauss]
  | succ k ih =>
    rw [Nat.mul_succ,integral_sin_pow,ih]
    simp [Real.cos_pi_div_two,Real.sin_zero]
    have fac (n : ℕ) : binGauss n =
        ((2*n).factorial:ℝ)/((n.factorial:ℝ)*n.factorial)/4^n := by
      rw [binGauss,Nat.cast_choose ℝ (by omega),show 2*n-n=n by omega]
    rw [fac,fac,Nat.mul_succ,Nat.factorial_succ (2*k+1),Nat.factorial_succ (2*k),
        Nat.factorial_succ k, pow_succ]
    push_cast
    field_simp
    <;> ring

theorem sinMoment (k : ℕ) :
    (∫ t in (0:ℝ)..π/2, sin t ^ (2*k) * cos t ^ 2) =
      π/4 * (binGauss k / (k+1)) := by
  have e : (fun t : ℝ => sin t ^ (2*k) * cos t ^ 2) =
      fun t : ℝ => sin t ^ (2*k) - sin t ^ (2*k+2) := by
    funext t
    rw [pow_add, show cos t ^ 2 = 1 - sin t ^ 2 by linarith [sin_sq_add_cos_sq t]]
    ring
  rw [e,intervalIntegral.integral_sub (by apply Continuous.intervalIntegrable;fun_prop) (by apply Continuous.intervalIntegrable;fun_prop),integral_sin_pow,wallMoment]
  simp [Real.cos_pi_div_two,Real.sin_zero]
  push_cast
  field_simp
  <;> ring

theorem expMoment (k : ℕ) :
    (∫ t : ℝ in Ioi 0, t ^ (2*k+1) * exp (-(t^2))) = k.factorial / 2 := by
  have h := integral_rpow_mul_exp_neg_rpow (p:=2) (q:=↑(2*k+1 : ℕ))
    (by norm_num) (by linarith [Nat.cast_nonneg (α := ℝ) (2*k+1)])
  rw [show ((↑(2*k+1 : ℕ):ℝ)+1)/2 = k+1 by push_cast;ring,Gamma_nat_eq_factorial] at h
  simpa only [rpow_natCast,rpow_two,div_eq_mul_inv,one_mul,mul_comm] using h

theorem intMoment (k : ℕ) :
    IntegrableOn (fun t : ℝ => t ^ (2*k+1) * exp (-(t^2))) (Ioi 0) := by
  have h := integrableOn_rpow_mul_exp_neg_mul_sq (s:=↑(2*k+1:ℕ)) (b:=1)
    (by norm_num) (by linarith [Nat.cast_nonneg (α := ℝ) (2*k+1)])
  simpa only [rpow_natCast,neg_one_mul] using h

theorem binGaussSummable (R : ℝ) :
    Summable fun k : ℕ => (-R^2)^k/k.factorial * (binGauss k / (k+1)) := by
  apply Summable.of_norm_bounded (Real.summable_pow_div_factorial (R^2))
  intro k
  have hb : binGauss k ≤ 1 := by
    rw [binGauss,div_le_iff₀ (by positivity),one_mul]
    have hc := Nat.choose_le_two_pow (2*k) k
    rw [pow_mul] at hc
    norm_num at hc
    exact_mod_cast hc
  have hp : 0 ≤ binGauss k := by unfold binGauss; positivity
  rw [Real.norm_eq_abs,abs_mul,abs_div,abs_pow,abs_neg,abs_of_nonneg (sq_nonneg _),
    abs_of_nonneg (by positivity : (0:ℝ) ≤ k.factorial),
    abs_of_nonneg (by positivity : (0:ℝ) ≤ binGauss k / (k+1))]
  apply mul_le_of_le_one_right (by positivity)
  rw [div_le_iff₀ (by positivity)]
  linarith [Nat.cast_nonneg (α := ℝ) k]

theorem integrateAtoms {s : Set ℝ} (hs : MeasurableSet s)
    (f : ℕ → ℝ → ℝ) (c w : ℕ → ℝ)
    (hi : ∀ n, IntegrableOn (f n) s)
    (hp : ∀ n, ∀ t ∈ s, 0 ≤ f n t)
    (he : ∀ n, c n * (∫ t in s, f n t) = w n)
    (hw : Summable w) :
    (∫ t in s, ∑' n, c n * f n t) = ∑' n, w n := by
  rw [←integral_tsum_of_summable_integral_norm (F:=fun n t => c n * f n t)
    (fun n => (hi n).const_mul (c n))]
  · simp_rw [integral_const_mul,he]
  · refine hw.norm.congr ?_
    intro n
    rw [← he, norm_mul]
    have hn : 0 ≤ ∫ t in s, f n t := integral_nonneg_of_ae
      ((ae_restrict_iff' hs).mpr (Eventually.of_forall (hp n)))
    rw [Real.norm_eq_abs (∫ t in s, f n t), abs_of_nonneg hn,←integral_const_mul]
    apply setIntegral_congr_fun hs
    intro t ht
    dsimp only
    rw [norm_mul,Real.norm_eq_abs (f n t),abs_of_nonneg (hp n t ht)]

def normWeight (R : ℝ) (k : ℕ) : ℝ :=
  (-R^2)^k/k.factorial * (binGauss k / (k+1))

theorem angularEq (R : ℝ) :
    (∫ t in (0:ℝ)..π/2, exp (-R^2 * sin t ^ 2) * cos t ^ 2) =
      π/4 * (∑' k, normWeight R k) := by
  have h0 : 0 ≤ π/2 := by positivity
  have h := integrateAtoms (s:=Ioc (0:ℝ) (π/2)) measurableSet_Ioc
    (fun k t => sin t ^ (2*k) * cos t ^ 2)
    (fun k => (-R^2)^k/k.factorial)
    (fun k => π/4 * normWeight R k)
    (by
      intro k
      exact (by fun_prop : Continuous (fun t : ℝ => sin t ^ (2*k) * cos t ^ 2)).integrableOn_Icc.mono_set Ioc_subset_Icc_self)
    (by intro k t ht; rw [pow_mul];positivity)
    (by intro k; rw [←intervalIntegral.integral_of_le h0,sinMoment,normWeight]; ring)
    ((binGaussSummable R).mul_left (π/4))
  rw [intervalIntegral.integral_of_le h0, ←tsum_mul_left,←h]
  apply setIntegral_congr_fun measurableSet_Ioc
  intro t _
  dsimp only
  rw [Real.exp_eq_exp_ℝ,NormedSpace.exp_eq_tsum_div,←tsum_mul_right]
  apply tsum_congr
  intro k
  rw [mul_pow,pow_mul]
  ring

theorem gaussianEq (S : ℝ → ℝ) (hS : ∀ x, HasSum (fun k : ℕ =>
    (-1:ℝ)^k * (↑(Nat.choose (2*k) k) : ℝ) /
      (4^k * ((k.factorial:ℝ)^2) * ((k:ℝ)+1)) * x^(2*k)) (S x)) (R : ℝ) :
    (∫ t in Ioi (0:ℝ), t * exp (-(t^2)) * S (R*t)) =
      1/2 * (∑' k, normWeight R k) := by
  have h := integrateAtoms (s:=Ioi (0:ℝ)) measurableSet_Ioi
    (fun k t => t ^ (2*k+1) * exp (-(t^2)))
    (fun k => (-1:ℝ)^k * ((2*k).choose k : ℝ) /
      (4^k * ((k.factorial:ℝ)^2) * ((k:ℝ)+1)) * R^(2*k))
    (fun k => 1/2 * normWeight R k)
    intMoment (by intro k t ht; have ht' : 0 < t := ht; positivity)
    (by
      intro k
      rw [expMoment,normWeight,binGauss,pow_mul,neg_pow]
      field_simp
      <;> ring)
    ((binGaussSummable R).mul_left (1/2))
  rw [←tsum_mul_left,←h]
  apply setIntegral_congr_fun measurableSet_Ioi
  intro t _
  dsimp only
  rw [←(hS (R*t)).tsum_eq,←tsum_mul_left]
  apply tsum_congr
  intro k
  rw [mul_pow,pow_succ]
  ring


theorem angularBound (R : ℝ) (hR : 0 < R) :
    0 < π/4 * (∑' k, normWeight R k) ∧
    π/4 * (∑' k, normWeight R k) ≤ √π / R / 2 := by
  rw [←angularEq]
  have hi : 0 < π/2 := by positivity
  constructor
  · exact intervalIntegral.integral_pos hi (by fun_prop)
      (by intro x hx; positivity) ⟨0, ⟨le_rfl,hi.le⟩, by simp⟩
  have hc : (∫ t in (0:ℝ)..π/2, exp (-R^2 * sin t ^ 2) * cos t ^ 2)
      ≤ ∫ t in (0:ℝ)..π/2, exp (-R^2 * sin t ^ 2) * cos t := by
    apply intervalIntegral.integral_mono_on hi.le
      (by apply Continuous.intervalIntegrable; fun_prop)
      (by apply Continuous.intervalIntegrable; fun_prop)
    intro t ht
    have hz : 0 ≤ cos t := cos_nonneg_of_mem_Icc ⟨by linarith [ht.1],ht.2⟩
    gcongr
    nlinarith [cos_le_one t]
  apply hc.trans
  have ht := intervalIntegral.integral_comp_mul_deriv (a:=0) (b:=π/2)
    (f:=Real.sin) (f':=Real.cos) (g:=fun t : ℝ => exp (-R^2 * t ^ 2))
    (fun x _ => hasDerivAt_sin x) continuous_cos.continuousOn (by fun_prop)
  simp only [sin_zero,sin_pi_div_two,Function.comp_apply] at ht
  rw [ht,intervalIntegral.integral_of_le zero_le_one]
  have hg := integral_gaussian_Ioi (R^2)
  rw [sqrt_div pi_pos.le,sqrt_sq hR.le] at hg
  rw [←hg]
  apply setIntegral_mono_set (integrable_exp_neg_mul_sq (by positivity : 0 < R^2)).integrableOn
    (Eventually.of_forall (fun x => (exp_pos _).le))
  exact Eventually.of_forall fun _ h => h.1

theorem gaussianBound (S : ℝ → ℝ) (hS : ∀ x, HasSum (fun k : ℕ =>
    (-1:ℝ)^k * (↑(Nat.choose (2*k) k) : ℝ) /
      (4^k * ((k.factorial:ℝ)^2) * ((k:ℝ)+1)) * x^(2*k)) (S x)) (R : ℝ) (hR : 0 < R) :
    IntegrableOn (fun t => R * (t * exp (-(t^2)) * S (R*t))) (Ioi 0) ∧
    (∫ t in Ioi (0:ℝ), R * (t * exp (-(t^2)) * S (R*t))) ≤ 2/π * (√π/2) := by
  obtain ⟨hp,hb⟩ := angularBound R hR
  constructor
  · by_contra hn
    have he := integral_undef hn
    rw [integral_const_mul,gaussianEq S hS] at he
    have hz : 0 < ∑' k, normWeight R k := pos_of_mul_pos_right hp (by positivity)
    exact (ne_of_gt (by positivity)) he
  · rw [integral_const_mul,gaussianEq S hS]
    field_simp at hb ⊢
    linarith


theorem gaussianSmall (S : ℝ → ℝ) (hp : ∀ x, 0 ≤ S x)
    (hS : ∀ x, HasSum (fun k : ℕ =>
    (-1:ℝ)^k * (↑(Nat.choose (2*k) k) : ℝ) /
      (4^k * ((k.factorial:ℝ)^2) * ((k:ℝ)+1)) * x^(2*k)) (S x)) :
    ∀ L B : ℝ, 2/π < L → ∃ x : ℝ, B < x ∧ x * S x ≤ L := by
  intro L B hL
  by_contra! h
  have hl : 0 < L := lt_trans (by positivity) hL
  let δ := (L - 2/π) * (√π/2) / (2*L)
  have hδ : 0 < δ := by unfold δ; exact div_pos (mul_pos (sub_pos.mpr hL) (by positivity)) (by positivity)
  let R := (|B|+1)/δ
  have hr : 0 < R := by unfold R; positivity
  obtain ⟨hi, hu⟩ := gaussianBound S hS R hr
  let f (t : ℝ) := R * (t * exp (-(t^2)) * S (R*t))
  let g := (Ioc 0 δ).indicator (fun _ : ℝ => L)
  have hg : Integrable g volume := (integrable_indicator_iff measurableSet_Ioc).mpr
    (integrableOn_const (by rw [Real.volume_Ioc]; exact ENNReal.ofReal_ne_top))
  have hv : IntegrableOn (fun t : ℝ => L * exp (-1 * t^2)) (Ioi 0) :=
    ((integrable_exp_neg_mul_sq (by norm_num : (0:ℝ) < 1)).const_mul L).integrableOn
  have ht : (∫ t in Ioi (0:ℝ), L * exp (-1 * t^2)) ≤
      ∫ t in Ioi (0:ℝ), f t + g t := by
    apply setIntegral_mono_on hv (hi.add hg.integrableOn) measurableSet_Ioi
    intro t ht
    have ht0 : 0 < t := ht
    change L * exp (-1 * t^2) ≤ f t + g t
    rw [neg_one_mul]
    by_cases hh : t ≤ δ
    · rw [show g t = L from indicator_of_mem (s:=Ioc 0 δ) ⟨ht0,hh⟩ _]
      have hz : 0 ≤ f t := by have := hp (R*t); unfold f; positivity
      exact (mul_le_of_le_one_right hl.le (exp_le_one_iff.mpr (neg_nonpos.mpr (sq_nonneg _)))).trans
        (le_add_of_nonneg_left hz)
    · have htδ : δ < t := lt_of_not_ge hh
      have hBt : B < R*t := by
        have e : R*δ = |B|+1 := div_mul_cancel₀ _ hδ.ne'
        linarith [mul_lt_mul_of_pos_left htδ hr,le_abs_self B]
      rw [show g t = 0 from indicator_of_notMem (s:=Ioc 0 δ) (fun m => hh m.2) _,add_zero]
      unfold f
      exact (mul_le_mul_of_nonneg_right (h (R*t) hBt).le (exp_pos (-(t^2))).le).trans_eq (by ring)
  have hg' : (∫ t in Ioi (0:ℝ), g t) = δ*L := by
    unfold g
    rw [integral_indicator measurableSet_Ioc,Measure.restrict_restrict measurableSet_Ioc,
      inter_eq_left.mpr (show Ioc 0 δ ⊆ Ioi 0 from fun _ ht => ht.1),setIntegral_const,
      Real.volume_real_Ioc,sub_zero,max_eq_left hδ.le,smul_eq_mul]
  rw [integral_const_mul, integral_gaussian_Ioi, div_one, integral_add hi hg.integrableOn, hg'] at ht
  have hδ' : δ * L = (L - 2/π) * (√π/2) / 2 := by unfold δ;field_simp
  rw [hδ'] at ht
  linarith [mul_pos (sub_pos.mpr hL) (by positivity : 0 < √π/2)]
end
end OMA.Bessel485404

/- Monotone energies and the critical point argument. -/
namespace OMA.Bessel485404

noncomputable def energy (a d x j u : ℝ) :=
  (x + d/x)*u^2 + (1 + 3*d/x^2)*j*u + (x + (d-a+1/2)/x + d*(9/2-a)/x^3)*j^2

private theorem energyDeriv (a d : ℝ) (J u : ℝ → ℝ) (x : ℝ) (hx : 0 < x)
    (hJ : HasDerivAt J (u x) x)
    (hU : HasDerivAt u (-u x / x - (1 - a / x ^ 2) * J x) x) :
    HasDerivAt (fun y => energy a d y (J y) (u y))
      (((2*a - 1/2 - 4*d) / x^2 + d*(6*a - 27/2) / x^4) * J x ^ 2) x := by
  have hi : HasDerivAt (fun y : ℝ => y) 1 x := hasDerivAt_id x
  have ha := hi.add ((hasDerivAt_const x d).div hi hx.ne')
  have hb := (hasDerivAt_const x (1 : ℝ)).add
    ((hasDerivAt_const x (3*d)).div (hi.pow 2) (pow_ne_zero 2 hx.ne'))
  have hc := (hi.add ((hasDerivAt_const x (d-a+1/2)).div hi hx.ne')).add
    ((hasDerivAt_const x (d*(9/2-a))).div (hi.pow 3) (pow_ne_zero 3 hx.ne'))
  convert ((ha.mul (hU.pow 2)).add ((hb.mul hJ).mul hU)).add (hc.mul (hJ.pow 2)) using 1 <;> try rfl
  simp only [Pi.pow_apply, Pi.add_apply, Pi.div_apply, Pi.mul_apply]
  field_simp
  ring

private theorem energyBound (a d : ℝ) (J u : ℝ → ℝ)
    (hJ : ∀ x : ℝ, 0 < x → HasDerivAt J (u x) x)
    (hU : ∀ x : ℝ, 0 < x → HasDerivAt u (-u x / x - (1 - a / x ^ 2) * J x) x)
    (hlim : ∀ d L R : ℝ, 2 / Real.pi < L → ∃ y : ℝ, R < y ∧ energy a d y (J y) (u y) ≤ L)
    (x : ℝ) (hx : 0 < x)
    (hs : ∀ y : ℝ, x ≤ y → 0 ≤ (2*a - 1/2 - 4*d) / y^2 + d*(6*a - 27/2) / y^4) :
    energy a d x (J x) (u x) ≤ 2 / Real.pi := by
  let E := fun y : ℝ => energy a d y (J y) (u y)
  let D := fun y : ℝ => ((2*a - 1/2 - 4*d) / y^2 + d*(6*a - 27/2) / y^4) * J y ^ 2
  have hD (y : ℝ) (hy : y ∈ Set.Ici x) : HasDerivAt E (D y) y :=
    energyDeriv a d J u y (hx.trans_le hy) (hJ y (hx.trans_le hy)) (hU y (hx.trans_le hy))
  have hm : MonotoneOn E (Set.Ici x) :=
    monotoneOn_of_hasDerivWithinAt_nonneg (f' := D) (convex_Ici x)
      (fun y hy => (hD y hy).continuousAt.continuousWithinAt)
      (fun y hy => (hD y (interior_subset hy)).hasDerivWithinAt)
      (fun y hy => mul_nonneg (hs y (interior_subset hy)) (sq_nonneg _))
  by_contra! hc
  obtain ⟨L, hL, hLt⟩ := exists_between hc
  obtain ⟨y, hy, hE⟩ := hlim d L x hL
  exact hLt.not_ge ((hm (Set.mem_Ici.mpr le_rfl) (Set.mem_Ici.mpr hy.le) hy.le).trans hE)

private theorem energySquare (A B C u j : ℝ) (hA : 0 < A) (hD : 0 ≤ 4*A*C - B^2) :
    0 ≤ A*u^2 + B*j*u + C*j^2 := by
  apply le_of_mul_le_mul_left _ (show 0 < 4*A by positivity)
  rw [mul_zero, show 4*A * (A*u^2 + B*j*u + C*j^2) =
    (2*A*u + B*j)^2 + (4*A*C - B^2)*j^2 by ring]
  exact add_nonneg (sq_nonneg _) (mul_nonneg hD (sq_nonneg _))

private theorem energyControls (a d x j u : ℝ) (hx : 0 < x) (hd : 0 < d)
    (hdet : 0 ≤ 4*d-1 + (4*d-4*a-4)*(d/x^2) + (9-4*a)*(d/x^2)^2) :
    x*u^2 ≤ energy a d x j u := by
  rw [← sub_nonneg, energy, show (x + d/x)*u^2 + (1 + 3*d/x^2)*j*u +
      (x + (d-a+1/2)/x + d*(9/2-a)/x^3)*j^2 - x*u^2 =
      (d/x)*u^2 + (1 + 3*d/x^2)*j*u +
      (x + (d-a+1/2)/x + d*(9/2-a)/x^3)*j^2 by ring]
  apply energySquare _ _ _ _ _ (by positivity)
  convert hdet using 1
  field_simp
  ring

private theorem energyLargeDet (a d x : ℝ) (ha : 4 ≤ a) (hd : d = (a - 1/4)/2)
    (hx : a + 1/2 ≤ x^2) :
    0 ≤ 4*d-1 + (4*d-4*a-4)*(d/x^2) + (9-4*a)*(d/x^2)^2 := by
  have hd0 : 0 < d := by linarith
  have ha0 : 0 < a + 1/2 := by linarith
  let r := d / x^2
  let s := d / (a + 1/2)
  have hrs : r ≤ s := div_le_div_of_nonneg_left hd0.le ha0 hx
  have hr : 0 ≤ r := div_nonneg hd0.le (sq_nonneg _)
  have hs : 5/12 ≤ s := (le_div_iff₀ ha0).2 (by linarith)
  have hs' : 0 ≤ 11*s^2 - 2*s - 1 := by nlinarith [sq_nonneg (s-5/12)]
  have he : 4*d-1 + (4*d-4*a-4)*s + (9-4*a)*s^2 = 11*s^2 - 2*s - 1 := by
    dsimp only [s]
    field_simp
    ring
  have hp := mul_le_mul_of_nonpos_left hrs (show 4*d-4*a-4 ≤ 0 by linarith)
  have hq := mul_le_mul_of_nonpos_left (pow_le_pow_left₀ hr hrs 2) (show 9-4*a ≤ 0 by linarith)
  change 0 ≤ 4*d-1 + (4*d-4*a-4)*r + (9-4*a)*r^2
  linarith only [hp, hq, he, hs']

private theorem energyAtMax (a x j u : ℝ) (hx : 0 < x) (h : x^2 ≤ a + 1/2)
    (hne : u ≠ 0) (hd : 1*u^2 + x*(↑(2:ℕ)*u^(2-1)*(-u/x - (1-a/x^2)*j)) = 0) :
    x*u^2 ≤ energy a 0 x j u := by
  have h0 : u * (-u - 2*x*(1-a/x^2)*j) = 0 := by
    convert hd using 1
    norm_num
    field_simp
    ring
  have he := (mul_eq_zero.mp h0).resolve_left hne
  rw [← sub_nonneg, show energy a 0 x j u - x*u^2 =
      (a + 1/2 - x^2)/x*j^2 by
    have hu : u = -2*x*(1-a/x^2)*j := by linarith only [he]
    rw [hu, energy]
    field_simp
    ring]
  exact mul_nonneg (div_nonneg (sub_nonneg.mpr h) hx.le) (sq_nonneg _)

theorem largeEnergy (a : ℝ) (J u : ℝ → ℝ) (ha : 4 ≤ a) (hu : Continuous u)
    (hJ : ∀ x : ℝ, 0 < x → HasDerivAt J (u x) x)
    (hU : ∀ x : ℝ, 0 < x → HasDerivAt u (-u x / x - (1 - a / x ^ 2) * J x) x)
    (hlim : ∀ d L R : ℝ, 2 / Real.pi < L → ∃ y : ℝ, R < y ∧ energy a d y (J y) (u y) ≤ L)
    (x : ℝ) (hx : 1 ≤ x) : x * u x ^ 2 ≤ 2 / Real.pi := by
  let b := Real.sqrt (a + 1/2)
  have hb : 0 < b := Real.sqrt_pos_of_pos (by linarith)
  have hbb : b^2 = a + 1/2 := Real.sq_sqrt (by linarith)
  have tail (z : ℝ) (hz : b ≤ z) : z * u z ^ 2 ≤ 2 / Real.pi := by
    let d := (a - 1/4)/2
    have hd : 0 < d := by dsimp [d]; linarith
    have hz' := hb.trans_le hz
    have hzt : a + 1/2 ≤ z^2 := hbb ▸ pow_le_pow_left₀ hb.le hz 2
    refine (energyControls a d z (J z) (u z) hz' hd (energyLargeDet a d z ha rfl hzt)).trans ?_
    apply energyBound a d J u hJ hU hlim z hz'
    intro y _
    have he : 2*a - 1/2 - 4*d = 0 := by dsimp [d]; ring
    rw [he, zero_div, zero_add]
    exact div_nonneg (mul_nonneg hd.le (by linarith)) (by positivity)
  rcases le_total b x with hx' | hx'
  · exact tail x hx'
  let f : ℝ → ℝ := fun t => t * u t ^ 2
  have hf : Continuous f := continuous_id.mul (hu.pow 2)
  obtain ⟨t, ht, hm⟩ := isCompact_Icc.exists_isMaxOn (Set.nonempty_Icc.mpr hb.le) hf.continuousOn
  refine le_trans (hm (show x ∈ Set.Icc 0 b from ⟨by linarith, hx'⟩)) ?_
  change t * u t ^ 2 ≤ 2 / Real.pi
  rcases ht.1.eq_or_lt with he | ht₀
  · rw [← he, zero_mul]
    positivity
  rcases ht.2.eq_or_lt with he | htb
  · exact tail t he.ge
  by_cases hn : u t = 0
  · rw [hn]
    norm_num
    positivity
  have hl : IsLocalMax f t := hm.isLocalMax (Icc_mem_nhds ht₀ htb)
  have hD := hl.hasDerivAt_eq_zero ((hasDerivAt_id t).mul ((hU t ht₀).pow 2))
  have hts : t^2 ≤ a + 1/2 := hbb ▸ pow_le_pow_left₀ ht₀.le htb.le 2
  refine (energyAtMax a t (J t) (u t) ht₀ hts hn hD).trans ?_
  apply energyBound a 0 J u hJ hU hlim t ht₀
  intro y _
  simp only [mul_zero, sub_zero, zero_mul, zero_div, add_zero]
  exact div_nonneg (by linarith) (sq_nonneg y)

private theorem energyOneSecond (x j u : ℝ) (hx : 3 ≤ x) :
    x * (-u / x - (1 - 1/x^2) * j)^2 ≤ energy 1 (31/100) x j u := by
  have hx0 : 0 < x := by linarith
  have hx2 : 9 ≤ x^2 := by nlinarith
  have hx4 : 81 ≤ x^4 := by nlinarith [sq_nonneg (x^2 - 9)]
  let A := x - 69 / (100*x)
  let B := -1 + 293 / (100*x^2)
  let C := 181 / (100*x) + 17 / (200*x^3)
  have hA : 0 < A := by
    dsimp [A]
    field_simp
    linarith only [hx2]
  have hD : 0 ≤ 4*A*C - B^2 := by
    dsimp [A,B,C]
    field_simp
    linarith only [hx2, hx4]
  rw [← sub_nonneg]
  convert energySquare A B C u j hA hD using 1
  dsimp only [energy, A, B, C]
  field_simp
  ring

theorem oneEnergy (J u : ℝ → ℝ)
    (hJ : ∀ x : ℝ, 0 < x → HasDerivAt J (u x) x)
    (hU : ∀ x : ℝ, 0 < x → HasDerivAt u (-u x / x - (1 - 1 / x ^ 2) * J x) x)
    (hlim : ∀ d L R : ℝ, 2 / Real.pi < L → ∃ y : ℝ, R < y ∧ energy 1 d y (J y) (u y) ≤ L)
    (x : ℝ) (hx : 3 ≤ x) :
    x * u x ^ 2 ≤ 2 / Real.pi ∧ x * (-u x / x - (1 - 1 / x ^ 2) * J x) ^ 2 ≤ 2 / Real.pi := by
  have hx0 : 0 < x := by linarith
  have hx2 : 9 ≤ x^2 := by nlinarith
  have hE : energy 1 (31/100) x (J x) (u x) ≤ 2 / Real.pi := by
    apply energyBound 1 (31/100) J u hJ hU hlim x hx0
    intro y hy
    have hy0 := hx0.trans_le hy
    have hy2 := hx2.trans (pow_le_pow_left₀ hx0.le hy 2)
    field_simp
    linarith only [hy2]
  refine ⟨(energyControls 1 (31/100) x (J x) (u x) hx0 (by norm_num) ?_).trans hE,
    (energyOneSecond x (J x) (u x) hx).trans hE⟩
  have hh : 9*x^2 ≤ x^4 := by nlinarith [mul_nonneg (sub_nonneg.mpr hx2) (sq_nonneg x)]
  field_simp
  linarith only [hx2, hh]

end OMA.Bessel485404

/- Transport of the normalization through asymptotically orthogonal changes. -/
namespace OMA.Bessel485404

private theorem energyQuadBound (f g h j u : ℝ) :
    f * j^2 + g * j * u + h * u^2 ≤
      (1 + |f - 1| + |g| + |h - 1|) * (j^2 + u^2) := by
  have hj : f * j^2 ≤ (1 + |f - 1|) * j^2 :=
    mul_le_mul_of_nonneg_right (by linarith [le_abs_self (f - 1)]) (sq_nonneg j)
  have hu : h * u^2 ≤ (1 + |h - 1|) * u^2 :=
    mul_le_mul_of_nonneg_right (by linarith [le_abs_self (h - 1)]) (sq_nonneg u)
  have hjj : |j| * |u| ≤ j^2 + u^2 := by
    nlinarith [sq_nonneg (|j| - |u|), sq_abs j, sq_abs u, sq_nonneg j, sq_nonneg u]
  have hg : g * j * u ≤ |g| * (j^2 + u^2) := by
    apply le_trans (le_abs_self _)
    rw [abs_mul, abs_mul, mul_assoc]
    exact mul_le_mul_of_nonneg_left hjj (abs_nonneg g)
  linarith only [hj, hu, hg, mul_nonneg (abs_nonneg (f-1)) (sq_nonneg u),
    mul_nonneg (abs_nonneg (h-1)) (sq_nonneg j)]

private theorem energyQuadTransfer (J u : ℝ → ℝ)
    (h : ∀ L R : ℝ, 2 / Real.pi < L → ∃ x : ℝ, R < x ∧ x * (J x ^ 2 + u x ^ 2) ≤ L)
    (f g k E : ℝ → ℝ) (hf : Continuous f) (hg : Continuous g) (hk : Continuous k)
    (hf0 : f 0 = 1) (hg0 : g 0 = 0) (hk0 : k 0 = 1)
    (he : ∀ x : ℝ, 0 < x → E x =
      x * (f x⁻¹ * J x ^ 2 + g x⁻¹ * J x * u x + k x⁻¹ * u x ^ 2)) :
    ∀ L R : ℝ, 2 / Real.pi < L → ∃ x : ℝ, R < x ∧ E x ≤ L := by
  intro L R hL
  obtain ⟨M, hM, hML⟩ := exists_between hL
  let c := fun t : ℝ => 1 + |f t - 1| + |g t| + |k t - 1|
  have hc : Continuous (fun t => c t * M) := by unfold c; fun_prop
  have hc0 : c 0 * M < L := by simpa [c, hf0, hg0, hk0] using hML
  have ht := (hc.tendsto 0).comp (tendsto_inv_atTop_zero (𝕜 := ℝ))
  obtain ⟨B, hB⟩ := Filter.eventually_atTop.1 (ht.eventually (gt_mem_nhds hc0))
  obtain ⟨x, hx, hm⟩ := h M (max B (max R 0)) hM
  obtain ⟨hbx, h'⟩ := max_lt_iff.mp hx
  obtain ⟨hrx, hx0⟩ := max_lt_iff.mp h'
  refine ⟨x, hrx, ?_⟩
  rw [he x hx0]
  calc
    _ ≤ x * (c x⁻¹ * (J x ^ 2 + u x ^ 2)) :=
      mul_le_mul_of_nonneg_left (energyQuadBound _ _ _ _ _) hx0.le
    _ = c x⁻¹ * (x * (J x ^ 2 + u x ^ 2)) := mul_left_comm _ _ _
    _ ≤ c x⁻¹ * M := mul_le_mul_of_nonneg_left hm (by unfold c; positivity)
    _ ≤ L := le_of_lt (hB x hbx.le)

theorem energyTransfer (a : ℝ) (J u : ℝ → ℝ)
    (h : ∀ L R : ℝ, 2 / Real.pi < L → ∃ x : ℝ, R < x ∧ x * (J x ^ 2 + u x ^ 2) ≤ L) :
    ∀ d L R : ℝ, 2 / Real.pi < L → ∃ x : ℝ, R < x ∧ energy a d x (J x) (u x) ≤ L := by
  intro d
  apply energyQuadTransfer J u h
    (fun t => 1 + (d - a + 1/2) * t^2 + d*(9/2 - a) * t^4)
    (fun t => t + 3*d*t^3) (fun t => 1 + d*t^2)
    (fun x => energy a d x (J x) (u x)) (by fun_prop) (by fun_prop) (by fun_prop)
    (by simp) (by simp) (by simp)
  intro x hx
  dsimp only [energy]
  field_simp
  ring

theorem normTransfer (J u v : ℝ → ℝ) (b : ℝ)
    (h : ∀ L R : ℝ, 2 / Real.pi < L → ∃ x : ℝ, R < x ∧ x * (J x ^ 2 + u x ^ 2) ≤ L)
    (hv : ∀ x : ℝ, 0 < x → v x = b / x * u x - J x) :
    ∀ L R : ℝ, 2 / Real.pi < L → ∃ x : ℝ, R < x ∧ x * (u x ^ 2 + v x ^ 2) ≤ L := by
  apply energyQuadTransfer J u h (fun _ => 1) (fun t => -2*b*t) (fun t => 1 + b^2*t^2)
    (fun x => x * (u x ^ 2 + v x ^ 2)) (by fun_prop) (by fun_prop) (by fun_prop)
    (by simp) (by simp) (by simp)
  intro x hx
  rw [hv x hx]
  field_simp
  ring

end OMA.Bessel485404

/- The two low profiles on the compact interval. -/
namespace OMA.Bessel485404
open OMA.S_mo_485404
open Complex
noncomputable section

/-- Both low profiles are alternating sums with a common recurrence. -/
private def lowTerm (m : ℕ) (x : ℝ) (k : ℕ) : ℝ :=
  (2*(k:ℝ) + 2*m + 1) * (x/2)^(2*k+m) /
    (2 * (k.factorial:ℝ) * ((k+m+1).factorial:ℝ))

private def lowSum (m : ℕ) (x : ℝ) : ℝ := ∑' k, (-1 : ℝ)^k * lowTerm m x k

private theorem lowSummable (m : ℕ) {x : ℝ} (hx : 0 ≤ x) :
    Summable (lowTerm m x) := by
  apply Summable.of_nonneg_of_le (fun k => by unfold lowTerm; positivity) _ (sumI m x)
  intro k
  rw [lowTerm, iTerm, Nat.factorial_succ (k+m)]
  push_cast
  field_simp
  linarith [show 0 ≤ (x/2)^(2*k+m) by positivity]

private theorem lowSigned (m : ℕ) {x : ℝ} (hx : 0 ≤ x) :
    Summable (fun k => (-1:ℝ)^k * lowTerm m x k) := by
  apply Summable.of_norm_bounded (lowSummable m hx)
  intro k
  have hp : 0 ≤ lowTerm m x k := by unfold lowTerm; positivity
  simp [norm_pow, Real.norm_eq_abs, abs_of_nonneg hp]

private theorem lowTail (m N : ℕ) (hN : 1 ≤ N) {x : ℝ} (hx : 0 ≤ x) (h3 : x ≤ 3) :
    0 ≤ ∑' k, (-1:ℝ)^k * lowTerm m x (k+N) := by
  have hm : Antitone (fun i => lowTerm m x (i+N)) := by
    apply antitone_nat_of_succ_le
    intro i
    rw [show i+1+N=i+N+1 by omega]
    generalize hk : i+N=k
    have hk1 : (1:ℝ) ≤ k := by exact_mod_cast (by omega : 1 ≤ k)
    unfold lowTerm
    rw [show 2*(k+1)+m=2*k+m+2 by omega, pow_add,
      show k+1+m+1=k+m+1+1 by omega, Nat.factorial_succ (k+m+1), Nat.factorial_succ k]
    push_cast
    have hA : (2*((k:ℝ)+1)+2*m+1)*(x/2)^2 ≤
        (2*(k:ℝ)+2*m+1)*((k:ℝ)+1)*(k+(m:ℝ)+1+1) := by
      have hp := Nat.cast_nonneg (α:=ℝ) m
      calc
        _ ≤ (2*((k:ℝ)+1)+2*m+1)*(3/2)^2 := by gcongr
        _ ≤ (2*(k:ℝ)+2*m+1)*2*3 := by linarith
        _ ≤ _ := by gcongr <;> linarith
    field_simp
    linarith [mul_le_mul_of_nonneg_right hA (show 0 ≤ (x/2)^(2*k+m) by positivity)]
  have hs := (summable_nat_add_iff N).mpr (lowSummable m hx)
  simpa using hm.alternating_series_le_tendsto hs.tendsto_alternating_series_tsum 0

private theorem lowTaylor (m N : ℕ) (hN : 1 ≤ N) {x : ℝ} (hx : 0 ≤ x) (h3 : x ≤ 3) :
    0 ≤ (-1:ℝ)^N * (lowSum m x -
      ∑ k ∈ Finset.range N, (-1:ℝ)^k * lowTerm m x k) := by
  rw [lowSum, ←(lowSigned m hx).sum_add_tsum_nat_add N, add_sub_cancel_left]
  have h : (∑' k, (-1:ℝ)^(k+N) * lowTerm m x (k+N)) =
      (-1:ℝ)^N * ∑' k, (-1:ℝ)^k * lowTerm m x (k+N) := by
    rw [← tsum_mul_left]
    congr 1
    funext k
    rw [pow_add]
    ring
  rw [h, ←mul_assoc, ←mul_pow]
  simpa using lowTail m N hN hx h3

private theorem lowRepresent (m : ℕ) {x : ℝ} (hx : 0 ≤ x) :
    (2*((m:ℂ)+1)) * (lowSum m x : ℂ) =
      (2*(m:ℂ)+1) * besselJNat m x - besselJNat (m+2) x := by
  rw [lowSum, (lowSigned m hx).tsum_eq_zero_add, Complex.ofReal_add, Complex.ofReal_tsum,
      mul_add (2*((m:ℂ)+1)), congrFun (splitTerm m) x, mul_add (2*(m:ℂ)+1), add_sub_assoc]
  congr 1
  · simp only [lowTerm, term, Nat.zero_add, Nat.factorial_succ m]
    push_cast
    field_simp [Nat.factorial_ne_zero]
    ring
  · have hs := ((summable_nat_add_iff 1).mpr (summTerm m x)).mul_left (2*(m:ℂ)+1)
    change _ = _ - ∑' k, term (m+2) k x
    rw [←tsum_mul_left, ←tsum_mul_left, ← hs.tsum_sub (summTerm (m+2) x)]
    congr 1
    funext k
    simp only [lowTerm, term, show 2*(k+1)+m=2*k+(m+2) by omega,
      show k+(m+2)=k+1+m+1 by omega, Nat.factorial_succ (k+1+m), Nat.factorial_succ k]
    push_cast
    rw [pow_succ (-1:ℂ)]
    have hd : (k:ℂ)+1+m+1 ≠ 0 := by exact_mod_cast (show k+1+m+1 ≠ 0 by omega)
    field_simp [Nat.factorial_ne_zero, hd]
    ring

private theorem lowFirst {x : ℝ} (hx : 1 ≤ x) (h3 : x ≤ 3) :
    |lowSum 0 x| ≤ 4/9 := by
  have hx0 : 0 ≤ x := by linarith
  have hL := lowTaylor 0 4 (by decide) hx0 h3
  have hU := lowTaylor 0 3 (by decide) hx0 h3
  norm_num [Finset.sum_range_succ, lowTerm, Nat.factorial] at hL hU
  have ht : 1 ≤ x^2 := by nlinarith
  have ht' : x^2 ≤ 9 := by nlinarith
  rw [abs_le]
  constructor
  · linarith only [hL, mul_nonneg (sub_nonneg.mpr ht')
      (show 0 ≤ 3/16 - 177*(x^2+9)/18432 by linarith),
      mul_nonneg (sub_nonneg.mpr ht') (sq_nonneg (x^2))]
  · linarith only [hU, ht, mul_nonneg (sub_nonneg.mpr ht') (sq_nonneg x)]

private theorem lowSecond {x : ℝ} (hx : 1 ≤ x) (h3 : x ≤ 3) :
    |lowSum 1 x| ≤ 4/9 := by
  have hx0 : 0 ≤ x := by linarith
  have hL := lowTaylor 1 2 (by decide) hx0 h3
  have hU := lowTaylor 1 3 (by decide) hx0 h3
  norm_num [Finset.sum_range_succ, lowTerm, Nat.factorial] at hL hU
  rw [abs_le]
  constructor
  · linarith only [hL,h3,mul_nonneg hx0 (show 0 ≤ 9-x^2 by nlinarith)]
  · have ha : x-2 ≤ 1 := by linarith
    have hb : (x-2)^2 ≤ 1 := by nlinarith
    have hc : (x-2)^3 ≤ 1 := by nlinarith [mul_le_mul_of_nonneg_left ha (sq_nonneg (x-2))]
    have hd : 0 ≤ 400-120*(x-2)-70*(x-2)^2-7*(x-2)^3-192 := by linarith
    linarith only [hU, mul_nonneg (sq_nonneg (x-2)) hd, sq_nonneg (x-2+13/24)]

theorem lowBound (x : ℝ) (hx : 1 ≤ x) (h3 : x ≤ 3) :
    ‖(besselJNat 0 x - besselJNat 2 x)/2‖ ≤ (4:ℝ)/9 ∧
      ‖(besselJNat 3 x - 3*besselJNat 1 x)/4‖ ≤ (4:ℝ)/9 := by
  have hx0 : 0 ≤ x := by linarith
  constructor
  · have he := lowRepresent 0 hx0
    norm_num at he
    rw [←he, show 2 * (lowSum 0 x:ℂ) / 2 = (lowSum 0 x:ℂ) by ring,
      Complex.norm_real, Real.norm_eq_abs]
    exact lowFirst hx h3
  · have he := lowRepresent 1 hx0
    norm_num at he
    rw [←neg_sub, ←he, show -(4 * (lowSum 1 x:ℂ)) / 4 = -(lowSum 1 x:ℂ) by ring,
      norm_neg, Complex.norm_real, Real.norm_eq_abs]
    exact lowSecond hx h3

end
end OMA.Bessel485404

/- The imaginary boundary by Wallis and Cauchy-Schwarz. -/
namespace OMA.Bessel485404
open OMA.S_mo_485404
open Complex
noncomputable section

private def imB (k : ℕ) : ℝ :=
  ((2*k+1).factorial : ℝ) / (2^(2*k+1) * (k.factorial : ℝ) * ((k+1).factorial : ℝ))

private def imC (y : ℝ) (k : ℕ) : ℝ :=
  y^(2*k) / ((2*k).factorial : ℝ)

private def imS (y : ℝ) (k : ℕ) : ℝ :=
  y^(2*k+1) / ((2*k+1).factorial : ℝ)

/-- A Wallis product gives the sharp coefficient needed for both profiles. -/
private theorem imWallis (k : ℕ) : Real.pi * (k+1 : ℝ) * (imB k)^2 ≤ 1 := by
  apply le_of_mul_le_mul_right _ (Real.Wallis.W_pos k)
  rw [one_mul]
  refine le_trans (le_of_eq ?_) (Real.Wallis.le_W k)
  rw [imB, Real.Wallis.W_eq_factorial_ratio, Nat.factorial_succ, Nat.factorial_succ k]
  push_cast
  rw [show 4*k=2*k*2 by omega, pow_mul, pow_succ]
  field_simp
  ring

/-- Weighted Cauchy–Schwarz for the two factorial series. -/
private theorem imCS {f g : ℕ → ℝ} {y a b s : ℝ}
    (hy : 0 ≤ y) (hf : HasSum f a) (hg : HasSum g b)
    (hs : HasSum (fun k => imB k * f k) s) (hn : ∀ k, 0 ≤ f k)
    (ht : ∀ k : ℕ, y * f k ≤ (k+1 : ℝ) * g k) :
    Real.pi * y * s^2 ≤ a * b := by
  have hp : 0 ≤ Real.pi * y := by positivity
  have gp (k : ℕ) : 0 ≤ g k := by
    exact nonneg_of_mul_nonneg_right ((mul_nonneg hy (hn k)).trans (ht k)) (by positivity)
  have hr (k : ℕ) : (Real.sqrt (Real.pi*y) * (imB k * f k))^2 ≤ f k * g k := by
    rw [mul_pow, Real.sq_sqrt hp]
    calc
      _ = Real.pi * (imB k)^2 * f k * (y * f k) := by ring
      _ ≤ Real.pi * (imB k)^2 * f k * ((k+1 : ℝ) * g k) := by
        exact mul_le_mul_of_nonneg_left (ht k) (mul_nonneg (by positivity) (hn k))
      _ = (Real.pi * (k+1 : ℝ) * (imB k)^2) * (f k * g k) := by ring
      _ ≤ _ := mul_le_of_le_one_left (mul_nonneg (hn k) (gp k)) (imWallis k)
  have h := le_of_tendsto_of_tendsto
    (((hs.mul_left (Real.sqrt (Real.pi*y))).tendsto_sum_nat).pow 2)
    (hf.tendsto_sum_nat.mul hg.tendsto_sum_nat)
    (Filter.Eventually.of_forall (fun n => Finset.sum_sq_le_sum_mul_sum_of_sq_le_mul
      (Finset.range n) (fun i _ => hn i) (fun i _ => gp i) (fun i _ => hr i)))
  rwa [mul_pow, Real.sq_sqrt hp] at h

private theorem imTerm {y : ℝ} (hy : 0 ≤ y) (m k : ℕ) :
    ‖term m k ((y:ℂ)*I)‖ =
    (y/2)^(2*k + m) / ((k.factorial : ℝ) * ((k+m).factorial : ℝ)) := by
  simp [term, norm_pow, abs_of_nonneg hy]

private theorem imOne {y : ℝ} (hy : 0 ≤ y) (k : ℕ) :
    imB k * imS y k = ‖term 1 k ((y:ℂ)*I)‖ := by
  rw [imTerm hy, imB, imS, div_pow]
  field_simp

private theorem imPair {y : ℝ} (hy : 0 ≤ y) (k : ℕ) :
    imB (k+1) * imC y (k+1) =
      (‖term 0 (k+1) ((y:ℂ)*I)‖ + ‖term 2 k ((y:ℂ)*I)‖) / 2 := by
  rw [imTerm hy, imTerm hy, imB, imC, Nat.add_zero, show 2*k+2=2*(k+1) by omega]
  rw [Nat.factorial_succ (2*(k+1)), Nat.factorial_succ (k+1), Nat.factorial_succ k]
  push_cast
  simp only [Nat.add_zero, div_pow]
  rw [pow_succ 2 (2*(k+1))]
  field_simp
  ring

private theorem imProfileOne {y : ℝ} (hy : 0 ≤ y) :
    Real.pi * y * ‖besselJNat 1 ((y:ℂ)*I)‖^2 ≤ Real.sinh y * (2*(Real.cosh y - 1)) := by
  have hc : HasSum (imC y) (Real.cosh y) := Real.hasSum_cosh y
  have hs : HasSum (imS y) (Real.sinh y) := Real.hasSum_sinh y
  have hct : HasSum (fun k => imC y (k+1)) (Real.cosh y - 1) := by
    simpa [imC] using (hasSum_nat_add_iff' 1).mpr hc
  have h := (summTerm 1 ((y:ℂ)*I)).norm
  apply le_trans (mul_le_mul_of_nonneg_left
    (pow_le_pow_left₀ (norm_nonneg _) (norm_tsum_le_tsum_norm h) 2)
    (show 0 ≤ Real.pi*y by positivity))
  refine imCS hy hs (hct.mul_left 2) (h.hasSum.congr_fun (imOne hy))
    (fun k => by unfold imS; positivity) ?_
  intro k
  dsimp only [imC, imS]
  rw [show 2*(k+1)=2*k+1+1 by omega, Nat.factorial_succ (2*k+1), pow_succ y (2*k+1)]
  push_cast
  apply le_of_eq
  field_simp
  ring

private theorem imProfileTwo {y : ℝ} (hy : 0 ≤ y) :
    Real.pi * y * ‖(besselJNat 0 ((y:ℂ)*I)-besselJNat 2 ((y:ℂ)*I))/2‖^2 ≤
      Real.cosh y * (2*Real.sinh y - y) := by
  let z := (y:ℂ)*I
  let F (m k : ℕ) := ‖term m k z‖
  have hF (m : ℕ) : Summable (F m) := (summTerm m z).norm
  have hc : HasSum (imC y) (Real.cosh y) := Real.hasSum_cosh y
  have hs : HasSum (imS y) (Real.sinh y) := Real.hasSum_sinh y
  have h : HasSum (fun k => imB k * imC y k) (((∑' k, F 0 k) + (∑' k, F 2 k))/2) := by
    apply (hasSum_nat_add_iff' 1).mp
    have h0 := (hasSum_nat_add_iff' 1).mpr (hF 0).hasSum
    have hsum := ((h0.add (hF 2).hasSum).div_const 2).congr_fun (imPair hy)
    simpa [Finset.sum_range_one, F, z, term, imB, imC, sub_div, add_div, sub_add_eq_add_sub] using hsum
  have hle : ‖(besselJNat 0 z-besselJNat 2 z)/2‖ ≤ ((∑' k, F 0 k)+(∑' k, F 2 k))/2 := by
    rw [norm_div, Complex.norm_ofNat]
    exact div_le_div_of_nonneg_right ((norm_sub_le _ _).trans (add_le_add
      (norm_tsum_le_tsum_norm (hF 0)) (norm_tsum_le_tsum_norm (hF 2)))) (by norm_num)
  apply le_trans (mul_le_mul_of_nonneg_left
    (pow_le_pow_left₀ (norm_nonneg _) hle 2) (show 0 ≤ Real.pi*y by positivity))
  refine imCS hy hc ((hs.mul_left 2).sub (hasSum_ite_eq (0:ℕ) y)) h
    (fun k => by unfold imC; positivity) ?_
  intro k
  by_cases hk : k = 0
  · subst k; simp [imC, imS]; linarith
  · dsimp only [imC, imS]
    rw [if_neg hk, sub_zero, Nat.factorial_succ, pow_succ]
    push_cast
    field_simp
    nlinarith [show 0 ≤ y*y^(2*k) by positivity]

/-- The imaginary ray follows from the Wallis bound and a saved first term. -/
theorem imaginaryBound : H2 := by
  intro y hy
  dsimp only
  have hy0 : 0 ≤ y := by linarith
  have hs : 1 ≤ Real.sinh y := by
    have hs0 : HasSum (imS y) (Real.sinh y) := Real.hasSum_sinh y
    have ht := (hasSum_nat_add_iff' 1).mpr hs0
    have hp := ht.nonneg (fun k => by unfold imS; positivity)
    rw [Finset.sum_range_one, show imS y 0 = y by simp [imS]] at hp
    exact hy.trans (sub_nonneg.mp hp)
  have hlow :
      Real.pi*y*(max ‖besselJNat 1 ((y:ℂ)*I)‖
        ‖(besselJNat 0 ((y:ℂ)*I)-besselJNat 2 ((y:ℂ)*I))/2‖)^2 ≤
        Real.sinh (2*y) - 1 := by
    rw [Real.sinh_two_mul]
    rcases le_total ‖besselJNat 1 ((y:ℂ)*I)‖
      ‖(besselJNat 0 ((y:ℂ)*I)-besselJNat 2 ((y:ℂ)*I))/2‖ with h|h
    · rw [max_eq_right h]
      apply (imProfileTwo hy0).trans
      nlinarith [Real.one_le_cosh y]
    · rw [max_eq_left h]
      apply (imProfileOne hy0).trans
      linarith
  have hc := Real.one_le_cosh (2*y)
  have he : Real.sinh (2*y) ≤ Real.cosh (2*y) := by
    rw [Real.sinh_eq, Real.cosh_eq]
    linarith [Real.exp_pos (-(2*y))]
  apply (mul_le_mul_of_nonneg_right hlow (show 0 ≤ Real.cosh (2*y) by linarith)).trans
  nlinarith [Real.cosh_sq_sub_sinh_sq (2*y)]

end
end OMA.Bessel485404

/- Assembly of the real boundary. -/
namespace OMA.Bessel485404
open OMA.S_mo_485404
open Real

theorem normJ (n : ℕ) :
    ∀ L B : ℝ, 2/π < L → ∃ x : ℝ, B < x ∧ x * (rJ n x ^2 + rJ (n+1) x ^2) ≤ L := by
  induction n with
  | zero =>
    exact gaussianSmall (fun x => rJ 0 x ^ 2 + rJ 1 x ^ 2) (by intro x;positivity) rJsum
  | succ n ih =>
    apply normTransfer (rJ n) (rJ (n+1)) (rJ (n+2)) (2*((n:ℝ)+1)) ih
    intro x hx
    field_simp
    linear_combination rJrec n x

theorem normU (n : ℕ) :
    ∀ L B : ℝ, 2/π < L → ∃ x : ℝ, B < x ∧ x * (rJ (n+1) x ^2 + rU n x ^2) ≤ L := by
  apply normTransfer (rJ (n+2)) (rJ (n+1)) (rU n) ((n:ℝ)+1)
  · simpa only [add_comm (rJ (n+2) _ ^2)] using normJ (n+1)
  · intro x hx
    rw [rUeq n x hx, div_mul_eq_mul_div]

theorem realOrderOne (x : ℝ) (hx : 1 ≤ x) :
    x*‖(besselJNat 0 x - besselJNat 2 x)/2‖^2 ≤ 2/π ∧
    x*‖(besselJNat 3 x - 3*besselJNat 1 x)/4‖^2 ≤ 2/π := by
  rcases le_total x 3 with h|h
  · obtain ⟨h₁,h₂⟩ := lowBound x hx h
    have aux (z : ℂ) (hz : ‖z‖ ≤ 4/9) : x*‖z‖^2 ≤ 2/π := by
      calc
        _ ≤ 3*(4/9:ℝ)^2 := by gcongr
        _ ≤ 2/π := by rw [le_div_iff₀ pi_pos]; linarith [Real.pi_lt_d2]
    exact ⟨aux _ h₁,aux _ h₂⟩
  have hx0 : 0 < x := by linarith
  have he := oneEnergy (rJ 1) (rU 0) (fun t _ => rJder 0 t)
    (fun t ht => by simpa using rUder 0 t ht)
    (energyTransfer 1 _ _ (normU 0)) x h
  have h2 : HasDerivAt (rU 0) ((rJ 3 x - 3*rJ 1 x)/4) x := by
    apply (((rJder0 x).sub (rJder 1 x)).div_const 2).congr_deriv
    norm_num;ring
  have eq := (rUder 0 x hx0).unique h2
  norm_num at eq
  rw [one_div,eq] at he
  have p : ((rU 0 x : ℝ) : ℂ) = (besselJNat 0 x - besselJNat 2 x)/2 := by
    simp [rU,ofReal_rJ]
  have q : (((rJ 3 x - 3*rJ 1 x)/4:ℝ):ℂ) = (besselJNat 3 x - 3*besselJNat 1 x)/4 := by
    push_cast;rw [ofReal_rJ,ofReal_rJ]
  simpa only [←p,←q,Complex.norm_real,Real.norm_eq_abs,sq_abs] using he

theorem realBound : H1 := by
  intro j x hx
  rw [mul_assoc,←le_div_iff₀' pi_pos]
  rcases j with _|_|n
  · exact (realOrderOne x hx).2
  · exact (realOrderOne x hx).1
  have he := largeEnergy ((((n+1:ℕ):ℝ)+1)^2) (rJ (n+2)) (rU (n+1))
    (by push_cast; nlinarith [Nat.cast_nonneg (α:=ℝ) n]) (rUcont (n+1))
    (fun t _ => rJder (n+1) t) (rUder (n+1)) (energyTransfer _ _ _ (normU (n+1))) x hx
  have p : ((rU (n+1) x : ℝ):ℂ) = (besselJNat (n+1) x - besselJNat (n+1+2) x)/2 := by
    simp only [rU,Complex.ofReal_div,Complex.ofReal_sub,ofReal_rJ,Complex.ofReal_ofNat]
  change x * ‖(besselJNat (n+1) x - besselJNat (n+1+2) x)/2‖ ^ 2 ≤ 2 / π
  rwa [←p,Complex.norm_real,Real.norm_eq_abs,sq_abs]
end OMA.Bessel485404

open OMA.Bessel485404

theorem OMA.solution : type_of% @OMA.S_mo_485404.main :=
  fromBoundaries realBound imaginaryBound
