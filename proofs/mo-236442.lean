import OMAStatements.S_mo_236442
import Mathlib

open Real Set OMA.S_mo_236442
noncomputable section
namespace CauchyAngle

/-! ## Uniqueness from the diagonal

In the weight cosh(2(u-v)), one integration from the diagonal
costs at most 1/2. The two integrations in the equation cost 1/4.
No global growth restriction is needed.
-/

private theorem mono {l r : ℝ} {f d : ℝ → ℝ}
    (hf : ∀ x, HasDerivAt f (d x) x) (hd : ∀ x ∈ Icc l r, 0 ≤ d x) :
    MonotoneOn f (Icc l r) := by
  apply monotoneOn_of_hasDerivWithinAt_nonneg (f' := d) (convex_Icc l r)
  · exact (continuous_iff_continuousAt.mpr fun x => (hf x).continuousAt).continuousOn
  · exact fun x _ => (hf x).hasDerivWithinAt
  · exact fun x hx => hd x (interior_subset hx)

private theorem control {l r M a b : ℝ} {f d : ℝ → ℝ}
    (hf : ∀ x, HasDerivAt f (d x) x) (ha : a ∈ Icc l r) (hb : b ∈ Icc l r)
    (hM : 0 ≤ M) (hz : f a = 0)
    (hd : ∀ x ∈ Icc l r, |d x| ≤ M * cosh (2*(x-a))) :
    |f b| ≤ M/2 * cosh (2*(b-a)) := by
  let w := fun x => M/2 * sinh (2*(x-a))
  have hw : ∀ x, HasDerivAt w (M * cosh (2*(x-a))) x := by
    intro x
    have h := (((hasDerivAt_id' x).sub_const a).const_mul (2:ℝ)).sinh.const_mul (M/2)
    rw [show M/2 * (cosh (2*(x-a)) * (2*1)) = M * cosh (2*(x-a)) by ring] at h
    exact h
  have hp : MonotoneOn (fun x => w x + f x) (Icc l r) :=
    mono (d := fun x => M*cosh (2*(x-a)) + d x) (fun x => (hw x).add (hf x))
      (fun x hx => by linarith [(abs_le.mp (hd x hx)).1])
  have hn : MonotoneOn (fun x => w x - f x) (Icc l r) :=
    mono (d := fun x => M*cosh (2*(x-a)) - d x) (fun x => (hw x).sub (hf x))
      (fun x hx => sub_nonneg.mpr (abs_le.mp (hd x hx)).2)
  have hw0 : w a = 0 := by simp [w]
  have h1 : sinh (2*(b-a)) ≤ cosh (2*(b-a)) := by
    rw [Real.sinh_eq, Real.cosh_eq]
    linarith [exp_pos (-(2*(b-a)))]
  have h2 : -sinh (2*(b-a)) ≤ cosh (2*(b-a)) := by
    rw [Real.sinh_eq, Real.cosh_eq]
    linarith [exp_pos (2*(b-a))]
  rcases le_total a b with e | e
  · have h := mul_le_mul_of_nonneg_left h1 (by positivity : 0 ≤ M/2)
    change w b ≤ _ at h
    rw [abs_le]
    constructor <;> linarith [hp ha hb e, hn ha hb e]
  · have h := mul_le_mul_of_nonneg_left h2 (by positivity : 0 ≤ M/2)
    rw [mul_neg] at h
    change -w b ≤ _ at h
    rw [abs_le]
    constructor <;> linarith [hp hb ha e, hn hb ha e]

private theorem unique {f p g q : SGField} (hf : Solves f p) (hg : Solves g q)
    (hd : ∀ s, f s s = g s s ∧ p s s = q s s) : f = g := by
  funext x y
  let L := min x y
  let R := max x y
  let I := Icc L R
  have hx : x ∈ I := ⟨min_le_left _ _, le_max_left _ _⟩
  have hy : y ∈ I := ⟨min_le_right _ _, le_max_right _ _⟩
  let W : ℝ × ℝ → ℝ := fun z => |f z.1 z.2 - g z.1 z.2| / cosh (2*(z.1-z.2))
  have hc : Continuous W :=
    (hf.1.sub hg.1).abs.div (by fun_prop) (fun _ => (cosh_pos _).ne')
  obtain ⟨⟨a,b⟩,⟨ha,hb⟩,hm⟩ :=
    (isCompact_Icc.prod isCompact_Icc).exists_isMaxOn
      (show (I ×ˢ I).Nonempty from ⟨(x,y),hx,hy⟩) hc.continuousOn
  let M := W (a,b)
  have hM : 0 ≤ M := div_nonneg (abs_nonneg _) (cosh_pos _).le
  have h : ∀ u ∈ I, ∀ v ∈ I, |f u v - g u v| ≤ M * cosh (2*(u-v)) := by
    intro u hu v hv
    exact (div_le_iff₀ (cosh_pos _)).mp (hm (show (u,v) ∈ I ×ˢ I from ⟨hu,hv⟩))
  have hp : ∀ u ∈ I, |p u b - q u b| ≤ M/2 * cosh (2*(u-b)) := by
    intro u hu
    have hc' := control (f := fun v => p u v - q u v)
      (d := fun v => sin (f u v) - sin (g u v))
      (fun v => ((hf.2 u v).2).sub ((hg.2 u v).2)) hu hb hM
      (sub_eq_zero.mpr (hd u).2) (fun v hv => by
        rw [show 2*(v-u) = -(2*(u-v)) by ring, cosh_neg]
        exact (abs_sin_sub_sin_le _ _).trans (h u hu v hv))
    rwa [show 2*(b-u) = -(2*(u-b)) by ring, cosh_neg] at hc'
  have hfin := control (f := fun u => f u b - g u b) (d := fun u => p u b - q u b)
    (fun u => ((hf.2 u b).1).sub ((hg.2 u b).1)) hb ha (by positivity : 0 ≤ M/2)
    (sub_eq_zero.mpr (hd b).1) hp
  have hsmall : M ≤ M/2/2 := (div_le_iff₀ (cosh_pos _)).mpr hfin
  have hzero : M = 0 := by linarith
  have he := h x hx y hy
  rw [hzero, zero_mul, abs_nonpos_iff, sub_eq_zero] at he
  exact he

private theorem certify {g p : SGField} {A B : ℝ → ℝ}
    (hg : Solves g p) (hd : ∀ s, g s s = A s ∧ p s s = B s) : Generates A B g := by
  intro f
  constructor
  · rintro ⟨q,hq,h⟩
    exact unique hq hg fun s => ⟨(h s).1.trans (hd s).1.symm, (h s).2.trans (hd s).2.symm⟩
  · rintro rfl
    exact ⟨p,hg,hd⟩

/-! ## The common rational identity for the three soliton profiles -/

private theorem sin4 (x : ℝ) :
    sin (4 * arctan x) = 4*x*(1-x^2)/(1+x^2)^2 := by
  rw [show 4 * arctan x = 2 * (2 * arctan x) by ring,
    sin_two_mul, sin_two_mul, cos_two_mul, sin_arctan, cos_arctan]
  have hp : 0 < 1 + x^2 := by positivity
  have hs := Real.sq_sqrt hp.le
  have hr := Real.sqrt_pos.mpr hp
  generalize Real.sqrt (1 + x^2) = s at hs hr ⊢
  field_simp
  ring_nf
  grind

private theorem first {f g : ℝ → ℝ} {u A B : ℝ} (hf : HasDerivAt f A u)
    (hg : HasDerivAt g B u) (hp : 0 < g u) :
    HasDerivAt (fun s => 4 * arctan (f s / g s))
      (4 * (A*g u - f u*B) / (f u^2 + g u^2)) u := by
  have h := (hf.div hg hp.ne').arctan.const_mul (4:ℝ)
  have he : 4 * (A*g u - f u*B) / (f u^2 + g u^2) =
      4 * (1 / (1 + (f u / g u)^2) * ((A*g u - f u*B) / g u^2)) := by
    field_simp
    ring
  rw [he]
  exact h

private theorem mixed {f g h j : ℝ → ℝ} {v c : ℝ}
    (hf : HasDerivAt f (-h v) v) (hg : HasDerivAt g (j v) v)
    (hh : HasDerivAt h (-(c-1)*f v) v) (hj : HasDerivAt j (c*g v) v)
    (hp : 0 < g v) (energy : h v^2 + j v^2 = (c-1)*f v^2 + c*g v^2) :
    HasDerivAt (fun s => 4 * (h s*g s - f s*j s) / (f s^2 + g s^2))
      (sin (4 * arctan (f v/g v))) v := by
  have hd : 0 < f v^2 + g v^2 := by positivity
  have H := ((((hh.mul hg).sub (hf.mul hj)).const_mul (4:ℝ)).div
    ((hf.pow 2).add (hg.pow 2)) hd.ne')
  rw [sin4]
  convert H using 1
  all_goals first | rfl | skip
  simp only [Pi.mul_apply, Pi.add_apply, Pi.sub_apply, Pi.pow_apply, Nat.cast_ofNat,
    Nat.reduceSub, pow_one]
  field_simp
  ring_nf
  grind

private def profile (F G : ℝ → ℝ) : SGField :=
  fun u v => 4 * arctan (F (u-v) / G (u+v))

private def speed (F G H J : ℝ → ℝ) : SGField :=
  fun u v => 4 * (H (u-v)*G (u+v) - F (u-v)*J (u+v)) /
    (F (u-v)^2 + G (u+v)^2)

private theorem wave {F G H J : ℝ → ℝ} {c : ℝ}
    (hf : ∀ t, HasDerivAt F (H t) t) (hg : ∀ x, HasDerivAt G (J x) x)
    (hh : ∀ t, HasDerivAt H ((c-1)*F t) t) (hj : ∀ x, HasDerivAt J (c*G x) x)
    (hp : ∀ x, 0 < G x) (energy : ∀ t x, H t^2 + J x^2 = (c-1)*F t^2 + c*G x^2) :
    Solves (profile F G) (speed F G H J) := by
  constructor
  · have cF : Continuous F := continuous_iff_continuousAt.mpr fun t => (hf t).continuousAt
    have cG : Continuous G := continuous_iff_continuousAt.mpr fun x => (hg x).continuousAt
    unfold Function.uncurry profile
    exact continuous_const.mul (Real.continuous_arctan.comp
      ((cF.comp (continuous_fst.sub continuous_snd)).div
        (cG.comp (continuous_fst.add continuous_snd)) (fun _ => (hp _).ne')))
  intro u v
  constructor
  · apply first (f := fun s => F (s-v)) (g := fun s => G (s+v))
    · simpa only [mul_one] using! (hf (u-v)).comp u ((hasDerivAt_id' u).sub_const v)
    · simpa only [mul_one] using! (hg (u+v)).comp u ((hasDerivAt_id' u).add_const v)
    · exact hp _
  · apply mixed (c := c) (f := fun s => F (u-s)) (g := fun s => G (u+s))
      (h := fun s => H (u-s)) (j := fun s => J (u+s))
    · simpa only [mul_neg_one] using! (hf (u-v)).comp v ((hasDerivAt_id' v).const_sub u)
    · simpa only [mul_one] using! (hg (u+v)).comp v ((hasDerivAt_id' v).const_add u)
    · simpa only [mul_neg_one, neg_mul] using! (hh (u-v)).comp v ((hasDerivAt_id' v).const_sub u)
    · simpa only [mul_one] using! (hj (u+v)).comp v ((hasDerivAt_id' v).const_add u)
    · exact hp _
    · exact energy _ _

/-! ## Kuen and the oscillating family -/

private theorem pulse {F H : ℝ → ℝ} {k : ℝ}
    (hf : ∀ t, HasDerivAt F (H t) t) (hh : ∀ t, HasDerivAt H ((k^2-1)*F t) t)
    (he : ∀ t, H t^2 = (k^2-1)*F t^2 + k^2) (hf0 : F 0 = 0) (hh0 : H 0 = -k) :
    Generates (fun _ => 0) (fun s => -4*k / cosh (2*k*s))
      (profile F (fun x => cosh (k*x))) := by
  have hg : ∀ x : ℝ, HasDerivAt (fun z => cosh (k*z)) (sinh (k*x)*k) x := by
    intro x
    simpa only [mul_one] using! ((hasDerivAt_id' x).const_mul k).cosh
  have hj : ∀ x : ℝ, HasDerivAt (fun z => sinh (k*z)*k) (k^2*cosh (k*x)) x := by
    intro x
    have h := ((hasDerivAt_id' x).const_mul k).sinh.mul_const k
    rw [show cosh (k*x) * (k*1)*k = k^2*cosh (k*x) by ring] at h
    exact h
  apply certify (wave (c := k^2) (J := fun x => sinh (k*x)*k) hf hg hh hj
    (fun x => cosh_pos (k*x)) (by
      intro t x
      rw [he]
      linear_combination -k^2 * cosh_sq_sub_sinh_sq (k*x)))
  intro s
  simp only [profile, speed, sub_self, hf0, hh0, zero_div, arctan_zero, mul_zero,
    zero_mul, sub_zero, zero_pow (by decide : 2 ≠ 0), zero_add,
    show k*(s+s) = 2*k*s by ring]
  have h := cosh_pos (2*k*s)
  constructor
  · trivial
  · field_simp

theorem kuen_data : Generates (fun _ => 0) (fun s => -4 / cosh (2*s)) kuen := by
  have h := pulse (F := fun t => -t) (H := fun _ => -1) (k := 1)
    (fun t => (hasDerivAt_id' t).neg)
    (fun t => by simpa using! hasDerivAt_const t (-1 : ℝ))
    (fun t => by ring) (by simp) rfl
  simpa [profile,kuen] using! h

theorem breather_data (k w : ℝ) (_hk : 0 < k) (hw : 0 < w) (e : k^2+w^2 = 1) :
    Generates (fun _ => 0) (fun s => -4*k / cosh (2*k*s)) (breather k w) := by
  apply pulse (F := fun t => -(k/w)*sin (w*t)) (H := fun t => -k*cos (w*t))
  · intro t
    have h := ((hasDerivAt_id' t).const_mul w).sin.const_mul (-(k/w))
    rw [show -(k/w) * (cos (w*t) * (w*1)) = -k*cos (w*t) by field_simp] at h
    exact h
  · intro t
    have h := ((hasDerivAt_id' t).const_mul w).cos.const_mul (-k)
    rw [show k^2-1 = -w^2 by linarith]
    convert h using 1
    all_goals first | rfl | field_simp
  · intro t
    rw [show k^2-1 = -w^2 by linarith]
    field_simp
    linarith [sin_sq_add_cos_sq (w*t)]
  · simp
  · simp

/-! ## A travelling kink and general stationary data -/

theorem dini_data (a b : ℝ) (e : b^2-a^2 = 1) :
    Generates (fun s => 4 * arctan (exp (2*b*s)))
      (fun s => 2*(a+b) / cosh (2*b*s)) (dini a b) := by
  let F := fun t => exp (a*t)
  let G := fun x => exp (-b*x)
  let H := fun t => a*F t
  let J := fun x => -b*G x
  have hf : ∀ t, HasDerivAt F (H t) t := by
    intro t
    simpa only [F, H, mul_one, mul_comm] using! ((hasDerivAt_id' t).const_mul a).exp
  have hg : ∀ x, HasDerivAt G (J x) x := by
    intro x
    simpa only [G, J, mul_one, mul_comm] using! ((hasDerivAt_id' x).const_mul (-b)).exp
  have hh : ∀ t, HasDerivAt H ((b^2-1)*F t) t := by
    intro t
    rw [show (b^2-1)*F t = a*H t by unfold H; rw [show b^2-1 = a^2 by linarith]; ring]
    exact (hf t).const_mul a
  have hj : ∀ x, HasDerivAt J (b^2*G x) x := by
    intro x
    rw [show b^2*G x = -b*J x by unfold J; ring]
    exact (hg x).const_mul (-b)
  have htarget : dini a b = profile F G := by
    funext u v
    unfold dini profile F G
    rw [← exp_sub, show a*(u-v) - -b*(u+v) = b*(u+v) + a*(u-v) by ring]
  rw [htarget]
  apply certify (wave hf hg hh hj (fun _ => exp_pos _) (by
    intro t x
    unfold H J
    rw [show b^2-1 = a^2 by linarith]
    ring))
  intro s
  constructor
  · rw [← htarget]
    simp [dini, show b*(s+s) = 2*b*s by ring]
  · simp only [speed, F, G, H, J, sub_self, mul_zero, exp_zero,
      show -b*(s+s) = -(2*b*s) by ring, cosh_eq, exp_neg]
    have hp := exp_pos (2*b*s)
    field_simp
    ring

theorem stationary_data (g h : ℝ → ℝ) (hg : ∀ x, HasDerivAt g (h x) x)
    (hh : ∀ x, HasDerivAt h (sin (g x)) x) :
    Generates (fun s => g (2*s)) (fun s => h (2*s)) (fun u v => g (u+v)) := by
  apply certify (p := fun u v => h (u+v))
  · constructor
    · exact (continuous_iff_continuousAt.mpr fun x => (hg x).continuousAt).comp
        (continuous_fst.add continuous_snd)
    · intro u v
      constructor
      · simpa only [mul_one] using! (hg (u+v)).comp u ((hasDerivAt_id' u).add_const v)
      · simpa only [mul_one] using! (hh (u+v)).comp v ((hasDerivAt_id' v).const_add u)
  · intro s
    rw [two_mul]
    exact ⟨rfl,rfl⟩

end CauchyAngle

theorem OMA.solution : type_of% @OMA.S_mo_236442.main := by
  exact ⟨CauchyAngle.kuen_data, CauchyAngle.breather_data, CauchyAngle.dini_data,
    CauchyAngle.stationary_data⟩

end
