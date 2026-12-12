import OMAStatements.S_mo_471414
import Mathlib

/-! ## Sign invariance and the sections of a ball -/

section
namespace Swirl
open MeasureTheory OMA.S_mo_471414 Set
open scoped RealInnerProductSpace ENNReal
variable {n : ℕ}

/-- Reversing the representative reflects the line parameter and preserves length. -/
theorem neg (p : Space n) (A : Set (Space n)) : steiner (-p) A = steiner p A := by
  ext x
  have hs : slice (-p) A x = Neg.neg ⁻¹' (slice p A x) := by
    ext t
    simp [slice, proj, inner_neg_left, smul_neg, neg_smul]
  change ENNReal.ofReal (2 * |⟪-p, x⟫|) < volume (slice (-p) A x) ↔
    ENNReal.ofReal (2 * |⟪p, x⟫|) < volume (slice p A x)
  rw [hs, Measure.measure_preimage_neg, inner_neg_left, abs_neg]

/-- Each fiber of a ball is an open interval, possibly empty. Centering all of
these intervals projects the center and leaves the radius unchanged. -/
theorem ball (p c : Space n) (hp : ‖p‖ = 1) (r : ℝ) (hr : 0 < r) :
    steiner p (Metric.ball c r) = Metric.ball (proj p c) r := by
  ext x
  let u := proj p x - proj p c
  let d := Real.sqrt (r^2 - ‖u‖^2)
  let b := ⟪p,c⟫
  have hu : ⟪u,p⟫ = 0 := by
    rw [real_inner_comm]
    simp [u, proj, inner_sub_right, real_inner_smul_right, hp]
  have hline (s : ℝ) : ‖u + s • p‖ < r ↔ |s| < d := by
    unfold d
    rw [← sq_lt_sq₀ (norm_nonneg _) hr.le, norm_add_sq_real, real_inner_smul_right, hu,
      norm_smul, hp, Real.norm_eq_abs, Real.lt_sqrt (abs_nonneg _), mul_one]
    constructor <;> intro h <;> linarith
  have hs : slice p (Metric.ball c r) x = Ioo (b-d) (b+d) := by
    ext t
    change proj p x + t • p ∈ Metric.ball c r ↔ b-d < t ∧ t < b+d
    have e : proj p x + t • p - c = u + (t-b) • p := by
      unfold u proj b
      module
    rw [Metric.mem_ball, dist_eq_norm, e, hline, abs_lt]
    constructor <;> rintro ⟨hl,hr'⟩ <;> constructor <;> linarith
  have e : x - proj p c = u + ⟪p,x⟫ • p := by
    unfold u proj
    module
  change ENNReal.ofReal (2 * |⟪p,x⟫|) < volume (slice p (Metric.ball c r) x) ↔
    x ∈ Metric.ball (proj p c) r
  rw [hs, Real.volume_Ioo, ENNReal.ofReal_lt_ofReal_iff_of_nonneg (by positivity),
    Metric.mem_ball, dist_eq_norm, e, hline]
  constructor <;> intro h <;> linarith

end Swirl
end

/-! ## Centered open sections and their fixed points -/

section
namespace Swirl
open OMA.S_mo_471414 MeasureTheory Set Filter Topology
open scoped RealInnerProductSpace ENNReal symmDiff
noncomputable section
variable {n : ℕ}


def place (p : Space n) (s : ℝ) (x : Space n) := proj p x + s • p

theorem height (p : Space n) (hp : ‖p‖ = 1) (s : ℝ) (x : Space n) :
    ⟪p,place p s x⟫ = s := by
  simp [place,proj,inner_add_right,inner_sub_right,real_inner_smul_right,hp]

theorem flat (p : Space n) (hp : ‖p‖ = 1) (s : ℝ) (x : Space n) :
    proj p (place p s x) = proj p x := by
  rw [proj, height p hp, place, add_sub_cancel_right]

theorem across {p q : Space n} (h : ⟪p,q⟫ = 0) (s : ℝ) (x : Space n) :
    ⟪p,place q s x⟫ = ⟪p,x⟫ := by
  simp [place,proj,inner_add_right,inner_sub_right,real_inner_smul_right,h]

theorem swap {p q : Space n} (h : ⟪p,q⟫ = 0) (s t : ℝ) (x : Space n) :
    place p s (place q t x) = place q t (place p s x) := by
  have h' : ⟪q,p⟫ = 0 := by rw [real_inner_comm,h]
  change place q t x - ⟪p,place q t x⟫ • p + s • p =
    place p s x - ⟪q,place p s x⟫ • q + t • q
  rw [across h, across h']
  unfold place proj
  abel

/-- A line section that contains a point contains a slightly wider open
centered interval. This formulation keeps track of the endpoints exactly. -/
def settled (p : Space n) (A : Set (Space n)) : Prop :=
  ∀ x ∈ A, ∃ r : ℝ, |⟪p,x⟫| < r ∧ ∀ s : ℝ, |s| < r → place p s x ∈ A

theorem settle (p : Space n) (hp : ‖p‖ = 1) (A : Set (Space n)) :
    settled p (steiner p A) := by
  intro x hx
  change ENNReal.ofReal (2 * |⟪p,x⟫|) < volume (slice p A x) at hx
  have hu : Continuous (fun r : ℝ => ENNReal.ofReal (2*r)) :=
    ENNReal.continuous_ofReal.comp (continuous_const.mul continuous_id)
  have hh : ∀ᶠ r in 𝓝[>] |⟪p,x⟫|, |⟪p,x⟫| < r := self_mem_nhdsWithin
  have he : ∀ᶠ r in 𝓝 |⟪p,x⟫|, ENNReal.ofReal (2*r) < volume (slice p A x) :=
    hu.continuousAt.eventually (gt_mem_nhds hx)
  obtain ⟨r,hr,hrr⟩ := (hh.and (he.filter_mono nhdsWithin_le_nhds)).exists
  refine ⟨r, hr, fun s hs => ?_⟩
  change ENNReal.ofReal (2 * |⟪p,place p s x⟫|) < volume (slice p A (place p s x))
  rw [height p hp]
  unfold slice
  rw [flat p hp]
  exact (ENNReal.ofReal_le_ofReal (by linarith : 2*|s| ≤ 2*r)).trans_lt hrr

theorem fixed (p : Space n) (hp : ‖p‖ = 1) (A : Set (Space n)) (h : settled p A) :
    steiner p A = A := by
  ext x
  change ENNReal.ofReal (2 * |⟪p,x⟫|) < volume (slice p A x) ↔ x ∈ A
  constructor
  · intro hx
    by_contra hn
    have hs : slice p A x ⊆ Ioo (-|⟪p,x⟫|) |⟪p,x⟫| := by
      intro t ht
      obtain ⟨r,hr,hf⟩ := h (place p t x) ht
      rw [height p hp] at hr
      apply abs_lt.mp
      by_contra! he
      have h' := hf ⟪p,x⟫ (he.trans_lt hr)
      rw [place, flat p hp, proj, sub_add_cancel] at h'
      exact hn h'
    have hm := measure_mono (μ:=volume) hs
    rw [Real.volume_Ioo, sub_neg_eq_add, ← two_mul] at hm
    exact hx.not_ge hm
  intro hx
  obtain ⟨r,hr,hf⟩ := h x hx
  have hs : Ioo (-r) r ⊆ slice p A x := fun s h' => hf s (abs_lt.mpr h')
  refine lt_of_lt_of_le ?_ (measure_mono hs)
  rw [Real.volume_Ioo,sub_neg_eq_add,←two_mul,ENNReal.ofReal_lt_ofReal_iff_of_nonneg (by positivity)]
  linarith

end
end Swirl
end

/-! ## Preservation and stabilization in a finite orthogonal family -/

section
namespace Swirl
open OMA.S_mo_471414 MeasureTheory Set Filter Topology
open scoped RealInnerProductSpace ENNReal symmDiff
noncomputable section
variable {n : ℕ}


/-- In an orthogonal direction, the lengths of the displaced parallel
sections increase to the original length as the outward displacement
decreases to zero. This preserves even the endpoint convention. -/
theorem preserve {p q : Space n} (hp : ‖p‖ = 1) (h : ⟪p,q⟫ = 0)
    {A : Set (Space n)} (ha : settled p A) : settled p (steiner q A) := by
  intro x hx
  have h' : ⟪q,p⟫ = 0 := by rw [real_inner_comm,h]
  let a := |⟪p,x⟫|
  let L (u : ℝ) := slice q A (place p u x)
  have hm (u v : ℝ) (hv : |u| ≤ |v|) : L v ⊆ L u := by
    intro t ht
    change place q t (place p v x) ∈ A at ht
    change place q t (place p u x) ∈ A
    rw [←swap h] at ht ⊢
    obtain ⟨r,hr,hs⟩ := ha _ ht
    rw [height p hp] at hr
    have he := hs u (hv.trans_lt hr)
    rwa [place,flat p hp] at he
  let R (k : ℕ) := a + 1 / ((k:ℝ) + 1)
  have hr (k) : 0 < R k := by unfold R a; positivity
  have har (k) : a < R k := by unfold R; exact lt_add_of_pos_right _ (by positivity)
  have inc : Monotone (fun k => L (R k)) := by
    intro j k hj
    apply hm
    rw [abs_of_pos (hr _),abs_of_pos (hr _)]
    exact add_le_add_right (one_div_le_one_div_of_le (by positivity)
      (by exact_mod_cast Nat.add_le_add_right hj 1)) _
  have sub : slice q A x ⊆ ⋃ k, L (R k) := by
    intro t ht
    obtain ⟨r,hr',hs⟩ := ha (place q t x) ht
    rw [across h] at hr'
    obtain ⟨k,hk⟩ := exists_nat_one_div_lt (sub_pos.mpr hr')
    refine mem_iUnion.mpr ⟨k,?_⟩
    change place q t (place p (R k) x) ∈ A
    rw [←swap h]
    apply hs
    rw [abs_of_pos (hr k)]
    exact add_lt_of_lt_sub_left hk
  have he : ENNReal.ofReal (2*|⟪q,x⟫|) < volume (⋃ k, L (R k)) :=
    lt_of_lt_of_le hx (measure_mono sub)
  obtain ⟨k,hk⟩ :=
    ((tendsto_measure_iUnion_atTop inc).eventually (lt_mem_nhds he)).exists
  refine ⟨R k,har k,fun s hs => ?_⟩
  change ENNReal.ofReal (2*|⟪q,place p s x⟫|) < volume (L s)
  rw [across h']
  exact lt_of_lt_of_le hk (measure_mono (hm s (R k) (by rw [abs_of_pos (hr k)]; exact hs.le)))

theorem stabilize (n : ℕ) (D : Finset (Space n)) (hd : ∀ d ∈ D, ‖d‖ = 1)
    (ho : ∀ d ∈ D, ∀ e ∈ D, d ≠ e → ⟪d,e⟫ = 0)
    (p : ℕ → Space n) (hp : ∀ k, ∃ d ∈ D, p k = d ∨ p k = -d)
    (A : Set (Space n)) : ∃ N : ℕ, ∀ k ≥ N, runS p A k = runS p A N := by
  have hs (d : Space n) (j : ℕ) (h : p j = d ∨ p j = -d) :
      runS p A (j+1) = steiner d (runS p A j) := by
    rw [runS]
    rcases h with h|h
    · rw [h]
    · rw [h,Swirl.neg]
  let Used := fun d => ∃ j, p j = d ∨ p j = -d
  have hev : ∀ᶠ k in atTop, ∀ d ∈ D, Used d → settled d (runS p A k) := by
    rw [D.eventually_all]
    intro d hD
    by_cases hu : Used d
    · obtain ⟨j,hj⟩ := hu
      filter_upwards [eventually_ge_atTop (j+1)] with k hk
      intro _
      induction k, hk using Nat.le_induction with
      | base => rw [hs d j hj]; exact settle d (hd d hD) _
      | succ k _ ih =>
        obtain ⟨e,hE,hk⟩ := hp k
        rw [hs e k hk]
        by_cases he : d = e
        · subst e
          exact settle d (hd d hD) _
        exact preserve (hd d hD) (ho d hD e hE he) ih
    exact Eventually.of_forall fun _ h => (hu h).elim
  obtain ⟨N,hN⟩ := hev.exists_forall_of_atTop
  refine ⟨N,fun k hk => ?_⟩
  induction k, hk using Nat.le_induction with
  | base => rfl
  | succ k hk ih =>
    obtain ⟨d,hD,hj⟩ := hp k
    rw [hs d k hj,fixed d (hd d hD) _ (hN k hk d hD ⟨k,hj⟩),ih]
end
end Swirl
end

/-! ## Slowly turning centers with orthogonal consecutive directions -/

section
namespace Swirl
open OMA.S_mo_471414 Real
open scoped RealInnerProductSpace
noncomputable section

namespace Turn

def step (k : ℕ) : ℝ := 1 / ((k:ℝ) + 3)

def angle : ℕ → ℝ
  | 0 => 0
  | k + 1 => angle k + step k

def radius : ℕ → ℝ
  | 0 => 16
  | k + 1 => radius k * cos (step k)

theorem radius_bounds (k : ℕ) : 8 + 16 / ((k:ℝ)+2) ≤ radius k ∧ radius k ≤ 16 := by
  induction k with
  | zero => norm_num [radius]
  | succ k ih =>
    have hk : 0 ≤ (k:ℝ) := by positivity
    have hr : 0 ≤ radius k := le_trans (by positivity) ih.1
    rw [radius]
    constructor
    · have decay : radius k * (step k)^2 / 2 ≤ 8 * (step k)^2 := by
        linarith [mul_le_mul_of_nonneg_right ih.2 (sq_nonneg (step k))]
      have gap : 16 / ((k:ℝ)+1+2) + 8 * (step k)^2 ≤ 16 / ((k:ℝ)+2) := by
        unfold step
        rw [show (k:ℝ)+1+2 = k+3 by ring]
        field_simp
        nlinarith
      push_cast
      linarith [ih.1, mul_le_mul_of_nonneg_left
        (Real.one_sub_sq_div_two_le_cos (x := step k)) hr]
    · exact (mul_le_of_le_one_right hr (Real.cos_le_one _)).trans ih.2

theorem angle_bounds (m j : ℕ) :
    (j : ℝ) / (m+j+3:ℝ) ≤ angle (m+j) - angle m ∧
    angle (m+j) - angle m ≤ (j : ℝ) / (m+3:ℝ) := by
  induction j with
  | zero => simp
  | succ j ih =>
    rw [← Nat.add_assoc, angle]
    unfold step
    push_cast
    have hu : 1 / ((m:ℝ)+j+3) ≤ 1 / ((m:ℝ)+3) :=
      one_div_le_one_div_of_le (by positivity) (by linarith [Nat.cast_nonneg (α := ℝ) j])
    have hl : ((j:ℝ)+1) / (m+(j+1)+3:ℝ) ≤ ((j:ℝ)+1) / (m+j+3:ℝ) :=
      div_le_div_of_nonneg_left (by positivity) (by positivity) (by linarith)
    constructor
    · refine hl.trans ?_
      rw [add_div]
      linarith [ih.1]
    · rw [add_div]
      linarith [ih.2]

theorem angle_double {m : ℕ} (hm : 3 ≤ m) :
    1/3 ≤ angle (2*m) - angle m ∧ angle (2*m) - angle m ≤ 1 := by
  have hm' : 3 ≤ (m:ℝ) := by exact_mod_cast hm
  rw [two_mul]
  obtain ⟨h₁,h₂⟩ := angle_bounds m m
  exact ⟨le_trans (by rw [div_le_div_iff₀ (by norm_num) (by positivity)]; linarith) h₁,
    le_trans h₂ (by rw [div_le_iff₀ (by positivity)]; linarith)⟩

def vec (a b c : ℝ) : Space 3 := !₂[a, b, c]

theorem dot (a b c d e f : ℝ) :
    ⟪vec a b c, vec d e f⟫ = d * a + e * b + f * c := by
  simp [vec, PiLp.inner_apply, Fin.sum_univ_succ]
  ring

theorem vec_sub (a b c d e f r : ℝ) :
    vec a b c - r • vec d e f = vec (a-r*d) (b-r*e) (c-r*f) := by
  ext i
  fin_cases i <;> rfl

def pt (r a : ℝ) := vec (r*cos a) (r*sin a) 0
def normal (a : ℝ) := vec (-sin a) (cos a) 0
def vertical := vec 0 0 1

theorem unit_normal (a : ℝ) : ‖normal a‖ = 1 := by
  have h : ‖normal a‖^2 = 1 := by
    rw [← real_inner_self_eq_norm_sq, normal, dot]
    nlinarith [Real.sin_sq_add_cos_sq a]
  nlinarith [norm_nonneg (normal a)]

theorem unit_vertical : ‖vertical‖ = 1 := by
  have h : ‖vertical‖^2 = 1 := by
    rw [← real_inner_self_eq_norm_sq, vertical, dot]
    norm_num
  nlinarith [norm_nonneg vertical]

theorem normal_dot (r a b : ℝ) :
    ⟪normal b, pt r a⟫ = r * sin (a-b) := by
  rw [normal, pt, dot, Real.sin_sub]
  ring

theorem proj_normal (r a b : ℝ) :
    proj (normal b) (pt r a) = pt (r * cos (b-a)) b := by
  have hc : cos a = cos b * cos (a-b) - sin b * sin (a-b) := by
    rw [← Real.cos_add, show b+(a-b)=a by ring]
  have hs : sin a = sin b * cos (a-b) + cos b * sin (a-b) := by
    rw [← Real.sin_add, show b+(a-b)=a by ring]
  rw [proj, normal_dot, pt, pt, normal, vec_sub, ← neg_sub a b, Real.cos_neg, hc, hs]
  congr 1 <;> ring

theorem far {m : ℕ} (hm : 3 ≤ m) :
    1 ≤ dist (pt (radius m) (angle m)) (pt (radius (2*m)) (angle (2*m))) := by
  obtain ⟨hl, hu⟩ := angle_double hm
  have hn : 0 ≤ angle (2*m) - angle m := by linarith
  have hs : 1/6 ≤ sin (angle (2*m) - angle m) := by
    nlinarith [Real.sin_ge_sub_cube hn, pow_le_pow_left₀ hn hu 3]
  have hr : 8 ≤ radius (2*m) :=
    le_trans (le_add_of_nonneg_right (by positivity)) (radius_bounds (2*m)).1
  rw [dist_comm, dist_eq_norm]
  have he := real_inner_le_norm (normal (angle m))
    (pt (radius (2*m)) (angle (2*m)) - pt (radius m) (angle m))
  rw [unit_normal, one_mul, inner_sub_right, normal_dot, normal_dot,
    sub_self, Real.sin_zero, mul_zero, sub_zero] at he
  exact le_trans (by norm_num : (1:ℝ) ≤ 8 * (1/6))
    ((mul_le_mul hr hs (by norm_num) (by linarith)).trans he)

def p (k : ℕ) := if k % 2 = 0 then vertical else normal (angle (k/2+1))
def c (k : ℕ) := pt (radius (k/2)) (angle (k/2))

theorem perp (k : ℕ) : ⟪p k, p (k+1)⟫ = 0 := by
  rcases Nat.mod_two_eq_zero_or_one k with h | h
  · simp [p, h, show (k+1)%2 ≠ 0 by omega, vertical, normal, dot]
  · simp [p, h, show (k+1)%2 = 0 by omega, vertical, normal, dot]

theorem update (k : ℕ) : c (k+1) = proj (p k) (c k) := by
  rcases Nat.mod_two_eq_zero_or_one k with h | h
  · simp [c, p, h, show (k+1)/2=k/2 by omega, proj, vertical, pt, dot]
  · simp only [p, c, if_neg (show k%2 ≠ 0 by omega), show (k+1)/2=k/2+1 by omega,
      proj_normal, radius, angle, add_sub_cancel_left]

end Turn

theorem rotate : ∃ (p : ℕ → Space 3) (c : ℕ → Space 3), (∀ k, ‖p k‖ = 1) ∧
    (∀ k, ⟪p k, p (k+1)⟫ = 0) ∧ (∀ k, c (k+1) = proj (p k) (c k)) ∧
    ∀ m : ℕ, 3 ≤ m → 1 ≤ dist (c (2*m)) (c (2*(2*m))) := by
  refine ⟨Turn.p, Turn.c, ?_, Turn.perp, Turn.update, ?_⟩
  · intro k
    unfold Turn.p
    split
    · exact Turn.unit_vertical
    · exact Turn.unit_normal _
  · intro m hm
    simpa [Turn.c] using Turn.far hm

end
end Swirl
end

/-! ## Failure of convergence in symmetric difference -/

section
open OMA.S_mo_471414 MeasureTheory Set Filter Topology
open scoped RealInnerProductSpace ENNReal symmDiff

theorem OMA.solution : type_of% @OMA.S_mo_471414.main := by
  refine ⟨Swirl.stabilize, ?_⟩
  obtain ⟨p,c,hp,ho,hu,hd⟩ := Swirl.rotate
  let r : ℝ := 1/4
  have hr : 0 < r := by norm_num [r]
  let B := fun k => Metric.ball (c k) r
  have hm : 0 < volume (B 0) := Metric.measure_ball_pos volume _ hr
  have hB (k : ℕ) : runS p (B 0) k = B k := by
    induction k with
    | zero => rfl
    | succ k ih =>
      rw [runS,ih]
      exact (Swirl.ball (p k) (c k) (hp k) r hr).trans (by unfold B; rw [hu k])
  refine ⟨p,c 0,r,hr,hm,measure_ball_lt_top,hp,ho,?_⟩
  intro Y hY
  have hf : Tendsto (fun k => volume (B k ∆ Y)) atTop (𝓝 0) := by
    change Tendsto (fun k => volume (runS p (B 0) k ∆ Y)) atTop (𝓝 0) at hY
    simpa only [hB] using hY
  have ht : Tendsto (fun k : ℕ => 2*k) atTop atTop :=
    tendsto_atTop_mono (fun k => by dsimp; omega) tendsto_id
  have hh := (hf.comp ht).add (hf.comp (ht.comp ht))
  rw [zero_add] at hh
  obtain ⟨k,hk,hlt⟩ := ((eventually_ge_atTop 3).and (hh.eventually (gt_mem_nhds hm))).exists
  have hsub : B (2*k) ⊆ (B (2*k) ∆ Y) ∪ (B (2*(2*k)) ∆ Y) := by
    intro x hx
    by_cases hy : x ∈ Y
    · right
      refine mem_symmDiff.mpr (.inr ⟨hy,?_⟩)
      intro hx'
      have hi : dist x (c (2*k)) < 1/4 := hx
      have hj : dist x (c (2*(2*k))) < 1/4 := hx'
      rw [dist_comm] at hi
      linarith [hd k hk,dist_triangle (c (2*k)) x (c (2*(2*k)))]
    exact .inl (mem_symmDiff.mpr (.inl ⟨hx,hy⟩))
  have eq : volume (B 0) = volume (B (2*k)) := by
    simp only [B,EuclideanSpace.volume_ball_fin_three]
  exact hlt.not_ge (eq.le.trans ((measure_mono hsub).trans (measure_union_le _ _)))
end
