import OMAStatements.S_mo_203620
import Mathlib

noncomputable section
open Set Filter
open scoped Topology ContDiff
namespace Zeno

/-- Coefficients small enough to smooth any one prescribed sequence of bumps. -/
theorem tiny (g : ℕ → ℝ → ℝ) (hg : ∀ n, ContDiff ℝ ∞ (g n))
    (hc : ∀ n, HasCompactSupport (g n)) :
    ∃ e : ℕ → ℝ, (∀ n, 0 < e n) ∧ ∀ a : ℕ → ℝ, (∀ n, |a n| ≤ e n) →
    ContDiff ℝ ∞ (fun x => ∑' n, a n * g n x) := by
  have bound (n k : ℕ) : ∃ B : ℝ, ∀ x, ‖iteratedFDeriv ℝ k (g n) x‖ ≤ B := by
    obtain ⟨B,hB⟩ := ((hg n).continuous_iteratedFDeriv (m := k) (mod_cast (le_top : (k : ℕ∞) ≤ ⊤))).norm.bddAbove_range_of_hasCompactSupport
      (HasCompactSupport.comp_left ((hc n).iteratedFDeriv k) norm_zero)
    exact ⟨B,fun x => hB (mem_range_self x)⟩
  choose B hB using bound
  let M (n : ℕ) := 1 + ∑ k ∈ Finset.range (n+1), |B n k|
  have hM (n : ℕ) : 0 < M n := by dsimp [M]; positivity
  refine ⟨fun n => (1/2 : ℝ)^n / M n, fun n => div_pos (by positivity) (hM n), ?_⟩
  intro a ha
  apply contDiff_tsum_of_eventually (v := fun _ n => (1/2 : ℝ)^n)
  · intro n
    exact contDiff_const.mul (hg n)
  · intro k _
    exact summable_geometric_of_norm_lt_one (by norm_num)
  · intro k _
    rw [Nat.cofinite_eq_atTop]
    filter_upwards [eventually_ge_atTop k] with n hn
    intro x
    have hm : ‖iteratedFDeriv ℝ k (g n) x‖ ≤ M n := by
      have hs := Finset.single_le_sum (f := fun j => |B n j|) (fun j _ => abs_nonneg _) (Finset.mem_range.mpr (Nat.lt_succ_of_le hn))
      exact (hB n k x).trans ((le_abs_self _).trans (by dsimp [M]; linarith))
    change ‖iteratedFDeriv ℝ k (a n • g n) x‖ ≤ _
    rw [iteratedFDeriv_const_smul_apply, norm_smul, Real.norm_eq_abs]
    · calc
        _ ≤ ((1/2 : ℝ)^n / M n) * M n := mul_le_mul (ha n) hm (norm_nonneg _) (div_nonneg (by positivity) (hM n).le)
        _ = _ := div_mul_cancel₀ _ (hM n).ne'
    · exact (hg n).contDiffAt.of_le (mod_cast le_top)
end Zeno
end

noncomputable section
open Set Filter
open scoped Topology ContDiff
namespace Zeno

def X (n : ℕ) := (1/2 : ℝ)^n
theorem xp (n : ℕ) : 0 < X n := by unfold X; positivity
theorem xs (n : ℕ) : X (n+1) = X n / 2 := by simp [X,pow_succ]; ring
theorem xd (n : ℕ) : X (n+1) < X n := by rw [xs]; linarith [xp n]
theorem anti : StrictAnti X := strictAnti_nat_of_succ_lt xd

def bump (n : ℕ) : ContDiffBump (X n) :=
  ⟨X n/16, X n/8, by positivity [xp n], by linarith [xp n]⟩
def g (n : ℕ) (x : ℝ) := bump n x
def j (n : ℕ) (x : ℝ) := g n x * (x-X n)
theorem g0 (n : ℕ) {x : ℝ} (h : x ≤ 7*X n/8 ∨ 9*X n/8 ≤ x) : g n x = 0 := by
  apply (bump n).zero_of_le_dist
  change X n / 8 ≤ dist x (X n)
  rw [Real.dist_eq, le_abs]; rcases h with h|h
  · right; linarith
  · left; linarith

theorem goff (n k : ℕ) {x : ℝ} (h1 : 7*X n/8 ≤ x) (h2 : x ≤ 9*X n/8) (hne : k ≠ n) : g k x = 0 := by
  apply g0
  rcases lt_or_gt_of_ne hne with h|h
  · left
    have hh := anti.antitone (Nat.succ_le_of_lt h)
    rw [xs] at hh
    linarith [xp k]
  · right
    have hh := anti.antitone (Nat.succ_le_of_lt h)
    rw [xs] at hh
    linarith [xp n]

theorem gfar (n k : ℕ) {x : ℝ} (h1 : X (n+1) ≤ x) (h2 : x ≤ X n)
    (ha : k ≠ n) (hb : k ≠ n+1) : g k x = 0 := by
  apply g0
  by_cases h : k<n
  · left
    have hh := anti.antitone (Nat.succ_le_of_lt h)
    rw [xs] at hh
    linarith [xp k]
  · right
    have hs : n+1<k := by omega
    have hh := anti.antitone (Nat.succ_le_of_lt hs)
    rw [xs] at hh
    linarith [xp (n+1)]

def slope (h : ℕ → ℝ) (n : ℕ) := (h n-h (n+1))/(X n-X (n+1))
theorem rise (h : ℕ → ℝ) (n : ℕ) :
    slope h n * (X n-X (n+1)) = h n-h (n+1) := div_mul_cancel₀ _ (sub_pos.mpr (xd n)).ne'
theorem sform (h : ℕ → ℝ) (n : ℕ) : slope h n = 2*(h n-h (n+1))/X n := by
  unfold slope; rw [xs]; field_simp [(xp n).ne']; ring

def weight (s : ℝ) := (Real.sqrt (1+s^2))⁻¹
theorem wp (s : ℝ) : 0 < weight s := by unfold weight; positivity

def mid (u v : ℝ) := (weight u * u + weight v * v)/(weight u + weight v)
theorem mrange {u v : ℝ} (h : v < u) : v < mid u v ∧ mid u v < u := by
  have hu := wp u; have hv := wp v
  constructor
  · apply (lt_div_iff₀ (add_pos hu hv)).2; nlinarith [mul_pos hu (sub_pos.mpr h)]
  · apply (div_lt_iff₀ (add_pos hu hv)).2; nlinarith [mul_pos hv (sub_pos.mpr h)]

def tangent (h : ℕ → ℝ) : ℕ → ℝ
  | 0 => 2*slope h 0
  | n+1 => mid (slope h n) (slope h (n+1))

def allowance (e d : ℕ → ℝ) (n : ℕ) := min (min (X n) (e n)) (min (X n * d n / 8) (X n * d (n+1) / 8))
def height (e d : ℕ → ℝ) : ℕ → ℝ
  | 0 => allowance e d 0
  | n+1 => min (height e d n / 8) (allowance e d (n+1))

theorem height_spec {e d : ℕ → ℝ} (he : ∀ n, 0 < e n) (hd : ∀ n, 0 < d n) :
    let h := height e d
    (∀ n, 0 < h n) ∧ (∀ n, h n ≤ allowance e d n) ∧ (∀ n, h (n+1) ≤ h n/8) := by
  have hp (n : ℕ) : 0 < allowance e d n := by
    simp only [allowance,lt_min_iff]; exact ⟨⟨xp n,he n⟩,by have := xp n; have := hd n; have := hd (n+1); constructor <;> positivity⟩
  refine ⟨?_,?_,fun n => min_le_left _ _⟩
  · intro n; induction n with
    | zero => exact hp 0
    | succ n ih => exact lt_min (by change 0 < height e d n / 8; positivity) (hp _)
  · intro n; cases n with
    | zero => exact le_rfl
    | succ n => exact min_le_right _ _

theorem slopes {h : ℕ → ℝ} (hp : ∀ n, 0 < h n) (hc : ∀ n, h (n+1) ≤ h n/8) (n : ℕ) :
    0 < slope h n ∧ slope h (n+1) < slope h n ∧ slope h n < 2*h n/X n := by
  rw [sform,sform,xs]
  have h0 := hp n; have h1 := hp (n+1); have h2 := hp (n+1+1)
  have h3 := hc n;have h4 := hc (n+1);have hx := xp n
  constructor
  · apply div_pos _ hx; linarith
  constructor
  · rw [div_lt_div_iff₀ (by positivity) hx]
    nlinarith [mul_pos hx (show 0 < h n - 3*h (n+1)+2*h (n+1+1) by linarith)]
  · apply (div_lt_div_iff_of_pos_right hx).2; linarith
end Zeno
end

noncomputable section
open Set Filter
open scoped Topology ContDiff
namespace Zeno

def graph (h m : ℕ → ℝ) (x : ℝ) := (∑' n, h n * g n x) + ∑' n, m n * j n x

theorem graph_one {h m : ℕ → ℝ} {x : ℝ} {n : ℕ} (hoff : ∀ k≠n, g k x = 0) :
    graph h m x = g n x * (h n + m n*(x-X n)) := by
  unfold graph
  rw [tsum_eq_single n (fun k hk => by rw [hoff k hk,mul_zero]), tsum_eq_single n (fun k hk => by simp [j,hoff k hk])]
  unfold j; ring

theorem graph_at (h m : ℕ → ℝ) (n : ℕ) :
    graph h m =ᶠ[𝓝 (X n)] (fun x => h n + m n*(x-X n)) := by
  have ha : 7*X n/8 < X n := by linarith [xp n]
  have hb : X n < 9*X n/8 := by linarith [xp n]
  filter_upwards [lt_mem_nhds ha,gt_mem_nhds hb,(bump n).eventuallyEq_one] with x hx hy hz
  rw [graph_one (fun k hk => goff n k hx.le hy.le hk)]
  change bump n x = 1 at hz
  simp [g,hz]

theorem graph_zero (h m : ℕ → ℝ) : graph h m 0 = 0 ∧ graph h m 2 = 0 := by
  have low (k : ℕ) : g k 0 = 0 := g0 k (Or.inl (by linarith [xp k]))
  have high (k : ℕ) : g k 2 = 0 := by
    have hh := anti.antitone (Nat.zero_le k)
    have h0 : X 0 = 1 := by simp [X]
    apply g0 k (Or.inr (by linarith))
  simp [graph,j,low,high]

theorem chord {h m : ℕ → ℝ} (hp : ∀ n, 0 < h n) (hm : ∀ n, slope h n < m n ∧ m (n+1) < slope h n)
    (n : ℕ) {x : ℝ} (h1 : X (n+1) < x) (h2 : x < X n) :
    graph h m x < h n + slope h n*(x-X n) := by
  let s := slope h n
  let y := h n + s*(x-X n)
  have hy : y = h (n+1) + s*(x-X (n+1)) := by dsimp [y,s]; linarith [rise h n]
  have hpos : 0 < y := by
    by_cases hs : 0 ≤ s
    · rw [hy]; linarith [hp (n+1), mul_nonneg hs (sub_pos.mpr h1).le]
    · dsimp [y]; linarith [hp n,mul_nonneg_of_nonpos_of_nonpos (le_of_not_ge hs) (sub_neg.mpr h2).le]
  have scale {b l : ℝ} (hb : 0 ≤ b) (hb' : b ≤ 1) (hl : l < y) : b*l < y := by
    by_cases h : 0 ≤ l
    · exact (mul_le_of_le_one_left h hb').trans_lt hl
    · exact (mul_nonpos_of_nonneg_of_nonpos hb (le_of_not_ge h)).trans_lt hpos
  have far := fun k => gfar n k h1.le h2.le
  by_cases hb : g n x = 0
  · rw [graph_one (n := n+1) (fun k hk => by by_cases t : k=n; simpa [t] using hb; exact far k t hk)]
    apply scale (bump (n+1)).nonneg (bump (n+1)).le_one
    rw [hy]; exact add_lt_add_right (mul_lt_mul_of_pos_right (hm n).2 (sub_pos.mpr h1)) _
  · have ht : 7*X n/8 < x := lt_of_not_ge (fun h => hb (g0 n (Or.inl h)))
    have ha : x ≤ 9*X n/8 := by linarith [xp n]
    rw [graph_one (fun k hk => goff n k ht.le ha hk)]
    apply scale (bump n).nonneg (bump n).le_one
    exact add_lt_add_right (mul_lt_mul_of_neg_right (hm n).1 (sub_neg.mpr h2)) _

theorem data_exists : ∃ h : ℕ → ℝ, (∀ n, 0<h n) ∧ (∀ n, h n ≤ X n) ∧
    (∀ n, 0 < slope h n ∧ slope h (n+1) < slope h n ∧ slope h n < 2) ∧
    (∀ n, slope h n < tangent h n ∧ tangent h (n+1) < slope h n) ∧
    ContDiff ℝ ∞ (graph h (tangent h)) := by
  have gs (n : ℕ) : ContDiff ℝ ∞ (g n) := (bump n).contDiff
  have gc (n : ℕ) : HasCompactSupport (g n) := (bump n).hasCompactSupport
  obtain ⟨e,he,hs⟩ := tiny g gs gc
  obtain ⟨d,hd,ht⟩ := tiny j (fun n => (gs n).mul (contDiff_id.sub contDiff_const))
    (fun n => (gc n).mul_right)
  let h := height e d
  obtain ⟨hp, ha, hc⟩ := height_spec he hd
  have hx (n : ℕ) : h n ≤ X n := (ha n).trans ((min_le_left _ _).trans (min_le_left _ _))
  have sd := slopes hp hc
  have sp (n : ℕ) : 0 < slope h n := (sd n).1
  have sb (n : ℕ) : slope h (n+1) < slope h n := (sd n).2.1
  have tr (n : ℕ) : slope h n < tangent h n ∧ tangent h (n+1) < slope h n := by
    refine ⟨?_,(mrange (sb n)).2⟩
    cases n with
    | zero => change slope h 0 < 2*slope h 0; linarith [sp 0]
    | succ n => exact (mrange (sb n)).1
  refine ⟨h,hp,hx,fun n => ⟨sp n,sb n,(sd n).2.2.trans_le ((div_le_iff₀ (xp n)).2 (by linarith [hx n]))⟩,tr,?_,⟩
  apply (hs h (fun n => ?_)).add (ht (tangent h) (fun n => ?_))
  · rw [abs_of_pos (hp n)]
    exact (ha n).trans ((min_le_left _ _).trans (min_le_right _ _))
  · rw [abs_of_pos ((sp n).trans (tr n).1)]
    cases n with
    | zero =>
      change 2*slope h 0 ≤ d 0
      have hh : h 0 ≤ X 0*d 0/8 := (ha 0).trans ((min_le_right _ _).trans (min_le_left _ _))
      have hv := (lt_div_iff₀ (xp 0)).1 (sd 0).2.2
      have hz : X 0 = 1 := by simp [X]
      rw [hz] at hh hv
      change slope h 0 * 1 < 2 * h 0 at hv
      linarith [hd 0]
    | succ n =>
      apply (tr n).2.le.trans
      apply (sd n).2.2.le.trans
      apply (div_le_iff₀ (xp n)).2
      have hh : h n ≤ X n*d (n+1)/8 := (ha n).trans ((min_le_right _ _).trans (min_le_right _ _))
      nlinarith [mul_pos (xp n) (hd (n+1))]
end Zeno
end

noncomputable section
open Set Filter OMA.S_mo_203620
open scoped Topology ContDiff
namespace Zeno

def table (f : ℝ → ℝ) : Set Pt := {p | f p.1 < p.2}
def phi (f : ℝ → ℝ) (p : Pt) := p.2 - f p.1

theorem normal_graph {f : ℝ → ℝ} {x d y : ℝ} (hf : HasDerivAt f d x) :
    normal (phi f) (x,y) = (-d,1) := by
  let p : Pt := (x,y)
  have hh := (hasFDerivAt_snd (𝕜 := ℝ) (p := p)).sub (hf.hasFDerivAt.comp p (hasFDerivAt_fst (𝕜 := ℝ) (p := p)))
  change HasFDerivAt (phi f) _ (x,y) at hh
  simp [normal,hh.fderiv,ContinuousLinearMap.comp_apply]

theorem boundary {f : ℝ → ℝ} (hf : Continuous f) (p : Pt) : p ∈ frontier (table f) ↔ f p.1 = p.2 := by
  refine ⟨fun hp => frontier_lt_subset_eq (hf.comp continuous_fst) continuous_snd hp,?_⟩
  intro hp
  have hop : IsOpen (table f) := isOpen_lt (hf.comp continuous_fst) continuous_snd
  rw [frontier,hop.interior_eq]
  refine ⟨Metric.mem_closure_iff.2 ?_,by change ¬f p.1 < p.2; rw [hp]; exact lt_irrefl _⟩
  intro ε hε
  refine ⟨(p.1,p.2+ε/2),?_,?_⟩
  · change f p.1 < p.2+ε/2; linarith
  · rw [Prod.dist_eq,dist_self,Real.dist_eq]
    simp only [sub_add_cancel_left,abs_neg]
    rw [max_lt_iff,abs_lt]; constructor <;> first | assumption | constructor <;> linarith

theorem region_def {f : ℝ → ℝ} (hf : ContDiff ℝ ∞ f) (p : Pt) (hp : f p.1 = p.2) :
    defines (table f) p (phi f) := by
  refine ⟨contDiff_snd.sub (hf.comp contDiff_fst),sub_eq_zero.mpr hp.symm,?_,?_⟩
  · have hd := (hf.differentiable (by simp)).differentiableAt (x := p.1)
    rw [show normal (phi f) p = (-deriv f p.1,1) from normal_graph hd.hasDerivAt]
    intro e; have := congrArg Prod.snd e; norm_num at this
  · exact .of_forall fun q => by change f q.1 < q.2 ↔ 0 < q.2 - f q.1; exact sub_pos.symm

theorem connected {f : ℝ → ℝ} (hf : Continuous f) : IsPreconnected (table f) := by
  let move : Pt → Pt := fun p => (p.1,p.2+f p.1)
  have eq : table f = move '' ((univ : Set ℝ) ×ˢ Ioi (0:ℝ)) := by
    ext ⟨x,y⟩
    constructor
    · intro h; exact ⟨(x,y-f x),⟨mem_univ _,show 0 < y-f x from sub_pos.mpr h⟩,by simp [move]⟩
    · rintro ⟨⟨x',y'⟩,⟨_,h⟩,he⟩; rw [← he]; change f x' < y'+f x'; change 0<y' at h; linarith
  rw [eq]
  exact (isPreconnected_univ.prod isPreconnected_Ioi).image _ (continuous_fst.prodMk (continuous_snd.add (hf.comp continuous_fst))).continuousOn

theorem nonconvex {f : ℝ → ℝ} (ha : f 0 = 0) (hb : f 2 = 0) (hc : 0 < f 1) : ¬Convex ℝ (table f) := by
  intro h
  let a : Pt := (0,f 1/2)
  let b : Pt := (2,f 1/2)
  have h1 : a ∈ table f := by change f 0 < f 1/2; linarith
  have h2 : b ∈ table f := by change f 2 < f 1/2; linarith
  have hh := h h1 h2 (a := (1/2:ℝ)) (b := (1/2:ℝ)) (by norm_num) (by norm_num) (by norm_num)
  change f ((1/2)*0 + (1/2)*2) < (1/2)*(f 1/2)+(1/2)*(f 1/2) at hh
  norm_num at hh; linarith
end Zeno
end

noncomputable section
open Set Filter OMA.S_mo_203620
open scoped Topology ContDiff
namespace Zeno

def vel (s : ℝ) : Pt := (-weight s,-(weight s*s))
theorem mag (s : ℝ) : (weight s)^2 + (weight s*s)^2 = 1 := by
  have hs : 0 < 1+s^2 := by positivity
  unfold weight
  rw [mul_pow,inv_pow,Real.sq_sqrt hs.le]
  field_simp [hs.ne']

theorem mirror (u v : ℝ) : reflects (vel u) (vel v) (-mid u v,1) := by
  let a := weight u;let b := weight v;let m := mid u v
  have hp : 0<a+b := add_pos (wp u) (wp v)
  have hm : m*(a+b)=a*u+b*v := div_mul_cancel₀ _ hp.ne'
  have uu : a^2+(a*u)^2=1 := mag u
  have vv : b^2+(b*v)^2=1 := mag v
  have ht : (a-b)+m*(a*u-b*v)=0 := by
    apply (mul_eq_zero.mp (show (a+b)*((a-b)+m*(a*u-b*v))=0 from ?_)).resolve_left hp.ne'
    calc
      _ = (a+b)*(a-b)+(m*(a+b))*(a*u-b*v) := by ring
      _ = 0 := by rw [hm]; linarith only [uu,vv]
  have den : 0 < m*m+1 := by nlinarith [sq_nonneg m]
  unfold reflects
  ext
  · change -b = -a - (2*((-a)*(-m)+(-(a*u))*1)/((-m)*(-m)+1*1))*(-m)
    have hu : (a+b)*m = a*u+b*v := by linarith only [hm]
    have d : (-m)*(-m)+1*1 ≠ 0 := by linarith only [den]
    field_simp [d]
    linear_combination (norm := ring_nf) ht - m*(hu)
  · change -(b*v) = -(a*u) - (2*((-a)*(-m)+(-(a*u))*1)/((-m)*(-m)+1*1))*1
    have hu : (a+b)*m = a*u+b*v := by linarith only [hm]
    have d : (-m)*(-m)+1*1 ≠ 0 := by linarith only [den]
    field_simp [d]
    linear_combination (norm := ring_nf) m*ht + hu

def duration (h : ℕ → ℝ) (n : ℕ) := (X n - X (n+1)) / weight (slope h n)
theorem dur_pos (h : ℕ → ℝ) (n : ℕ) : 0<duration h n := div_pos (sub_pos.mpr (xd n)) (wp _)
theorem dur_mul (h : ℕ → ℝ) (n : ℕ) :
    duration h n * weight (slope h n) = X n-X (n+1) := div_mul_cancel₀ _ (wp _).ne'

theorem finite_time {h : ℕ → ℝ} (hs : ∀ n, 0 < slope h n ∧ slope h n < 2) : Summable (duration h) := by
  apply Summable.of_nonneg_of_le (fun n => (dur_pos _ _).le) (f := fun n => 3*X n)
  · intro n
    unfold duration weight; rw [div_inv_eq_mul]
    have hb : Real.sqrt (1+slope h n^2) ≤ 3 := by
      apply Real.sqrt_le_iff.mpr; constructor
      · norm_num
      · nlinarith [(hs n).1,(hs n).2,mul_pos (sub_pos.mpr (hs n).2) (show 0<2+slope h n by linarith [(hs n).1])]
    calc
      _ ≤ (X n-X (n+1))*3 := mul_le_mul_of_nonneg_left hb (sub_nonneg.mpr (xd n).le)
      _ ≤ _ := by linarith [xp (n+1)]
  · exact (summable_geometric_of_norm_lt_one (show ‖(1/2:ℝ)‖ < 1 by norm_num)).mul_left _
end Zeno
end

noncomputable section
open Set Filter OMA.S_mo_203620
open scoped Topology ContDiff
namespace Zeno

theorem result : type_of% @OMA.S_mo_203620.main := by
  obtain ⟨h,hp,hx,hs,hm,hf⟩ := data_exists
  let m := tangent h
  let f := graph h m
  let p (n : ℕ) : Pt := (X n,h n)
  let v (n : ℕ) := vel (slope h n)
  have smooth : ContDiff ℝ ∞ f := hf
  have atX (n : ℕ) : f (X n) = h n := by simpa using (graph_at h m n).eq_of_nhds
  have derivative (n : ℕ) : HasDerivAt f (m n) (X n) := by
    apply HasDerivAt.congr_of_eventuallyEq _ (graph_at h m n)
    simpa using (((hasDerivAt_id (X n)).sub_const (X n)).const_mul (m n)).const_add (h n)
  obtain ⟨hz,h2⟩ := graph_zero h m
  have h1 : 0 < f 1 := by simpa [X] using (atX 0).symm ▸ hp 0
  refine ⟨table f,isOpen_lt (smooth.continuous.comp continuous_fst) continuous_snd,connected smooth.continuous,
    nonconvex hz h2 h1,fun z hlim => ⟨phi f,region_def smooth z ((boundary smooth.continuous z).1 hlim)⟩,
    p,v,duration h,(0,0),(boundary smooth.continuous _).2 hz,?_,finite_time (fun n => ⟨(hs n).1,(hs n).2.2⟩),?_,?_⟩
  · have tx : Tendsto X atTop (𝓝 0) :=
      tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num : 0 ≤ (1/2:ℝ)) (by norm_num)
    exact tx.prodMk_nhds (squeeze_zero (fun n => (hp n).le) hx tx)
  · intro n
    refine ⟨dur_pos _ _,?_,(boundary smooth.continuous _).2 (atX n),?_,?_⟩
    · change (-weight (slope h n))*(-weight (slope h n))+(-(weight (slope h n)*slope h n))*(-(weight (slope h n)*slope h n))=1
      linarith only [mag (slope h n)]
    · ext
      · change X (n+1) = X n + duration h n * (-weight (slope h n))
        linarith only [dur_mul h n]
      · change h (n+1) = h n + duration h n * (-(weight (slope h n)*slope h n))
        calc
          _ = h n-(X n-X (n+1))*slope h n := by linarith only [rise h n]
          _ = _ := by rw [← dur_mul h n]; ring
    · intro t ht ht'
      let x := X n + t*(-weight (slope h n))
      have hxl : X (n+1) < x := by dsimp [x]; linarith only [mul_lt_mul_of_pos_right ht' (wp (slope h n)),dur_mul h n]
      have hxr : x < X n := by dsimp [x]; linarith only [mul_pos ht (wp (slope h n))]
      change f x < h n + t*(-(weight (slope h n)*slope h n))
      have hch := chord hp hm n hxl hxr
      change f x < h n + slope h n*(x-X n) at hch
      convert hch using 1 <;> dsimp [x] <;> ring
  · intro n
    refine ⟨phi f,region_def smooth _ (atX _),?_⟩
    change reflects _ _ (normal (phi f) (X (n+1),h (n+1)))
    rw [normal_graph (derivative (n+1))]
    exact mirror _ _
end Zeno
end

theorem OMA.solution : type_of% @OMA.S_mo_203620.main := Zeno.result
