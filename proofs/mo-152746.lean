import OMAStatements.S_mo_152746
import Mathlib

/-!
# Reversing shortest paths in the hexagonal penny packing

Joseph O'Rourke posed the problem at https://mathoverflow.net/questions/152746.
The endpoints, destination face and four-arc route come from vlad-ds's written
solution in https://github.com/lefttosolve2/open-math-agents/pull/114217.
Here a polygonal comparison path replaces the arcs. Exact arithmetic in
ℚ(√3) checks all its segments against the infinite packing. Even lattice
strips force any competing short path to enter the destination through one
particular gate. A rational ray forces a strict decrease in projection.

The existence argument minimizes the Lipschitz constant in a compact family
and uses the arclength parameter to compare against arbitrary rectifiable paths.
-/

/- Arclength factorization. -/
namespace HexPath
open Set Filter
open scoped Topology unitInterval
noncomputable section
variable {E : Type*} [MetricSpace E]
def arcParam (f : unitInterval → E) := variationOnFromTo f univ 0
theorem arc_cont {f : unitInterval → E} (hc : Continuous f)
    (hv : BoundedVariationOn f univ) : Continuous (arcParam f) := by
  apply continuous_iff_continuousAt.mpr
  intro b
  apply continuousAt_iff_continuous_left'_right'.2
  constructor
  · have h := variationOnFromTo.tendsto_left (f:=f) (l:=f b) (mem_univ (0:unitInterval)) (mem_univ b)
      hv.locallyBoundedVariationOn (hc.continuousAt.tendsto.mono_left nhdsWithin_le_nhds)
    simpa [arcParam, ContinuousWithinAt] using h
  · have h := variationOnFromTo.tendsto_right (f:=f) (l:=f b) (mem_univ (0:unitInterval)) (mem_univ b)
      hv.locallyBoundedVariationOn (hc.continuousAt.tendsto.mono_left nhdsWithin_le_nhds)
    simpa [arcParam, ContinuousWithinAt] using h
theorem arc_dist {f : unitInterval → E} (hv : BoundedVariationOn f univ) (a b : unitInterval) :
    dist (f a) (f b) ≤ |arcParam f b - arcParam f a| := by
  wlog hab : a ≤ b generalizing a b
  · rw [dist_comm,abs_sub_comm]
    exact this b a (le_of_not_ge hab)
  have hd := eVariationOn.edist_le (f:=f)
    (show a ∈ (univ : Set unitInterval) ∩ Icc a b from ⟨mem_univ _, le_rfl, hab⟩)
    (show b ∈ (univ : Set unitInterval) ∩ Icc a b from ⟨mem_univ _,hab,le_rfl⟩)
  rw [arcParam, variationOnFromTo.sub_right hv.locallyBoundedVariationOn (mem_univ _) (mem_univ _) (mem_univ _),
    abs_of_nonneg (variationOnFromTo.nonneg_of_le _ _ hab), variationOnFromTo.eq_of_le _ _ hab, dist_edist]
  exact ENNReal.toReal_mono (hv.locallyBoundedVariationOn a b (mem_univ _) (mem_univ _)) hd

theorem arc_factor {f : unitInterval → E} (hc : Continuous f)
    (hv : BoundedVariationOn f univ) : ∃ g : unitInterval → E,
    g 0 = f 0 ∧ g 1 = f 1 ∧ range g ⊆ range f ∧
    ∀ s t, dist (g s) (g t) ≤ arcParam f 1 * dist s t := by
  let L := arcParam f 1
  have hz : arcParam f 0 = 0 := variationOnFromTo.self _ _ _
  have hL : 0 ≤ L := variationOnFromTo.nonneg_of_le _ _ zero_le_one
  have pre (s : unitInterval) : ∃ t, arcParam f t = L*(s:ℝ) := by
    have hs : L*(s:ℝ) ∈ Icc (arcParam f 0) (arcParam f 1) := by
      rw [hz]; exact ⟨mul_nonneg hL s.2.1,by simpa [L] using mul_le_mul_of_nonneg_left s.2.2 hL⟩
    obtain ⟨t,_,ht⟩ := intermediate_value_Icc (a:=(0:unitInterval)) (b:=1) zero_le_one
      (arc_cont hc hv).continuousOn hs
    exact ⟨t,ht⟩
  choose τ hτ using pre
  refine ⟨f ∘ τ,?_,?_,Set.range_comp_subset_range _ _,?_⟩
  · apply dist_eq_zero.mp
    have h := arc_dist hv (τ 0) 0
    simpa [hτ,hz,Function.comp_def] using h
  · apply dist_eq_zero.mp
    have h := arc_dist hv (τ 1) 1
    simpa [hτ,L,Function.comp_def] using h
  · intro s t
    have h := arc_dist hv (τ s) (τ t)
    rw [hτ,hτ,← mul_sub,abs_mul,abs_of_nonneg hL,abs_sub_comm] at h
    exact h
end
end HexPath

/- Compactness of paths with a uniform speed bound. -/
namespace HexPath
open Set Metric
open scoped unitInterval
noncomputable section
variable {E : Type*} [MetricSpace E] [ProperSpace E]
def admissible (F : Set E) (a b : E) (z : ℝ × (unitInterval → E)) :=
  z.2 0 = a ∧ z.2 1 = b ∧ (∀ t, z.2 t ∈ F) ∧
  ∀ s t, dist (z.2 s) (z.2 t) ≤ z.1 * dist s t

theorem compact_min {F : Set E} (hF : IsClosed F) {a b : E} {L : ℝ}
    (hL : 0 ≤ L) (path : unitInterval → E) (hp : admissible F a b (L,path)) :
    ∃ z : ℝ × (unitInterval → E), admissible F a b z ∧
      0 ≤ z.1 ∧ ∀ w, admissible F a b w → 0 ≤ w.1 → z.1 ≤ w.1 := by
  let K := Icc 0 L ×ˢ (univ.pi fun _ : unitInterval => closedBall a L)
  let S := {z : ℝ × (unitInterval → E) | admissible F a b z}
  have hK : IsCompact K := isCompact_Icc.prod (isCompact_univ_pi fun _ => isCompact_closedBall _ _)
  have ev (t : unitInterval) : Continuous (fun z : ℝ × (unitInterval → E) => z.2 t) :=
    (continuous_apply _).comp continuous_snd
  have hS : IsClosed S := by
    have ha := isClosed_eq (ev 0) (continuous_const (y:=a))
    have hb := isClosed_eq (ev 1) (continuous_const (y:=b))
    have hf := isClosed_iInter fun t : unitInterval => hF.preimage (ev t)
    have hh := isClosed_iInter fun s : unitInterval => isClosed_iInter fun t : unitInterval =>
      isClosed_le ((ev s).dist (ev t)) (continuous_fst.mul continuous_const (g:=fun _ : ℝ × (unitInterval → E) => dist s t))
    convert ha.inter (hb.inter (hf.inter hh)) using 1
    ext z
    simp only [S,admissible,mem_ofPred_eq,mem_inter_iff,mem_iInter,mem_preimage,Pi.mul_apply]
  have inK (w : ℝ × (unitInterval → E)) (hw : admissible F a b w) (hlo : 0 ≤ w.1) (hhi : w.1 ≤ L) : w ∈ K := by
    refine ⟨⟨hlo,hhi⟩,?_⟩
    intro s _
    have h := hw.2.2.2 s 0
    rw [hw.1] at h
    have hd : dist s 0 ≤ 1 := by
      change |(s:ℝ)-0| ≤ 1
      simpa [abs_of_nonneg s.2.1] using s.2.2
    exact h.trans ((mul_le_of_le_one_right hlo hd).trans hhi)
  obtain ⟨z,hz,hmin⟩ := (hK.inter_right hS).exists_isMinOn
    (show (K ∩ S).Nonempty from ⟨(L,path),inK _ hp hL le_rfl,hp⟩) continuous_fst.continuousOn
  refine ⟨z,hz.2,hz.1.1.1,?_⟩
  intro w hw hlo
  by_cases hhi : w.1 ≤ L
  · exact hmin ⟨inK w hw hlo hhi,hw⟩
  · exact hz.1.1.2.trans (le_of_not_ge hhi)
end
end HexPath

/- Existence against all continuous competitors. -/
namespace HexPath
open Set
open scoped unitInterval ENNReal NNReal
noncomputable section
variable {E : Type*} [MetricSpace E] [ProperSpace E]
theorem unit_image : (Subtype.val : unitInterval → ℝ) '' univ = Icc 0 1 := by rw [Set.image_univ,Subtype.range_coe]
theorem restrict_var (f : ℝ → E) :
    eVariationOn (fun t : unitInterval => f t) univ = eVariationOn f (Icc 0 1) := by
  simpa only [unit_image,Function.comp_def] using eVariationOn.comp_eq_of_monotoneOn (t:=univ) f
    (Subtype.val : unitInterval → ℝ) (fun _ _ _ _ h => h)
theorem unit_id_var : eVariationOn (id : unitInterval → unitInterval) univ = 1 := by
  change eVariationOn (fun t : unitInterval => id (t:ℝ)) univ = 1
  rw [restrict_var,eVariationOn_id_Icc]
  norm_num
theorem arc_one (f : unitInterval → E) : arcParam f 1 = (eVariationOn f univ).toReal := by
  rw [arcParam, variationOnFromTo.eq_of_le _ _ zero_le_one]
  have h : Icc (0:unitInterval) 1 = univ := by exact Set.eq_univ_of_forall (fun x => ⟨x.2.1,x.2.2⟩)
  simp [h]
theorem least_length {F : Set E} (hf : IsClosed F) {a b : E} {L : ℝ}
    (hL : 0 ≤ L) (path : unitInterval → E) (hp : admissible F a b (L,path)) :
    ∃ g : unitInterval → E, Continuous g ∧ g 0 = a ∧ g 1 = b ∧ (∀ t, g t ∈ F) ∧
    eVariationOn g univ ≤ ENNReal.ofReal L ∧
    ∀ f : unitInterval → E, Continuous f → f 0 = a → f 1 = b → (∀ t, f t ∈ F) →
      eVariationOn g univ ≤ eVariationOn f univ := by
  obtain ⟨⟨K,g⟩,hg,hK,hmin⟩ := compact_min hf hL path hp
  let C : NNReal := ⟨K,hK⟩
  have hLip : LipschitzWith C g := LipschitzWith.of_dist_le_mul hg.2.2.2
  have hglen : eVariationOn g univ ≤ ENNReal.ofReal K := by
    have h := hLip.lipschitzOnWith.comp_eVariationOn_le
      (g:=id) (s:=univ) (t:=univ) (mapsTo_univ _ _)
    have heq : ENNReal.ofReal K = (C : ENNReal) := ENNReal.ofReal_eq_coe_nnreal hK
    rw [heq]
    simpa only [Function.comp_id,unit_id_var,mul_one] using h
  refine ⟨g,hLip.continuous,hg.1,hg.2.1,hg.2.2.1,hglen.trans (ENNReal.ofReal_le_ofReal (hmin _ hp hL)),?_⟩
  intro f hc h0 h1 hF
  by_cases htop : eVariationOn f univ = ⊤
  · simp [htop]
  obtain ⟨h,hh0,hh1,hr,hbound⟩ := arc_factor hc htop
  have hlen := ENNReal.toReal_nonneg (a:=eVariationOn f univ)
  have ha : admissible F a b ((eVariationOn f univ).toReal,h) := by
    refine ⟨hh0.trans h0,hh1.trans h1,?_,?_⟩
    · intro t; obtain ⟨s,hs⟩ := hr (mem_range_self t); change h t ∈ F; rw [← hs]; exact hF s
    · simpa [arc_one] using hbound
  exact hglen.trans ((ENNReal.ofReal_le_ofReal (hmin _ ha hlen)).trans_eq (ENNReal.ofReal_toReal htop))
end
end HexPath
namespace HexPath
open Set
noncomputable section
-- Coordinates relative to the center C. A rational unit ray strictly overshoots b.
def side (x y : ℝ) : ℝ := 88*x+105*y
def forward (x y : ℝ) : ℝ := -(14/5)*x + (Real.sqrt 3+3/5)*y
theorem ray_gain {x y : ℝ} (hside : side x y = 0)
    (hy : 0 ≤ y) (hfree : 1 ≤ x^2+y^2) :
    forward (-(4/5)) (3/5) < forward x y := by
  unfold side at hside
  have hx : x = -(105/88)*y := by linarith
  have hu : (88/137:ℝ) ≤ y := by
    rw [hx] at hfree
    by_contra! h
    nlinarith [mul_pos (show 0 < y+88/137 by linarith) (sub_pos.mpr h)]
  have hs := Real.sq_sqrt (by norm_num : (0:ℝ) ≤ 3)
  have hs' : (47/29:ℝ) < Real.sqrt 3 := by nlinarith [Real.sqrt_nonneg 3]
  unfold forward
  rw [hx]
  have hd : 0 ≤ (14/5*(105/88) + (Real.sqrt 3+3/5)) := by positivity
  nlinarith [mul_nonneg hd (sub_nonneg.mpr hu)]
theorem crosses_gain {x y : ℝ → ℝ} {s t : ℝ} (hst : s ≤ t)
    (hx : ContinuousOn x (Icc s t)) (hy : ContinuousOn y (Icc s t))
    (hs : 0 ≤ side (x s) (y s)) (ht : side (x t) (y t) ≤ 0)
    (hupper : ∀ u ∈ Icc s t, 0 ≤ y u)
    (hfree : ∀ u ∈ Icc s t, 1 ≤ (x u)^2+(y u)^2)
    (hend : x t = -(4/5) ∧ y t = 3/5) :
    ∃ u ∈ Icc s t, u < t ∧ forward (x t) (y t) < forward (x u) (y u) := by
  let g := fun u => side (x u) (y u)
  have hg : ContinuousOn g (Icc s t) := by unfold g side; fun_prop
  obtain ⟨u,hu,hu0⟩ := intermediate_value_Icc' hst hg (show (0:ℝ) ∈ Icc (g t) (g s) from ⟨ht,hs⟩)
  have h := ray_gain hu0 (hupper u hu) (hfree u hu)
  rw [← hend.1,← hend.2] at h
  exact ⟨u,hu,lt_of_le_of_ne hu.2 (by rintro rfl; exact lt_irrefl _ h),h⟩
end
end HexPath
namespace HexPath
noncomputable section
-- In oblique coordinates a difference (du,dv) has squared length du²+du*dv+dv².
def normSq (u v : ℝ) := u^2+u*v+v^2
def openSpace (u v : ℝ) := ∀ i j : ℤ, 1 ≤ normSq (u-2*i) (v-2*j)

theorem even_strip {k : ℤ} {v : ℝ} (h : openSpace (2*k) v) :
    ∃ j : ℤ, v = 2*j+1 := by
  let j : ℤ := ⌊v/2⌋
  have h₀ : (j:ℝ) ≤ v/2 := Int.floor_le _
  have h₁ : v/2 < (j:ℝ)+1 := Int.lt_floor_add_one _
  have hl := h k j
  have hr := h k (j+1)
  simp [normSq] at hl hr
  push_cast at hr
  refine ⟨j, ?_⟩
  rw [abs_of_nonneg (by linarith)] at hl
  rw [abs_of_nonpos (by linarith)] at hr
  linarith

theorem between_strips (j k : ℤ) : (4:ℝ) ≤ normSq (-2) ((2*k+1)-(2*j+1)) := by
  have hp : 0 ≤ (k-j)*(k-j-1) := by
    rcases le_or_gt k j with h|h
    · exact mul_nonneg_of_nonpos_of_nonpos (by omega) (by omega)
    · exact mul_nonneg (by omega) (by omega)
  have hpr : (0:ℝ) ≤ ((k:ℝ)-j)*(k-j-1) := by exact_mod_cast hp
  unfold normSq
  nlinarith
theorem adjacent_gate (j : ℤ) : (1:ℝ) ≤ normSq (-1) (j:ℝ) := by
  have hp : (0:ℤ) ≤ j*(j-1) := by
    by_cases h : j ≤ 0
    · exact mul_nonneg_of_nonpos_of_nonpos h (by omega)
    · exact mul_nonneg (by omega) (by omega)
  have hpr : (0:ℝ) ≤ (j:ℝ)*(j-1) := by exact_mod_cast hp
  unfold normSq
  linarith
end
end HexPath

/- The registered packing in oblique coordinates. -/
namespace HexPath
open OMA.S_mo_152746 Set
noncomputable section
abbrev rt := Real.sqrt 3
theorem rt_sq : rt^2 = 3 := Real.sq_sqrt (by norm_num)
theorem rt_pos : 0 < rt := Real.sqrt_pos.2 (by norm_num)
def uu (p : Point) : ℝ := p 0 - (rt/3)*p 1
def vv (p : Point) : ℝ := (2*rt/3)*p 1
def cart (u v : ℝ) := point (u+v/2) (rt*v/2)
@[simp] theorem px (a b : ℝ) : point a b 0 = a := rfl
@[simp] theorem py (a b : ℝ) : point a b 1 = b := rfl
@[simp] theorem uu_cart (u v : ℝ) : uu (cart u v) = u := by
  simp only [uu,cart,px,py]
  linear_combination -(v/6)*rt_sq
@[simp] theorem vv_cart (u v : ℝ) : vv (cart u v) = v := by
  simp only [vv,cart,py]
  linear_combination (v/3)*rt_sq
theorem x_from (p : Point) : p 0 = uu p + vv p/2 := by unfold uu vv; ring
theorem y_from (p : Point) : p 1 = rt * vv p / 2 := by
  unfold vv; linear_combination -(p 1/3)*rt_sq
theorem cont_u : Continuous uu := by unfold uu; fun_prop
theorem cont_v : Continuous vv := by unfold vv; fun_prop
theorem dist_coords (p q : Point) :
    dist p q ^ 2 = normSq (uu p-uu q) (vv p-vv q) := by
  rw [EuclideanSpace.dist_sq_eq, Fin.sum_univ_two]
  simp only [Real.dist_eq, sq_abs]
  rw [x_from p,x_from q,y_from p,y_from q]
  unfold normSq
  linear_combination ((vv p-vv q)^2/4)*rt_sq
theorem center_cart (i j : ℤ) : center i j = cart (2*i) (2*j) := by
  unfold OMA.S_mo_152746.center cart
  congr 1 <;> ring
theorem free_coords (p : Point) : Free p ↔ openSpace (uu p) (vv p) := by
  have h (i j : ℤ) := dist_coords p (center i j)
  have h' (i j : ℤ) : dist p (center i j)^2 = normSq (uu p-2*i) (vv p-2*j) := by
    simpa only [center_cart,uu_cart,vv_cart] using h i j
  constructor <;> intro hp i j
  · rw [← h']; nlinarith [hp i j]
  · have he := h' i j
    by_contra! hh
    nlinarith [hp i j, mul_pos (sub_pos.mpr hh) (show 0 < 1 + dist p (center i j) by positivity)]
def startP := cart 1 0
def endP := point (-(9/5)) (rt+3/5)
def gateP := cart (-3) 2
def gateQ := cart (-3) 3
def gateR := cart (-4) 3
end
end HexPath

/- Every path enters the final triangular face at a gate. -/
namespace HexPath
open OMA.S_mo_152746 Set
noncomputable section
theorem point_ext {x y : Point} (hu : uu x = uu y) (hv : vv x = vv y) : x = y := by
  ext j
  fin_cases j
  · change x 0 = y 0
    rw [x_from x,x_from y,hu,hv]
  · change x 1 = y 1
    rw [y_from x,y_from y,hv]
def depth (p : Point) := min (uu p+4) (min (vv p-2) (-uu p-vv p))
theorem mid_interval {z : ℝ} (hl : 0 ≤ z) (hu : z ≤ 2) (h1 : 1 ≤ z^2) (h2 : 1 ≤ (z-2)^2) : z=1 := by
  by_contra! hn
  rcases lt_or_gt_of_ne hn with h|h
  · nlinarith [mul_pos (show 0 < 1+z by linarith) (sub_pos.mpr h)]
  · nlinarith [mul_pos (show 0 < 3-z by linarith) (sub_pos.mpr h)]
theorem face_gate {x : Point} (hf : Free x) (hz : depth x = 0) : x = gateP ∨ x = gateQ ∨ x = gateR := by
  let u := uu x
  let v := vv x
  change min (u+4) (min (v-2) (-u-v)) = 0 at hz
  have h := (free_coords _).mp hf
  have h0 := h (-2) 1
  have h1 := h (-1) 1
  have h2 := h (-2) 2
  change 1 ≤ normSq (u-2*(-2:ℤ)) (v-2*(1:ℤ)) at h0
  change 1 ≤ normSq (u-2*(-1:ℤ)) (v-2*(1:ℤ)) at h1
  change 1 ≤ normSq (u-2*(-2:ℤ)) (v-2*(2:ℤ)) at h2
  norm_num [normSq] at h0 h1 h2
  have hu : 0 ≤ u+4 := hz ▸ min_le_left _ _
  have hv : 0 ≤ v-2 := hz ▸ (min_le_right _ _).trans (min_le_left _ _)
  have hs : 0 ≤ -u-v := hz ▸ (min_le_right _ _).trans (min_le_right _ _)
  rcases le_total (u+4) (min (v-2) (-u-v)) with ha|ha
  · rw [min_eq_left ha] at hz
    rw [show u = -4 by linarith] at h0 h2
    have he : v-2=1 := mid_interval hv (by linarith) (by nlinarith [hz]) (by nlinarith [hz])
    right; right; apply point_ext <;> simp only [gateR,uu_cart,vv_cart] <;> dsimp [u,v] at * <;> linarith
  · rw [min_eq_right ha] at hz
    rcases le_total (v-2) (-u-v) with hb|hb
    · rw [min_eq_left hb] at hz
      rw [show v = 2 by linarith] at h0 h1
      have he : u+4=1 := mid_interval hu (by linarith) (by nlinarith [hz]) (by nlinarith [hz])
      left; apply point_ext <;> simp only [gateP,uu_cart,vv_cart] <;> dsimp [u,v] at * <;> linarith
    · rw [min_eq_right hb] at hz
      rw [show u = -v by linarith] at h1 h2
      have he : v-2=1 := mid_interval hv (by linarith) (by nlinarith) (by nlinarith)
      right; left; apply point_ext <;> simp only [gateQ,uu_cart,vv_cart] <;> dsimp [u,v] at * <;> linarith
end
end HexPath

namespace HexPath
open OMA.S_mo_152746 Set
theorem visits_gate {f : ℝ → Point} (hf : AllowedPath startP endP f) :
    ∃ t ∈ interval, f t = gateP ∨ f t = gateQ ∨ f t = gateR := by
  have hd : Continuous depth := ((cont_u.add continuous_const).min
    ((cont_v.sub continuous_const).min (cont_u.neg.sub cont_v)))
  have h0 : depth (f 0) ≤ 0 := by rw [hf.2.1]; norm_num [depth,startP]
  have hr : (5/3:ℝ) < rt ∧ rt < 2 := by constructor <;> nlinarith [rt_sq,rt_pos]
  have h1 : 0 ≤ depth (f 1) := by
    rw [hf.2.2.1]; simp only [depth,le_min_iff,uu,vv,endP,px,py]
    constructor
    · nlinarith [rt_sq]
    · constructor <;> nlinarith [rt_sq]
  obtain ⟨t,ht,he⟩ := intermediate_value_Icc (zero_le_one : (0:ℝ) ≤ 1)
    (hd.comp_continuousOn hf.1) (show (0:ℝ) ∈ Icc (depth (f 0)) (depth (f 1)) from ⟨h0,h1⟩)
  exact ⟨t,ht,face_gate (hf.2.2.2 t ht) he⟩
end HexPath

/- Length spent crossing the first two lattice strips. -/
namespace HexPath
open OMA.S_mo_152746 Set
noncomputable section
def elapsed (f : ℝ → Point) (t : ℝ) := variationOnFromTo f interval 0 t
theorem elapsed_dist {f : ℝ → Point} (hv : pathLength f ≠ ⊤)
    {s t : ℝ} (hs : s ∈ interval) (ht : t ∈ interval) (hst : s ≤ t) :
    dist (f s) (f t) ≤ elapsed f t - elapsed f s := by
  have hh : LocallyBoundedVariationOn f interval := (show BoundedVariationOn f interval from hv).locallyBoundedVariationOn
  have hz : (0:ℝ) ∈ interval := ⟨le_rfl,zero_le_one⟩
  rw [elapsed,elapsed,variationOnFromTo.sub_right hh hz ht hs, variationOnFromTo.eq_of_le _ _ hst,dist_edist]
  exact ENNReal.toReal_mono (hh s t hs ht) (eVariationOn.edist_le _
    (show s ∈ interval ∩ Icc s t from ⟨hs,le_rfl,hst⟩) ⟨ht,hst,le_rfl⟩)
theorem reached {f : ℝ → Point} (hf : AllowedPath startP endP f) (hv : pathLength f ≠ ⊤)
    {t : ℝ} (ht : t ∈ interval) (hu : uu (f t) ≤ -2) :
    ∃ s ∈ Icc 0 t, ∃ k : ℤ, uu (f s) = -2 ∧ vv (f s) = 2*k+1 ∧ 3 ≤ elapsed f s := by
  have hs0 : uu (f 0) = 1 := by rw [hf.2.1]; simp [startP]
  have hcu := cont_u.comp_continuousOn hf.1
  have cc : ContinuousOn (fun r => uu (f r)) (Icc 0 t) := hcu.mono (Icc_subset_Icc_right ht.2)
  obtain ⟨s,hs,hsU⟩ := intermediate_value_Icc' ht.1 cc
    (show (-2:ℝ) ∈ Icc (uu (f t)) (uu (f 0)) from ⟨hu,by linarith⟩)
  have hsI : s ∈ interval := ⟨hs.1, hs.2.trans ht.2⟩
  obtain ⟨r,hr,hrU⟩ := intermediate_value_Icc' hs.1 (cc.mono (Icc_subset_Icc_right hs.2))
    (show (0:ℝ) ∈ Icc (uu (f s)) (uu (f 0)) from ⟨by linarith,by linarith⟩)
  have hrI : r ∈ interval := ⟨hr.1,hr.2.trans hsI.2⟩
  change uu (f s) = -2 at hsU
  change uu (f r) = 0 at hrU
  have fs := (free_coords _).mp (hf.2.2.2 s hsI)
  have fr := (free_coords _).mp (hf.2.2.2 r hrI)
  obtain ⟨j,hj⟩ := even_strip (k:=0) (v:=vv (f r)) (by simpa [hrU] using fr)
  obtain ⟨k,hk⟩ := even_strip (k:= -1) (v:=vv (f s)) (by simpa [hsU] using fs)
  have h1 := dist_coords (f r) (f 0)
  rw [hf.2.1,hrU,hj] at h1
  simp only [startP,uu_cart,vv_cart,zero_sub,sub_zero] at h1
  have h2 := dist_coords (f s) (f r)
  rw [hsU,hrU,hj,hk,sub_zero] at h2
  have ha := adjacent_gate (2*j+1)
  push_cast at ha
  have e1 := elapsed_dist hv (show (0:ℝ) ∈ interval from ⟨le_rfl,zero_le_one⟩) hrI hr.1
  have e2 := elapsed_dist hv hrI hsI hr.2
  rw [dist_comm] at e1 e2
  have e0 : elapsed f 0 = 0 := variationOnFromTo.self _ _ _
  rw [e0] at e1
  refine ⟨s,hs,k,hsU,hk,?_⟩
  have h1' : 1 ≤ dist (f r) (f 0) := by
    rw [hf.2.1]
    change 1 ≤ dist (f r) (cart 1 0)
    apply (sq_le_sq₀ (by norm_num) dist_nonneg).mp
    nlinarith [ha,(dist_nonneg : 0 ≤ dist (f r) startP)]
  have h2' : 2 ≤ dist (f s) (f r) := by
    apply (sq_le_sq₀ (by norm_num) dist_nonneg).mp
    nlinarith [between_strips j k,(dist_nonneg : 0 ≤ dist (f s) (f r))]
  linarith
end
end HexPath

/- Only the middle gate is viable for a short path. It forces reversal. -/
namespace HexPath
open OMA.S_mo_152746 Set
open scoped ENNReal
noncomputable section
theorem elapsed_one (f : ℝ → Point) : elapsed f 1 = (pathLength f).toReal := by
  rw [elapsed,variationOnFromTo.eq_of_le _ _ zero_le_one]
  simp only [interval,inter_self,pathLength]
theorem xy_sq (p q : Point) :
    dist p q ^2 = (p 0-q 0)^2+(p 1-q 1)^2 := by
  rw [EuclideanSpace.dist_sq_eq,Fin.sum_univ_two]
  simp only [Real.dist_eq,sq_abs]
theorem vert_le (p q : Point) : |p 1-q 1| ≤ dist p q := by
  apply (sq_le_sq₀ (abs_nonneg _) dist_nonneg).mp
  rw [sq_abs,xy_sq]; nlinarith [sq_nonneg (p 0-q 0)]
theorem gate_lower {f : ℝ → Point} (hf : AllowedPath startP endP f) (hv : pathLength f ≠ ⊤)
    {t : ℝ} (ht : t ∈ interval) {w : ℤ}
    (hw : vv (f t) = w) :
    (uu (f t) = -3 → 4 ≤ elapsed f t) ∧
    (uu (f t) = -4 → w = 3 → 5 ≤ elapsed f t) := by
  have reach : uu (f t) ≤ -2 → ∃ s ∈ Icc 0 t, ∃ k : ℤ, uu (f s) = -2 ∧ vv (f s) = 2*k+1 ∧ 3 ≤ elapsed f s :=
    reached hf hv ht
  constructor
  · intro hu
    obtain ⟨s,hs,k,hsU,hsV,he⟩ := reach (by linarith)
    have hc := dist_coords (f t) (f s)
    rw [hu,hw,hsU,hsV] at hc
    have hnear := adjacent_gate (w-(2*k+1))
    push_cast at hnear
    norm_num at hc
    have hdist : 1 ≤ dist (f t) (f s) := (sq_le_sq₀ (by norm_num) dist_nonneg).mp (by nlinarith)
    have hd := elapsed_dist hv (show s ∈ interval from ⟨hs.1,hs.2.trans ht.2⟩) ht hs.2
    rw [dist_comm] at hd; linarith
  · intro hu h3
    obtain ⟨s,hs,k,hsU,hsV,he⟩ := reach (by linarith)
    have hc := dist_coords (f t) (f s)
    rw [hu,hw,h3,hsU,hsV] at hc
    have hfar := between_strips k 1
    norm_num at hc hfar
    have hdist : 2 ≤ dist (f t) (f s) := (sq_le_sq₀ (by norm_num) dist_nonneg).mp (by nlinarith)
    have hd := elapsed_dist hv (show s ∈ interval from ⟨hs.1,hs.2.trans ht.2⟩) ht hs.2
    rw [dist_comm] at hd; linarith
theorem must_pass_q {f : ℝ → Point} (hf : AllowedPath startP endP f)
    (hv : pathLength f ≠ ⊤) (hl : elapsed f 1 < 37/8) :
    ∃ t ∈ interval, f t = gateQ ∧ 4 ≤ elapsed f t := by
  obtain ⟨t,ht,hp|hq|hr⟩ := visits_gate hf
  · have hcost := (gate_lower hf hv ht (w:=2) (by simp [hp,gateP])).1 (by simp [hp,gateP])
    have hd := elapsed_dist hv ht (show (1:ℝ) ∈ interval from ⟨zero_le_one,le_rfl⟩) ht.2
    rw [hp,hf.2.2.1] at hd
    have hsq : dist gateP endP ^ 2 = 2/5 := by rw [xy_sq]; norm_num [gateP,cart,endP]
    have hgt : 5/8 < dist gateP endP := (sq_lt_sq₀ (by norm_num) dist_nonneg).mp (by nlinarith)
    linarith
  · exact ⟨t,ht,hq,(gate_lower hf hv ht (w:=3) (by simp [hq,gateQ])).1 (by simp [hq,gateQ])⟩
  · have hcost := (gate_lower hf hv ht (w:=3) (by simp [hr,gateR])).2 (by simp [hr,gateR]) rfl
    have hd := elapsed_dist hv ht (show (1:ℝ) ∈ interval from ⟨zero_le_one,le_rfl⟩) ht.2
    linarith [show 0 ≤ dist (f t) (f 1) from dist_nonneg]
end
end HexPath

namespace HexPath
open OMA.S_mo_152746 Set
theorem full_reversal {f : ℝ → Point} (hf : AllowedPath startP endP f)
    (hv : pathLength f ≠ ⊤) (hl : elapsed f 1 < 37/8) :
    ∃ s ∈ interval, ∃ t ∈ interval, s < t ∧ projection startP endP (f t) < projection startP endP (f s) := by
  obtain ⟨q,hq,hpos,hcost⟩ := must_pass_q hf hv hl
  let x (t : ℝ) := (f t) 0 + 1
  let y (t : ℝ) := (f t) 1 - rt
  have hxr : ContinuousOn x (Icc q 1) := by
    have h := hf.1.mono (Icc_subset_Icc_left hq.1)
    unfold x; fun_prop
  have hyr : ContinuousOn y (Icc q 1) := by
    have h := hf.1.mono (Icc_subset_Icc_left hq.1)
    unfold y; fun_prop
  have hr : (5/3:ℝ) < rt := by nlinarith [rt_sq,rt_pos]
  have ha : 0 ≤ side (x q) (y q) := by
    simp only [x,y,hpos,gateQ,cart,px,py,side]; linarith
  have he : x 1 = -(4/5) ∧ y 1 = 3/5 := by
    simp only [x,y,hf.2.2.1,endP,px,py]; constructor <;> ring
  have hb : side (x 1) (y 1) ≤ 0 := by rw [he.1,he.2]; norm_num [side]
  have up (s : ℝ) (hs : s ∈ Icc q 1) : 0 ≤ y s := by
    have hsI : s ∈ interval := ⟨hq.1.trans hs.1,hs.2⟩
    have h1 := elapsed_dist hv hq hsI hs.1
    have h2 := elapsed_dist hv hsI (show (1:ℝ) ∈ interval from ⟨zero_le_one,le_rfl⟩) hs.2
    have h3 := vert_le (f q) (f s)
    have hh := (abs_le.mp h3).2
    have hqy : (f q) 1 = rt*3/2 := by rw [hpos]; rfl
    rw [hqy] at hh
    unfold y
    linarith [show 0 ≤ dist (f s) (f 1) from dist_nonneg]
  have ff (s : ℝ) (hs : s ∈ Icc q 1) : 1 ≤ (x s)^2+(y s)^2 := by
    have hf' := hf.2.2.2 s ⟨hq.1.trans hs.1,hs.2⟩ (-1) 1
    have hd := xy_sq (f s) (center (-1) 1)
    have hsq : 1^2 ≤ dist (f s) (center (-1) 1)^2 := (sq_le_sq₀ (by norm_num) dist_nonneg).mpr hf'
    rw [hd] at hsq
    norm_num [OMA.S_mo_152746.center] at hsq
    simpa [x,y,rt,sub_neg_eq_add] using hsq
  obtain ⟨s,hs,hlt,hgain⟩ := crosses_gain hq.2 hxr hyr ha hb up ff he
  refine ⟨s,⟨hq.1.trans hs.1,hs.2⟩,1,⟨zero_le_one,le_rfl⟩,hlt,?_⟩
  simp only [projection,startP,cart,endP,px,py] 
  unfold forward x y at hgain
  linarith
end HexPath
namespace HexPath
noncomputable section
abbrev Surd := ℚ × ℚ
def ev (z : Surd) : ℝ := (z.1:ℝ)+(z.2:ℝ)*rt
def plus (x y : Surd) : Surd := (x.1+y.1,x.2+y.2)
def minus (x y : Surd) : Surd := (x.1-y.1,x.2-y.2)
def times (x y : Surd) : Surd := (x.1*y.1+3*x.2*y.2,x.1*y.2+x.2*y.1)
def rat (x : ℚ) : Surd := (x,0)
@[simp] theorem r_ev (x : ℚ) : ev (rat x) = x := by simp [rat,ev]
@[simp] theorem add_ev (x y : Surd) : ev (plus x y) = ev x + ev y := by simp [plus,ev]; ring
@[simp] theorem sub_ev (x y : Surd) : ev (minus x y) = ev x - ev y := by simp [minus,ev]; ring
@[simp] theorem mul_ev (x y : Surd) : ev (times x y) = ev x * ev y := by
  simp [times,ev]; linear_combination -(x.2:ℝ)*(y.2:ℝ)*rt_sq
def geZero (z : Surd) : Bool :=
  if 0 ≤ z.2 then decide (0 ≤ z.1 ∨ z.1^2 ≤ 3*z.2^2)
  else decide (0 ≤ z.1 ∧ 3*z.2^2 ≤ z.1^2)
theorem geZero_ok (z : Surd) (h : geZero z = true) : 0 ≤ ev z := by
  rcases z with ⟨a,b⟩
  unfold geZero at h
  change 0 ≤ (a:ℝ)+(b:ℝ)*rt
  have hsq : ((b:ℝ)*rt)^2 = 3*(b:ℝ)^2 := by linear_combination (b:ℝ)^2*rt_sq
  split_ifs at h with hb <;> simp only [decide_eq_true_eq] at h
  · have hb' : 0 ≤ (b:ℝ) := by exact_mod_cast hb
    have ht := mul_nonneg hb' rt_pos.le
    rcases h with ha|ha
    · have ha' : 0 ≤ (a:ℝ) := by exact_mod_cast ha
      linarith
    · have ha' : (a:ℝ)^2 ≤ 3*(b:ℝ)^2 := by exact_mod_cast ha
      have hle : |(a:ℝ)| ≤ |(b:ℝ)*rt| := sq_le_sq.mp (by linarith)
      rw [abs_of_nonneg ht] at hle
      linarith [(abs_le.mp hle).1]
  · obtain ⟨ha,hs⟩ := h
    have ha' : 0 ≤ (a:ℝ) := by exact_mod_cast ha
    have hs' : 3*(b:ℝ)^2 ≤ (a:ℝ)^2 := by exact_mod_cast hs
    have hle : |(b:ℝ)*rt| ≤ |(a:ℝ)| := sq_le_sq.mp (by linarith)
    rw [abs_of_nonneg ha'] at hle
    linarith [(abs_le.mp hle).1]
def below (x y : Surd) : Bool := geZero (minus y x)
theorem below_ok {x y : Surd} (h : below x y) : ev x ≤ ev y := by
  have := geZero_ok _ h
  simpa using this
end
end HexPath

/- Algebraic certificate for the distance from a disk center to a segment. -/
namespace HexPath
open OMA.S_mo_152746 Set
noncomputable section
abbrev PairS := Surd × Surd
def ptE (a : PairS) := point (ev a.1) (ev a.2)
def vsub (a b : PairS) : PairS := (minus a.1 b.1,minus a.2 b.2)
def innerS (a b : PairS) := plus (times a.1 b.1) (times a.2 b.2)
def sqS (a : PairS) := innerS a a
def cenS (i j : ℤ) : PairS := (rat (2*i+j),(0,(j:ℚ)))
@[simp] theorem center_ev (i j : ℤ) : ptE (cenS i j) = center i j := by
  simp [ptE,cenS,rat,ev,OMA.S_mo_152746.center,mul_comm]
def lerpP (a b : Point) (t : ℝ) := a + t • (b-a)
@[simp] theorem coord_lerp (a b : Point) (t : ℝ) (i : Fin 2) :
    lerpP a b t i = a i + t * (b i - a i) := by rfl
def clear (a b c : PairS) : Bool :=
  let d := vsub b a
  let w := vsub c a
  let dd := sqS d
  let ww := sqS w
  let dw := innerS d w
  (below dw (rat 0) && below (rat 1) ww) ||
  (below dd dw && below (rat 1) (sqS (vsub c b))) ||
  (below (rat (1/1000000)) dd && below dd (minus (times ww dd) (times dw dw)))
theorem segment_safe_real {D W P t : ℝ} (hD : 0 ≤ D) (ht : t ∈ Icc 0 1)
    (h : (P ≤ 0 ∧ 1 ≤ W) ∨ (D ≤ P ∧ 1 ≤ W-2*P+D) ∨
      (0 < D ∧ D ≤ W*D-P^2)) : 1 ≤ W-2*t*P+t^2*D := by
  rcases h with ⟨h1,h2⟩ | ⟨h1,h2⟩ | ⟨h1,h2⟩
  · nlinarith [mul_nonpos_of_nonneg_of_nonpos ht.1 h1,mul_nonneg (sq_nonneg t) hD]
  · nlinarith [mul_nonneg (sub_nonneg.mpr ht.2) (sub_nonneg.mpr h1),
       mul_nonneg (sq_nonneg (1-t)) hD]
  · by_contra! hn
    nlinarith [mul_pos (sub_pos.mpr hn) h1,sq_nonneg (P-t*D)]
theorem segment_safe {a b c : PairS} (h : clear a b c) {t : ℝ} (ht : t ∈ Icc 0 1) :
    1 ≤ dist (lerpP (ptE a) (ptE b) t) (ptE c) := by
  let D := ev (sqS (vsub b a))
  let W := ev (sqS (vsub c a))
  let P := ev (innerS (vsub b a) (vsub c a))
  have hd : 0 ≤ D := by simp [D,sqS,vsub,innerS] <;> nlinarith [sq_nonneg (ev b.1-ev a.1),sq_nonneg (ev b.2-ev a.2)]
  have he : ev (sqS (vsub c b)) = W-2*P+D := by simp [W,P,D,sqS,innerS,vsub]; ring
  have hh : (P ≤ 0 ∧ 1 ≤ W) ∨ (D ≤ P ∧ 1 ≤ W-2*P+D) ∨ (0 < D ∧ D ≤ W*D-P^2) := by
    simp only [clear,Bool.or_eq_true,Bool.and_eq_true] at h
    rcases h with (⟨h1,h2⟩ | ⟨h1,h2⟩) | ⟨h1,h2⟩
    · exact Or.inl ⟨by simpa [P] using below_ok h1,by simpa [W] using below_ok h2⟩
    · exact Or.inr (Or.inl ⟨below_ok h1,by simpa only [← he,r_ev,Rat.cast_one] using below_ok h2⟩)
    · have hpos := below_ok h1
      norm_num [r_ev] at hpos
      exact Or.inr (Or.inr ⟨lt_of_lt_of_le (by norm_num) hpos,by simpa [P,D,W,pow_two] using below_ok h2⟩)
  have hcalc := segment_safe_real hd ht hh
  apply (sq_le_sq₀ (by norm_num) dist_nonneg).mp
  rw [EuclideanSpace.dist_sq_eq,Fin.sum_univ_two]
  simp only [Real.dist_eq,sq_abs,coord_lerp,ptE,px,py]
  simp [D,W,P,sqS,innerS,vsub] at hcalc
  linarith
end
end HexPath

/- A finite set of nearby centers suffices; all remaining centers are separated by a coordinate. -/
namespace HexPath
open OMA.S_mo_152746 Set
noncomputable section
def inside (a : PairS) := below (rat (-2)) a.1 && below a.1 (rat 1) &&
    below (rat 0) a.2 && below a.2 (rat 3)
def box12 (a b : PairS) := [-2,-1,0,1].all fun i : ℤ =>
  [0,1,2].all fun j : ℤ => clear a b (cenS i j)
def stepOK (a b : PairS) (w : ℚ) := decide (0 < w) && below (sqS (vsub a b)) (rat (w^2)) &&
  inside a && inside b && box12 a b
theorem inside_ok {a : PairS} (h : inside a) :
  -2 ≤ ev a.1 ∧ ev a.1 ≤ 1 ∧ 0 ≤ ev a.2 ∧ ev a.2 ≤ 3 := by
  simp only [inside,Bool.and_eq_true] at h
  obtain ⟨⟨⟨h1,h2⟩,h3⟩,h4⟩ := h
  exact ⟨by simpa using below_ok h1,by simpa using below_ok h2,by simpa using below_ok h3,by simpa using below_ok h4⟩
theorem interp_bounds {lo hi a b t : ℝ} (ha : lo ≤ a ∧ a ≤ hi) (hb : lo ≤ b ∧ b ≤ hi)
    (ht : t ∈ Icc 0 1) : lo ≤ a+t*(b-a) ∧ a+t*(b-a) ≤ hi := by
  constructor
  · nlinarith [mul_nonneg (sub_nonneg.mpr ha.1) (sub_nonneg.mpr ht.2),mul_nonneg ht.1 (sub_nonneg.mpr hb.1)]
  · nlinarith [mul_nonneg (sub_nonneg.mpr ha.2) (sub_nonneg.mpr ht.2),mul_nonneg ht.1 (sub_nonneg.mpr hb.2)]
theorem segment_outer {x : Point} {i j : ℤ}
    (hx : -2 ≤ x 0 ∧ x 0 ≤ 1) (hy : 0 ≤ x 1 ∧ x 1 ≤ 3)
    (hout : ¬ (-2 ≤ i ∧ i ≤ 1 ∧ 0 ≤ j ∧ j ≤ 2)) : 1 ≤ dist x (center i j) := by
  have hd : dist x (center i j)^2 = (x 0-(2*(i:ℝ)+j))^2+(x 1-rt*j)^2 := by
    rw [EuclideanSpace.dist_sq_eq,Fin.sum_univ_two]; simp [OMA.S_mo_152746.center,Real.dist_eq]
  suffices h : 1 ≤ |x 0-(2*(i:ℝ)+j)| ∨ 1 ≤ |x 1-rt*j| by
    apply (sq_le_sq₀ (by norm_num) dist_nonneg).mp
    rw [hd]
    rcases h with h|h <;> have hh := (sq_le_sq₀ (by norm_num) (abs_nonneg _)).mpr h <;> rw [sq_abs] at hh <;>
      nlinarith [sq_nonneg (x 0-(2*(i:ℝ)+j)),sq_nonneg (x 1-rt*j)]
  have hr : (5/3:ℝ) ≤ rt := by nlinarith [rt_sq,rt_pos]
  by_cases jl : j < 0
  · have h : (j:ℝ) ≤ -1 := by exact_mod_cast (show j ≤ -1 by omega)
    right; exact (by nlinarith [mul_le_mul_of_nonneg_left h rt_pos.le] : 1 ≤ x 1-rt*j) |>.trans (le_abs_self _)
  by_cases jh : 2 < j
  · have h : (3:ℝ) ≤ j := by exact_mod_cast (show 3 ≤ j by omega)
    right; exact (by nlinarith [mul_le_mul_of_nonneg_left h rt_pos.le] : 1 ≤ -(x 1-rt*j)) |>.trans (neg_le_abs _)
  have jb : (0:ℝ) ≤ j ∧ (j:ℝ) ≤ 2 := by constructor <;> exact_mod_cast (by omega : _)
  left
  by_cases il : i < -2
  · have h : (i:ℝ) ≤ -3 := by exact_mod_cast (show i ≤ -3 by omega)
    exact (by linarith : 1 ≤ x 0-(2*(i:ℝ)+j)) |>.trans (le_abs_self _)
  · have h : (2:ℝ) ≤ i := by exact_mod_cast (show 2 ≤ i by omega)
    exact (by linarith : 1 ≤ -(x 0-(2*(i:ℝ)+j))) |>.trans (neg_le_abs _)
theorem step_sound {a b : PairS} {w : ℚ} (hok : stepOK a b w) :
    (0:ℝ) < w ∧ dist (ptE a) (ptE b) ≤ w ∧ ∀ t ∈ Icc (0:ℝ) 1, Free (lerpP (ptE a) (ptE b) t) := by
  simp only [stepOK,Bool.and_eq_true,decide_eq_true_eq] at hok
  obtain ⟨⟨⟨⟨hw,hd⟩,ha⟩,hb⟩,hc⟩ := hok
  have hw' : (0:ℝ) < w := by exact_mod_cast hw
  refine ⟨hw',?_,?_⟩
  · apply (sq_le_sq₀ dist_nonneg hw'.le).mp
    rw [EuclideanSpace.dist_sq_eq,Fin.sum_univ_two]
    simpa [ptE,Real.dist_eq,sqS,innerS,vsub,pow_two] using below_ok hd
  · intro t ht i j
    by_cases hi : -2 ≤ i ∧ i ≤ 1 ∧ 0 ≤ j ∧ j ≤ 2
    · have hi' : i ∈ ([-2,-1,0,1] : List ℤ) := by simp; omega
      have hj' : j ∈ ([0,1,2] : List ℤ) := by simp; omega
      have h := List.all_eq_true.mp (List.all_eq_true.mp hc i hi') j hj'
      simpa using segment_safe h ht
    · have ha' := inside_ok ha
      have hb' := inside_ok hb
      exact segment_outer (interp_bounds ⟨ha'.1,ha'.2.1⟩ ⟨hb'.1,hb'.2.1⟩ ht)
        (interp_bounds ha'.2.2 hb'.2.2 ht) hi
end
end HexPath
namespace HexPath
open OMA.S_mo_152746 Set
noncomputable section
def Walk (a b : Point) (L : ℝ) := 0 ≤ L ∧ ∃ f : ℝ → Point,
  f 0 = a ∧ f L = b ∧ (∀ t ∈ Icc 0 L, Free (f t)) ∧
  ∀ s t, 0 ≤ s → s ≤ t → t ≤ L → dist (f s) (f t) ≤ t-s
theorem walk_one {a b : PairS} {w : ℚ} (h : stepOK a b w) : Walk (ptE a) (ptE b) w := by
  obtain ⟨hw,hd,hf⟩ := step_sound h
  let f (t : ℝ) := AffineMap.lineMap (ptE a) (ptE b) (t/w)
  refine ⟨hw.le,f,by simp [f],by simp [f,hw.ne'],?_,?_⟩
  · intro t ht
    have h := hf (t/w) ⟨div_nonneg ht.1 hw.le,(div_le_one hw).mpr ht.2⟩
    simpa [f,lerpP,AffineMap.lineMap_apply_module',add_comm] using h
  · intro s t hs hst ht
    rw [show dist (f s) (f t) = dist (s/(w:ℝ)) (t/w)*dist (ptE a) (ptE b) from dist_lineMap_lineMap ..]
    rw [Real.dist_eq,abs_of_nonpos (sub_nonpos.mpr (div_le_div_of_nonneg_right hst hw.le))]
    calc
      _ ≤ -(s/w-t/w)*w := mul_le_mul_of_nonneg_left hd (by linarith [div_le_div_of_nonneg_right hst hw.le])
      _ = _ := by field_simp; ring
theorem walk_join {a b c : Point} {L M : ℝ} (h1 : Walk a b L) (h2 : Walk b c M) : Walk a c (L+M) := by
  obtain ⟨hL,f,fa,fb,fF,fD⟩ := h1
  obtain ⟨hM,g,gb,gc,gF,gD⟩ := h2
  let h (t : ℝ) := if t ≤ L then f t else g (t-L)
  refine ⟨by linarith,h,by simp [h,hL,fa],?_,?_,?_⟩
  · by_cases hm : M=0
    · subst M; simpa [h,fb] using gb.symm.trans gc
    · have hmpos : 0 < M := lt_of_le_of_ne hM (Ne.symm hm)
      simp [h,hmpos.not_ge,gc]
  · intro t ht; dsimp [h]; split_ifs with htl
    · exact fF _ ⟨ht.1,htl⟩
    · exact gF _ ⟨by linarith,by linarith [ht.2]⟩
  · intro s t hs hst ht
    dsimp [h]
    split_ifs with hsL htL htL
    · exact fD _ _ hs hst htL
    · have hfirst := fD _ _ hs hsL le_rfl
      have hlast := gD 0 (t-L) le_rfl (by linarith) (by linarith)
      rw [fb] at hfirst
      rw [gb] at hlast
      exact (dist_triangle _ b _).trans (by linarith)
    · linarith
    · exact (gD _ _ (by linarith) (by linarith) (by linarith)).trans (by linarith)
def stepsCheck (a : PairS) : List (PairS × ℚ) → Bool
  | [] => true
  | (b,w)::tail => stepOK a b w && stepsCheck b tail
def lastP (a : PairS) : List (PairS × ℚ) → PairS
  | [] => a
  | (b,_)::tail => lastP b tail
def total : List (PairS × ℚ) → ℚ
  | [] => 0
  | (_,w)::tail => w+total tail
theorem checked_walk (a : PairS) (s : List (PairS × ℚ)) (ha : Free (ptE a)) (h : stepsCheck a s) :
    Walk (ptE a) (ptE (lastP a s)) (total s) := by
  induction s generalizing a with
  | nil => exact ⟨by simp [total],fun _ => ptE a,rfl,rfl,fun _ _ => ha,by intros; simp_all⟩
  | cons head tail ih =>
    rcases head with ⟨b,w⟩
    obtain ⟨hb,hh⟩ := Bool.and_eq_true_iff.mp h
    have hs := walk_one hb
    obtain ⟨hw,f,hf0,hf1,hfree,_⟩ := hs
    have hbf : Free (ptE b) := hf1 ▸ hfree _ ⟨hw,le_rfl⟩
    simpa only [total,lastP,Rat.cast_add] using walk_join (walk_one hb) (ih b hbf hh)
end
end HexPath

/- Checked tangent-polygon vertices and upper bounds on their edge lengths. -/
namespace HexPath
open OMA.S_mo_152746 Set
noncomputable section
def v0 : PairS := ((1, 0), (0, 0))
def v1 : PairS := ((1, 0), ((2/15), 0))
def v2 : PairS := (((217/233), 0), ((90/233), 0))
def v3 : PairS := (((4/5), 0), ((123/200), 0))
def v4 : PairS := (((457/407), (-120/407)), ((120/407), (119/407)))
def v5 : PairS := (((1/2), 0), (0, (1/2)))
def v6 : PairS := (((1/2), (-1/15)), ((1/15), (1/2)))
def v7 : PairS := (((249/466), (-45/233)), ((45/233), (249/466)))
def v8 : PairS := (((3/5), (-123/400)), ((123/400), (3/5)))
def v9 : PairS := ((0, 0), ((240/407), (238/407)))
def v10 : PairS := ((0, 0), (0, 1))
def v11 : PairS := ((0, 0), ((2/15), 1))
def v12 : PairS := (((-16/233), 0), ((90/233), 1))
def v13 : PairS := (((-1/5), 0), ((123/200), 1))
def v14 : PairS := (((50/407), (-120/407)), ((120/407), (526/407)))
def v15 : PairS := (((-1/2), 0), (0, (3/2)))
def v16 : PairS := (((-1/2), (-1/15)), ((1/15), (3/2)))
def v17 : PairS := (((-249/466), (-45/233)), ((45/233), (683/466)))
def v18 : PairS := (((-3/5), (-123/400)), ((123/400), (7/5)))
def v19 : PairS := (((-357/407), (-120/407)), ((-120/407), (695/407)))
def v20 : PairS := (((-3/2), 0), (0, (3/2)))
def v21 : PairS := (((-3/2), (-1/15)), ((-1/15), (3/2)))
def v22 : PairS := (((-1893/851), (229/851)), ((29/851), (3469/2553)))
def v23 : PairS := (((-9/5), 0), ((3/5), 1))
def ledger : List (PairS × ℚ) := [
  (v1, (6667/50000)),
  (v2, (26209/100000)),
  (v3, (3297/12500)),
  (v4, (26453/100000)),
  (v5, (12953/100000)),
  (v6, (6667/50000)),
  (v7, (26209/100000)),
  (v8, (3297/12500)),
  (v9, (26453/100000)),
  (v10, (12953/100000)),
  (v11, (6667/50000)),
  (v12, (26209/100000)),
  (v13, (3297/12500)),
  (v14, (26453/100000)),
  (v15, (12953/100000)),
  (v16, (6667/50000)),
  (v17, (26209/100000)),
  (v18, (3297/12500)),
  (v19, (26453/100000)),
  (v20, (12953/100000)),
  (v21, (6667/50000)),
  (v22, (811/4000)),
  (v23, (6941/100000))
]
theorem edge0 : stepOK v0 v1 (6667/50000) = true := by decide +kernel
theorem edge1 : stepOK v1 v2 (26209/100000) = true := by decide +kernel
theorem edge2 : stepOK v2 v3 (3297/12500) = true := by decide +kernel
theorem edge3 : stepOK v3 v4 (26453/100000) = true := by decide +kernel
theorem edge4 : stepOK v4 v5 (12953/100000) = true := by decide +kernel
theorem edge5 : stepOK v5 v6 (6667/50000) = true := by decide +kernel
theorem edge6 : stepOK v6 v7 (26209/100000) = true := by decide +kernel
theorem edge7 : stepOK v7 v8 (3297/12500) = true := by decide +kernel
theorem edge8 : stepOK v8 v9 (26453/100000) = true := by decide +kernel
theorem edge9 : stepOK v9 v10 (12953/100000) = true := by decide +kernel
theorem edge10 : stepOK v10 v11 (6667/50000) = true := by decide +kernel
theorem edge11 : stepOK v11 v12 (26209/100000) = true := by decide +kernel
theorem edge12 : stepOK v12 v13 (3297/12500) = true := by decide +kernel
theorem edge13 : stepOK v13 v14 (26453/100000) = true := by decide +kernel
theorem edge14 : stepOK v14 v15 (12953/100000) = true := by decide +kernel
theorem edge15 : stepOK v15 v16 (6667/50000) = true := by decide +kernel
theorem edge16 : stepOK v16 v17 (26209/100000) = true := by decide +kernel
theorem edge17 : stepOK v17 v18 (3297/12500) = true := by decide +kernel
theorem edge18 : stepOK v18 v19 (26453/100000) = true := by decide +kernel
theorem edge19 : stepOK v19 v20 (12953/100000) = true := by decide +kernel
theorem edge20 : stepOK v20 v21 (6667/50000) = true := by decide +kernel
theorem edge21 : stepOK v21 v22 (811/4000) = true := by decide +kernel
theorem edge22 : stepOK v22 v23 (6941/100000) = true := by decide +kernel
theorem ledger_ok : stepsCheck v0 ledger = true := by
  simp only [ledger,stepsCheck,edge0,edge1,edge2,edge3,edge4,edge5,edge6,edge7,edge8,edge9,edge10,edge11,edge12,edge13,edge14,edge15,edge16,edge17,edge18,edge19,edge20,edge21,edge22,Bool.and_self]
theorem ledger_sum : total ledger = (9237/2000 : ℚ) := by decide +kernel
theorem witness_walk : Walk startP endP (9237/2000) := by
  have h0 : ptE v0 = startP := by norm_num [ptE,v0,startP,cart,ev]
  have hn : ptE (lastP v0 ledger) = endP := by
    change ptE v23 = endP
    norm_num [ptE,v23,ev,endP,add_comm,neg_div]
  have hf : Free (ptE v0) := by
    have h := (step_sound edge0).2.2 0 (show (0:ℝ) ∈ Icc 0 1 from ⟨le_rfl,zero_le_one⟩)
    simpa [lerpP] using h
  have h := checked_walk _ _ hf ledger_ok
  rw [ledger_sum,h0,hn] at h
  simpa only [Rat.cast_div,Rat.cast_ofNat] using h
end
end HexPath
namespace HexPath
open OMA.S_mo_152746 Set
open scoped unitInterval ENNReal
noncomputable section
theorem free_closed : IsClosed {p : Point | Free p} := by
  unfold Free
  simp only [ofPred_forall]
  exact isClosed_iInter fun i => isClosed_iInter fun j => isClosed_le continuous_const (continuous_id.dist continuous_const)
theorem from_walk {a b : Point} {L : ℝ} (hw : Walk a b L) :
    ∃ f, Shortest a b f ∧ pathLength f ≤ ENNReal.ofReal L := by
  obtain ⟨hL,p,p0,p1,pF,pD⟩ := hw
  let g (t : unitInterval) := p (L*(t:ℝ))
  have bound (s : unitInterval) : L*(s:ℝ) ∈ Icc 0 L :=
    ⟨mul_nonneg hL s.2.1,by simpa using mul_le_mul_of_nonneg_left s.2.2 hL⟩
  have hd (s t : unitInterval) (h : s ≤ t) : dist (g s) (g t) ≤ L * dist s t := by
    have hh := pD _ _ (bound s).1 (mul_le_mul_of_nonneg_left (show (s:ℝ) ≤ t from h) hL) (bound t).2
    change dist (p _) (p _) ≤ L * |(s:ℝ)-t|
    rw [abs_of_nonpos (sub_nonpos.mpr (show (s:ℝ) ≤ (t:ℝ) from h))]
    linarith
  have ha : admissible {p : Point | Free p} a b (L,g) := by
    refine ⟨by simp [g,p0],by simp [g,p1], fun t => pF _ (bound t),?_⟩
    intro s t
    rcases le_total s t with h|h
    · exact hd _ _ h
    · simpa only [dist_comm t s,dist_comm (g t) (g s)] using hd t s h
  obtain ⟨winner,hc,h0,h1,hF,hbound,hmin⟩ := least_length free_closed hL g ha
  let f (t : ℝ) := winner (projIcc 0 1 zero_le_one t)
  have rest : (fun t : unitInterval => f (t:ℝ)) = winner := by
    funext t; simp [f,projIcc_of_mem _ t.2]
  have hlen : pathLength f = eVariationOn winner univ := by
    rw [pathLength,interval,← restrict_var,rest]
  have allow : AllowedPath a b f := by
    refine ⟨(hc.comp continuous_projIcc).continuousOn,?_,?_,fun t _ => hF _⟩
    · simpa [f,projIcc_left] using h0
    · simpa [f,projIcc_right] using h1
  refine ⟨f,⟨allow,hlen ▸ hbound.trans_lt ENNReal.ofReal_lt_top,?_⟩,hlen ▸ hbound⟩
  intro other hother
  rw [hlen,pathLength,interval,← restrict_var]
  exact hmin _ (continuousOn_iff_continuous_domRestrict.mp hother.1) hother.2.1
    hother.2.2.1 (fun t => hother.2.2.2 _ t.2)

theorem conclude (hw : Walk startP endP (9237/2000)) :
    type_of% @OMA.S_mo_152746.main := by
  obtain ⟨f,hf,hl⟩ := from_walk hw
  refine ⟨startP,endP,?_,⟨f,hf⟩,?_⟩
  · intro h
    have hd := congrArg (fun p : Point => p 0) h
    norm_num [startP,endP,cart] at hd
  · intro h hh
    apply full_reversal hh.1 hh.2.1.ne
    rw [elapsed_one]
    have hx : pathLength h ≤ ENNReal.ofReal (9237/2000) := (hh.2.2 f hf.1).trans hl
    have ht := ENNReal.toReal_mono ENNReal.ofReal_ne_top hx
    rw [ENNReal.toReal_ofReal (by norm_num)] at ht
    linarith
end
end HexPath

theorem OMA.solution : type_of% @OMA.S_mo_152746.main :=
  HexPath.conclude HexPath.witness_walk
