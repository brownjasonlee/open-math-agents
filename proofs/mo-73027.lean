import OMAStatements.S_mo_73027
import Mathlib

/-! Spherical curve placement. Finite test feasibility passes to a common
rotation tuple by compactness. A known sample radius gives a finite positive
certificate, and axial rotations give an explicit spiral construction. -/

noncomputable section
open Set OMA.S_mo_73027
namespace SphericalSamples

lemma closed_all {X I : Type*} [TopologicalSpace X] {P : I → X → Prop}
    (h : ∀ i, IsClosed {x | P i x}) : IsClosed {x | ∀ i, P i x} := by
  rw [Set.ofPred_forall]; exact isClosed_iInter h

lemma proper_closed : IsClosed {b : Box | proper b} := by
  unfold proper
  apply IsClosed.inter
  · apply closed_all
    intro i
    apply closed_all
    intro j
    apply isClosed_eq _ continuous_const
    unfold mat
    apply continuous_finsetSum
    intro k _
    exact (continuous_subtype_val.comp ((continuous_apply i).comp (continuous_apply k))).mul
      (continuous_subtype_val.comp ((continuous_apply j).comp (continuous_apply k)))
  · apply isClosed_eq _ continuous_const
    apply Continuous.matrix_det
    unfold mat
    exact continuous_pi fun i => continuous_pi fun j =>
      continuous_subtype_val.comp ((continuous_apply j).comp (continuous_apply i))

instance : CompactSpace Rot := isCompact_iff_compactSpace.mp proper_closed.isCompact

lemma act_left (x : Point) : Continuous (fun b : Rot => act b x) := by
  apply continuous_pi
  intro i
  apply continuous_finsetSum
  intro j _
  have cij : Continuous (fun a : Box => (a i j : ℝ)) :=
    continuous_subtype_val.comp ((continuous_apply j).comp (continuous_apply i))
  exact (cij.comp (continuous_subtype_val : Continuous (Subtype.val : Rot → Box))).mul continuous_const

lemma act_right (b : Rot) : Continuous (act b) := by
  unfold act mat
  fun_prop

lemma act_lip (b : Rot) (x y : Point) : dist (act b x) (act b y) ≤ 3 * dist x y := by
  apply (dist_pi_le_iff (by positivity)).2
  intro i
  rw [Real.dist_eq]
  unfold act
  rw [← Finset.sum_sub_distrib]
  calc
    _ ≤ ∑ j : Fin 3, |mat b.val i j * x j - mat b.val i j * y j| := Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ _ : Fin 3, dist x y := by
      apply Finset.sum_le_sum
      intro j _
      rw [← mul_sub,abs_mul]
      have h : |mat b.val i j| ≤ 1 := abs_le.mpr (b.val i j).property
      exact (mul_le_mul_of_nonneg_right h (abs_nonneg _)).trans (by simpa only [one_mul, ← Real.dist_eq] using (show 1 * dist (x j) (y j) ≤ _ from by simpa using dist_le_pi_dist x y j))
    _ = _ := by simp

lemma arc_compact (u : ℕ → Point) (h : ∀ a, onSphere (u a)) :
    IsCompact (closure (range u)) := by
  let B : Set Point := univ.pi (fun _ => Icc (-1:ℝ) 1)
  have hc : IsCompact B := isCompact_univ_pi fun _ => isCompact_Icc
  apply hc.of_isClosed_subset isClosed_closure
  apply closure_minimal _ hc.isClosed
  rintro x ⟨a,rfl⟩ i _
  have hi : (u a i)^2 ≤ 1 := (Finset.single_le_sum (f:=fun k => (u a k)^2) (fun _ _ => sq_nonneg _) (Finset.mem_univ i)).trans_eq (h a)
  constructor <;> nlinarith [sq_nonneg (u a i + 1),sq_nonneg (u a i - 1)]

set_option maxHeartbeats 1200000 in
lemma gap {C D S : Set Point} (hc : IsCompact C) (hd : IsCompact D)
    (nc : C.Nonempty) (nd : D.Nonempty) (cs : C ⊆ S) (ds : D ⊆ S) {A B : Rot}
    (h : Disjoint (act A '' S) (act B '' S)) :
    ∃ d : ℝ, 0 < d ∧ ∀ x ∈ C, ∀ y ∈ D, d ≤ dist (act A x) (act B y) := by
  let f := fun p : Point × Point => dist (act A p.1) (act B p.2)
  have cf : Continuous f := ((act_right A).comp continuous_fst).dist ((act_right B).comp continuous_snd)
  obtain ⟨⟨x,y⟩, hp, hm⟩ := (hc.prod hd).exists_isMinOn (nc.prod nd) cf.continuousOn
  refine ⟨f (x,y),dist_pos.mpr ?_,fun a ha b hb => (isMinOn_iff.mp hm) (a,b) ⟨ha,hb⟩⟩
  intro same
  exact (Set.disjoint_left.mp h) (mem_image_of_mem _ (cs hp.1)) ⟨y,ds hp.2,same.symm⟩

lemma sample_mem (u : ℕ → Point) (a : ℕ) : u a ∈ closure (range u) := subset_closure (mem_range_self a)
end SphericalSamples
end

noncomputable section
open Set OMA.S_mo_73027
namespace SphericalSamples

lemma closed_imp {X : Type*} [TopologicalSpace X] {P : Prop} {Q : X → Prop}
    (h : P → IsClosed {x | Q x}) : IsClosed {x | P → Q x} := by
  by_cases hp : P
  · simpa [hp] using h hp
  · simp [hp]

lemma closed_stage {n} (q : ℕ → ℕ → Point) (d : Fin n → Fin n → ℕ → ℕ → ℝ) (m : ℕ) :
    IsClosed {R | passes q d m R} := by
  unfold passes
  repeat' first | (apply closed_all; intro) | (apply closed_imp; intro)
  apply isClosed_le continuous_const
  apply Continuous.dist
  · exact (act_left _).comp (continuous_apply _)
  · exact (act_left _).comp (continuous_apply _)

set_option maxHeartbeats 1400000 in
lemma general (n : ℕ) (q : ℕ → ℕ → Point) : generalTest n q := by
  classical
  intro hs
  constructor
  · rintro ⟨R,hr⟩
    have h : ∀ i j : Fin n, ∀ r s : ℕ, ∃ d : ℝ, 0 < d ∧
         (i ≠ j → ∀ x ∈ arc q r, ∀ y ∈ arc q s, d ≤ dist (act (R i) x) (act (R j) y)) := by
      intro i j r s
      by_cases hij : i = j
      · exact ⟨1,one_pos,fun h => (h hij).elim⟩
      obtain ⟨d,hd,H⟩ := gap (arc_compact _ (hs r)) (arc_compact _ (hs s))
        ⟨_,sample_mem (q r) 0⟩ ⟨_,sample_mem (q s) 0⟩
        (subset_iUnion (arc q) r) (subset_iUnion (arc q) s) (hr i j hij)
      exact ⟨d,hd,fun _ => H⟩
    choose d hd husing using h
    exact ⟨d,hd,fun _ => ⟨R,fun i j hij r _ s _ a _ b _ => husing i j r s hij _ (sample_mem _ a) _ (sample_mem _ b)⟩⟩
  · rintro ⟨d,hd,hn⟩
    let K := fun m => {R : Fin n → Rot | passes q d m R}
    have closed : ∀ m, IsClosed (K m) := closed_stage q d
    have dec : ∀ m, K (m+1) ⊆ K m := by
      intro m R h i j hij r hr s hs' a ha b hb
      exact h i j hij r (by omega) s (by omega) a (by omega) b (by omega)
    obtain ⟨R,hR⟩ := IsCompact.nonempty_iInter_of_sequence_nonempty_isCompact_isClosed K dec hn (closed 0).isCompact closed
    refine ⟨R,fun i j hij => Set.disjoint_left.mpr ?_⟩
    rintro _ ⟨x,hx,rfl⟩ ⟨y,hy,eq⟩
    obtain ⟨r,hr⟩ := mem_iUnion.mp hx
    obtain ⟨s,hs'⟩ := mem_iUnion.mp hy
    let G : Set (Point × Point) := {z | d i j r s ≤ dist (act (R i) z.1) (act (R j) z.2)}
    have cg : IsClosed G := isClosed_le continuous_const
      (((act_right _).comp continuous_fst).dist ((act_right _).comp continuous_snd))
    have inc : range (q r) ×ˢ range (q s) ⊆ G := by
      rintro ⟨_,_⟩ ⟨⟨a,rfl⟩,⟨b,rfl⟩⟩
      exact (mem_iInter.mp hR (r+s+a+b)) i j hij r (by omega) s (by omega) a (by omega) b (by omega)
    have cp := closure_minimal inc cg
    rw [closure_prod_eq] at cp
    have H : d i j r s ≤ dist (act (R i) x) (act (R j) y) := @cp (x,y) ⟨hr,hs'⟩
    rw [eq,dist_self] at H
    exact (not_le_of_gt (hd i j r s)) H

end SphericalSamples
end

noncomputable section
open Set Filter OMA.S_mo_73027
namespace SphericalSamples

lemma compact_curve (n : ℕ) (u : ℕ → Point) (e : ℕ → ℝ) : compactTest n u e := by
  classical
  intro hs he hnet
  constructor
  · rintro ⟨R,hR⟩
    let C := closure (range u)
    have hc := arc_compact u hs
    have ne : C.Nonempty := ⟨_, sample_mem u 0⟩
    have pairs : ∀ i j : Fin n, ∀ᶠ m in atTop, i ≠ j →
        ∀ a b : ℕ, 6 * e m < dist (act (R i) (u a)) (act (R j) (u b)) := by
      intro i j
      by_cases h : i = j
      · exact Eventually.of_forall fun _ hn => (hn h).elim
      obtain ⟨d,hd,low⟩ := gap hc hc ne ne (Subset.rfl) (Subset.rfl) (hR i j h)
      have eh : Tendsto (fun m => 6 * e m) atTop (nhds 0) := by
        simpa using (tendsto_const_nhds (x := (6:ℝ))).mul he
      filter_upwards [eh.eventually_lt_const hd] with m hm _ a b
      exact hm.trans_le (low _ (sample_mem u a) _ (sample_mem u b))
    have allpairs := (Filter.eventually_all.2 fun i => Filter.eventually_all.2 (pairs i))
    obtain ⟨m,hm⟩ := allpairs.exists
    exact ⟨m,R,fun i j hij a _ b _ => hm i j hij a b⟩
  · rintro ⟨m,R,sep⟩
    refine ⟨R,fun i j hij => Set.disjoint_left.mpr ?_⟩
    rintro _ ⟨x,hx,rfl⟩ ⟨y,hy,eq⟩
    obtain ⟨a,ha,da⟩ := hnet m x hx
    obtain ⟨b,hb,db⟩ := hnet m y hy
    have A := (act_lip (R i) x (u a)).trans (mul_le_mul_of_nonneg_left da (by norm_num : (0:ℝ) ≤ 3))
    have B := (act_lip (R j) y (u b)).trans (mul_le_mul_of_nonneg_left db (by norm_num : (0:ℝ) ≤ 3))
    have triangle := dist_triangle (act (R i) (u a)) (act (R i) x) (act (R j) (u b))
    rw [dist_comm (act (R i) (u a)) (act (R i) x), ← eq] at triangle
    rw [← eq] at A
    linarith [sep i j hij a ha b hb]

end SphericalSamples
end

noncomputable section
open Set OMA.S_mo_73027
namespace SphericalSamples

def rz (t : ℝ) : Matrix (Fin 3) (Fin 3) ℝ :=
  !![Real.cos t, -Real.sin t, 0; Real.sin t, Real.cos t, 0; 0, 0, 1]

lemma rbound (t : ℝ) (i j : Fin 3) : rz t i j ∈ Icc (-1:ℝ) 1 := by
  have hc := Real.cos_mem_Icc t
  have hs := Real.sin_mem_Icc t
  obtain ⟨hc₁,hc₂⟩ := hc
  obtain ⟨hs₁,hs₂⟩ := hs
  fin_cases i <;> fin_cases j <;> simp [rz,Set.mem_Icc] <;> constructor <;> linarith

def zbox (t : ℝ) : Box := fun i j => ⟨rz t i j,rbound t i j⟩

lemma zproper (t : ℝ) : proper (zbox t) := by
  constructor
  · intro i j
    fin_cases i <;> fin_cases j <;> simp [mat,zbox,rz,Fin.sum_univ_three] <;> nlinarith [Real.sin_sq_add_cos_sq t]
  · change (rz t).det = 1
    simp [rz,Matrix.det_fin_three]
    nlinarith [Real.sin_sq_add_cos_sq t]

def spin (t : ℝ) : Rot := ⟨zbox t,zproper t⟩

lemma axial {S : Set Point} (n : ℕ)
    (hh : InjOn (fun x : Point => x 2) S)
    (hp : ∀ x ∈ S, 0 < (x 0)^2 + (x 1)^2) : fits n S := by
  let angle := fun i : Fin n => (i.val:ℝ) / (n+1)
  refine ⟨fun i => spin (angle i),fun i j hij => Set.disjoint_left.mpr ?_⟩
  rintro _ ⟨x,hx,rfl⟩ ⟨y,hy,heq⟩
  have E := fun k : Fin 3 => congrFun heq k
  have H : y 2 = x 2 := by simpa [act,spin,mat,zbox,rz,Fin.sum_univ_three] using E 2
  have he : y=x := hh hy hx H
  subst y
  have h0 := E 0
  have h1 := E 1
  simp [act,spin,mat,zbox,rz,Fin.sum_univ_three] at h0 h1
  have hc : (Real.cos (angle j) - Real.cos (angle i)) * ((x 0)^2+(x 1)^2) = 0 := by
    linear_combination (x 0) * h0 + (x 1) * h1
  have hc' := sub_eq_zero.mp ((mul_eq_zero.mp hc).resolve_right (hp x hx).ne')
  have mem : ∀ k, angle k ∈ Icc 0 Real.pi := by
    intro k
    have hk : (k.val:ℝ) < n+1 := by exact_mod_cast (show k.val < n+1 by omega)
    have hn : (0:ℝ) < n+1 := by positivity
    exact ⟨by dsimp [angle]; positivity, (show angle k < 1 from (div_lt_one hn).2 hk).le.trans (by linarith [Real.pi_gt_three])⟩
  have he' := Real.strictAntiOn_cos.injOn (mem j) (mem i) hc'
  have hne : (n:ℝ)+1 ≠ 0 := by positivity
  have eqv : (j.val:ℝ) = i.val := (div_left_inj' hne).mp he'
  exact hij (Fin.ext (by exact_mod_cast eqv.symm))
end SphericalSamples
end

theorem OMA.solution : type_of% @OMA.S_mo_73027.main :=
  ⟨SphericalSamples.general, SphericalSamples.compact_curve, fun _ n => SphericalSamples.axial n⟩
