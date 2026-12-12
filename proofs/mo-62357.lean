import OMAStatements.S_mo_62357
import Mathlib

open OMA.S_mo_62357 Filter Topology
noncomputable section

namespace Endpoints

variable {U V W : Type} [NormedAddCommGroup U] [NormedSpace ℝ U]
  [NormedAddCommGroup V] [NormedSpace ℝ V] [NormedAddCommGroup W] [NormedSpace ℝ W]
  {x : U} {f : U → V} {L : U → V →L[ℝ] W}

lemma diff (h : ContDiffAt ℝ 2 f x) : DifferentiableAt ℝ f x :=
  h.differentiableAt (by norm_num)

lemma lower (h : ContDiffAt ℝ 2 f x) : ContDiffAt ℝ 1 (fderiv ℝ f) x :=
  h.fderiv_right (by norm_num)

lemma dir (h : ContDiffAt ℝ 2 f x) (v : U) : DifferentiableAt ℝ (D f v) x :=
  ((lower h).differentiableAt (by norm_num)).clm_apply (differentiableAt_const _)

lemma eqD {g : U → V} (h : f =ᶠ[𝓝 x] g) (v : U) : D f v x = D g v x := by
  unfold D
  rw [h.fderiv_eq]

lemma eval (h : DifferentiableAt ℝ L x) (k : DifferentiableAt ℝ f x) (v : U) :
    D (fun y => L y (f y)) v x = D L v x (f x) + L x (D f v x) := by
  unfold D
  rw [fderiv_clm_apply h k]
  simp [add_comm]

lemma dd (h : ContDiffAt ℝ 2 f x) (u v : U) :
    D (D f v) u x = D (fderiv ℝ f) u x v := by
  have hd := eval ((lower h).differentiableAt (by norm_num))
    (differentiableAt_const (x := x) v) u
  simp [D] at hd
  exact hd

lemma chain {g : V → W} (h : DifferentiableAt ℝ g (f x)) (k : DifferentiableAt ℝ f x)
    (v : U) : D (g ∘ f) v x = D g (D f v x) (f x) := by
  unfold D
  rw [fderiv_comp x h k]
  rfl

lemma twice {g : V → W} (h : ContDiffAt ℝ 2 g (f x)) (k : ContDiffAt ℝ 2 f x)
    (u v : U) : D (D (g ∘ f) v) u x =
      D (D g (D f v x)) (D f u x) (f x) + D g (D (D f v) u x) (f x) := by
  have he : D (g ∘ f) v =ᶠ[𝓝 x] fun y => (fderiv ℝ g ∘ f) y (D f v y) := by
    filter_upwards [k.eventually (by norm_num),
      k.continuousAt.eventually (h.eventually (by norm_num))] with y hy hg
    exact chain (diff hg) (diff hy) v
  have hd := (lower h).differentiableAt (by norm_num)
  rw [eqD he, eval (hd.comp x (diff k)) (dir k v), chain hd (diff k), dd h]
  rfl

lemma negEval (h : DifferentiableAt ℝ L x) (k : DifferentiableAt ℝ f x) (v : U) :
    D (fun y => -(L y (f y))) v x = -(D L v x (f x) + L x (D f v x)) := by
  rw [← eval h k]
  unfold D
  rw [fderiv_fun_neg]
  rfl

lemma twiceEval (h : ContDiffAt ℝ 2 L x) (k : ContDiffAt ℝ 2 f x) (u v : U) :
    D (D (fun y => -(L y (f y))) v) u x =
      -(D (D L v) u x (f x) + D L v x (D f u x) +
        D L u x (D f v x) + L x (D (D f v) u x)) := by
  have he : D (fun y => -(L y (f y))) v =ᶠ[𝓝 x]
      fun y => -(D L v y (f y) + L y (D f v y)) := by
    filter_upwards [h.eventually (by norm_num), k.eventually (by norm_num)] with y hy ky
    exact negEval (diff hy) (diff ky) v
  have hl := (dir h v).clm_apply (diff k)
  have hr := (diff h).clm_apply (dir k v)
  rw [eqD he, ← eval (dir h v) (diff k), add_assoc,
      ← eval (diff h) (dir k v)]
  unfold D at hl hr ⊢
  rw [fderiv_fun_neg, fderiv_fun_add hl hr]
  rfl

lemma ddd (h : ContDiffAt ℝ 3 f x) (u v w : U) :
    D (D (D f w) v) u x = D (D (fderiv ℝ f) v) u x w := by
  have he : D (D f w) v =ᶠ[𝓝 x] fun y => D (fderiv ℝ f) v y w := by
    filter_upwards [h.eventually (by norm_num)] with y hy
    exact dd (hy.of_le (by norm_num)) v w
  have hd : ContDiffAt ℝ 2 (fderiv ℝ f) x := h.fderiv_right (by norm_num)
  rw [eqD he]
  have e := eval (dir hd v) (differentiableAt_const (x := x) w) u
  simp [D] at e
  exact e

end Endpoints

open Endpoints

theorem OMA.solution : type_of% @OMA.S_mo_62357.main := by
  intro U V _ _ _ _ d i n x u v hd hi hn
  have h : ContDiffAt ℝ 2 d (i x) := hd.of_le (by norm_num)
  have hk : ContDiffAt ℝ 2 (fderiv ℝ d) (i x) := hd.fderiv_right (by norm_num)
  have hl := hk.comp x hi
  refine ⟨(hl.clm_apply hn).neg, chain (diff h) (diff hi) v, twice h hi u v, ?_, ?_⟩
  · rw [dd h]
    have e := negEval (diff hl) (diff hn) v
    rw [chain (diff hk) (diff hi)] at e
    exact e
  · rw [ddd hd, dd h, dd h, dd h]
    have e := twiceEval hl hn u v
    rw [twice hk hi, chain (diff hk) (diff hi), chain (diff hk) (diff hi)] at e
    exact e

