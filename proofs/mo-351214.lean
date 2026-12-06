import OMAStatements.S_mo_351214
import Mathlib

open OMA.S_mo_351214 MeasureTheory ProbabilityTheory
namespace CouplingPullback
variable {X Y Z : Type} [MeasurableSpace X] [MeasurableSpace Y] [MeasurableSpace Z]
private theorem mf : Measurable (first : X × Y × Z → X × Y) :=
  measurable_fst.prodMk (measurable_fst.comp measurable_snd)
private theorem ml : Measurable (last : X × Y × Z → Y × Z) := measurable_snd
private theorem lift_m {k : Y → X} (hk : Measurable k) :
    Measurable (graphLift k : Y × Z → _) := (hk.comp measurable_fst).prodMk measurable_id

theorem criterion (a : Measure (X × Y)) (b : Measure (Y × Z)) (q : Measure (X × Y × Z)) :
    universal a b q ↔ joint a b q ∧ ∀ q', joint a b q' → q' = q := by
  constructor
  · rintro ⟨hq,U⟩
    refine ⟨hq, fun q' hj => ?_⟩
    obtain ⟨h,hh,_⟩ := U _ q' first last ⟨mf,hj.1⟩ ⟨ml,hj.2⟩ (fun _ => rfl)
    have hid : h = id := by
      funext w
      exact Prod.ext (congrArg (fun z : X × Y => z.1) (hh.2.1 w)) (hh.2.2 w)
    simpa [hid] using hh.1.map_eq
  · rintro ⟨hq,U⟩
    refine ⟨hq, ?_⟩
    intro W inst μ f g F G comm
    let h (w : W) : X × Y × Z := ((f w).1, g w)
    have mh : Measurable h := (measurable_fst.comp F.measurable).prodMk G.measurable
    have hf : first ∘ h = f := funext fun w => Prod.ext rfl (comm w).symm
    have hg : last ∘ h = g := rfl
    have hj : joint a b (μ.map h) := by
      exact ⟨by rw [Measure.map_map mf mh, hf, F.map_eq],
             by rw [Measure.map_map ml mh, hg, G.map_eq]⟩
    refine ⟨h, ⟨⟨mh,U _ hj⟩, congrFun hf, congrFun hg⟩, ?_⟩
    intro h' H
    funext w
    exact Prod.ext (congrArg (fun z : X × Y => z.1) (H.2.1 w)) (H.2.2 w)

theorem deterministic [MeasurableEq X] (k : Y → X) (hk : Measurable k) (b : Measure (Y × Z)) :
    let q := b.map (graphLift k)
    universal (q.map first) b q ∧ q.map outer = b.map (fun yz => (k yz.1, yz.2)) := by
  dsimp only
  have mh := lift_m (Z := Z) hk
  have mlh : last ∘ (graphLift k : Y × Z → _) = id := rfl
  refine ⟨(criterion _ _ _).2 ⟨⟨rfl, by rw [Measure.map_map ml mh, mlh, Measure.map_id]⟩, ?_⟩, ?_⟩
  · intro q' H
    have hs : MeasurableSet {v : X × Y | v.1 = k v.2} :=
      measurableSet_eq_fun measurable_fst (hk.comp measurable_snd)
    have law : ∀ᵐ v ∂(b.map (graphLift k)).map first, v.1 = k v.2 := by
      rw [Measure.map_map mf mh, ae_map_iff (mf.comp mh).aemeasurable hs]
      exact Filter.Eventually.of_forall fun _ => rfl
    rw [← H.1] at law
    have agree := ae_of_ae_map mf.aemeasurable law
    calc
      q' = q'.map id := Measure.map_id.symm
      _ = q'.map (graphLift k ∘ last) := Measure.map_congr (agree.mono fun w hw => Prod.ext hw rfl)
      _ = (q'.map last).map (graphLift k) := (Measure.map_map mh ml).symm
      _ = _ := by rw [H.2]
  · exact Measure.map_map (measurable_fst.prodMk (measurable_snd.comp measurable_snd)) mh

private noncomputable def half : unitInterval := ⟨1/2, by constructor <;> norm_num⟩
private theorem flipHalf : unitInterval.symm half = half := by
  apply Subtype.ext
  norm_num [half,unitInterval.symm]

theorem obstruction :
    ∃ (a : Measure (Bool × Unit)) (b : Measure (Unit × Bool)),
      IsProbabilityMeasure a ∧ IsProbabilityMeasure b ∧
      (∃ q, joint a b q) ∧ ¬ ∃ q, universal a b q := by
  let a := bernoulliMeasure (false,()) (true,()) half
  let b := bernoulliMeasure ((),false) ((),true) half
  let q := bernoulliMeasure (false,(),false) (true,(),true) half
  let r := bernoulliMeasure (false,(),true) (true,(),false) half
  have hq : joint a b q := by
    constructor <;> simp only [q, map_bernoulliMeasure] <;> rfl
  have hr : joint a b r := by
    constructor
    · simp only [r, map_bernoulliMeasure]; rfl
    · change (bernoulliMeasure _ _ half).map last = bernoulliMeasure _ _ half
      rw [map_bernoulliMeasure]
      simp only [last,bernoulliMeasure_def,flipHalf]
      exact add_comm _ _
  refine ⟨a,b,inferInstanceAs (IsProbabilityMeasure (bernoulliMeasure _ _ _)),
    inferInstanceAs (IsProbabilityMeasure (bernoulliMeasure _ _ _)),⟨q,hq⟩,?_⟩
  rintro ⟨p,hp⟩
  have u := ((criterion _ _ _).1 hp).2
  have h := congrArg (fun m : Measure (Bool × Unit × Bool) => m {(false,(),false)})
    ((u q hq).trans (u r hr).symm)
  norm_num [q,r,bernoulliMeasure_apply half (measurableSet_singleton _),half,unitInterval.toNNReal] at h
  exact (by norm_num : (1 / 2 : ℝ) ≠ 0) (congrArg (fun t : NNReal => (t : ℝ)) (ENNReal.coe_eq_zero.mp h))
end CouplingPullback

theorem OMA.solution : type_of% @OMA.S_mo_351214.main := by
  intro X Y Z _ _ _
  exact ⟨CouplingPullback.criterion, CouplingPullback.deterministic, CouplingPullback.obstruction, by
    intro A B C W _ _ _ _
    have hfst : LipschitzWith 1 (first : A × B × C → A × B) := by
      have h : LipschitzWith 1 (fun v : A × B × C => v.2.1) := by
        simpa only [one_mul,Function.comp_def] using (LipschitzWith.prod_fst (α := B) (β := C)).comp
          (LipschitzWith.prod_snd (α := A) (β := B × C))
      change LipschitzWith 1 (fun v : A × B × C => (v.1,v.2.1))
      simpa only [max_self] using (LipschitzWith.prod_fst (α := A) (β := B × C)).prodMk h
    refine ⟨hfst, LipschitzWith.prod_snd, ?_⟩
    intro f g hf hg
    have h : LipschitzWith 1 (fun w => (f w).1) := by
      simpa only [one_mul,Function.comp_def] using (LipschitzWith.prod_fst (α := A) (β := B)).comp hf
    simpa using h.prodMk hg⟩
