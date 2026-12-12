import OMAStatements.S_mo_281095
import Mathlib

/-! ## Thresholds, ties and the optimality criterion -/

section
open MeasureTheory Set Filter Topology
open OMA.S_mo_281095
namespace Flux
namespace Best
noncomputable section

lemma qmes : MeasurableSet Q := measurableSet_Ioc.prod measurableSet_Ioc

lemma qvol : volume Q = 1 := by
  unfold Q box
  rw [Measure.volume_eq_prod, Measure.prod_prod, Real.volume_Ioc]
  norm_num

lemma qfin : volume Q ≠ ⊤ := by rw [qvol]; simp

lemma qreal : volume.real Q = 1 := by rw [measureReal_def, qvol]; simp

def square : Set Pt := Icc (0:ℝ) 1 ×ˢ Icc (0:ℝ) 1

lemma qcpt : IsCompact square := isCompact_Icc.prod isCompact_Icc

lemma qsub : Q ⊆ square :=
  fun _ h => ⟨⟨h.1.1.le, h.1.2⟩, ⟨h.2.1.le, h.2.2⟩⟩

lemma qint {H : Pt → ℝ} (hH : Continuous H) : Integrable H (volume.restrict Q) :=
  (hH.continuousOn.integrableOn_compact qcpt).mono_set qsub

def upper (H : Pt → ℝ) (r : ℝ) := Q ∩ {p | r < H p}
def weak (H : Pt → ℝ) (r : ℝ) := Q ∩ {p | r ≤ H p}

lemma upperMes {H : Pt → ℝ} (hH : Continuous H) (r : ℝ) : MeasurableSet (upper H r) :=
  qmes.inter (measurableSet_lt measurable_const hH.measurable)

lemma upperAnti (H : Pt → ℝ) : Antitone (upper H) :=
  fun _ _ h _ hp => ⟨hp.1, lt_of_le_of_lt h hp.2⟩

lemma threshold {H : Pt → ℝ} (hH : Continuous H) {a : ℝ} (ha : 0 < a) (hb : a < 1) :
    ∃ c, mass (upper H c) ≤ a ∧ a ≤ mass (weak H c) := by
  let A := {r : ℝ | volume (upper H r) ≤ ENNReal.ofReal a}
  have hA : A.Nonempty := by
    obtain ⟨M, hM⟩ := qcpt.bddAbove_image hH.continuousOn
    have he : upper H M = ∅ := eq_empty_of_forall_notMem fun p hp =>
      not_lt_of_ge (hM ⟨p, qsub hp.1, rfl⟩) hp.2
    refine ⟨M, ?_⟩
    change volume (upper H M) ≤ ENNReal.ofReal a
    rw [he, measure_empty]
    exact zero_le
  have hB : BddBelow A := by
    obtain ⟨m, hm⟩ := qcpt.bddBelow_image hH.continuousOn
    refine ⟨m, ?_⟩
    intro r hr
    by_contra! h
    have hq : Q ⊆ upper H r := fun p hp =>
      ⟨hp, lt_of_lt_of_le h (hm ⟨p, qsub hp, rfl⟩)⟩
    have h1 := (ENNReal.le_ofReal_iff_toReal_le qfin ha.le).mp ((measure_mono hq).trans hr)
    rw [qvol, ENNReal.toReal_one] at h1
    exact hb.not_ge h1
  let c := sInf A
  let w (n : ℕ) : ℝ := 1 / ((n : ℝ) + 1)
  have wp (n : ℕ) : 0 < w n := by unfold w; positivity
  have wa : Antitone w := by
    intro i j hij
    exact one_div_le_one_div_of_le (by positivity) (by exact_mod_cast Nat.add_le_add_right hij 1)
  have wt : Tendsto w atTop (𝓝 0) := tendsto_one_div_add_atTop_nhds_zero_nat
  refine ⟨c, ?_, ?_⟩
  · let s (n : ℕ) := upper H (c + w n)
    have sm : Monotone s := fun _ _ h => upperAnti H (add_le_add_right (wa h) c)
    have se : upper H c = ⋃ n, s n := by
      ext p
      refine ⟨fun hp => ?_, fun hp => ?_⟩
      · obtain ⟨n, hn⟩ := (wt.eventually_lt_const (sub_pos.mpr (show c < H p from hp.2))).exists
        exact mem_iUnion.mpr ⟨n, hp.1, by change c + w n < H p; linarith⟩
      · obtain ⟨n, hn⟩ := mem_iUnion.mp hp
        exact upperAnti H (le_add_of_nonneg_right (wp n).le) hn
    apply (ENNReal.le_ofReal_iff_toReal_le
      (measure_ne_top_of_subset (show upper H c ⊆ Q from inter_subset_left) qfin) ha.le).mp
    rw [se]
    apply le_of_tendsto (tendsto_measure_iUnion_atTop sm)
    refine Eventually.of_forall fun n => ?_
    obtain ⟨r, hr, hrc⟩ := exists_lt_of_csInf_lt hA (show c < c + w n by linarith [wp n])
    exact (measure_mono (upperAnti H hrc.le)).trans hr
  · let t (n : ℕ) := upper H (c - w n)
    have tm : Antitone t := fun _ _ h => upperAnti H (sub_le_sub_left (wa h) c)
    have te : weak H c = ⋂ n, t n := by
      ext p
      refine ⟨fun hp => mem_iInter.mpr fun n =>
        ⟨hp.1, lt_of_lt_of_le (sub_lt_self c (wp n)) hp.2⟩, fun hp => ⟨(mem_iInter.mp hp 0).1, ?_⟩⟩
      change c ≤ H p
      by_contra! h
      obtain ⟨n, hn⟩ := (wt.eventually_lt_const (sub_pos.mpr h)).exists
      have h' : c - w n < H p := (mem_iInter.mp hp n).2
      linarith
    apply (ENNReal.ofReal_le_iff_le_toReal
      (measure_ne_top_of_subset (show weak H c ⊆ Q from inter_subset_left) qfin)).mp
    rw [te]
    apply ge_of_tendsto (tendsto_measure_iInter_atTop
      (fun n => (upperMes hH (c - w n)).nullMeasurableSet) tm
      ⟨0, measure_ne_top_of_subset inter_subset_left qfin⟩)
    refine Eventually.of_forall fun n => le_of_not_ge fun h => ?_
    exact (sub_lt_self c (wp n)).not_ge (csInf_le hB (show c - w n ∈ A from h))

def fill (H : Pt → ℝ) (c x : ℝ) :=
  upper H c ∪ (weak H c ∩ {p : Pt | p.1 ≤ x})

lemma fillMes {H : Pt → ℝ} (hH : Continuous H) (c x : ℝ) : MeasurableSet (fill H c x) :=
  (upperMes hH c).union ((qmes.inter (measurableSet_le measurable_const hH.measurable)).inter
    (measurableSet_le measurable_fst measurable_const))

lemma fillSub (H : Pt → ℝ) (c x : ℝ) : fill H c x ⊆ Q :=
  fun _ hp => hp.elim (fun h => h.1) (fun h => h.1.1)

lemma fillMono (H : Pt → ℝ) (c : ℝ) : Monotone (fill H c) := by
  intro x y h p hp
  exact hp.imp_right fun ht => ⟨ht.1, le_trans ht.2 h⟩

lemma fillCont {H : Pt → ℝ} (hH : Continuous H) (c : ℝ) :
    Continuous (fun x => mass (fill H c x)) := by
  apply (LipschitzWith.of_le_add_mul 1 ?_).continuous
  intro x y
  simp only [NNReal.coe_one, one_mul, mass, Real.dist_eq]
  rcases le_total x y with h | h
  · exact (measureReal_mono (fillMono H c h)
      (measure_ne_top_of_subset (fillSub H c y) qfin)).trans (le_add_of_nonneg_right (abs_nonneg _))
  · rw [abs_of_nonneg (sub_nonneg.mpr h)]
    have hs : fill H c x \ fill H c y ⊆ box y x 0 1 := by
      rintro p ⟨hp, hy⟩
      rcases hp with hp | ⟨hp, hx⟩
      · exact (hy (Or.inl hp)).elim
      · exact ⟨⟨lt_of_not_ge fun hp' => hy (Or.inr ⟨hp, hp'⟩), hx⟩, hp.1.2⟩
    have hfin : volume (box y x 0 1) ≠ ⊤ := by
      unfold box
      rw [Measure.volume_eq_prod, Measure.prod_prod, Real.volume_Ioc, Real.volume_Ioc]
      finiteness
    have hbox : volume.real (box y x 0 1) = x - y := by
      unfold box
      rw [Measure.volume_eq_prod, measureReal_prod_prod, Real.volume_real_Ioc, Real.volume_real_Ioc,
        max_eq_left (sub_nonneg.mpr h)]
      norm_num
    have hle := measureReal_mono hs hfin
    rw [hbox, measureReal_sdiff (fillMono H c h) (fillMes hH c y)
      (measure_ne_top_of_subset (fillSub H c x) qfin)] at hle
    linarith

lemma fillExists {H : Pt → ℝ} (hH : Continuous H) {a : ℝ} (ha : 0 < a) (hb : a < 1) :
    ∃ c E, fits a E ∧ cutoff H c E := by
  obtain ⟨c, hd, hu⟩ := threshold hH ha hb
  have h0 : fill H c 0 = upper H c := by
    refine Subset.antisymm ?_ subset_union_left
    rintro p (hp | ⟨hp, hx⟩)
    · exact hp
    · exact (hp.1.1.1.not_ge hx).elim
  have h1 : fill H c 1 = weak H c := by
    refine Subset.antisymm ?_ (fun p hp => Or.inr ⟨hp, hp.1.1.2⟩)
    rintro p (hp | hp)
    · exact ⟨hp.1, show c ≤ H p from le_of_lt hp.2⟩
    · exact hp.1
  have hint : a ∈ Icc (mass (fill H c 0)) (mass (fill H c 1)) := by
    rw [h0, h1]
    exact ⟨hd, hu⟩
  obtain ⟨x, _, hx⟩ := intermediate_value_Icc (by norm_num : (0:ℝ) ≤ 1)
    (fillCont hH c).continuousOn hint
  refine ⟨c, fill H c x, ⟨fillMes hH c x, fillSub H c x, hx⟩,
    ae_restrict_of_forall_mem qmes ?_⟩
  intro p hp
  exact ⟨fun h => Or.inl ⟨hp, h⟩, fun h => h.elim (fun ht => le_of_lt ht.2) (fun ht => ht.1.2)⟩

def gap (H : Pt → ℝ) (c : ℝ) (S : Set Pt) (p : Pt) : ℝ :=
  max (H p - c) 0 - S.indicator (fun q => H q - c) p

def charge (H : Pt → ℝ) (a c : ℝ) : ℝ :=
  (∫ p in Q, max (H p - c) 0) + a*c

lemma gapNonneg (H : Pt → ℝ) (c : ℝ) (S : Set Pt) : 0 ≤ gap H c S := by
  intro p
  by_cases hp : p ∈ S
  · simpa only [Pi.zero_apply, gap, indicator_of_mem hp, sub_nonneg] using le_max_left (H p - c) 0
  · simpa only [Pi.zero_apply, gap, indicator_of_notMem hp, sub_zero] using le_max_right (H p - c) 0

lemma gapZero (H : Pt → ℝ) (c : ℝ) (S : Set Pt) (p : Pt) :
    gap H c S p = 0 ↔ (c < H p → p ∈ S) ∧ (p ∈ S → c ≤ H p) := by
  by_cases hp : p ∈ S
  · simp only [gap, indicator_of_mem hp, sub_eq_zero, max_eq_left_iff, sub_nonneg, hp,
      implies_true, true_implies, true_and]
  · simp only [gap, indicator_of_notMem hp, sub_zero, max_eq_right_iff, sub_nonpos, hp,
      false_implies, imp_false, not_lt, and_true]

lemma chargeBound {H : Pt → ℝ} (hH : Continuous H) {a : ℝ} (c : ℝ) {S : Set Pt} (hs : fits a S) :
    flux H S ≤ charge H a c ∧ (flux H S = charge H a c ↔ cutoff H c S) := by
  have hu : Integrable (fun p => H p - c) (volume.restrict Q) := qint (hH.sub continuous_const)
  have hm : Integrable (fun p => max (H p - c) 0) (volume.restrict Q) :=
    qint ((hH.sub continuous_const).max continuous_const)
  have hgap : Integrable (gap H c S) (volume.restrict Q) := hm.sub (hu.indicator hs.1)
  have hval : (∫ p in Q, gap H c S p) = charge H a c - flux H S := by
    unfold gap charge flux
    rw [integral_sub hm (hu.indicator hs.1), integral_indicator hs.1,
      Measure.restrict_restrict hs.1, inter_eq_self_of_subset_left hs.2.1,
      integral_sub ((show IntegrableOn H Q volume from qint hH).mono_set hs.2.1)
        (integrableOn_const (C := c) (measure_ne_top_of_subset hs.2.1 qfin)),
      setIntegral_const, smul_eq_mul, show volume.real S = a from hs.2.2]
    ring
  constructor
  · exact sub_nonneg.mp (hval ▸ integral_nonneg (gapNonneg H c S))
  · rw [eq_comm, ← sub_eq_zero, ← hval, integral_eq_zero_iff_of_nonneg (gapNonneg H c S) hgap]
    exact ⟨fun h => h.mono fun p hp => (gapZero H c S p).mp hp,
      fun h => h.mono fun p hp => (gapZero H c S p).mpr hp⟩

end
end Best
open Best
noncomputable section

theorem best {H : Pt → ℝ} (hH : Continuous H) {a : ℝ} (ha : 0 < a) (hb : a < 1) :
    ∃ c E, optimum H a c E := by
  obtain ⟨c, E, hf, hc⟩ := fillExists hH ha hb
  refine ⟨c, E, hf, hc, ?_⟩
  intro S hs
  rw [(chargeBound hH c hf).2.mpr hc]
  exact chargeBound hH c hs

theorem strict_best {H : Pt → ℝ} (hH : Continuous H) {a c : ℝ} {E : Set Pt}
    (ho : optimum H a c E) (ha : 0 < a) (hb : a < 1) (hz : flux H Q = 0)
    (hne : ¬ (∀ᵐ p ∂(volume.restrict Q), H p = 0)) : 0 < flux H E := by
  let f (p : Pt) := max (H p - c) 0 - a * (H p - c)
  have hs (p : Pt) (hp : H p ≠ c) : 0 < f p := by
    unfold f
    rcases hp.lt_or_gt with h | h
    · rw [max_eq_right (sub_nonpos.mpr h.le)]
      exact sub_pos.mpr (mul_neg_of_pos_of_neg ha (sub_neg.mpr h))
    · rw [max_eq_left (sub_nonneg.mpr h.le)]
      exact sub_pos.mpr (mul_lt_of_lt_one_left (sub_pos.mpr h) hb)
  have hn : 0 ≤ f := by
    intro p
    by_cases hp : H p = c
    · simp [f, hp]
    · exact (hs p hp).le
  have hu : Integrable (fun p => H p - c) (volume.restrict Q) := qint (hH.sub continuous_const)
  have hm : Integrable (fun p => max (H p - c) 0) (volume.restrict Q) :=
    qint ((hH.sub continuous_const).max continuous_const)
  have hi : Integrable f (volume.restrict Q) := hm.sub (hu.const_mul a)
  have hv : (∫ p in Q, f p) = flux H E := by
    rw [(chargeBound hH c ho.1).2.mpr ho.2.1]
    unfold f charge
    rw [integral_sub hm (hu.const_mul a), integral_const_mul,
      integral_sub (qint hH) (integrableOn_const (C := c) qfin),
      setIntegral_const, smul_eq_mul, qreal, show (∫ p in Q, H p) = 0 from hz]
    ring
  rw [← hv]
  refine lt_of_le_of_ne (integral_nonneg hn) fun h => ?_
  have he := (integral_eq_zero_iff_of_nonneg hn hi).mp h.symm
  have hc : H =ᵐ[volume.restrict Q] (fun _ => c) :=
    he.mono fun p hp => by
      change H p = c
      exact by_contradiction fun hne' => (hs p hne').ne' hp
  have hval : flux H Q = c := by
    unfold flux
    rw [integral_congr_ae hc, setIntegral_const, qreal, one_smul]
  exact hne (hc.mono fun p hp => hp.trans (hval.symm.trans hz))

end
end Flux
end

/-! ## Disjoint geometry and exact area of a stepped polygon -/

section
noncomputable section
open OMA.S_mo_281095 MeasureTheory Set
namespace Flux
namespace Shape

variable {s : ℝ} {n : ℕ} {r : Fin n → Fin n → ℝ}

theorem measurable (a b c d : ℝ) : MeasurableSet (box a b c d) :=
  measurableSet_Ioc.prod measurableSet_Ioc

theorem area {a b c d : ℝ} (ha : a ≤ b) (hc : c ≤ d) :
    mass (box a b c d) = (b-a)*(d-c) := by
  change ((volume.prod volume) (Ioc a b ×ˢ Ioc c d)).toReal = _
  rw [Measure.prod_prod, ENNReal.toReal_mul,Real.volume_Ioc, Real.volume_Ioc,
    ENNReal.toReal_ofReal (sub_nonneg.mpr ha), ENNReal.toReal_ofReal (sub_nonneg.mpr hc)]

theorem inside (s : ℝ) : stem s ⊆ Q := by
  rintro x ⟨⟨h1,h2⟩,⟨h3,h4⟩⟩
  change s < x.1 at h1
  change x.1 ≤ 2*s at h2
  change s < x.2 at h3
  change x.2 ≤ 1-s at h4
  exact ⟨⟨by linarith,by linarith⟩,⟨by linarith,by linarith⟩⟩

theorem intervalInside (hn : 0 < n) (i : Fin n) {a b x t : ℝ}
    (ha : 0 ≤ a) (hab : a ≤ b) (hb : b ≤ 1) (ht : t ≤ 1)
    (h : x ∈ Ioc (a+i.val*((b-a)/n)) (a+(i.val+t)*((b-a)/n))) : x ∈ Ioc (0:ℝ) 1 := by
  have hi : (i.val:ℝ)+1 ≤ n := by exact_mod_cast i.isLt
  have hp : 0 ≤ (b-a)/n := div_nonneg (by linarith) (by positivity)
  refine ⟨lt_of_le_of_lt (by exact add_nonneg ha (by positivity)) h.1, h.2.trans ?_⟩
  have hu := mul_le_mul_of_nonneg_right (show (i.val:ℝ)+t ≤ n by linarith) hp
  have he : (n:ℝ)*((b-a)/n) = b-a := by field_simp
  linarith

theorem tooth_inside (hn : 0 < n) (hs : 0 ≤ s) (hs' : s < 1/3)
    (i j : Fin n) {t : ℝ} (ht : t ≤ 1) : tooth s i j t ⊆ Q := by
  have hw : 1-3*s = (1-s)-2*s := by ring
  have hh : 1-2*s = (1-s)-s := by ring
  unfold tooth
  dsimp only
  rw [hw,hh]
  intro x h
  exact ⟨intervalInside hn i (by linarith) (by linarith) (by linarith) le_rfl h.1,
    intervalInside hn j hs (by linarith) (by linarith) ht h.2⟩

theorem tooth_mass (hs' : s < 1/3) (i j : Fin n) {t : ℝ} (ht : 0 ≤ t) :
    mass (tooth s i j t) = ((1-3*s)/n)*((1-2*s)/n)*t := by
  have hw : 0 ≤ (1-3*s)/n := div_nonneg (by linarith) (by positivity)
  have hh : 0 ≤ (1-2*s)/n := div_nonneg (by linarith) (by positivity)
  unfold tooth
  dsimp only
  rw [area (by linarith) (by linarith [mul_nonneg ht hh])]
  ring

theorem cell_index {a h t u x : ℝ} (hh : 0 ≤ h) (ht : t ≤ 1) (hu : u ≤ 1) (i k : Fin n)
    (hi : x ∈ Ioc (a+i.val*h) (a+(i.val+t)*h)) (hk : x ∈ Ioc (a+k.val*h) (a+(k.val+u)*h)) :
    i = k := by
  rcases lt_trichotomy i k with hik|hik|hik
  · have hh' : (i.val:ℝ)+1 ≤ k.val := by exact_mod_cast (Fin.lt_def.mp hik)
    have hle := mul_le_mul_of_nonneg_right (show (i.val:ℝ)+t ≤ k.val by linarith) hh
    linarith [hi.2,hk.1]
  · exact hik
  · have hh' : (k.val:ℝ)+1 ≤ i.val := by exact_mod_cast (Fin.lt_def.mp hik)
    have hle := mul_le_mul_of_nonneg_right (show (k.val:ℝ)+u ≤ i.val by linarith) hh
    linarith [hk.2,hi.1]

def plate (s : ℝ) (r : Fin n → Fin n → ℝ) (k : Fin n × Fin n) :=
  tooth s k.1 k.2 (r k.1 k.2)

theorem pairwise (hs' : s < 1/3) (hr : ∀ i j, r i j ∈ Icc (0:ℝ) 1) :
    Pairwise (Function.onFun Disjoint (plate s r)) := by
  have hw : 0 ≤ (1-3*s)/n := div_nonneg (by linarith) (by positivity)
  have hh : 0 ≤ (1-2*s)/n := div_nonneg (by linarith) (by positivity)
  intro k l h
  apply Set.disjoint_left.mpr
  intro x hx hy
  apply h
  exact Prod.ext (cell_index hw le_rfl le_rfl k.1 l.1 hx.1 hy.1)
    (cell_index hh (hr _ _).2 (hr _ _).2 k.2 l.2 hx.2 hy.2)

theorem stem_disjoint (hs' : s < 1/3) (r : Fin n → Fin n → ℝ) :
    Disjoint (stem s) (⋃ k, plate s r k) := by
  have hw : 0 ≤ (1-3*s)/n := div_nonneg (by linarith) (by positivity)
  apply disjoint_iUnion_right.mpr
  intro k
  apply Set.disjoint_left.mpr
  intro x hx hy
  have h1 : x.1 ≤ 2*s := hx.1.2
  have h2 : 2*s+k.1.val*((1-3*s)/n) < x.1 := hy.1.1
  linarith [mul_nonneg (Nat.cast_nonneg (α := ℝ) k.1.val) hw]

theorem decomp (s : ℝ) (r : Fin n → Fin n → ℝ) :
    comb s r = stem s ∪ ⋃ k, plate s r k := by
  ext x
  simp [comb,plate,Prod.exists]

theorem integrable {H : Pt → ℝ} (hH : Continuous H) {E : Set Pt} (h : E ⊆ Q) :
    IntegrableOn H E volume := by
  have hu : Q ⊆ Icc (0:ℝ) 1 ×ˢ Icc (0:ℝ) 1 :=
    fun _ hx => ⟨⟨hx.1.1.le,hx.1.2⟩,⟨hx.2.1.le,hx.2.2⟩⟩
  exact (hH.continuousOn.integrableOn_compact (isCompact_Icc.prod isCompact_Icc)).mono_set
    (h.trans hu)

theorem sumFlux {H : Pt → ℝ} (hH : Continuous H) {ι : Type} [Fintype ι] (f : ι → Set Pt)
    (hmeas : ∀ k, MeasurableSet (f k)) (hsub : ∀ k, f k ⊆ Q)
    (hd : Pairwise (Function.onFun Disjoint f)) :
    flux H (⋃ k, f k) = ∑ k, flux H (f k) := by
  classical
  suffices hh : ∀ T : Finset ι, flux H (⋃ k ∈ T, f k) = ∑ k ∈ T, flux H (f k) by
    simpa using hh Finset.univ
  intro T
  induction T using Finset.induction_on with
  | empty => simp [flux]
  | @insert a T ha ih =>
    have hT : MeasurableSet (⋃ k ∈ T, f k) :=
      MeasurableSet.biUnion T.countable_toSet (fun k _ => hmeas k)
    have hu : (⋃ k ∈ T, f k) ⊆ Q := iUnion₂_subset fun k _ => hsub k
    have hd' : Disjoint (f a) (⋃ k ∈ T, f k) := by
      apply disjoint_iUnion_right.mpr
      intro k
      apply disjoint_iUnion_right.mpr
      intro hk
      exact hd (by rintro rfl; contradiction)
    rw [Finset.sum_insert ha, ← ih, Finset.set_biUnion_insert]
    exact setIntegral_union hd' hT (integrable hH (hsub a)) (integrable hH hu)

end Shape

theorem flux_eq {H : Pt → ℝ} (hH : Continuous H) {n : ℕ} (hn : 0 < n)
    {s : ℝ} (hs : 0 ≤ s) (hs' : s < 1/3) {r : Fin n → Fin n → ℝ}
    (hr : ∀ i j, r i j ∈ Icc (0:ℝ) 1) :
    flux H (comb s r) = flux H (stem s) + ∑ i, ∑ j, flux H (tooth s i j (r i j)) := by
  have hm (k) : MeasurableSet (Shape.plate s r k) := Shape.measurable _ _ _ _
  have hu (k) : Shape.plate s r k ⊆ Q := Shape.tooth_inside hn hs hs' _ _ (hr _ _).2
  rw [Shape.decomp]
  have hh : flux H (stem s ∪ ⋃ k, Shape.plate s r k) =
      flux H (stem s) + flux H (⋃ k, Shape.plate s r k) :=
    setIntegral_union (Shape.stem_disjoint hs' r) (MeasurableSet.iUnion hm)
      (Shape.integrable hH (Shape.inside s)) (Shape.integrable hH (iUnion_subset hu))
  rw [hh, Shape.sumFlux hH _ hm hu (Shape.pairwise hs' hr), Fintype.sum_prod_type]
  rfl

theorem good {n : ℕ} (hn : 0 < n) {s : ℝ} (hs : 0 ≤ s) (hs' : s < 1/3)
    {r : Fin n → Fin n → ℝ} (hr : ∀ i j, r i j ∈ Icc (0:ℝ) 1) :
    MeasurableSet (comb s r) ∧ comb s r ⊆ Q ∧
      mass (comb s r) = s*(1-2*s) + ((1-3*s)/n)*((1-2*s)/n)*(∑ i, ∑ j, r i j) := by
  have hm (k) : MeasurableSet (Shape.plate s r k) := Shape.measurable _ _ _ _
  have hu (k) : Shape.plate s r k ⊆ Q := Shape.tooth_inside hn hs hs' _ _ (hr _ _).2
  refine ⟨?_,?_,?_⟩
  · rw [Shape.decomp]
    exact (Shape.measurable _ _ _ _).union (MeasurableSet.iUnion hm)
  · rw [Shape.decomp]
    exact union_subset (Shape.inside s) (iUnion_subset hu)
  · have hc : ∀ S : Set Pt, flux (fun _ => 1) S = mass S := by
      intro S
      simp [flux,mass]
    have he := flux_eq (H := fun _ => 1) continuous_const hn hs hs' hr
    simp_rw [hc] at he
    have hb : mass (stem s) = s*(1-2*s) := by
      unfold stem
      rw [Shape.area (by linarith) (by linarith)]
      ring
    rw [he,hb]
    simp_rw [Finset.mul_sum]
    congr 1
    exact Finset.sum_congr rfl (fun i _ => Finset.sum_congr rfl fun j _ =>
      Shape.tooth_mass hs' i j (hr i j).1)

end Flux
end
end

/-! ## Partition of the square -/

section
namespace Flux.Mesh

open OMA.S_mo_281095 Set MeasureTheory Filter
noncomputable section

variable {n : ℕ}

def square : Set Pt := Icc (0,0) (1,1)
lemma compact : IsCompact square := isCompact_Icc
lemma Q_sq : Q ⊆ square := fun _ h => ⟨⟨h.1.1.le, h.2.1.le⟩, ⟨h.1.2,h.2.2⟩⟩
lemma finite {T : Set Pt} (hT : T ⊆ Q) : volume T < ⊤ :=
  measure_lt_top_of_subset (hT.trans Q_sq) compact.measure_lt_top.ne

def strip (i : Fin n) : Set ℝ := Ioc ((i.val:ℝ)/n) ((i.val+1:ℝ)/n)

lemma strip_sub (i : Fin n) : strip i ⊆ Ioc 0 1 := by
  have hn : (0:ℝ) < n := by exact_mod_cast i.pos
  intro x hx
  have hi : (i.val:ℝ) + 1 ≤ n := by exact_mod_cast i.isLt
  exact ⟨lt_of_le_of_lt (by positivity) hx.1, hx.2.trans ((div_le_iff₀ hn).mpr (by simpa using hi))⟩

lemma strip_hit (hn : 0 < n) {x : ℝ} (hx : x ∈ Ioc 0 1) : ∃ i : Fin n, x ∈ strip i := by
  have hn' : (0:ℝ) < n := by exact_mod_cast hn
  have hp : 0 < x*n := mul_pos hx.1 hn'
  have hpos : 0 < ⌈x*n⌉₊ := Nat.ceil_pos.mpr hp
  have hle : ⌈x*n⌉₊ ≤ n := Nat.ceil_le.mpr (mul_le_of_le_one_left hn'.le hx.2)
  let i : Fin n := ⟨⌈x*n⌉₊-1, by omega⟩
  have hi : (i.val:ℝ) + 1 = ⌈x*n⌉₊ := by
    have hh : i.val + 1 = ⌈x*n⌉₊ := by dsimp [i]; omega
    exact_mod_cast hh
  refine ⟨i, (div_lt_iff₀ hn').mpr ?_, (le_div_iff₀ hn').mpr ?_⟩
  · linarith [Nat.ceil_lt_add_one hp.le]
  · rw [hi]
    exact Nat.le_ceil _

lemma strip_unique {i j : Fin n} {x : ℝ} (hi : x ∈ strip i) (hj : x ∈ strip j) : i = j := by
  have hn : (0:ℝ) < n := by exact_mod_cast i.pos
  have lt (p q : Fin n) (hp : x ∈ strip p) (hq : x ∈ strip q) : p.val < q.val + 1 := by
    have h : (p.val:ℝ) < q.val + 1 := (div_lt_div_iff_of_pos_right hn).mp (hp.1.trans_le hq.2)
    exact_mod_cast h
  have h₁ := lt i j hi hj
  have h₂ := lt j i hj hi
  omega

def tile (p : Fin n × Fin n) : Set Pt := strip p.1 ×ˢ strip p.2
lemma tile_sub (p : Fin n × Fin n) : tile p ⊆ Q :=
  fun _ h => ⟨strip_sub _ h.1, strip_sub _ h.2⟩

lemma tooth_zero (i j : Fin n) (r : ℝ) :
    tooth 0 i j r = strip i ×ˢ Ioc ((j.val:ℝ)/n) ((j.val+r:ℝ)/n) := by
  simp [tooth, box, strip, div_eq_mul_inv]

lemma tooth_sub (p : Fin n × Fin n) {r : ℝ} (hr : r ≤ 1) :
    tooth 0 p.1 p.2 r ⊆ tile p := by
  rw [tooth_zero]
  exact fun _ h => ⟨h.1, h.2.1,
    h.2.2.trans (div_le_div_of_nonneg_right (add_le_add_right hr _) (by positivity))⟩

lemma tooth_mass (p : Fin n × Fin n) {r : ℝ} (hr : 0 ≤ r) :
    mass (tooth 0 p.1 p.2 r) = r / (n:ℝ)^2 := by
  rw [tooth_zero]
  unfold mass strip
  change ((volume : Measure ℝ).prod (volume : Measure ℝ)).real _ = _
  rw [measureReal_prod_prod, Real.volume_real_Ioc, Real.volume_real_Ioc,
    ← sub_div, ← sub_div, add_sub_cancel_left, add_sub_cancel_left, max_eq_left (by positivity),
    max_eq_left (by positivity)]
  ring

lemma tile_mass (p : Fin n × Fin n) : mass (tile p) = 1 / (n:ℝ)^2 := by
  rw [← tooth_mass p zero_le_one, tooth_zero]
  rfl

def cut (S : Set Pt) (p : Fin n × Fin n) := S ∩ tile p

lemma flux_sum (hn : 0 < n) {H : Pt → ℝ} (hH : Continuous H) {S : Set Pt}
    (hs : MeasurableSet S) (hsQ : S ⊆ Q) :
    ∑ p : Fin n × Fin n, flux H (cut S p) = flux H S := by
  have hU : (⋃ p : Fin n × Fin n, cut S p) = S := by
    refine Set.Subset.antisymm (iUnion_subset fun p => inter_subset_left) ?_
    intro x hx
    obtain ⟨i, hi⟩ := strip_hit hn (hsQ hx).1
    obtain ⟨j, hj⟩ := strip_hit hn (hsQ hx).2
    exact mem_iUnion.mpr ⟨(i,j), hx, hi, hj⟩
  have hI : IntegrableOn H square := ContinuousOn.integrableOn_compact compact hH.continuousOn
  have hm : ∀ p : Fin n × Fin n, MeasurableSet (cut S p) :=
    fun _ => hs.inter (measurableSet_Ioc.prod measurableSet_Ioc)
  have hd : ∀ p q : Fin n × Fin n, p ≠ q → Disjoint (cut S p) (cut S q) := by
    intro p q hp
    exact disjoint_left.mpr fun _ hx hy =>
      hp (Prod.ext (strip_unique hx.2.1 hy.2.1) (strip_unique hx.2.2 hy.2.2))
  have h := integral_iUnion_fintype hm (fun {p q} hp => hd p q hp)
    (fun p => hI.mono_set (inter_subset_left.trans (hsQ.trans Q_sq)))
  rw [hU] at h
  exact h.symm

lemma mass_sum (hn : 0 < n) {a : ℝ} {S : Set Pt} (hf : fits a S) :
    ∑ p : Fin n × Fin n, mass (cut S p) = a := by
  have he := flux_sum hn (H := fun _ => 1) continuous_const hf.1 hf.2.1
  simpa only [flux, setIntegral_const, smul_eq_mul, mul_one, ← hf.2.2, mass] using he

end
end Flux.Mesh
end

/-! ## Cellwise approximation preserving mass -/

section
namespace Flux
open OMA.S_mo_281095 Set MeasureTheory Filter
noncomputable section
namespace Mesh

variable {n : ℕ}

def corner (p : Fin n × Fin n) : Pt := ((p.1.val:ℝ)/n, (p.2.val:ℝ)/n)

lemma corner_sq (p : Fin n × Fin n) : corner p ∈ square := by
  have hn : (0:ℝ) < n := by exact_mod_cast p.1.pos
  have le (i : Fin n) : (i.val:ℝ)/n ≤ 1 := by
    rw [div_le_iff₀ hn, one_mul]
    exact_mod_cast i.isLt.le
  exact ⟨⟨by change 0 ≤ (p.1.val:ℝ)/n; positivity,
    by change 0 ≤ (p.2.val:ℝ)/n; positivity⟩, le p.1, le p.2⟩

lemma dist_corner (p : Fin n × Fin n) {x : Pt} (hx : x ∈ tile p) :
    dist x (corner p) ≤ 1/(n:ℝ) := by
  have bd (i : Fin n) {t : ℝ} (h : t ∈ strip i) : dist t ((i.val:ℝ)/n) ≤ 1/(n:ℝ) := by
    rw [Real.dist_eq, abs_of_pos (sub_pos.mpr h.1), sub_le_iff_le_add, ← add_div, add_comm (1:ℝ)]
    exact h.2
  rw [Prod.dist_eq]
  exact max_le (bd _ hx.1) (bd _ hx.2)

def ratio (S : Set Pt) (p : Fin n × Fin n) := (n:ℝ)^2 * mass (cut S p)

lemma ratio_mem (S : Set Pt) (p : Fin n × Fin n) : ratio S p ∈ Icc (0:ℝ) 1 := by
  have hn : (0:ℝ) < n := by exact_mod_cast p.1.pos
  have ht : mass (cut S p) ≤ mass (tile p) :=
    measureReal_mono inter_subset_right (finite (tile_sub p)).ne
  rw [tile_mass] at ht
  exact ⟨mul_nonneg (sq_nonneg _) measureReal_nonneg,
    (mul_le_mul_of_nonneg_left ht (sq_nonneg (n:ℝ))).trans_eq (by field_simp)⟩

lemma equal_mass (S : Set Pt) (p : Fin n × Fin n) :
    mass (tooth 0 p.1 p.2 (ratio S p)) = mass (cut S p) := by
  have hn : (0:ℝ) < n := by exact_mod_cast p.1.pos
  rw [tooth_mass p (ratio_mem S p).1, ratio]
  field_simp

lemma local_error {H : Pt → ℝ} (hH : Continuous H) {d : ℝ} (p : Fin n × Fin n)
    (hd : ∀ x ∈ tile p, |H x - H (corner p)| ≤ d) {T : Set Pt} (ht : T ⊆ tile p) :
    |flux H T - mass T * H (corner p)| ≤ d * mass T := by
  have hf := finite (ht.trans (tile_sub p))
  have hi : IntegrableOn H T :=
    (ContinuousOn.integrableOn_compact compact hH.continuousOn).mono_set
      (ht.trans ((tile_sub p).trans Q_sq))
  have hj : IntegrableOn (fun _ => H (corner p)) T := integrableOn_const hf.ne
  have he := norm_setIntegral_le_of_norm_le_const
    (f := fun x => H x - H (corner p)) (C := d) hf
    (fun x hx => by rw [Real.norm_eq_abs]; exact hd x (ht hx))
  rw [integral_sub hi hj, setIntegral_const, smul_eq_mul, Real.norm_eq_abs] at he
  exact he

lemma error {H : Pt → ℝ} (hH : Continuous H) {d : ℝ} (S : Set Pt) (p : Fin n × Fin n)
    (hd : ∀ x ∈ tile p, |H x - H (corner p)| ≤ d) :
    |flux H (tooth 0 p.1 p.2 (ratio S p)) - flux H (cut S p)| ≤ 2*d * mass (cut S p) := by
  have h₁ := local_error hH p hd (tooth_sub p (ratio_mem S p).2)
  rw [equal_mass S p] at h₁
  have h₂ := local_error hH p hd (T := cut S p) inter_subset_right
  rw [abs_sub_comm] at h₂
  exact (abs_sub_le _ _ _).trans ((add_le_add h₁ h₂).trans_eq (by ring))

lemma area_le {a : ℝ} {S : Set Pt} (hf : fits a S) : a ≤ 1 := by
  have h : mass S ≤ mass Q := measureReal_mono hf.2.1 (finite Subset.rfl).ne
  rw [hf.2.2] at h
  refine h.trans_eq ?_
  unfold mass Q box
  change ((volume : Measure ℝ).prod (volume : Measure ℝ)).real _ = _
  rw [measureReal_prod_prod, Real.volume_real_Ioc]
  norm_num

end Mesh

open Mesh

theorem mesh {H : Pt → ℝ} (hH : Continuous H) {a : ℝ} {S : Set Pt} (hf : fits a S)
    {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ n : ℕ in Filter.atTop, ∃ r : Fin n → Fin n → ℝ,
      (∀ i j, r i j ∈ Set.Icc (0:ℝ) 1) ∧ (∑ i, ∑ j, r i j) = (n:ℝ)^2 * a ∧
      |(∑ i, ∑ j, flux H (tooth 0 i j (r i j))) - flux H S| < ε := by
  obtain ⟨δ,hδ,hu⟩ := Metric.uniformContinuousOn_iff.mp
    (Mesh.compact.uniformContinuousOn_of_continuous hH.continuousOn) (ε/4) (by positivity)
  filter_upwards [eventually_gt_atTop (0:ℕ),
    tendsto_one_div_atTop_nhds_zero_nat.eventually_lt_const hδ] with n hn hsmall
  refine ⟨fun i j => ratio S (i,j), fun i j => ratio_mem S (i,j), ?_, ?_⟩
  · rw [← Fintype.sum_prod_type (ratio S)]
    simp only [ratio, ← Finset.mul_sum, mass_sum hn hf]
  · have hcell (p : Fin n × Fin n) (x : Pt) (hx : x ∈ tile p) :
        |H x - H (corner p)| ≤ ε/4 := by
      rw [← Real.dist_eq]
      exact (hu x (Q_sq (tile_sub p hx)) _ (corner_sq p)
        ((dist_corner p hx).trans_lt hsmall)).le
    rw [← Fintype.sum_prod_type (fun p : Fin n × Fin n =>
      flux H (tooth 0 p.1 p.2 (ratio S p))), ← flux_sum hn hH hf.1 hf.2.1,
      ← Finset.sum_sub_distrib]
    refine lt_of_le_of_lt (Finset.abs_sum_le_sum_abs _ _) ?_
    refine lt_of_le_of_lt (Finset.sum_le_sum fun p _ => Mesh.error hH S p (hcell p)) ?_
    rw [← Finset.mul_sum, mass_sum hn hf]
    nlinarith [area_le hf]

end
end Flux
end

/-! ## Continuity of the flux as the edges move -/

section
noncomputable section
namespace Flux
open OMA.S_mo_281095 Set MeasureTheory Filter Topology
variable {H : Pt → ℝ} {n : ℕ}

theorem rect_int (hH : Continuous H) (a b c d : ℝ) :
    flux H (box a b c d) =
      ∫ x in a..max a b, ∫ y in c..max c d, H (x,y) := by
  have he (a b : ℝ) : Ioc a (max a b) = Ioc a b := by
    rcases le_total a b with h|h
    · rw [max_eq_right h]
    · rw [max_eq_left h,Ioc_eq_empty_of_le h,Ioc_self]
  have h : IntegrableOn H (box a b c d) (volume.prod volume) := by
    apply (hH.integrableOn_Icc (a:=(a,c)) (b:=(b,d))).mono_set
    rintro ⟨x,y⟩ ⟨⟨hx,hb⟩,⟨hy,hd⟩⟩
    exact ⟨⟨hx.le,hy.le⟩,hb,hd⟩
  rw [flux,Measure.volume_eq_prod,box,setIntegral_prod H h,
      intervalIntegral.integral_of_le (le_max_left a b),he]
  simp_rw [intervalIntegral.integral_of_le (le_max_left c d),he]

theorem move_int {X : Type*} [TopologicalSpace X] {f : X → ℝ → ℝ}
    (hf : Continuous (Function.uncurry f)) {a b : X → ℝ} (ha : Continuous a) (hb : Continuous b) :
    Continuous (fun x => ∫ z in a x..b x, f x z) := by
  have hc (x) : Continuous (f x) := hf.comp (continuous_const.prodMk continuous_id)
  have hi (x) (u v : ℝ) := (hc x).intervalIntegrable (μ:=volume) u v
  have he (x) : (∫ z in a x..b x, f x z) = (∫ z in (0:ℝ)..b x, f x z) -
      (∫ z in (0:ℝ)..a x, f x z) := by
    rw [eq_sub_iff_add_eq,add_comm]
    exact intervalIntegral.integral_add_adjacent_intervals (hi _ _ _) (hi _ _ _)
  simp_rw [he]
  exact (intervalIntegral.continuous_parametric_intervalIntegral_of_continuous hf hb).sub
    (intervalIntegral.continuous_parametric_intervalIntegral_of_continuous hf ha)

theorem move_box {X : Type*} [TopologicalSpace X] (hH : Continuous H)
    {a b c d : X → ℝ} (ha : Continuous a) (hb : Continuous b) (hc : Continuous c) (hd : Continuous d) :
    Continuous (fun x => flux H (box (a x) (b x) (c x) (d x))) := by
  simp_rw [rect_int hH]
  apply move_int _ ha (ha.max hb)
  unfold Function.uncurry
  apply move_int _ (hc.comp continuous_fst) ((hc.max hd).comp continuous_fst)
  unfold Function.uncurry
  fun_prop

abbrev Heights (n : ℕ) := Fin n → Fin n → ℝ
def amount (H : Pt → ℝ) (s : ℝ) (r : Heights n) :=
  flux H (stem s) + ∑ i, ∑ j, flux H (tooth s i j (r i j))

theorem move_amount (hH : Continuous H) :
    Continuous (fun p : ℝ × Heights n => amount H p.1 p.2) := by
  unfold amount stem
  apply Continuous.add
  · apply move_box hH <;> fun_prop
  · apply continuous_finsetSum
    intro i _
    apply continuous_finsetSum
    intro j _
    unfold tooth
    dsimp only
    apply move_box hH <;> fun_prop

theorem amount_zero (H : Pt → ℝ) (r : Heights n) :
    amount H 0 r = ∑ i, ∑ j, flux H (tooth 0 i j (r i j)) := by
  have h0 : stem 0 = ∅ := by simp [stem,box]
  simp only [amount,h0,show flux H ∅ = 0 by simp [flux],zero_add]

end Flux
end
end

/-! ## Corrections for the spine and the gaps -/

section
noncomputable section
namespace Flux
open OMA.S_mo_281095 Set Filter Topology Finset
variable {H : Pt → ℝ} {n : ℕ} {a t x : ℝ}

def tilt (a x : ℝ) :=
  a + x*((5*a-1)+(2-6*a)*x^2)/((1-3*x^2)*(1-2*x^2))

def tweak (a x : ℝ) (r : Heights n) : Heights n :=
  fun i j => (1-x)*r i j + x*tilt a x

theorem tilt_at (a : ℝ) : Tendsto (tilt a) (𝓝[>] 0) (𝓝 a) := by
  have h : ContinuousAt (tilt a) 0 := by
    unfold tilt
    fun_prop (disch := norm_num)
  simpa [tilt] using (h.continuousWithinAt (s:=Ioi 0)).tendsto

theorem tweak_at (hH : Continuous H) (a : ℝ) (r : Heights n) :
    Tendsto (fun x => amount H (x^2) (tweak a x r)) (𝓝[>] 0) (𝓝 (amount H 0 r)) := by
  have hx : Tendsto (fun x : ℝ => x) (𝓝[>] 0) (𝓝 0) := nhdsWithin_le_nhds
  have ht : Tendsto (fun x => tweak a x r) (𝓝[>] 0) (𝓝 r) := by
    refine tendsto_pi_nhds.mpr fun i => tendsto_pi_nhds.mpr fun j => ?_
    simpa [tweak] using (((tendsto_const_nhds (x:=(1:ℝ))).sub hx).mul
      (tendsto_const_nhds (x:=r i j))).add (hx.mul (tilt_at a))
  exact (move_amount (n:=n) hH).continuousAt.tendsto.comp
    (show Tendsto (fun x => (x^2,tweak a x r)) (𝓝[>] 0) (𝓝 (0,r)) by
      simpa using (hx.pow 2).prodMk_nhds ht)

theorem tweak_strict {r : Heights n} (hr : ∀ i j, r i j ∈ Set.Icc (0:ℝ) 1)
    (hx : x ∈ Set.Ioo (0:ℝ) 1) (ht : tilt a x ∈ Set.Ioo (0:ℝ) 1) :
    ∀ i j, tweak a x r i j ∈ Set.Ioo (0:ℝ) 1 := by
  intro i j
  obtain ⟨h0,h1⟩ := hr i j
  have hh := mul_lt_mul_of_pos_left ht.2 hx.1
  have hp := mul_pos hx.1 ht.1
  have hb := sub_pos.mpr hx.2
  unfold tweak
  exact ⟨add_pos_of_nonneg_of_pos (mul_nonneg hb.le h0) hp,
    by linarith only [hh, mul_le_mul_of_nonneg_left h1 hb.le]⟩

theorem exact_area (hn : 0 < n) (hx : x^2 < 1/3)
    {r : Heights n} (hr : ∑ i, ∑ j, r i j = (n:ℝ)^2*a) :
    x^2*(1-2*x^2) + ((1-3*x^2)/n)*((1-2*x^2)/n)*
      (∑ i, ∑ j, tweak a x r i j) = a := by
  have hn' : (n:ℝ) ≠ 0 := by positivity
  have h1 : 1-3*x^2 ≠ 0 := by linarith
  have h2 : 1-2*x^2 ≠ 0 := by linarith
  simp only [tweak,sum_add_distrib,←mul_sum,hr,sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul]
  have htilt : (1-3*x^2)*(1-2*x^2) * (tilt a x - a) = x*((5*a-1)+(2-6*a)*x^2) := by
    unfold tilt
    rw [add_sub_cancel_left, mul_div_cancel₀ _ (mul_ne_zero h1 h2)]
  have hscale : ((1-3*x^2)/(n:ℝ))*((1-2*x^2)/(n:ℝ)) = (1-3*x^2)*(1-2*x^2)/(n:ℝ)^2 := by ring
  rw [hscale]
  apply (mul_left_cancel₀ (pow_ne_zero 2 hn'))
  rw [mul_add,← mul_assoc _ (_ / _),mul_div_cancel₀ _ (pow_ne_zero 2 hn')]
  linear_combination (n:ℝ)^2*x*htilt

def blend (r v : Heights n) (u : ℝ) : Heights n := fun i j => (1-u)*r i j + u*v i j

theorem blend_mem {r v : Heights n} (hr : ∀ i j, r i j ∈ Set.Ioo (0:ℝ) 1)
    (hv : ∀ i j, v i j ∈ Set.Ioo (0:ℝ) 1) {u : ℝ} (hu : u ∈ Set.Icc (0:ℝ) 1) :
    ∀ i j, blend r v u i j ∈ Set.Ioo (0:ℝ) 1 := by
  intro i j
  exact convex_Ioo (0:ℝ) 1 (hr i j) (hv i j) (sub_nonneg.mpr hu.2) hu.1 (sub_add_cancel 1 u)

theorem mix_amount (hH : Continuous H) (s : ℝ) (r v : Heights n)
    (hr : amount H s r < t) (hv : t < amount H s v) :
    ∃ u ∈ Set.Icc (0:ℝ) 1, amount H s (blend r v u) = t := by
  have hc : Continuous (blend r v) := by unfold blend; fun_prop
  have hg : Continuous (fun u => amount H s (blend r v u)) :=
    (move_amount hH).comp (continuous_const.prodMk hc)
  have h0 : blend r v 0 = r := by ext; simp [blend]
  have h1 : blend r v 1 = v := by ext; simp [blend]
  exact intermediate_value_Icc zero_le_one hg.continuousOn
    (show t ∈ Set.Icc (amount H s (blend r v 0)) (amount H s (blend r v 1)) by
      rw [h0,h1]; exact ⟨hr.le,hv.le⟩)

theorem mix_area (s : ℝ) (r v : Heights n) (u : ℝ)
    (hr : s*(1-2*s) + ((1-3*s)/n)*((1-2*s)/n)*(∑ i, ∑ j, r i j) = a)
    (hv : s*(1-2*s) + ((1-3*s)/n)*((1-2*s)/n)*(∑ i, ∑ j, v i j) = a) :
    s*(1-2*s) + ((1-3*s)/n)*((1-2*s)/n)*(∑ i, ∑ j, blend r v u i j) = a := by
  simp only [blend,sum_add_distrib,←mul_sum]
  linear_combination (1-u)*hr + u*hv

end Flux
end
end

/-! ## Deforming the mesh without changing the prescribed area -/

section
noncomputable section
namespace Flux
open OMA.S_mo_281095 Set Filter Topology MeasureTheory
variable {H : Pt → ℝ} {n : ℕ} {a t x : ℝ}

def normalized (a s : ℝ) (r : Heights n) :=
  (∀ i j, r i j ∈ Set.Ioo (0:ℝ) 1) ∧
    s*(1-2*s) + ((1-3*s)/n)*((1-2*s)/n)*(∑ i, ∑ j, r i j) = a

theorem normalize_small (ha : 0 < a) (hb : a < 1) (hn : 0 < n)
    {r : Heights n} (hr : ∀ i j, r i j ∈ Set.Icc (0:ℝ) 1)
    (he : ∑ i, ∑ j, r i j = (n:ℝ)^2*a) :
    ∀ᶠ x in 𝓝[>] (0:ℝ), 0 < x^2 ∧ x^2 < 1/3 ∧ normalized a (x^2) (tweak a x r) := by
  have ht := (tilt_at a).eventually (Ioo_mem_nhds ha hb)
  have hi : ∀ᶠ x in 𝓝[>] (0:ℝ), x ∈ Set.Ioo (0:ℝ) (1/3) := Ioo_mem_nhdsGT (by norm_num)
  filter_upwards [ht,hi] with x hx hy
  have h1 : 0 < x := hy.1
  have h2 : x < 1/3 := hy.2
  have h3 : x^2 < 1/3 := by nlinarith
  exact ⟨sq_pos_of_pos h1, h3, tweak_strict hr ⟨h1,by linarith⟩ hx,exact_area hn h3 he⟩

theorem intermediate_approx (hH : Continuous H) (ha : 0 < a) (hb : a < 1) (hn : 0 < n)
    (r v : Heights n)
    (hr : ∀ i j, r i j ∈ Set.Icc (0:ℝ) 1) (hv : ∀ i j, v i j ∈ Set.Icc (0:ℝ) 1)
    (er : ∑ i, ∑ j, r i j = (n:ℝ)^2*a) (ev : ∑ i, ∑ j, v i j = (n:ℝ)^2*a)
    (lt : amount H 0 r < t) (gt : t < amount H 0 v) :
    ∃ (s : ℝ) (w : Heights n), 0 < s ∧ s < 1/3 ∧ normalized a s w ∧ amount H s w = t := by
  have h : ∀ᶠ x in 𝓝[>] (0:ℝ), ∃ w : Heights n,
      0 < x^2 ∧ x^2 < 1/3 ∧ normalized a (x^2) w ∧ amount H (x^2) w = t := by
    filter_upwards [normalize_small ha hb hn hr er,normalize_small ha hb hn hv ev,
      (tweak_at hH a r).eventually (gt_mem_nhds lt),
      (tweak_at hH a v).eventually (lt_mem_nhds gt)] with x hu hw h1 h2
    obtain ⟨u,hu',eq⟩ := mix_amount hH (x^2) (tweak a x r) (tweak a x v) (t:=t) h1 h2
    exact ⟨_,hu.1,hu.2.1,⟨blend_mem hu.2.2.1 hw.2.2.1 hu',mix_area _ _ _ u hu.2.2.2 hw.2.2.2⟩,eq⟩
  obtain ⟨x,w,hw⟩ := h.exists
  exact ⟨x^2,w,hw⟩

theorem one_normalized (ha : 0 < a) (hb : a < 1) :
    ∃ (s : ℝ) (w : Heights 1), 0 < s ∧ s < 1/3 ∧ normalized a s w := by
  let r : Heights 1 := fun _ _ => a
  have h := normalize_small ha hb (n:=1) (by decide)
    (r:=r) (fun _ _ => ⟨ha.le,hb.le⟩) (by simp [r])
  obtain ⟨x,hx⟩ := h.exists
  exact ⟨x^2,_,hx⟩

theorem zero_ae {S : Set Pt} (hs : S ⊆ Q)
    (hz : ∀ᵐ p ∂(volume.restrict Q), H p = 0) : flux H S = 0 := by
  have h : H =ᵐ[volume.restrict S] fun _ => 0 := ae_restrict_of_ae_restrict_of_subset hs hz
  rw [flux,integral_congr_ae h,integral_zero]

end Flux
end
end

/-! ## Realizing every intermediate flux -/

section
noncomputable section
open OMA.S_mo_281095 Set Filter Topology MeasureTheory
namespace Flux
variable {H : Pt → ℝ} {n : ℕ} {a t s : ℝ}

theorem realize {w : Heights n} (hn : 0 < n) (hs : 0 < s) (hb : s < 1/3)
    (hw : normalized a s w) (hH : Continuous H) :
    polygon (comb s w) ∧ fits a (comb s w) ∧ flux H (comb s w) = amount H s w := by
  have h (i j) : w i j ∈ Set.Icc (0:ℝ) 1 := Ioo_subset_Icc_self (hw.1 i j)
  obtain ⟨hm,he,hg⟩ := good hn hs.le hb h
  exact ⟨⟨n,hn,s,hs,hb,w,hw.1,rfl⟩,⟨hm,he,hg.trans hw.2⟩,flux_eq hH hn hs.le hb h⟩

theorem between (hH : Continuous H) (ha : 0 < a) (hb : a < 1)
    (E F : Set Pt) (he : fits a E) (hf : fits a F)
    (t : ℝ) (hl : flux H E < t) (hu : t < flux H F) :
    ∃ S, polygon S ∧ fits a S ∧ flux H S = t := by
  obtain ⟨n,hn,⟨r,hr,er,fr⟩,v,hv,ev,fv⟩ := ((eventually_gt_atTop (0:ℕ)).and
    ((mesh hH he (sub_pos.mpr hl)).and (mesh hH hf (sub_pos.mpr hu)))).exists
  have h1 : amount H 0 r < t := by rw [amount_zero]; linarith only [(abs_lt.mp fr).2]
  have h2 : t < amount H 0 v := by rw [amount_zero]; linarith only [(abs_lt.mp fv).1]
  obtain ⟨s,w,hs,hs',hw,eq⟩ := intermediate_approx hH ha hb hn r v hr hv er ev h1 h2
  obtain ⟨h,f,g⟩ := realize hn hs hs' hw hH
  exact ⟨_,h,f,g.trans eq⟩

theorem flux_neg (H : Pt → ℝ) (E : Set Pt) : flux (-H) E = -flux H E := by
  simp only [flux, Pi.neg_apply, integral_neg]

end Flux
end
end

/-! ## Why one connected open region need not attain the maximum -/

section
noncomputable section
open OMA.S_mo_281095 MeasureTheory Set
namespace Flux

/-- A continuous field for which connected open regions cannot attain the sharp upper bound. -/
def ridges (p : Pt) : ℝ := |p.1-1/2|
def sides := box 0 (1/4) 0 1 ∪ box (3/4) 1 0 1

theorem side_optimum : optimum ridges (1/2) (1/4) sides := by
  have h : Continuous ridges := by unfold ridges; fun_prop
  have hsub : sides ⊆ Q := by
    rintro p (hp|hp)
    · exact ⟨⟨hp.1.1, hp.1.2.trans (by norm_num)⟩,hp.2⟩
    · exact ⟨⟨lt_trans (by norm_num : (0:ℝ)<3/4) hp.1.1,hp.1.2⟩,hp.2⟩
  have hdis : Disjoint (box 0 (1/4) 0 1) (box (3/4) 1 0 1) :=
    disjoint_left.mpr fun _ hx hy => (not_lt.mpr (by norm_num : (1:ℝ)/4 ≤ 3/4)) (hy.1.1.trans_le hx.1.2)
  have ha : fits (1/2) sides := by
    refine ⟨(Shape.measurable _ _ _ _).union (Shape.measurable _ _ _ _),hsub,?_⟩
    change volume.real (_ ∪ _) = _
    rw [measureReal_union hdis (Shape.measurable _ _ _ _)
      (measure_ne_top_of_subset (fun _ h => hsub (Or.inl h)) Best.qfin)
      (measure_ne_top_of_subset (fun _ h => hsub (Or.inr h)) Best.qfin)]
    change mass (box 0 (1/4) 0 1) + mass (box (3/4) 1 0 1) = _
    rw [Shape.area (by norm_num) (by norm_num),Shape.area (by norm_num) (by norm_num)]
    norm_num
  have hc : cutoff ridges (1/4) sides := by
    refine ae_restrict_of_forall_mem Best.qmes (fun p hp => ?_)
    constructor
    · intro h1
      rcases lt_abs.mp h1 with h2|h2
      · exact Or.inr ⟨⟨by linarith,hp.1.2⟩,hp.2⟩
      · exact Or.inl ⟨⟨hp.1.1,by linarith⟩,hp.2⟩
    · rintro (hr|hr)
      · exact le_trans (by linarith [show p.1 ≤ 1/4 from hr.1.2]) (neg_le_abs (p.1-1/2))
      · exact le_trans (by linarith [show 3/4 < p.1 from hr.1.1]) (le_abs_self _)
  refine ⟨ha,hc,fun S hs => ?_⟩
  rw [(Best.chargeBound h _ ha).2.mpr hc]
  exact Best.chargeBound h _ hs

theorem hit {S U : Set Pt} (hc : cutoff ridges (1/4) S)
    (ho : IsOpen U) (hu : U ⊆ Q) (he : U.Nonempty) :
    ∃ p ∈ U, (1/4 < ridges p → p ∈ S) ∧ (p ∈ S → 1/4 ≤ ridges p) := by
  by_contra h
  have hn : volume.restrict Q U = 0 := by
    apply measure_mono_null _ (ae_iff.mp hc)
    exact fun p hp hg => h ⟨p,hp,hg⟩
  rw [Measure.restrict_apply ho.measurableSet,inter_eq_self_of_subset_left hu] at hn
  exact (ho.measure_pos volume he).ne' hn

theorem no_open_connected_maximum {S : Set Pt} (hs : fits (1/2) S)
    (ho : IsOpen S) (hp : IsPreconnected S) : flux ridges S < flux ridges sides := by
  obtain ⟨h1,h2⟩ := side_optimum.2.2 S hs
  refine lt_of_le_of_ne h1 (fun he => ?_)
  have hc := h2.mp he
  obtain ⟨u,hu,fu,_⟩ := hit hc
    (isOpen_Ioo.prod isOpen_Ioo : IsOpen (Ioo (0:ℝ) (1/4) ×ˢ Ioo (0:ℝ) 1))
    (fun p h => ⟨⟨h.1.1,h.1.2.le.trans (by norm_num)⟩,Ioo_subset_Ioc_self h.2⟩)
    ⟨(1/8,1/2),by norm_num⟩
  obtain ⟨v,hv,fv,_⟩ := hit hc
    (isOpen_Ioo.prod isOpen_Ioo : IsOpen (Ioo (3/4:ℝ) 1 ×ˢ Ioo (0:ℝ) 1))
    (fun p h => ⟨⟨lt_trans (by norm_num) h.1.1,h.1.2.le⟩,Ioo_subset_Ioc_self h.2⟩)
    ⟨(7/8,1/2),by norm_num⟩
  have hl : u.1 < 1/4 := hu.1.2
  have hr : 3/4 < v.1 := hv.1.1
  have hu' := fu (lt_of_lt_of_le (by linarith) (neg_le_abs (u.1-1/2)))
  have hv' := fv (lt_of_lt_of_le (by linarith) (le_abs_self (v.1-1/2)))
  obtain ⟨w,hw,heq⟩ := hp.intermediate_value hu' hv' continuous_fst.continuousOn
    (show (1/2:ℝ) ∈ Icc u.1 v.1 from ⟨by linarith,by linarith⟩)
  have hd : Continuous ridges := by unfold ridges; fun_prop
  obtain ⟨p,hp,_,hg⟩ := hit hc (ho.inter (isOpen_lt hd (continuous_const (y:=(1/4:ℝ)))))
    (fun p h => hs.2.1 h.1) ⟨w,hw,by simp [ridges,heq]⟩
  exact (not_lt.mpr (hg hp.1)) hp.2

end Flux
end
end

/-! ## Fixed area and exact cancellation -/

section
open Flux OMA.S_mo_281095 MeasureTheory
theorem OMA.solution : type_of% @OMA.S_mo_281095.main := by
  intro H hH a ha hb
  obtain ⟨c,E,hE⟩ := best hH ha hb
  obtain ⟨d,F,hF⟩ := best hH.neg ha hb
  refine ⟨⟨c,E,hE⟩,⟨d,F,hF⟩,between hH ha hb,?_⟩
  intro hz
  by_cases h : ∀ᵐ p ∂(volume.restrict Q), H p = 0
  · obtain ⟨s,r,hs,hb',hw⟩ := one_normalized ha hb
    obtain ⟨hp,hf,_⟩ := realize (by decide) hs hb' hw hH
    exact ⟨_,hp,hf,zero_ae hf.2.1 h⟩
  have he := strict_best hH hE ha hb hz h
  have h' : ¬ (∀ᵐ p ∂(volume.restrict Q), (-H) p = 0) := by simpa using h
  have hf := strict_best hH.neg hF ha hb (by rw [flux_neg,hz,neg_zero]) h'
  rw [flux_neg] at hf
  exact between hH ha hb F E hF.1 hE.1 0 (by linarith) he
end
