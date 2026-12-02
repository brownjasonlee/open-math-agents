import OMAStatements.S_mo_124640
import Mathlib

namespace OMA.S_mo_124640
noncomputable section
section



theorem act_mul {n k : ℕ} (p q : Equiv.Perm (Fin (n+2))) (x : Config n k) :
    act (p*q) x = act p (act q x) := by
  apply Subtype.ext
  simp only [act, Finset.map_map]
  rfl

theorem act_one {n k : ℕ} (x : Config n k) : act 1 x = x := by
  apply Subtype.ext
  exact Finset.map_refl

theorem reach {n k : ℕ} (x y : Config n k) (P : Config n k → Prop)
    (hp : P x) (hh : ∀ z, P z → ∀ i, P (step z i)) : P y := by
  classical
  obtain ⟨p,he⟩ := Equiv.Perm.exists_map_finset_eq x.1 y.1 (x.2.trans y.2.symm)
  have hm : p ∈ Submonoid.closure (Set.range fun i : Fin (n+1) => Equiv.swap i.castSucc i.succ) := by
    rw [Equiv.Perm.mclosure_swap_castSucc_succ]; trivial
  have actP : ∀ z, P z → P (act p z) := by
    clear he
    induction hm using Submonoid.closure_induction with
    | mem _ h =>
      obtain ⟨i,rfl⟩ := h
      exact fun z hz => hh z hz i
    | one => exact fun z hz => (by simpa only [act_one] using hz)
    | mul p q _ _ h1 h2 =>
      intro z hz
      rw [act_mul]
      exact h1 _ (h2 _ hz)
  exact (show act p x = y from Subtype.ext he) ▸ actP x hp

theorem step_twice {n k : ℕ} (x : Config n k) (i : Fin (n+1)) :
    step (step x i) i = x := by
  rw [step, step, ← act_mul]
  simp [act_one]
end

section
open Finset Matrix
variable {n k : ℕ}

theorem rows (y : Config n k) (f : Config n k → ℝ) (x : Config n k) :
    ((D y) *ᵥ f) x = degree n*f x - (if x=y then 0 else ∑ i, f (step x i)) := by
  classical
  simp only [Matrix.mulVec, dotProduct, D, Matrix.of_apply, sub_mul, Finset.sum_sub_distrib]
  congr 1
  · simp [ite_mul]
  · split_ifs with h
    · simp
    · simp only [Finset.sum_mul]
      rw [Finset.sum_comm]
      simp [ite_mul]

theorem maximum_principle (y : Config n k) (f : Config n k → ℝ) (hy : f y ≤ 0)
    (h : ∀ x, x ≠ y → degree n * f x ≤ ∑ i, f (step x i)) : ∀ x, f x ≤ 0 := by
  classical
  obtain ⟨a,_,ha⟩ := Finset.exists_max_image (univ : Finset (Config n k)) f ⟨y,mem_univ y⟩
  have maxf (z) := ha z (mem_univ z)
  by_contra! bad
  obtain ⟨z,hz⟩ := bad
  have pos : 0 < f a := hz.trans_le (maxf z)
  have eq : f y = f a := by
    apply reach a y (fun x => f x = f a) rfl
    intro x hx i
    have ne : x ≠ y := by rintro rfl; linarith
    have sum := h x ne
    have dif : ∑ j : Fin (n+1), (f a-f (step x j)) ≤ 0 := by
      rw [sum_sub_distrib]
      simp only [sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul, Nat.cast_add, Nat.cast_one]
      dsimp [degree] at sum
      rw [hx] at sum
      linarith
    have one := Finset.single_le_sum (f:=fun j : Fin (n+1) => f a - f (step x j))
      (fun j _ => sub_nonneg.mpr (maxf _)) (mem_univ i)
    exact le_antisymm (maxf _) (by linarith)
  linarith

theorem zero_kernel (y : Config n k) (f : Config n k → ℝ) (hf : D y *ᵥ f = 0) : f=0 := by
  have hz (x) := congrFun hf x
  simp only [rows,Pi.zero_apply] at hz
  have hy := hz y
  simp at hy
  have degpos : 0 < degree n := by dsimp [degree];positivity
  have eqy : f y=0 := hy.resolve_left degpos.ne'
  have he (x) (hx : x ≠ y) : degree n * f x = ∑ i, f (step x i) := by
    simpa [hx,sub_eq_zero] using hz x
  have lo := maximum_principle y f eqy.le (fun x hx => (he x hx).le)
  have hi := maximum_principle y (fun x => -f x) (by simp [eqy]) (fun x hx => by
    rw [mul_neg,Finset.sum_neg_distrib,he x hx])
  funext x
  exact le_antisymm (lo x) (neg_nonpos.mp (hi x))

theorem det_ne (y : Config n k) : (D y).det ≠ 0 := by
  apply isUnit_iff_ne_zero.mp
  apply (Matrix.isUnit_iff_isUnit_det _).mp
  apply Matrix.mulVec_injective_iff_isUnit.mp
  intro f g he
  have h := zero_kernel y (f-g) (by rw [Matrix.mulVec_sub,he,sub_self])
  exact sub_eq_zero.mp h

theorem solution_eq (y : Config n k) : D y *ᵥ value y = rhs y := by
  have e : value y = ((D y).det)⁻¹ • (Matrix.cramer (D y) (rhs y)) := by
    funext x; simp [value,div_eq_inv_mul]
  rw [e,Matrix.mulVec_smul,Matrix.mulVec_cramer,smul_smul,inv_mul_cancel₀ (det_ne y),one_smul]
end

section
open Finset Filter Matrix
open scoped Topology
variable {n k : ℕ}

def cost (y x : Config n k) : (t : ℕ) → (Fin t → Fin (n+1)) → ℕ
  | 0, _ => 0
  | t+1, word => if x=y then 0 else 1 + cost y (step x (word 0)) t (Fin.tail word)

def average (y x : Config n k) (t : ℕ) : ℝ :=
  (∑ word : Fin t → Fin (n+1), (cost y x t word : ℝ)) / degree n ^ t

def evolve (y : Config n k) (f : Config n k → ℝ) (x : Config n k) : ℝ :=
  if x=y then 0 else 1+(∑ i, f (step x i))/degree n

theorem value_fixed (y : Config n k) : evolve y (value y) = value y := by
  funext x
  have hh := congrFun (solution_eq y) x
  have hd : 0 < degree n := by dsimp [degree];positivity
  rw [rows] at hh
  by_cases hx : x=y
  · simp [hx,rhs] at hh
    simp [evolve,hx,hh.resolve_left hd.ne']
  · simp [hx,rhs] at hh
    simp [evolve,hx]
    field_simp
    linarith

theorem value_pos (y : Config n k) (x : Config n k) : 0 ≤ value y x := by
  have hd : 0 < degree n := by dsimp [degree];positivity
  have fixed (z) := congrFun (value_fixed y) z
  have hy : value y y=0 := by simpa [evolve] using (fixed y).symm
  apply neg_nonpos.mp
  apply maximum_principle y (fun z => -value y z) (by simp [hy]) _ x
  intro z hz
  have e := fixed z
  simp [evolve,hz] at e
  field_simp at e
  rw [mul_neg,Finset.sum_neg_distrib]
  nlinarith

theorem average_zero (y x : Config n k) : average y x 0 = 0 := by simp [average,cost]

theorem average_succ (y x : Config n k) (t : ℕ) :
    average y x (t+1) = evolve y (fun z => average y z t) x := by
  classical
  by_cases hx : x=y
  · simp [average,cost,evolve,hx]
  have hd : 0 < degree n := by dsimp [degree];positivity
  rw [average]
  rw [← (Fin.consEquiv (fun _ : Fin (t+1) => Fin (n+1))).sum_comp]
  have tail (i : Fin (n+1)) (u : Fin t → Fin (n+1)) :
      Fin.tail ((Fin.consEquiv (fun _ : Fin (t+1) => Fin (n+1))) (i,u)) = u := by
    change Fin.tail (Fin.cons (α := fun _ : Fin (t+1) => Fin (n+1)) i u) = u
    exact Fin.tail_cons _ _
  simp only [Fintype.sum_prod_type, cost, hx, if_false, tail, Fin.consEquiv_apply, Fin.cons_zero,
    Nat.cast_add,Nat.cast_one,Finset.sum_add_distrib,Finset.sum_const,
    Finset.card_univ,Fintype.card_prod,Fintype.card_fun,Fintype.card_fin,nsmul_eq_mul,mul_one,Nat.cast_pow,
    Nat.cast_mul,Nat.cast_add,Nat.cast_one]
  simp only [evolve,hx,if_false,average,← Finset.sum_div]
  dsimp [degree]
  field_simp
  ring

theorem evolve_mono (y : Config n k) {f g : Config n k → ℝ} (h : f ≤ g) :
    evolve y f ≤ evolve y g := by
  intro x
  by_cases hx : x=y
  · simp [evolve,hx]
  · dsimp [evolve];simp only [hx,if_false]
    gcongr
    exact h _

theorem mean_limit (y x : Config n k) :
    Tendsto (average y x) atTop (𝓝 (value y x)) := by
  let a (t : ℕ) (z : Config n k) := average y z t
  have mono : Monotone a := by
    apply monotone_nat_of_le_succ
    intro t
    induction t with
    | zero =>
      intro z
      rw [show a 0 z = 0 from average_zero y z]
      dsimp [a,average,degree]
      positivity
    | succ t ih =>
      intro z
      change average y z (t+1) ≤ average y z ((t+1)+1)
      rw [average_succ y z (t+1),average_succ y z t]
      exact evolve_mono y ih z
  have hb (t) : a t ≤ value y := by
    induction t with
    | zero =>
      intro z
      exact (average_zero y z).le.trans (value_pos y z)
    | succ t ih =>
      intro z
      change average y z (t+1) ≤ _
      rw [average_succ]
      exact (evolve_mono y ih z).trans_eq (congrFun (value_fixed y) z)
  let v (z : Config n k) := ⨆ t, a t z
  have ht (z) : Tendsto (fun t => a t z) atTop (𝓝 (v z)) :=
    tendsto_atTop_ciSup (fun i j h => mono h z) ⟨_,fun r ⟨t, ht⟩ => ht.ge.trans (hb t z)⟩
  have hf : ∀ z, evolve y v z = v z := by
    intro z
    have h1 := (ht z).comp (Filter.tendsto_add_atTop_nat 1)
    apply tendsto_nhds_unique _ h1
    change Tendsto (fun t => average y z (t+1)) atTop (𝓝 (evolve y v z))
    simp_rw [average_succ]
    by_cases hz : z=y
    · simp [evolve,hz]
    · simp only [evolve,hz,if_false]
      exact tendsto_const_nhds.add ((tendsto_finsetSum _ fun i _ => ht (step z i)).div_const _)
  have hd : 0 < degree n := by dsimp [degree];positivity
  have eq : D y *ᵥ v = rhs y := by
    funext z
    rw [rows]
    have e := hf z
    by_cases hz : z=y
    · simp [evolve,hz] at e
      simp [rhs,hz,← e]
    · simp [evolve,hz] at e
      simp [rhs,hz]
      field_simp at e
      linarith
  have hv := (Matrix.mulVec_injective_iff_isUnit.mpr
    ((Matrix.isUnit_iff_isUnit_det _).mpr (isUnit_iff_ne_zero.mpr (det_ne y)))) (eq.trans (solution_eq y).symm)
  exact hv ▸ ht x
end

section
open Set Filter MeasureTheory ProbabilityTheory
open scoped ENNReal Topology
variable {n k : ℕ}

def cut (y x : Config n k) (a : ℕ → Fin (n+1)) (t : ℕ) :=
  cost y x t fun i => a i.val

theorem cut_succ (y x : Config n k) (a : ℕ → Fin (n+1)) (t : ℕ) :
    cut y x a (t+1) = if x=y then 0 else 1+cut y (step x (a 0)) (fun j => a (j+1)) t := rfl

theorem cut_mono (y x : Config n k) (a : ℕ → Fin (n+1)) : Monotone (cut y x a) := by
  apply monotone_nat_of_le_succ
  intro t
  induction t generalizing x a with
  | zero => exact Nat.zero_le _
  | succ t ih =>
    rw [cut_succ y x a (t+1),cut_succ y x a t]
    split
    · exact le_rfl
    · exact Nat.add_le_add_left (ih _ _) 1

theorem cut_le_horizon (y x : Config n k) (a : ℕ → Fin (n+1)) (t : ℕ) : cut y x a t ≤ t := by
  induction t generalizing x a with
  | zero => rfl
  | succ t ih => rw [cut_succ];split <;> first | omega | have := ih (step x (a 0)) (fun j => a (j+1));omega

theorem cut_no_hit (y x : Config n k) (a : ℕ → Fin (n+1)) (t : ℕ)
    (h : ∀ j < t, position x a j ≠ y) : cut y x a t = t := by
  induction t generalizing x a with
  | zero => rfl
  | succ t ih =>
    have hx : x ≠ y := h 0 (by omega)
    rw [cut_succ,if_neg hx,ih (step x (a 0)) (fun j => a (j+1))
      (fun j hj => h (j+1) (by omega))]
    omega

theorem cut_le_hit (y x : Config n k) (a : ℕ → Fin (n+1)) (s t : ℕ)
    (h : position x a s = y) : cut y x a t ≤ s := by
  induction s generalizing x a t with
  | zero =>
    change x=y at h
    cases t with
    | zero => rfl
    | succ t => simp [cut_succ,h]
  | succ s ih =>
    cases t with
    | zero => exact Nat.zero_le _
    | succ t =>
      rw [cut_succ]
      split <;> first | omega | have := ih (step x (a 0)) (fun j => a (j+1)) t h;omega

theorem sup_cut (y x : Config n k) (a : ℕ → Fin (n+1)) :
    (⨆ t, (cut y x a t : ℝ≥0∞)) = firstHit y x a := by
  unfold firstHit
  split
  next h =>
    apply le_antisymm
    · exact iSup_le fun t => by exact_mod_cast cut_le_hit y x a (Nat.find h) t (Nat.find_spec h)
    · have e := cut_no_hit y x a (Nat.find h) (fun j hj => Nat.find_min h hj)
      have hl := le_iSup (fun t => (cut y x a t : ℝ≥0∞)) (Nat.find h)
      simpa only [e] using hl
  next h =>
    simp_rw [cut_no_hit y x a _ (fun j _ hj => h ⟨j,hj⟩)]
    exact ENNReal.iSup_natCast
end

section
open Set Filter MeasureTheory ProbabilityTheory
open scoped ENNReal Topology
variable {n k : ℕ} {Ω : Type*} [MeasurableSpace Ω]

def prefixWord (A : ℕ → Ω → Fin (n+1)) (t : ℕ) (ω : Ω) (i : Fin t) := A i.val ω

theorem word_meas (A : ℕ → Ω → Fin (n+1)) (hm : ∀ j, Measurable (A j)) (t : ℕ) :
    Measurable (prefixWord A t) := measurable_pi_lambda _ (fun i => hm i.val)

theorem word_mass (μ : Measure Ω) (A : ℕ → Ω → Fin (n+1))
    (hm : ∀ j, Measurable (A j)) (hi : iIndepFun A μ)
    (hl : ∀ j i, μ (A j ⁻¹' {i}) = ((n:ℝ≥0∞)+1)⁻¹) (t : ℕ) (u : Fin t → Fin (n+1)) :
    μ.map (prefixWord A t) {u} = (((n:ℝ≥0∞)+1)⁻¹)^t := by
  rw [Measure.map_apply (word_meas A hm t) (measurableSet_singleton _)]
  have e : prefixWord A t ⁻¹' {u} = ⋂ i ∈ (Finset.univ : Finset (Fin t)), A i.val ⁻¹' {u i} := by
    ext ω
    simp [prefixWord,funext_iff]
  rw [e,(iIndepFun.precomp (g:=fun i : Fin t => i.val) Fin.val_injective hi).measure_inter_preimage_eq_mul
    Finset.univ (sets:=fun i => {u i}) (fun _ _ => measurableSet_singleton _)]
  simp [hl]

theorem integral_cut (μ : Measure Ω) (A : ℕ → Ω → Fin (n+1))
    (hm : ∀ j, Measurable (A j)) (hi : iIndepFun A μ)
    (hl : ∀ j i, μ (A j ⁻¹' {i}) = ((n:ℝ≥0∞)+1)⁻¹) (y x : Config n k) (t : ℕ) :
    (∫⁻ ω, (cut y x (fun j => A j ω) t : ℝ≥0∞) ∂μ) = ENNReal.ofReal (average y x t) := by
  let f (u : Fin t → Fin (n+1)) : ℝ≥0∞ := cost y x t u
  change (∫⁻ ω, f (prefixWord A t ω) ∂μ) = _
  rw [← lintegral_map (measurable_of_finite f) (word_meas A hm t),lintegral_fintype]
  simp_rw [word_mass μ A hm hi hl]
  have hd : 0 < degree n := by dsimp [degree]; positivity
  rw [← Finset.sum_mul,average,ENNReal.ofReal_div_of_pos (pow_pos hd t),
    ENNReal.ofReal_sum_of_nonneg (fun _ _ => Nat.cast_nonneg _),ENNReal.ofReal_pow hd.le]
  simp [f,degree,div_eq_mul_inv,ENNReal.ofReal_add (Nat.cast_nonneg n) zero_le_one,← ENNReal.inv_pow]

theorem expected_hit (μ : Measure Ω) (A : ℕ → Ω → Fin (n+1))
    (hm : ∀ j, Measurable (A j)) (hi : iIndepFun A μ)
    (hl : ∀ j i, μ (A j ⁻¹' {i}) = ((n:ℝ≥0∞)+1)⁻¹) (y x : Config n k) :
    (∫⁻ ω, firstHit y x (fun j => A j ω) ∂μ) = ENNReal.ofReal (value y x) := by
  let f (t : ℕ) (ω : Ω) : ℝ≥0∞ := cut y x (fun j => A j ω) t
  have hm' (t) : Measurable (f t) :=
    (measurable_of_finite (fun u : Fin t → Fin (n+1) => (cost y x t u : ℝ≥0∞))).comp (word_meas A hm t)
  have mono : Monotone f := fun s t h ω => by dsimp [f]; exact_mod_cast cut_mono y x (fun j => A j ω) h
  simp_rw [← sup_cut]
  change (∫⁻ ω, ⨆ t, f t ω ∂μ) = _
  rw [lintegral_iSup hm' mono]
  apply tendsto_nhds_unique (tendsto_atTop_iSup (fun s t h => lintegral_mono (μ:=μ) (mono h))) 
  simp_rw [show ∀ t, (∫⁻ ω, f t ω ∂μ) = ENNReal.ofReal (average y x t) from integral_cut μ A hm hi hl y x]
  exact ENNReal.continuous_ofReal.continuousAt.tendsto.comp (mean_limit y x)
end

section
open Finset
variable {n k : ℕ}

theorem neighbor_bound (y z : Config n k) (i : Fin (n+1)) :
    value y z - value y (step z i) ≤ degree n * ((Fintype.card (Config n k):ℝ)-1) := by
  classical
  let q := value y (step z i)
  let p (w : Config n k) := max (value y w - q) 0
  let flow (w : Config n k) (j : Fin (n+1)) := if q < value y w then value y w - value y (step w j) else 0
  let r (w : Config n k) (j : Fin (n+1)) := flow w j - (p w - p (step w j))
  have nonneg (w j) : 0 ≤ r w j := by
    dsimp [r,flow,p]
    split_ifs <;> grind
  have chosen : value y z - q ≤ r (step z i) i := by
    dsimp [r,flow,p,q]
    simp [step_twice]
  have one : value y z - q ≤ ∑ w : Config n k, ∑ j : Fin (n+1), r w j :=
    chosen.trans ((single_le_sum (fun j _ => nonneg (step z i) j) (mem_univ i)).trans
      (single_le_sum (fun w _ => sum_nonneg (fun j _ => nonneg w j)) (mem_univ (step z i))))
  have cancel (j : Fin (n+1)) : ∑ w : Config n k, (p w - p (step w j)) = 0 := by
    have e := Fintype.sum_equiv (⟨fun w => step w j, fun w => step w j, fun w => step_twice w j, fun w => step_twice w j⟩ : Config n k ≃ Config n k)
      (fun w => p (step w j)) p (fun _ => rfl)
    rw [sum_sub_distrib,e,sub_self]
  have tot : ∑ w : Config n k, ∑ j : Fin (n+1), r w j = ∑ w : Config n k, ∑ j : Fin (n+1), flow w j := by
    let delta (w : Config n k) (j : Fin (n+1)) := p w - p (step w j)
    change (∑ w : Config n k, ∑ j, (flow w j - delta w j)) = _
    simp only [sum_sub_distrib]
    rw [sum_comm (f:=delta)]
    simp [delta,cancel]
  have hy : value y y = 0 := by simpa [evolve] using (congrFun (value_fixed y) y).symm
  have upper (w : Config n k) : ∑ j, flow w j ≤ if w=y then 0 else degree n := by
    by_cases h : q < value y w
    · have hw : w ≠ y := by rintro rfl; exact (not_lt_of_ge (value_pos w (step z i))) (hy ▸ h)
      have eq := congrFun (solution_eq y) w
      simp only [rows,hw,if_false,rhs] at eq
      simp only [flow,h,if_true,hw,if_false,sum_sub_distrib,sum_const,card_univ,Fintype.card_fin,
        nsmul_eq_mul,Nat.cast_add,Nat.cast_one]
      exact eq.le
    · simp only [flow,h,if_false,sum_const_zero]
      split <;> first | exact le_rfl | positivity
  rw [tot] at one
  apply one.trans
  calc
    _ ≤ ∑ w : Config n k, (if w=y then 0 else degree n) := sum_le_sum (fun w _ => upper w)
    _ = _ := by
      have h (w : Config n k) : (if w=y then 0 else degree n) = degree n - (if w=y then degree n else 0) := by split <;> simp_all
      simp_rw [h,sum_sub_distrib]
      simp
      ring

theorem route_bound (y x : Config n k) (route : List (Fin (n+1))) :
    value y x - value y (route.foldl step x) ≤ (route.length:ℝ) * (degree n * ((Fintype.card (Config n k):ℝ)-1)) := by
  induction route generalizing x with
  | nil => simp
  | cons i tail ih =>
    have h := neighbor_bound y x i
    have h' := ih (step x i)
    simp only [List.foldl_cons,List.length_cons,Nat.cast_add,Nat.cast_one,add_mul,one_mul]
    linarith
end

end
end OMA.S_mo_124640

open OMA.S_mo_124640 in
theorem OMA.solution : type_of% @OMA.S_mo_124640.main := by
  intro n k x y
  refine ⟨det_ne y, ?_, ?_, ?_⟩
  · intro Ω _ μ _ A hm hi hl
    exact expected_hit μ A hm hi hl y x
  · apply reach x y (fun w => ∃ r : List (Fin (n+1)), r.foldl step x = w) ⟨[],rfl⟩
    rintro w ⟨r,hr⟩ i
    exact ⟨r ++ [i], by simp [List.foldl_append,hr]⟩
  · intro route he
    have h := route_bound y x route
    have hy : value y y = 0 := by simpa [evolve] using (congrFun (value_fixed y) y).symm
    have card : Fintype.card (Config n k) = (n+2).choose k := by
      simp [Config,Fintype.card_finset_len]
    simpa only [he,hy,sub_zero,card] using h
