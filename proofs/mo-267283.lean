import OMAStatements.S_mo_267283
import Mathlib

/-! ## Velocities in a rotating frame and strict determinant sign -/

section
namespace Bench
open OMA.S_mo_267283 Real Set
noncomputable section


theorem turn {s a b : ℝ} {f g : ℝ → ℝ} (k : P)
    (ha : HasDerivAt f a s) (hb : HasDerivAt g b s) :
    deriv (fun u => k + rot u (f u,g u)) s = rot s (a - g s,b + f s) := by
  have hc := Real.hasDerivAt_cos s
  have hd := Real.hasDerivAt_sin s
  apply HasDerivAt.deriv
  apply (((((hc.mul ha).sub (hd.mul hb)).prodMk
    ((hd.mul ha).add (hc.mul hb))).const_add k)).congr_deriv
  ext <;> simp [rot] <;> ring

def v₁ (D : Params) (s : ℝ) : P :=
  (-2*D.a*sin s-cos s/2+1/2,2*D.a*cos s-sin s/2-1)
def v₂ (D : Params) (s : ℝ) : P := (2*D.b+1-s,-s^2/4+D.b*s+D.d+1/2)
def v₃ (D : Params) (s : ℝ) : P := (-1-D.c+π/2-s,1+D.c-s)

theorem d₁ (D : Params) (s : ℝ) : deriv (x₁ D) s = rot s (v₁ D s) := by
  have hc := Real.hasDerivAt_cos s
  have hs := Real.hasDerivAt_sin s
  refine (turn (1-D.a,1/4) (((hc.const_mul D.a).sub (hs.div_const 4)).sub_const 1)
    (((hc.div_const 4).add (hs.const_mul D.a)).sub_const (1/2))).trans ?_
  congr 1
  ext <;> simp [v₁] <;> ring

theorem d₂ (D : Params) (s : ℝ) : deriv (x₂ D) s = rot s (v₂ D s) := by
  have h := hasDerivAt_id' s
  refine (turn D.k (((((h.pow 2).neg).div_const 4).add (h.const_mul D.b)).add_const D.d)
    (((h.div_const 2).sub_const D.b).sub_const 1)).trans ?_
  congr 1
  ext <;> simp [v₂] <;> ring

theorem d₃ (D : Params) (s : ℝ) : deriv (x₃ D) s = rot s (v₃ D s) := by
  have h := hasDerivAt_id' s
  refine (turn D.l (h.const_sub D.c) (h.const_add (D.c-π/2))).trans ?_
  congr 1
  ext <;> simp [v₃] <;> ring

theorem turn_injective (s : ℝ) : Function.Injective (rot s) := by
  have hl (z : P) : rot (-s) (rot s z) = z := by
    ext <;> simp [rot]
    · linear_combination z.1 * Real.sin_sq_add_cos_sq s
    · linear_combination z.2 * Real.sin_sq_add_cos_sq s
  exact Function.LeftInverse.injective hl

theorem det_pos {p t : ℝ} (hp : 0 < p) (hp' : p < t) (ht : t < π/4) :
    0 < 2*cos p - (2+t-p)*sin p := by
  have hd : 0 < π/4-p := by linarith
  have h1 : 1/2 < 2/π := by rw [lt_div_iff₀ pi_pos]; linarith [pi_lt_four]
  have h2 := (mul_lt_mul_of_pos_right h1 hd).trans_le
    (Real.mul_le_sin hd.le (by linarith))
  have h3 : sin (π/4-p) = cos (π/4)*(cos p - sin p) := by
    rw [sin_sub,sin_pi_div_four,cos_pi_div_four]; ring
  have h4 : 0 < cos (π/4) := Real.cos_pos_of_mem_Ioo ⟨by linarith,by linarith⟩
  have h5 : 0 < cos p - sin p := pos_of_mul_pos_right (by rw [←h3]; linarith) h4.le
  have h6 := mul_le_of_le_one_left h5.le (cos_le_one (π/4))
  nlinarith [mul_le_of_le_one_right (sub_nonneg.mpr hp'.le) (sin_le_one p)]

end
end Bench
end

/-! ## Eliminating the eight unknowns from the two joins -/

section
namespace Bench
open OMA.S_mo_267283 Real Set
noncomputable section

def firstShift (a p : ℝ) : P :=
  (1-a,1/4) + rot p (-a*cos p+sin p/4+1/2,1/4)
def lastShift (b t : ℝ) : P := rot t (1/2,1+b-t/2)

def equations (p t : ℝ) (D : Params) :=
  -2*D.a*sin p-cos p/2+1/2 = 2*D.b+1-p ∧
  2*D.a*cos p-sin p/2-1 = -p^2/4+D.b*p+D.d+1/2 ∧
  2*D.b+1-t = -1-D.c+π/2-t ∧
  -t^2/4+D.b*t+D.d+1/2 = 1+D.c-t

theorem velocities {p t : ℝ} {D : Params} :
    deriv (x₁ D) p = deriv (x₂ D) p ∧ deriv (x₂ D) t = deriv (x₃ D) t ↔ equations p t D := by
  rw [d₁,d₂,d₂,d₃,(turn_injective p).eq_iff,(turn_injective t).eq_iff]
  simp only [v₁,v₂,v₃,equations,Prod.mk.injEq,and_assoc]

theorem positions {p t : ℝ} {D : Params} (he : equations p t D) :
    (x₁ D p = x₂ D p ∧ x₂ D t = x₃ D t) ↔
    D.k = firstShift D.a p ∧ D.l = D.k + lastShift D.b t := by
  rcases he with ⟨h₁,h₂,h₃,h₄⟩
  have u : x₁ D p - x₂ D p = firstShift D.a p - D.k := by
    ext <;> simp [x₁,x₂,firstShift,rot]
    · linear_combination cos p * h₂ + (sin p/2) * h₁
    · linear_combination sin p * h₂ - (cos p/2) * h₁
  have v : x₂ D t - x₃ D t = D.k + lastShift D.b t - D.l := by
    ext <;> simp [x₂,x₃,lastShift,rot]
    · linear_combination cos t * h₄ + sin t * h₃
    · linear_combination sin t * h₄ - cos t * h₃
  rw [← sub_eq_zero (a:=x₁ D p),← sub_eq_zero (a:=x₂ D t),u,v,
      sub_eq_zero,sub_eq_zero]
  exact and_congr eq_comm eq_comm

theorem normalize (p t : ℝ) (D : Params) :
    joins p t D ↔ equations p t D ∧ D.k = firstShift D.a p ∧
      D.l = D.k + lastShift D.b t := by
  constructor
  · rintro ⟨h1,h2,h3,h4⟩
    have he := velocities.mp ⟨h2,h4⟩
    exact ⟨he,(positions he).mp ⟨h1,h3⟩⟩
  · rintro ⟨he,h⟩
    obtain ⟨h1,h3⟩ := (positions he).mpr h
    obtain ⟨h2,h4⟩ := velocities.mpr he
    exact ⟨h1,h2,h3,h4⟩

def γ (p t : ℝ) := π/2-2-2*β p t
def coeff (p t : ℝ) := 2*α p t*cos p-sin p/2-3/2+p^2/4-β p t*p
def result (p t : ℝ) : Params :=
  ⟨α p t,β p t,γ p t,coeff p t,firstShift (α p t) p,firstShift (α p t) p + lastShift (β p t) t⟩

variable {p t : ℝ}

theorem constants (D : Params) (hp : 0 < p) (hp' : p < t) (ht : t < π/4) :
    equations p t D ↔ D.a = α p t ∧ D.b = β p t ∧ D.c = γ p t ∧ D.d = coeff p t := by
  have hd := (det_pos hp hp' ht).ne'
  constructor
  · rintro ⟨h₁,h₂,h₃,h₄⟩
    have ha : D.a = α p t := by
      apply (eq_div_iff hd).mpr
      linear_combination h₂ + h₃ + h₄ + ((2+t-p)/2)*h₁
    have hb : D.b = β p t := by
      unfold β
      rw [←ha]
      linarith
    refine ⟨ha,hb,?_,?_⟩
    · unfold γ
      rw [←hb]
      linarith
    · unfold coeff
      rw [←ha,←hb]
      linarith
  · rintro ⟨ha,hb,hc,hf⟩
    have he := (eq_div_iff hd).mp (show α p t =
      (π/2-t+(t^2-p^2)/4-(2+t-p)*(p/2-(1+cos p)/4)+sin p/2) /
        (2*cos p-(2+t-p)*sin p) by rfl)
    unfold equations
    rw [ha,hb,hc,hf]
    unfold γ coeff β
    refine ⟨by ring,by ring,by ring,?_⟩
    linear_combination he

theorem unique_params (hp : 0 < p) (hp' : p < t) (ht : t < π/4) (D : Params) :
    joins p t D ↔ D = result p t := by
  rw [normalize,constants D hp hp' ht]
  constructor
  · rcases D with ⟨a,b,c,d,k,l⟩
    simp only [result]
    rintro ⟨⟨rfl,rfl,rfl,rfl⟩,rfl,rfl⟩
    rfl
  · rintro rfl
    exact ⟨⟨rfl,rfl,rfl,rfl⟩,rfl,rfl⟩

theorem length_rule (p t : ℝ) : span p t = 2 - 2 * axis (result p t) := by
  simp only [span,axis,x₃,result,rot,firstShift,lastShift,Prod.fst_add,
    Real.cos_pi_div_four,Real.sin_pi_div_four]
  ring
end
end Bench
end

/-! ## The full hallway intersection and its vertical slices -/

section
namespace Bench
open OMA.S_mo_267283 Real Set MeasureTheory
noncomputable section

namespace Geometry

theorem closedHall : IsClosed {z : P | hall z} := by
  change IsClosed ({z : P | z.1 ≤ 1} ∩ ({z : P | z.2 ≤ 1} ∩
    ({z : P | 0 ≤ z.1} ∪ {z : P | 0 ≤ z.2})))
  exact (isClosed_le continuous_fst continuous_const).inter
    ((isClosed_le continuous_snd continuous_const).inter
      ((isClosed_le continuous_const continuous_fst).union
       (isClosed_le continuous_const continuous_snd)))

theorem closedHalf (p t : ℝ) (D : Params) :
    IsClosed {z : P | halfHall p t D z} := by
  have h : {z : P | halfHall p t D z} =
      {z : P | z.1 ≤ 1} ∩ (Prod.snd ⁻¹' Icc (0:ℝ) 1 ∩
        ⋂ s ∈ Icc 0 (π/4), (fun z : P => rot (-s) (z - path p t D s)) ⁻¹'
          {z : P | hall z}) := by
    ext z
    simp [halfHall]
  rw [h]
  refine (isClosed_le continuous_fst continuous_const).inter
    ((isClosed_Icc.preimage continuous_snd).inter (isClosed_biInter fun s _ =>
      closedHall.preimage ?_))
  unfold rot
  fun_prop

theorem closedSofa (p t : ℝ) (D : Params) : IsClosed (sofa p t D) := by
  change IsClosed ({z : P | halfHall p t D z} ∩
    reflect (axis D) ⁻¹' {z : P | halfHall p t D z})
  exact (closedHalf p t D).inter ((closedHalf p t D).preimage (by unfold reflect; fun_prop))

theorem area (S : Set P) (hS : IsCompact S) {l r : ℝ}
    (hs : ∀ z ∈ S, z.1 ∈ Icc l r) :
    (∫ x in Icc l r, height S x) = volume.real S := by
  have h0 : ∀ x ∉ Icc l r, height S x = 0 := by
    intro x hx
    have hxy : ∀ y : ℝ, (x,y) ∉ S := fun y h => hx (hs _ h)
    simp [height, hxy]
  rw [setIntegral_eq_integral_of_forall_compl_eq_zero h0]
  have hint : Integrable (S.indicator (fun _ => (1:ℝ))) (volume.prod volume) :=
    (integrable_indicator_iff hS.measurableSet).mpr
      (integrableOn_const hS.measure_lt_top.ne)
  unfold height
  rw [← integral_prod _ hint, ← Measure.volume_eq_prod, integral_indicator hS.measurableSet,
    setIntegral_const, smul_eq_mul, mul_one]

end Geometry

theorem geo (p t : ℝ) (D : Params) (hs : span p t = 2 - 2 * axis D)
    (hc : (1,0) ∈ sofa p t D) (hi : (interior (sofa p t D)).Nonempty) :
    0 < span p t ∧
    IsLeast (Prod.fst '' sofa p t D) (1 - span p t) ∧
    IsGreatest (Prod.fst '' sofa p t D) 1 ∧
    right (sofa p t D) - left (sofa p t D) = span p t ∧
    meanHeight (sofa p t D) = volume.real (sofa p t D) / span p t := by
  have hb : ∀ z ∈ sofa p t D, z.1 ∈ Icc (1 - span p t) 1 := by
    intro z hz
    have hl : 2*axis D - z.1 ≤ 1 := hz.2.1
    exact ⟨by linarith, hz.1.1⟩
  have he : (1 - span p t, 0) ∈ sofa p t D := by
    have e : (1 - span p t, (0:ℝ)) = reflect (axis D) (1,0) := by
      ext <;> simp [reflect, hs]
      ring
    rw [e]
    exact ⟨hc.2, by simpa [reflect] using hc.1⟩
  have hl : IsLeast (Prod.fst '' sofa p t D) (1 - span p t) := by
    refine ⟨⟨_, he, rfl⟩, ?_⟩
    rintro _ ⟨z,hz,rfl⟩
    exact (hb z hz).1
  have hr : IsGreatest (Prod.fst '' sofa p t D) 1 := by
    refine ⟨⟨_, hc, rfl⟩, ?_⟩
    rintro _ ⟨z,hz,rfl⟩
    exact (hb z hz).2
  have hspan : right (sofa p t D) - left (sofa p t D) = span p t := by
    rw [right, left, hr.csSup_eq, hl.csInf_eq]
    ring
  refine ⟨?_, hl, hr, hspan, ?_⟩
  · obtain ⟨z, hz⟩ := hi
    obtain ⟨r, hr₀, hball⟩ := Metric.mem_nhds_iff.mp (mem_interior_iff_mem_nhds.mp hz)
    have hnear : (z.1 + r/2,z.2) ∈ Metric.ball z r := by
      rw [Metric.mem_ball, Prod.dist_eq]
      simp only [Real.dist_eq, add_sub_cancel_left, sub_self, abs_zero, max_lt_iff, abs_lt]
      exact ⟨⟨by linarith, by linarith⟩, hr₀⟩
    have hupper : z.1 + r/2 ≤ 1 := (hb _ (hball hnear)).2
    linarith [(hb z (interior_subset hz)).1]
  · have hcomp : IsCompact (sofa p t D) := by
      have hbox : IsCompact (Icc (1 - span p t) 1 ×ˢ Icc (0:ℝ) 1) :=
        isCompact_Icc.prod isCompact_Icc
      exact hbox.of_isClosed_subset (Geometry.closedSofa p t D)
        (fun z hz => ⟨hb z hz, hz.1.2.1⟩)
    rw [meanHeight, hspan, left, right, hl.csInf_eq, hr.csSup_eq, Geometry.area _ hcomp hb]

end
end Bench
end

/-! ## The two dimensions -/

section
open OMA.S_mo_267283 Bench
theorem OMA.solution : type_of% @OMA.S_mo_267283.main := by
  intro p t hp hpt ht
  have he := unique_params hp hpt ht
  refine ⟨⟨result p t,(he _).mpr rfl,fun D hj => (he D).mp hj⟩,?_⟩
  intro D hj
  rw [(he D).mp hj]
  exact geo p t (result p t) (length_rule p t)
end
