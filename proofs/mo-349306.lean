import OMAStatements.S_mo_349306
import Mathlib

namespace SuperArea
open OMA.S_mo_349306 Real ProbabilityTheory Set MeasureTheory
def I := Ioo (0 : ℝ) 1
noncomputable def density (u v x : ℝ) := x^u*(1-x)^v
noncomputable def weight (e : Powers) (s t : ℝ) := density (e 0) (e 1) s * density (e 2) (e 3) t
theorem beta_moment (u v : ℝ) (hu : -1<u) (hv : -1<v) :
    ∫ x in I, density u v x = beta (u+1) (v+1) := by
  let a := u+1
  let b := v+1
  have ha : 0<a := by dsimp [a]; linarith
  have hb : 0<b := by dsimp [b]; linarith
  have conv := Complex.betaIntegral_convergent (u:=(a:ℂ)) (v:=(b:ℂ)) (by simpa) (by simpa)
  rw [intervalIntegrable_iff_integrableOn_Ioc_of_le (by norm_num)] at conv
  rw [beta_eq_betaIntegralReal a b ha hb,Complex.betaIntegral,intervalIntegral.integral_of_le (by norm_num),
    ←RCLike.re_to_complex,←integral_re conv,integral_Ioc_eq_integral_Ioo]
  apply setIntegral_congr_fun measurableSet_Ioo
  intro x hx
  have au : (a:ℂ)-1=(u:ℂ) := by dsimp [a]; push_cast; ring
  have bv : (b:ℂ)-1=(v:ℂ) := by dsimp [b]; push_cast; ring
  change x^u*(1-x)^v = ( (x:ℂ)^((a:ℂ)-1) * (1-(x:ℂ))^((b:ℂ)-1) ).re
  rw [au,bv,show (1:ℂ)-(x:ℂ)=((1-x:ℝ):ℂ) by push_cast; rfl,
    ←Complex.ofReal_cpow hx.1.le,←Complex.ofReal_cpow (by linarith [hx.2] : 0≤1-x)]
  norm_cast

theorem density_integrable (u v : ℝ) (hu : -1<u) (hv : -1<v) :
    IntegrableOn (density u v) I := by
  by_contra h
  have z := integral_undef h
  have hm := beta_moment u v hu hv
  have pos := beta_pos (α:=u+1) (β:=v+1) (by linarith) (by linarith)
  linarith

theorem weight_int (p : Surface) (e : Powers) (he : ∀ i, -1<e i) :
    (∫ s in I, ∫ t in I, weight e s t)=moment p 0 e := by
  simp_rw [weight,integral_const_mul,beta_moment _ _ (he 2) (he 3)]
  rw [integral_mul_const,beta_moment _ _ (he 0) (he 1)]
  rfl
end SuperArea

namespace SuperArea
open OMA.S_mo_349306 Real Set MeasureTheory Finset
noncomputable def boxMeasure := ((volume : Measure ℝ).restrict I).prod ((volume : Measure ℝ).restrict I)
def inside (z : ℝ × ℝ) := z.1 ∈ I ∧ z.2 ∈ I
theorem inside_ae : ∀ᵐ z ∂boxMeasure, inside z := by
  change ∀ᵐ z ∂((volume.restrict I).prod (volume.restrict I)), z ∈ I ×ˢ I
  rw [Measure.prod_restrict]
  exact ae_restrict_mem (measurableSet_Ioo.prod measurableSet_Ioo)

noncomputable def w (e : Powers) (z : ℝ × ℝ) := weight e z.1 z.2
theorem w_pos (e : Powers) (z : ℝ × ℝ) (hz : inside z) : 0 < w e z := by
  have ⟨⟨h1,h2⟩,⟨h3,h4⟩⟩ := hz
  dsimp [w,weight,density]
  exact mul_pos (mul_pos (rpow_pos_of_pos h1 _) (rpow_pos_of_pos (by linarith) _))
    (mul_pos (rpow_pos_of_pos h3 _) (rpow_pos_of_pos (by linarith) _))

theorem w_integrable (e : Powers) (he : ∀ i, -1<e i) : Integrable (w e) boxMeasure :=
  (density_integrable _ _ (he 0) (he 1)).mul_prod (density_integrable _ _ (he 2) (he 3))

theorem w_mom (p : Surface) (e : Powers) (he : ∀ i, -1<e i) :
    ∫ z, w e z ∂boxMeasure = moment p 0 e := by
  rw [boxMeasure,integral_prod _ (w_integrable e he)]
  exact weight_int p e he

theorem w_add (e f : Powers) (z : ℝ × ℝ) (hz : inside z) :
    w (e+f) z=w e z*w f z := by
  have ⟨⟨h1,h2⟩,⟨h3,h4⟩⟩ := hz
  dsimp [w,weight,density]
  rw [rpow_add h1,rpow_add (sub_pos.mpr h2),rpow_add h3,rpow_add (sub_pos.mpr h4)]; ring

theorem base_valid (p : Surface) (hp : p.Positive) (j : Fin 4) : -1<base p j := by
  rcases hp with ⟨ha,hb,hc,hα,hβ,hγ⟩
  fin_cases j <;> simp [base,exponents] <;> (repeat' constructor) <;> linarith

theorem base_le (p : Surface) (i : Fin 3) (j : Fin 4) : base p j≤exponents p i j := by
  fin_cases i <;> simp [base]
theorem shift_nn (p : Surface) (i : Fin 3) (j : Fin 4) : 0 ≤ shift p i j := by
  dsimp [shift]; linarith [base_le p i j]
theorem w_le (e : Powers) (he : ∀ j, 0≤e j) (z : ℝ × ℝ) (hz : inside z) : w e z≤1 := by
  have ⟨⟨h1,h2⟩,⟨h3,h4⟩⟩ := hz
  have a := rpow_le_one h1.le h2.le (he 0)
  have b := rpow_le_one (sub_nonneg.mpr h2.le) (by linarith : 1-z.1≤1) (he 1)
  have c := rpow_le_one h3.le h4.le (he 2)
  have d := rpow_le_one (sub_nonneg.mpr h4.le) (by linarith : 1-z.2≤1) (he 3)
  dsimp [w,weight,density]
  apply mul_le_one₀ _ (by positivity) (mul_le_one₀ c (rpow_nonneg (by linarith) _) d)
  exact mul_le_one₀ a (rpow_nonneg (by linarith) _) b

theorem scale_pos (p : Surface) (hp : p.Positive) : 0<scaleSq p := by
  rcases hp with ⟨ha,hb,hc,hα,hβ,hγ⟩
  simp only [scaleSq,Fin.sum_univ_three]; dsimp [factors]; positivity

noncomputable def normalized (p : Surface) (z : ℝ × ℝ) :=
  ∑ i, (factors p i)^2/scaleSq p*w (shift p i) z

theorem normalized_unit (p : Surface) (hp : p.Positive) (z : ℝ × ℝ) (hz : inside z) :
    normalized p z ∈ Set.Icc 0 1 := by
  have hpos := scale_pos p hp
  have hn (i : Fin 3) : 0≤(factors p i)^2/scaleSq p := div_nonneg (sq_nonneg _) hpos.le
  constructor
  · exact sum_nonneg (fun i _ => mul_nonneg (hn i) (w_pos _ z hz).le)
  · calc
      _ ≤ ∑ i, (factors p i)^2/scaleSq p := by
        exact sum_le_sum (fun i _ => mul_le_of_le_one_right (hn i) (w_le _ (shift_nn p i) z hz))
      _ = 1 := by rw [←sum_div]; exact div_self hpos.ne'
end SuperArea

namespace SuperArea
open OMA.S_mo_349306 Real Set MeasureTheory Finset
theorem rstep {x : ℝ} (hx : 0<x) (a : ℝ) : x^a = x^(a-1)*x := by
  conv_lhs => rw [show a=a-1+1 by ring,rpow_add hx,rpow_one]

theorem derivs (p : Surface) (s t : ℝ) (hz : inside (s,t)) :
    (fun i => deriv (fun x => chart p x t i) s) =
      ![p.a*(p.α*s^(p.α-1)),-p.b*(p.β*(1-s)^(p.β-1))*t^p.β,-p.c*(p.γ*(1-s)^(p.γ-1))*(1-t)^p.γ] ∧
    (fun i => deriv (fun x => chart p s x i) t) =
      ![0,p.b*(1-s)^p.β*(p.β*t^(p.β-1)),-(p.c*(1-s)^p.γ)*(p.γ*(1-t)^(p.γ-1))] := by
  obtain ⟨⟨hs,hs'⟩,⟨ht,ht'⟩⟩ := hz
  change 0<s at hs; change s<1 at hs'; change 0<t at ht; change t<1 at ht'
  have power (x a : ℝ) (hx : 0<x) := Real.hasDerivAt_rpow_const (x:=x) (p:=a) (Or.inl hx.ne')
  have negpower (x a : ℝ) (hx : x<1) :
      HasDerivAt (fun u : ℝ => (1-u)^a) (-(a*(1-x)^(a-1))) x := by
    have e := (((hasDerivAt_const x (1:ℝ)).sub (hasDerivAt_id x)).rpow_const
      (p:=a) (Or.inl (show 1-x≠0 by linarith)))
    convert e using 1 <;> simp <;> ring
  constructor <;> funext i <;> fin_cases i <;>
    simp [chart,(power s p.α hs).deriv,(power t p.β ht).deriv,
      (negpower s p.β hs').deriv,(negpower s p.γ hs').deriv,(negpower t p.γ ht').deriv] <;> ring

theorem cross_density (p : Surface) (z : ℝ × ℝ) (hz : inside z) :
    areaDensity p z.1 z.2 = sqrt (∑ i, (factors p i*w (exponents p i) z)^2) := by
  obtain ⟨s,t⟩ := z
  obtain ⟨du,dv⟩ := derivs p s t hz
  obtain ⟨⟨hs,hs'⟩,⟨ht,ht'⟩⟩ := hz
  change 0<s at hs; change s<1 at hs'; change 0<t at ht; change t<1 at ht'
  dsimp only [areaDensity,Prod.fst,Prod.snd]
  rw [congrFun du 0,congrFun du 1,congrFun du 2,congrFun dv 0,congrFun dv 1,congrFun dv 2]
  congr 1
  simp [Fin.sum_univ_three,factors,exponents,w,weight,density]
  have hb := rstep (sub_pos.mpr hs') p.β
  have hg := rstep (sub_pos.mpr hs') p.γ
  have htβ := rstep ht p.β
  have htγ := rstep (sub_pos.mpr ht') p.γ
  rw [show p.β+p.γ-1=(p.β-1)+p.γ by ring,rpow_add (sub_pos.mpr hs'),hb,hg,htβ,htγ]
  ring

theorem norm_density (p : Surface) (hp : p.Positive) (z : ℝ × ℝ) (hz : inside z) :
    areaDensity p z.1 z.2 = sqrt (scaleSq p)*w (base p) z*sqrt (normalized p z) := by
  rw [cross_density p z hz]
  have hpos := scale_pos p hp
  have hbase := w_pos (base p) z hz
  have hunit := normalized_unit p hp z hz
  have one (i : Fin 3) : w (base p) z^2*w (shift p i) z=w (exponents p i) z^2 := by
    rw [sq,sq,←w_add _ _ _ hz,←w_add _ _ _ hz,←w_add _ _ _ hz]
    congr 1
    funext j; dsimp [shift]; ring
  apply (sq_eq_sq₀ (sqrt_nonneg _) (mul_nonneg (mul_nonneg (sqrt_nonneg _) hbase.le) (sqrt_nonneg _))).mp
  rw [sq_sqrt (sum_nonneg (fun i _ => sq_nonneg _)),mul_pow,mul_pow,sq_sqrt hpos.le,sq_sqrt hunit.1]
  unfold normalized
  rw [mul_sum]
  apply sum_congr rfl
  intro i _
  rw [mul_pow,←one]
  field_simp
end SuperArea

namespace SuperArea
open OMA.S_mo_349306 Real Set MeasureTheory Finset Polynomial
theorem w_meas (e : Powers) : Measurable (w e) := by
  unfold w weight density; fun_prop
theorem normal_meas (p : Surface) : Measurable (normalized p) := by
  unfold normalized w weight density; fun_prop

theorem moment_integrable (p : Surface) (hp : p.Positive) (e : Powers) (he : ∀ j,-1<e j) (n : ℕ) :
    Integrable (fun z => w e z*(normalized p z)^n) boxMeasure := by
  apply (w_integrable e he).mono' ((w_meas e).mul ((normal_meas p).pow_const n)).aestronglyMeasurable
  filter_upwards [inside_ae] with z hz
  have u := normalized_unit p hp z hz
  have h := w_pos e z hz
  change ‖w e z*(normalized p z)^n‖≤w e z
  rw [Real.norm_eq_abs,abs_of_nonneg (mul_nonneg h.le (pow_nonneg u.1 n))]
  exact mul_le_of_le_one_right h.le (pow_le_one₀ u.1 u.2)

theorem moments_exact (p : Surface) (hp : p.Positive) (n : ℕ) (e : Powers) (he : ∀ j,-1<e j) :
    (∫ z, w e z*(normalized p z)^n ∂boxMeasure) = moment p n e := by
  induction n generalizing e with
  | zero => simpa using w_mom p e he
  | succ n ih =>
    let k := fun i => (factors p i)^2/scaleSq p
    have fact (i : Fin 3) (j : Fin 4) : -1 < (e+shift p i) j := by
      change -1<e j+shift p i j; linarith [he j,shift_nn p i j]
    have h (i : Fin 3) := (moment_integrable p hp (e+shift p i) (fact i) n).const_mul (k i)
    calc
      _ = ∫ z, ∑ i, k i*(w (e+shift p i) z*normalized p z^n) ∂boxMeasure := by
        apply integral_congr_ae
        filter_upwards [inside_ae] with z hz
        simp_rw [w_add _ _ _ hz]
        rw [pow_succ,show normalized p z = ∑ i, k i*w (shift p i) z from rfl]
        rw [←mul_assoc, mul_sum]
        apply sum_congr rfl; intro i _; ring
      _ = _ := by
        rw [integral_finsetSum _ (fun i _ => h i)]
        simp_rw [integral_const_mul,ih _ (fact _)]
        rfl

theorem poly_int (p : Surface) (hp : p.Positive) (Q : ℝ[X]) :
    (∫ z, w (base p) z*Q.eval (normalized p z) ∂boxMeasure) =
      Q.sum (fun k c => c*moment p k (base p)) := by
  have he := base_valid p hp
  simp_rw [Polynomial.eval_eq_sum,Polynomial.sum,Finset.mul_sum]
  have hh (k : ℕ) : Integrable (fun z => w (base p) z*(Q.coeff k*normalized p z^k)) boxMeasure := by
    simpa only [mul_left_comm] using (moment_integrable p hp (base p) he k).const_mul (Q.coeff k)
  rw [integral_finsetSum _ (fun k _ => hh k)]
  apply sum_congr rfl
  intro k _
  simp_rw [mul_left_comm (w (base p) _) (Q.coeff k),integral_const_mul,moments_exact p hp k _ he]
end SuperArea

namespace SuperArea
open OMA.S_mo_349306 Real Set
theorem chart_covers (p : Surface) (hp : p.Positive) (x : Fin 3 → ℝ) :
    (∃ s ∈ I, ∃ t ∈ I, chart p s t=x) ↔ (∀ i, 0<x i) ∧
      (x 0/p.a)^(1/p.α)+(x 1/p.b)^(1/p.β)+(x 2/p.c)^(1/p.γ)=1 := by
  obtain ⟨ha,hb,hc,hα,hβ,hγ⟩ := hp
  have invert (u a : ℝ) (hu : 0<u) (h : 0<a) : (u^a)^(1/a)=u := by
    rw [←rpow_mul hu.le,mul_one_div_cancel h.ne',rpow_one]
  have inv' (u a : ℝ) (hu : 0<u) (h : 0<a) : (u^(1/a))^a=u := by
    rw [←rpow_mul hu.le,one_div_mul_cancel h.ne',rpow_one]
  constructor
  · rintro ⟨s,⟨hs,hs'⟩,t,⟨ht,ht'⟩,rfl⟩
    have Hs : 0<1-s := sub_pos.mpr hs'
    have Ht : 0<1-t := sub_pos.mpr ht'
    constructor
    · intro i; fin_cases i <;> dsimp [chart] <;> positivity
    · simp [chart,mul_assoc,ha.ne',hb.ne',hc.ne',
        ←mul_rpow Hs.le ht.le,←mul_rpow Hs.le Ht.le]
      rw [←one_div,←one_div,←one_div,invert _ _ hs hα,invert _ _ (mul_pos Hs ht) hβ,
        invert _ _ (mul_pos Hs Ht) hγ]
      ring
  · rintro ⟨hx,eq⟩
    let s := (x 0/p.a)^(1/p.α)
    let v := (x 1/p.b)^(1/p.β)
    let w := (x 2/p.c)^(1/p.γ)
    have hs : 0<s := rpow_pos_of_pos (div_pos (hx 0) ha) _
    have hv : 0<v := rpow_pos_of_pos (div_pos (hx 1) hb) _
    have hw : 0<w := rpow_pos_of_pos (div_pos (hx 2) hc) _
    change s+v+w=1 at eq
    have h : 0<1-s := by linarith
    let t := v/(1-s)
    have ht : 0<t := div_pos hv h
    have ht' : t<1 := (div_lt_one h).mpr (by linarith)
    have vEq : (1-s)*t=v := by dsimp [t]; field_simp
    have wEq : (1-s)*(1-t)=w := by linarith [vEq]
    refine ⟨s,⟨hs,by linarith⟩,t,⟨ht,ht'⟩,?_⟩
    funext i; fin_cases i <;> dsimp [chart]
    · rw [show s^p.α=x 0/p.a from inv' _ _ (div_pos (hx 0) ha) hα]; field_simp
    · rw [mul_assoc,←mul_rpow h.le ht.le,vEq,show v^p.β=x 1/p.b from inv' _ _ (div_pos (hx 1) hb) hβ]; field_simp
    · rw [mul_assoc,←mul_rpow h.le (sub_nonneg.mpr ht'.le),wEq,show w^p.γ=x 2/p.c from inv' _ _ (div_pos (hx 2) hc) hγ]; field_simp
end SuperArea

namespace SuperArea
open OMA.S_mo_349306 Real Set MeasureTheory Finset Polynomial Filter
open scoped Topology
noncomputable def rootMap : C(unitInterval,ℝ) := ⟨fun x => sqrt x, by fun_prop⟩

theorem approx_eq (n : ℕ) (x : unitInterval) :
    (approxPoly n).eval (x:ℝ) = bernsteinApproximation n rootMap x := by
  rw [approxPoly,bernsteinApproximation.apply]
  simp only [eval_finsetSum,eval_mul,eval_C]
  apply sum_congr rfl
  intro k _
  change sqrt ((k:ℝ)/n)*(bernsteinPolynomial ℝ n k).eval (x:ℝ) = bernstein n k x*sqrt ((k:ℝ)/n)
  exact mul_comm _ _

theorem approx_unit (n : ℕ) (x : unitInterval) : (approxPoly n).eval (x:ℝ) ∈ Set.Icc 0 1 := by
  rw [approx_eq,bernsteinApproximation.apply]
  have bound (k : Fin (n+1)) : rootMap (bernstein.z k)≤1 := by
    change sqrt ((bernstein.z k):ℝ) ≤ 1
    exact sqrt_le_one.mpr (bernstein.z k).property.2
  constructor
  · apply sum_nonneg; intro k _; exact mul_nonneg bernstein_nonneg (sqrt_nonneg _)
  · calc
      _ ≤ ∑ k : Fin (n+1), bernstein n k x := Finset.sum_le_sum (fun k _ =>
        mul_le_of_le_one_right bernstein_nonneg (bound k))
      _ = 1 := bernstein.probability n x

theorem approx_limit (x : unitInterval) :
    Tendsto (fun n => (approxPoly n).eval (x:ℝ)) atTop (𝓝 (sqrt (x:ℝ))) := by
  simp only [approx_eq]
  have h := (continuous_eval_const (F:=C(unitInterval,ℝ)) x).tendsto rootMap
  exact h.comp (bernsteinApproximation_uniform rootMap)

theorem result (p : Surface) (hp : p.Positive) : Tendsto (gammaArea p) atTop (𝓝 (area p)) := by
  let B := w (base p)
  let r := normalized p
  let H := fun n z => B z*(approxPoly n).eval (r z)
  let G := fun z => B z*sqrt (r z)
  have hB := w_integrable (base p) (base_valid p hp)
  have hmB := w_meas (base p)
  have hmr := normal_meas p
  have hm (n : ℕ) : AEStronglyMeasurable (H n) boxMeasure :=
    (hmB.mul ((approxPoly n).continuous.measurable.comp hmr)).aestronglyMeasurable
  have bound (n : ℕ) : ∀ᵐ z ∂boxMeasure, ‖H n z‖≤B z := by
    filter_upwards [inside_ae] with z hz
    have hu := approx_unit n ⟨r z,normalized_unit p hp z hz⟩
    have h0 := (w_pos (base p) z hz).le
    change |B z*(approxPoly n).eval (r z)|≤B z
    rw [abs_of_nonneg (mul_nonneg h0 hu.1)]
    exact mul_le_of_le_one_right h0 hu.2
  have lim : ∀ᵐ z ∂boxMeasure, Tendsto (fun n => H n z) atTop (𝓝 (G z)) := by
    filter_upwards [inside_ae] with z hz
    exact tendsto_const_nhds.mul (approx_limit ⟨r z,normalized_unit p hp z hz⟩)
  have dct := tendsto_integral_of_dominated_convergence B hm hB bound lim
  have hG : Integrable G boxMeasure := by
    apply hB.mono' (hmB.mul (continuous_sqrt.measurable.comp hmr)).aestronglyMeasurable
    filter_upwards [inside_ae] with z hz
    change |B z*sqrt (r z)|≤B z
    rw [abs_of_nonneg (mul_nonneg (w_pos _ z hz).le (sqrt_nonneg _))]
    exact mul_le_of_le_one_right (w_pos _ z hz).le (sqrt_le_one.mpr (normalized_unit p hp z hz).2)
  have den (z : ℝ × ℝ) (hz : inside z) : areaDensity p z.1 z.2 = sqrt (scaleSq p)*G z := by
    rw [norm_density p hp z hz]; dsimp [G,B,r]; ring
  have areaEq : area p = 8*sqrt (scaleSq p)* ∫ z, G z ∂boxMeasure := by
    have integr := hG.const_mul (sqrt (scaleSq p))
    have dae : (fun z : ℝ×ℝ => areaDensity p z.1 z.2) =ᵐ[boxMeasure] (fun z => sqrt (scaleSq p)*G z) :=
      inside_ae.mono (fun z hz => den z hz)
    have di := integr.congr dae.symm
    have fub : (∫ s in I, ∫ t in I, areaDensity p s t) =
        ∫ z, areaDensity p z.1 z.2 ∂boxMeasure := (integral_prod _ di).symm
    change 8*(∫ s in I, ∫ t in I, areaDensity p s t) = _
    rw [fub,integral_congr_ae dae,integral_const_mul]
    ring
  rw [areaEq]
  have h := dct.const_mul (8*sqrt (scaleSq p))
  unfold gammaArea
  simpa only [H,B,r,poly_int p hp] using h
end SuperArea

theorem OMA.solution : type_of% @OMA.S_mo_349306.main := by
  intro p hp
  exact ⟨SuperArea.chart_covers p hp, SuperArea.result p hp⟩
