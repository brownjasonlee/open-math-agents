import OMAStatements.S_mo_157016
import Mathlib

namespace ExteriorLink
open Complex
noncomputable section
def sq (z : ℂ) := z.re^2+z.im^2
theorem sq_norm (z : ℂ) : sq z=‖z‖^2 := by
  rw [Complex.sq_norm,Complex.normSq_apply]; unfold sq; ring
theorem sq_zero {z : ℂ} (h : sq z=0) : z=0 := by rw [sq_norm] at h; simpa using h
theorem midpoint_bar {x y z : ℂ} {r : ℝ}
    (h1 : dist x y=r) (h2 : dist y z=r) (h3 : dist x z=2*r) : z=2*y-x := by
  have a : sq (x-y)=r^2 := by rw [sq_norm,← dist_eq_norm,h1]
  have b : sq (y-z)=r^2 := by rw [sq_norm,← dist_eq_norm,h2]
  have c : sq (x-z)=(2*r)^2 := by rw [sq_norm,← dist_eq_norm,h3]
  apply sub_eq_zero.mp
  apply sq_zero
  simp [sq,Complex.mul_re,Complex.mul_im] at a b c ⊢
  linarith only [a,b,c]
theorem equal_offsets {a h : ℂ} (h1 : ‖a+h‖=‖a‖) (h2 : ‖a+2*h‖=‖a‖) : h=0 := by
  have x : sq (a+h)=sq a := by rw [sq_norm,sq_norm,h1]
  have y : sq (a+2*h)=sq a := by rw [sq_norm,sq_norm,h2]
  apply sq_zero; simp [sq,Complex.mul_re,Complex.mul_im] at x y ⊢; linarith only [x,y]

inductive Joint where
  | g | h | a1 | a2 | b1 | b2 | c | d | m | n | p | q | tip
deriving DecidableEq
open Joint
instance : Fintype Joint := Fintype.ofList [g,h,a1,a2,b1,b2,c,d,m,n,p,q,tip] (by intro x; cases x <;> simp)
abbrev Bar := Joint × Joint × ℝ
def rod (i j k : Joint) (r : ℝ) : List Bar := [(i,j,r),(j,k,r),(i,k,2*r)]
def bars : List Bar := rod g a1 a2 4 ++ rod h b1 b2 4 ++ rod c a1 b1 20 ++
  rod d a2 b2 20 ++ rod c m p (1/2) ++ rod d n q (1/2) ++ rod tip p q 4 ++ [(m,n,4)]
def fits (v : Joint → ℂ) := ∀ e∈bars, dist (v e.1) (v e.2.1)=e.2.2
theorem rod_forces {v : Joint → ℂ} (hv : fits v) (i j k : Joint) (r : ℝ)
    (inc : ∀ e∈rod i j k r, e∈bars) : v k=2*v j-v i :=
  midpoint_bar (hv (i,j,r) (inc _ (by simp [rod]))) (hv (j,k,r) (inc _ (by simp [rod]))) (hv (i,k,2*r) (inc _ (by simp [rod])))
theorem forces (v : Joint → ℂ) (hg : v g=20) (hh : v h=40) (hv : fits v) : ‖v tip‖=1 := by
  have ra := rod_forces hv g a1 a2 4 (by intro e he; simp only [bars,List.mem_append]; tauto)
  have rb := rod_forces hv h b1 b2 4 (by intro e he; simp only [bars,List.mem_append]; tauto)
  have rc := rod_forces hv c a1 b1 20 (by intro e he; simp only [bars,List.mem_append]; tauto)
  have rd := rod_forces hv d a2 b2 20 (by intro e he; simp only [bars,List.mem_append]; tauto)
  have re' := rod_forces hv c m p (1/2) (by intro e he; simp only [bars,List.mem_append]; tauto)
  have rf := rod_forces hv d n q (1/2) (by intro e he; simp only [bars,List.mem_append]; tauto)
  have rt := rod_forces hv tip p q 4 (by intro e he; simp only [bars,List.mem_append]; tauto)
  rw [hg] at ra
  rw [hh] at rb
  have len (i j : Joint) (r : ℝ) (h : (i,j,r)∈bars) : ‖v j-v i‖=r := by
    rw [← dist_eq_norm,dist_comm]; exact hv _ h
  have l1 := len a1 b1 20 (by simp [bars,rod])
  have l2 := len a2 b2 20 (by simp [bars,rod])
  let e := v b1-v a1-20
  have z : e=0 := by
    apply equal_offsets (a:=(20:ℂ))
    · rw [show (20:ℂ)+e=v b1-v a1 by dsimp [e]; ring,l1]; norm_num
    · rw [show (20:ℂ)+2*e=v b2-v a2 by rw [ra,rb]; dsimp [e]; ring,l2]; norm_num
  have b1' : v b1=v a1+20 := by dsimp [e] at z; linear_combination z
  have c' : v c=v a1-20 := by linear_combination rc - b1'
  have d' : v d=2*v c := by linear_combination rd - rb + 2*ra - 2*b1' - 2*c'
  let u := v p-v c
  let w := v q-v d
  have dm : v n-v m=(v d-v c)+(w-u)/2 := by dsimp [w,u]; linear_combination (re'-rf)/2
  have dq : v q-v p=(v d-v c)+2*((w-u)/2) := by dsimp [w,u]; ring
  have ln := len m n 4 (by simp [bars,rod])
  have lp := len p q 4 (by simp [bars,rod])
  have lbase : ‖v d-v c‖=4 := by
    convert len g a1 4 (by simp [bars,rod]) using 1
    rw [hg,d',c']; ring_nf
  have hz : (w-u)/2=0 := by
    apply equal_offsets (a:=v d-v c)
    · rw [← dm,ln,lbase]
    · rw [← dq,lp,lbase]
  have wu : w=u := by linear_combination 2*hz
  have tip' : v tip=v p-v c := by dsimp [u,w] at wu; linear_combination rt - wu - d'
  rw [tip']; convert len c p (2*(1/2)) (by simp [bars,rod]) using 1 <;> norm_num
end
end ExteriorLink

namespace ExteriorLink
open Joint Complex Set
noncomputable section
def pos (V : ℂ) : Joint → ℂ
  | g => 20
  | h => 40
  | a1 => 20+4*V
  | a2 => 20+8*V
  | b1 => 40+4*V
  | b2 => 40+8*V
  | c => 4*V
  | d => 8*V
  | m => 4*V+V^2/2
  | n => 8*V+V^2/2
  | p => 4*V+V^2
  | q => 8*V+V^2
  | tip => V^2
def clearBar (v : Joint → ℂ) (e : Bar) := ∀ t∈Icc (0:ℝ) 1,
    1  ≤  ‖v e.1 + (t:ℂ)*(v e.2.1-v e.1)‖
def good (v : Joint → ℂ) (e : Bar) := dist (v e.1) (v e.2.1)=e.2.2 ∧ clearBar v e

theorem line_good {v : Joint → ℂ} {a b : Joint} {L : ℝ} {x w : ℂ} {i j : ℝ}
    (hi : 0 ≤ i) (hij : i ≤ j) (hj : j ≤ 2) (ha : v a=x+(i:ℂ)*w)
    (hb : v b=x+(j:ℂ)*w) (hl : L=(j-i)*‖w‖)
    (safe : ∀ t∈Icc (0:ℝ) 2, 1 ≤ ‖x+(t:ℂ)*w‖) : good v (a,b,L) := by
  constructor
  · change dist (v a) (v b)=L
    rw [dist_eq_norm,ha,hb,show x+(i:ℂ)*w-(x+(j:ℂ)*w)=((i-j:ℝ):ℂ)*w by push_cast; ring,
      norm_mul,Complex.norm_real,Real.norm_eq_abs,abs_of_nonpos (by linarith),hl]; ring
  · intro t ht; change 1  ≤  ‖v a+(t:ℂ)*(v b-v a)‖
    rw [ha,hb,show x+(i:ℂ)*w+(t:ℂ)*(x+(j:ℂ)*w-(x+(i:ℂ)*w))=x+((i+t*(j-i):ℝ):ℂ)*w by push_cast; ring]
    apply safe; constructor <;> nlinarith [mul_nonneg ht.1 (sub_nonneg.mpr hij),mul_nonneg (sub_nonneg.mpr ht.2) (sub_nonneg.mpr hij)]
theorem rod_good {v : Joint → ℂ} {a b c : Joint} {r : ℝ} {x w : ℂ}
    (ha : v a=x) (hb : v b=x+w) (hc : v c=x+2*w) (hr : ‖w‖=r)
    (h : ∀ t∈Icc (0:ℝ) 2, 1 ≤ ‖x+(t:ℂ)*w‖) : ∀ e∈rod a b c r, good v e := by
  intro e he; simp only [rod,List.mem_cons,List.not_mem_nil,or_false] at he
  rcases he with rfl | rfl | rfl
  · apply line_good (i:=0) (j:=1) (x:=x) (w:=w) <;> first | exact h | norm_num [ha,hb,hr]
  · apply line_good (i:=1) (j:=2) (x:=x) (w:=w) <;> first | exact h | norm_num [hb,hc,hr]
  · apply line_good (i:=0) (j:=2) (x:=x) (w:=w) <;> first | exact h | norm_num [ha,hc,hr]
theorem shift_bounds {V : ℂ} (hv : ‖V‖=1) (hx : 0 ≤ V.re) {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) :
    a ≤ ‖(a:ℂ)+(b:ℂ)*V‖ ∧ b ≤ ‖(a:ℂ)+(b:ℂ)*V‖ := by
  let y : ℂ := (a:ℂ)+(b:ℂ)*V
  have he : ‖y‖^2=a^2+b^2+2*a*b*V.re := by
    rw [←sq_norm]; have hunit : sq V=1 := by rw [sq_norm,hv]; norm_num
    simp [sq,y,Complex.mul_re,Complex.mul_im] at hunit ⊢
    linear_combination b^2*hunit
  constructor <;> apply (sq_le_sq₀ (by assumption) (norm_nonneg y)).mp <;>
    nlinarith [mul_nonneg (mul_nonneg ha hb) hx,sq_nonneg a,sq_nonneg b]
theorem near_ray {V : ℂ} (hv : ‖V‖=1) {b u : ℝ} (hb : 2 ≤ b) (hu : |u| ≤ 1) :
    1 ≤ ‖(b:ℂ)*V+(u:ℂ)*V^2‖ := by
  have hh := norm_sub_norm_le ((b:ℂ)*V) (-(u:ℂ)*V^2)
  simp only [neg_mul,norm_neg,norm_mul,norm_pow,hv,one_pow,mul_one,Complex.norm_real,Real.norm_eq_abs,
    abs_of_nonneg (show 0 ≤ b by linarith),sub_neg_eq_add] at hh
  linarith

theorem safe_motion (V : ℂ) (hv : ‖V‖=1) (hx : 0 ≤ V.re) : ∀ e∈bars, good (pos V) e := by
  have base (a : ℝ) (ha : 1 ≤ a) (t : ℝ) (ht : t∈Icc 0 2) :
      1 ≤ ‖(a:ℂ)+(t:ℂ)*(4*V)‖ := by
    rw [show (a:ℂ)+(t:ℂ)*(4*V)=(a:ℂ)+((t*4:ℝ):ℂ)*V by push_cast; ring]
    exact ha.trans (shift_bounds hv hx (a:=a) (b:=t*4) (by linarith) (by nlinarith [ht.1])).1
  have row (b : ℝ) (hb : 1 ≤ b) (t : ℝ) (ht : t∈Icc 0 2) :
      1 ≤ ‖(b:ℂ)*V+(t:ℂ)*20‖ := by
    rw [show (b:ℂ)*V+(t:ℂ)*20=((t*20:ℝ):ℂ)+(b:ℂ)*V by push_cast; ring]
    exact hb.trans (shift_bounds hv hx (a:=t*20) (b:=b) (by nlinarith [ht.1]) (by linarith)).2
  have crank (b : ℝ) (hb : 2 ≤ b) (t : ℝ) (ht : t∈Icc 0 2) :
      1 ≤ ‖(b:ℂ)*V+(t:ℂ)*(V^2/2)‖ := by
    rw [show (b:ℂ)*V+(t:ℂ)*(V^2/2)=(b:ℂ)*V+((t/2:ℝ):ℂ)*V^2 by push_cast; ring]
    exact near_ray hv hb (u:=t/2) (abs_le.mpr ⟨by linarith [ht.1],by linarith [ht.2]⟩)
  have arm (t : ℝ) (ht : t∈Icc 0 2) : 1 ≤ ‖V^2+(t:ℂ)*(4*V)‖ := by
    rw [show V^2+(t:ℂ)*(4*V)=(((t*4:ℝ):ℂ)+(1:ℂ)*V)*V by push_cast; ring,norm_mul,hv,mul_one]
    exact (shift_bounds hv hx (a:=t*4) (b:=1) (by nlinarith [ht.1]) (by norm_num)).2
  intro e he
  simp only [bars,List.mem_append,List.mem_singleton] at he
  rcases he with ((((((h|h)|h)|h)|h)|h)|h)|rfl
  · apply rod_good (x:=20) (w:=4*V) _ _ _ _ _ e h
    all_goals first | exact base 20 (by norm_num) | norm_num [pos,norm_mul,norm_div,hv,norm_pow] <;> ring
  · apply rod_good (x:=40) (w:=4*V) _ _ _ _ _ e h
    all_goals first | exact base 40 (by norm_num) | norm_num [pos,norm_mul,norm_div,hv,norm_pow] <;> ring
  · apply rod_good (x:=4*V) (w:=20) _ _ _ _ _ e h
    all_goals first | exact row 4 (by norm_num) | norm_num [pos,norm_mul,norm_div,hv,norm_pow] <;> ring
  · apply rod_good (x:=8*V) (w:=20) _ _ _ _ _ e h
    all_goals first | exact row 8 (by norm_num) | norm_num [pos,norm_mul,norm_div,hv,norm_pow] <;> ring
  · apply rod_good (x:=4*V) (w:=V^2/2) _ _ _ _ _ e h
    all_goals first | exact crank 4 (by norm_num) | norm_num [pos,norm_mul,norm_div,hv,norm_pow] <;> ring
  · apply rod_good (x:=8*V) (w:=V^2/2) _ _ _ _ _ e h
    all_goals first | exact crank 8 (by norm_num) | norm_num [pos,norm_mul,norm_div,hv,norm_pow] <;> ring
  · apply rod_good (x:=V^2) (w:=4*V) _ _ _ _ _ e h
    all_goals first | exact arm | norm_num [pos,norm_mul,norm_div,hv,norm_pow] <;> ring
  · apply line_good (i:=0) (j:=1) (x:=4*V+V^2/2) (w:=4*V)
    all_goals try (solve | norm_num [pos,norm_mul,hv] <;> ring)
    intro t ht
    rw [show 4*V+V^2/2+(t:ℂ)*(4*V)=((4+t*4:ℝ):ℂ)*V+((1/2:ℝ):ℂ)*V^2 by push_cast; ring]
    exact near_ray hv (b:=4+t*4) (u:=1/2) (by nlinarith [ht.1]) (by norm_num)
end
end ExteriorLink

namespace ExteriorLink
open Set Metric Complex Real Joint OMA.S_mo_157016
open scoped unitInterval
noncomputable section
theorem conn : connectedTo bars g := by
  intro S hg hS
  have link (i j : Joint) (r : ℝ) (h : (i,j,r)∈bars) : i∈S ↔ j∈S := hS _ h
  have ha1 := (link g a1 4 (by simp [bars,rod])).mp hg
  have ha2 := (link a1 a2 4 (by simp [bars,rod])).mp ha1
  have hb1 := (link a1 b1 20 (by simp [bars,rod])).mp ha1
  have hb2 := (link a2 b2 20 (by simp [bars,rod])).mp ha2
  have hh := (link h b1 4 (by simp [bars,rod])).mpr hb1
  have hc := (link c a1 20 (by simp [bars,rod])).mpr ha1
  have hd := (link d a2 20 (by simp [bars,rod])).mpr ha2
  have hm := (link c m (1/2) (by simp [bars,rod])).mp hc
  have hn := (link d n (1/2) (by simp [bars,rod])).mp hd
  have hp := (link m p (1/2) (by simp [bars,rod])).mp hm
  have hq := (link n q (1/2) (by simp [bars,rod])).mp hn
  have ht := (link tip p 4 (by simp [bars,rod])).mpr hp
  intro j; cases j <;> assumption

def phase (t : unitInterval) := Complex.exp (((π*((t:ℝ)-1/2):ℝ):ℂ)*Complex.I)
theorem phase_norm (t : unitInterval) : ‖phase t‖=1 := by unfold phase; exact Complex.norm_exp_ofReal_mul_I _
theorem phase_pos (t : unitInterval) : 0 ≤ (phase t).re := by
  rw [phase,Complex.exp_ofReal_mul_I_re]; apply Real.cos_nonneg_of_mem_Icc
  constructor <;> nlinarith [mul_nonneg Real.pi_pos.le t.2.1,mul_le_mul_of_nonneg_left t.2.2 Real.pi_pos.le]
theorem phase_cont (j : Joint) : Continuous (fun t : unitInterval => pos (phase t) j) := by
  cases j <;> unfold pos phase <;> fun_prop
theorem trace_range : range (fun t : unitInterval => pos (phase t) tip) = sphere 0 1 := by
  ext z; constructor
  · rintro ⟨t,rfl⟩; simp [pos,norm_pow,phase_norm]
  · intro hz; have hn : ‖z‖=1 := by simpa using hz
    let s := (z.arg/π+1)/2
    have hs : s ∈ Icc 0 1 := by
      have hl : -1 ≤ z.arg/π := (le_div_iff₀ Real.pi_pos).mpr (by linarith [Complex.neg_pi_lt_arg z])
      have hh : z.arg/π ≤ 1 := (div_le_one Real.pi_pos).mpr (Complex.arg_le_pi z)
      constructor <;> dsimp [s] <;> linarith
    refine ⟨⟨s,hs⟩,?_⟩
    change Complex.exp _ ^2=z
    rw [pow_two,← Complex.exp_add]
    have hangle : π*(s-1/2)+π*(s-1/2)=z.arg := by dsimp [s]; field_simp; ring
    rw [← add_mul,← Complex.ofReal_add,hangle]
    simpa [hn] using Complex.norm_mul_exp_arg_mul_I z
end
end ExteriorLink

open ExteriorLink ExteriorLink.Joint Real in
theorem OMA.solution : type_of% @OMA.S_mo_157016.main := by
  refine ⟨Joint,inferInstance,bars,g,h,tip,20,40,fun t => pos (phase t),by norm_num,conn,?_,
    forces,phase_cont,?_,trace_range,?_⟩
  · have positive : bars.all (fun e => decide (0 < e.2.2)) = true := by norm_num [bars,rod]
    simpa only [List.all_eq_true,decide_eq_true_eq] using positive
  · intro t
    have hs := safe_motion _ (phase_norm t) (phase_pos t)
    exact ⟨rfl,rfl,fun e he => (hs e he).1,fun e he => (hs e he).2⟩
  · intro t
    change Complex.exp _ ^2 = _
    rw [pow_two,← Complex.exp_add]; congr 1; push_cast; ring
