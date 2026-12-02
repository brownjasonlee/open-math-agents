import OMAStatements.S_mo_392596
import Mathlib

namespace EqualDiam
open OMA.S_mo_392596
noncomputable section
def mix (a b : Pt) (u : ℝ) : Pt := (a.1+u*(b.1-a.1),a.2+u*(b.2-a.2))
def line (a b c : Pt) (s t : ℝ) : Pt :=
  (a.1+s*(b.1-a.1)+t*(c.1-a.1),a.2+s*(b.2-a.2)+t*(c.2-a.2))
theorem rev (a b z : Pt) : ray b a z= -ray a b z := by unfold ray; ring
theorem turn_rev (a b z : Pt) : turn b a z= -turn a b z := by unfold turn; ring
theorem turn_cyc (a b c : Pt) : turn b c a=turn a b c := by unfold turn; ring
theorem sq_rev (a b : Pt) : sqDist b a=sqDist a b := by unfold sqDist; ring
theorem subdiv (a b z : Pt) (u : ℝ) (hu : 0≤u) (hu' : u≤1) :
    ray a (mix a b u) z+ray (mix a b u) b z=ray a b z := by
  rcases hu.eq_or_lt with h|hp
  · subst u; simp [mix,ray]
  rcases hu'.eq_or_lt with h|hq
  · subst u; simp [mix,ray]
  let c := mix a b u
  have h1 : turn a c z=u*turn a b z := by unfold c mix turn; dsimp; ring
  have h2 : turn c b z=(1-u)*turn a b z := by unfold c mix turn; dsimp; ring
  have one : 0<1-u := by linarith
  change ray a c z+ray c b z=ray a b z
  unfold ray
  rw [turn_rev a c, turn_rev c b, turn_rev a b]
  have nh {w : ℝ} (hw : 0<w) (f : ℝ) : w*f<0 ↔ f<0 := by
    constructor <;> intro h
    · by_contra! hh; exact h.not_ge (mul_nonneg hw.le hh)
    · exact mul_neg_of_pos_of_neg hw h
  simp only [neg_pos, h1,h2,mul_pos_iff_of_pos_left hp,mul_pos_iff_of_pos_left one,
    nh hp,nh one]
  have cy : c.2=a.2+u*(b.2-a.2) := rfl
  rcases le_total a.2 b.2 with hab|hba
  · have ha : a.2≤c.2 := by nlinarith [mul_nonneg hu (sub_nonneg.mpr hab)]
    have hb : c.2≤b.2 := by nlinarith [mul_nonneg (sub_nonneg.mpr hu') (sub_nonneg.mpr hab)]
    split_ifs <;> first | rfl | omega | grind
  · have ha : b.2≤c.2 := by nlinarith [mul_nonneg (sub_nonneg.mpr hu') (sub_nonneg.mpr hba)]
    have hb : c.2≤a.2 := by nlinarith [mul_nonneg hu (sub_nonneg.mpr hba)]
    split_ifs <;> first | rfl | omega | grind

theorem size_edge (a b c : Pt) (hab : sqDist b c ≤ sqDist a b) (hac : sqDist c a ≤ sqDist a b) :
    sizeSq ⟨a,b,c⟩=sqDist a b := by exact max_eq_left (max_le hab hac)
theorem wind_cyc (a b c z : Pt) : wind ⟨b,c,a⟩ z=wind ⟨a,b,c⟩ z := by unfold wind; dsimp; ring
theorem size_cyc (a b c : Pt) : sizeSq ⟨b,c,a⟩=sizeSq ⟨a,b,c⟩ := by simp [sizeSq,max_comm,max_assoc,max_left_comm]
theorem cov_append (l r : List Tile) (z : Pt) : coverage (l++r) z=coverage l z+coverage r z := by simp [coverage]
end
end EqualDiam

namespace EqualDiam
open OMA.S_mo_392596
noncomputable section
structure Lattice where
  o : Pt
  h : Pt
  v : Pt
def Lattice.atR (g : Lattice) (i j : ℝ) : Pt :=
  (g.o.1+i*g.h.1+j*g.v.1,g.o.2+i*g.h.2+j*g.v.2)
def G (g : Lattice) (i j : ℕ) := g.atR i j
def up (g : Lattice) (i j : ℕ) : Tile := ⟨G g i j,G g (i+1) j,G g i (j+1)⟩
def down (g : Lattice) (i j : ℕ) : Tile := ⟨G g (i+1) j,G g (i+1) (j+1),G g i (j+1)⟩
def band (g : Lattice) (i j : ℕ) : ℕ → List Tile
  | 0 => [up g i j]
  | k+1 => up g i j :: down g i j :: band g (i+1) j k
def mesh (g : Lattice) (i j : ℕ) : ℕ → List Tile
  | 0 => []
  | k+1 => band g i j k ++ mesh g i (j+1) k

theorem lin_split (g : Lattice) (i j u v : ℝ) (k : ℕ) (z : Pt) :
    ray (g.atR i j) (g.atR (i+u) (j+v)) z +
    ray (g.atR (i+u) (j+v)) (g.atR (i+(k+1)*u) (j+(k+1)*v)) z =
    ray (g.atR i j) (g.atR (i+(k+1)*u) (j+(k+1)*v)) z := by
  have hp : 0 < (k:ℝ)+1 := by positivity
  have eq : mix (g.atR i j) (g.atR (i+(k+1)*u) (j+(k+1)*v)) (1/(k+1)) =
      g.atR (i+u) (j+v) := by
    ext <;> dsimp [mix,Lattice.atR] <;> field_simp <;> ring
  simpa only [eq] using subdiv (g.atR i j) (g.atR (i+(k+1)*u) (j+(k+1)*v))
    z (1/(k+1)) (by positivity) ((div_le_one hp).mpr (by linarith))
theorem hsplit (g : Lattice) (i j k : ℕ) (z : Pt) :
    ray (G g i j) (G g (i+1) j) z+ray (G g (i+1) j) (G g (i+k+1) j) z =
    ray (G g i j) (G g (i+k+1) j) z := by
  simpa [G,Nat.cast_add,add_assoc] using lin_split g i j 1 0 k z
theorem vsplit (g : Lattice) (i j k : ℕ) (z : Pt) :
    ray (G g i j) (G g i (j+1)) z+ray (G g i (j+1)) (G g i (j+k+1)) z =
    ray (G g i j) (G g i (j+k+1)) z := by
  simpa [G,Nat.cast_add,add_assoc] using lin_split g i j 0 1 k z
theorem dsplit (g : Lattice) (i j k : ℕ) (z : Pt) :
    ray (G g (i+k+1) j) (G g (i+k) (j+1)) z+
      ray (G g (i+k) (j+1)) (G g i (j+k+1)) z =
    ray (G g (i+k+1) j) (G g i (j+k+1)) z := by
  have h := lin_split g (i+k+1) j (-1) 1 k z
  simpa [G,Nat.cast_add,add_assoc] using h

theorem wind_band (g : Lattice) (i j k : ℕ) (z : Pt) : coverage (band g i j k) z =
    ray (G g i j) (G g (i+k+1) j) z + ray (G g (i+k+1) j) (G g (i+k) (j+1)) z +
    ray (G g (i+k) (j+1)) (G g i (j+1)) z + ray (G g i (j+1)) (G g i j) z := by
  induction k generalizing i with
  | zero => simp [band,up,coverage,wind,ray]
  | succ k ih =>
    change wind (up g i j) z + (wind (down g i j) z + coverage (band g (i+1) j k) z) = _
    rw [ih]
    simp only [wind,up,down]
    simp only [Nat.add_assoc,Nat.add_comm 1 k] at *
    have hb := hsplit g i j (k+1) z
    have ht := hsplit g i (j+1) k z
    have r := rev (G g (i+1) j) (G g i (j+1)) z
    have r' := rev (G g (i+1) j) (G g (i+1) (j+1)) z
    have r1 := rev (G g i (j+1)) (G g (i+1) (j+1)) z
    have r2 := rev (G g (i+1) (j+1)) (G g (i+k+1) (j+1)) z
    have r3 := rev (G g i (j+1)) (G g (i+k+1) (j+1)) z
    simp only [Nat.add_assoc,Nat.add_comm 1 k] at *
    omega

theorem wind_mesh (g : Lattice) (i j k : ℕ) (z : Pt) : coverage (mesh g i j k) z =
    wind ⟨G g i j,G g (i+k) j,G g i (j+k)⟩ z := by
  induction k generalizing j with
  | zero => simp [mesh,coverage,wind,ray]
  | succ k ih =>
    rw [mesh,cov_append,wind_band,ih]
    dsimp only [wind]
    have hd := dsplit g i j k z
    have hv := vsplit g i j k z
    have r := rev (G g i (j+1)) (G g (i+k) (j+1)) z
    have r1 := rev (G g i j) (G g i (j+1)) z
    have r2 := rev (G g i (j+1)) (G g i (j+k+1)) z
    have r3 := rev (G g i j) (G g i (j+k+1)) z
    simp only [Nat.add_assoc,Nat.add_comm 1 k] at *
    omega
end
end EqualDiam

namespace EqualDiam
open OMA.S_mo_392596
noncomputable section
def scaled (t : Tile) (k : ℕ) : Lattice :=
  ⟨t.a, ((t.b.1-t.a.1)/k,(t.b.2-t.a.2)/k), ((t.c.1-t.a.1)/k,(t.c.2-t.a.2)/k)⟩
def small (g : Lattice) :=
  max (g.h.1^2+g.h.2^2) (max ((g.h.1-g.v.1)^2+(g.h.2-g.v.2)^2) (g.v.1^2+g.v.2^2))
def det (g : Lattice) := g.h.1*g.v.2-g.h.2*g.v.1
theorem up_down (g : Lattice) (i j : ℕ) :
    turn (up g i j).a (up g i j).b (up g i j).c=det g ∧
    turn (down g i j).a (down g i j).b (down g i j).c=det g ∧
    sizeSq (up g i j)=small g ∧ sizeSq (down g i j)=small g := by
  dsimp [up,down,G,Lattice.atR,turn,det,sizeSq,sqDist,small]
  push_cast
  constructor
  · ring
  constructor
  · ring
  constructor
  · congr 1 <;> first | ring | congr 1 <;> ring
  · rw [max_left_comm (g.h.1^2+g.h.2^2),max_comm ((g.h.1-g.v.1)^2+(g.h.2-g.v.2)^2) _]
    ac_nf
    ring_nf
    simp [max_comm,max_assoc,max_left_comm]

theorem members (g : Lattice) (t : Tile) (i j k : ℕ) (ht : t∈mesh g i j k) :
    (∃ u v, t=up g u v) ∨ ∃ u v, t=down g u v := by
  have hb (i j k : ℕ) (h : t∈band g i j k) : (∃ u v, t=up g u v) ∨ ∃ u v, t=down g u v := by
    induction k generalizing i with
    | zero => simp [band] at h; exact Or.inl ⟨_,_,h⟩
    | succ k ih =>
      simp only [band,List.mem_cons] at h
      rcases h with h|h|h
      · exact Or.inl ⟨_,_,h⟩
      · exact Or.inr ⟨_,_,h⟩
      · exact ih _ h
  induction k generalizing j with
  | zero => simp [mesh] at ht
  | succ k ih =>
    simp only [mesh,List.mem_append] at ht
    exact ht.elim (hb _ _ _) (ih _)

theorem refinement (t : Tile) (k : ℕ) (hk : 0<k) (ht : oriented t) :
    ∃ ts : List Tile, (∀ z, coverage ts z=wind t z) ∧
      ∀ s∈ts, oriented s ∧ sizeSq s=sizeSq t/(k:ℝ)^2 := by
  let g := scaled t k
  have hkr : (k:ℝ)≠0 := by exact_mod_cast hk.ne'
  have h0 : G g 0 0=t.a := by simp [g,scaled,G,Lattice.atR]
  have h1 : G g k 0=t.b := by ext <;> dsimp [g,scaled,G,Lattice.atR] <;> push_cast <;> field_simp <;> ring
  have h2 : G g 0 k=t.c := by ext <;> dsimp [g,scaled,G,Lattice.atR] <;> push_cast <;> field_simp <;> ring
  have hd : det g=turn t.a t.b t.c/(k:ℝ)^2 := by dsimp [det,g,scaled,turn]; ring
  have hs : small g=sizeSq t/(k:ℝ)^2 := by
    dsimp [small,sizeSq,sqDist,g,scaled]
    simp only [← max_div_div_right (sq_nonneg (k:ℝ))]
    congr 1 <;> first | ring | congr 1 <;> ring
  refine ⟨mesh g 0 0 k,?_,?_⟩
  · intro z; simpa [h0,h1,h2] using wind_mesh g 0 0 k z
  · intro s hm
    rcases members g s 0 0 k hm with ⟨i,j,rfl⟩|⟨i,j,rfl⟩
    · exact ⟨by unfold oriented; rw [(up_down g i j).1,hd]; exact div_pos ht (sq_pos_of_ne_zero hkr),
        (up_down g i j).2.2.1.trans hs⟩
    · exact ⟨by unfold oriented; rw [(up_down g i j).2.1,hd]; exact div_pos ht (sq_pos_of_ne_zero hkr),
        (up_down g i j).2.2.2.trans hs⟩
end
end EqualDiam

namespace EqualDiam
open OMA.S_mo_392596 Real
noncomputable section
def rigid (a : Pt) (u v : ℝ) (z : Pt) : Pt :=
  (a.1+u*z.1-v*z.2,a.2+v*z.1+u*z.2)
def mapped (f : Pt → Pt) (t : Tile) : Tile := ⟨f t.a,f t.b,f t.c⟩
theorem move_sq (a : Pt) (u v : ℝ) (hh : u^2+v^2=1) (p q : Pt) :
    sqDist (rigid a u v p) (rigid a u v q)=sqDist p q := by
  unfold sqDist rigid; dsimp
  linear_combination ((q.1-p.1)^2+(q.2-p.2)^2)*hh
theorem move_turn (a : Pt) (u v : ℝ) (hh : u^2+v^2=1) (p q r : Pt) :
    turn (rigid a u v p) (rigid a u v q) (rigid a u v r)=turn p q r := by
  unfold turn rigid; dsimp
  linear_combination ((q.1-p.1)*(r.2-p.2)-(q.2-p.2)*(r.1-p.1))*hh
theorem move_size (a : Pt) (u v : ℝ) (hh : u^2+v^2=1) (t : Tile) :
    sizeSq (mapped (rigid a u v) t)=sizeSq t := by simp [sizeSq,mapped,move_sq _ _ _ hh]
theorem move_mix (a : Pt) (u v : ℝ) (p q : Pt) (w : ℝ) :
    rigid a u v (mix p q w)=mix (rigid a u v p) (rigid a u v q) w := by
  ext <;> dsimp [rigid,mix] <;> ring

theorem frame (a b c : Pt) (ht : 0<turn a b c) (h1 : sqDist b c ≤ sqDist a b)
    (h2 : sqDist c a ≤ sqDist a b) :
    ∃ L x h u v : ℝ, 0<L ∧ 0<x ∧ x<L ∧ 0<h ∧ u^2+v^2=1 ∧
      rigid a u v (0,0)=a ∧ rigid a u v (L,0)=b ∧ rigid a u v (x,h)=c ∧
      x^2+h^2≤L^2 ∧ (x-L)^2+h^2≤L^2 := by
  let L := sqrt (sqDist a b)
  have hs : 0<sqDist a b := by
    by_contra! hc
    unfold sqDist at hc
    have hxy : b.1-a.1=0 ∧ b.2-a.2=0 :=
      ⟨by nlinarith [sq_nonneg (b.2-a.2),sq_nonneg (b.1-a.1)],by nlinarith [sq_nonneg (b.1-a.1),sq_nonneg (b.2-a.2)]⟩
    unfold turn at ht; rw [hxy.1,hxy.2] at ht; linarith
  have hL : 0<L := sqrt_pos.mpr hs
  have hL2 : L^2=sqDist a b := sq_sqrt hs.le
  let u := (b.1-a.1)/L
  let v := (b.2-a.2)/L
  have huv : u^2+v^2=1 := by unfold u v; unfold sqDist at hL2; field_simp; nlinarith
  let x := u*(c.1-a.1)+v*(c.2-a.2)
  let h := -v*(c.1-a.1)+u*(c.2-a.2)
  have hpos : 0<h := by
    have e : h=turn a b c/L := by dsimp [h,u,v,turn]; ring
    rw [e]; exact div_pos ht hL
  have ha : rigid a u v (0,0)=a := by simp [rigid]
  have hb : rigid a u v (L,0)=b := by ext <;> dsimp [rigid,u,v] <;> field_simp <;> ring
  have hc : rigid a u v (x,h)=c := by
    ext
    · dsimp [rigid,x,h]; linear_combination (c.1-a.1)*huv
    · dsimp [rigid,x,h]; linear_combination (c.2-a.2)*huv
  have d1 := move_sq a u v huv (x,h) (0,0)
  have d2 := move_sq a u v huv (L,0) (x,h)
  rw [ha,hc] at d1; rw [hb,hc] at d2
  rw [d1] at h2
  rw [d2] at h1
  have l1 : x^2+h^2 ≤ L^2 := by rw [hL2]; simpa only [sqDist,zero_sub,neg_sq] using h2
  have l2 : (x-L)^2+h^2 ≤ L^2 := by rw [hL2]; simpa only [sqDist,sub_zero] using h1
  have xp : 0<x := by
    by_contra! hx
    nlinarith [sq_nonneg x,sq_pos_of_pos hpos,mul_nonpos_of_nonpos_of_nonneg hx hL.le]
  have xl : x<L := by
    by_contra! hx
    nlinarith [sq_nonneg (x-L),sq_pos_of_pos hpos,mul_nonneg (sub_nonneg.mpr hx) hL.le]
  exact ⟨L,x,h,u,v,hL,xp,xl,hpos,huv,ha,hb,hc,l1,l2⟩
end
end EqualDiam

namespace EqualDiam
open OMA.S_mo_392596 Set Filter Topology
noncomputable section
abbrev Params := ℝ × ℝ × ℝ
def A : Pt := (0,0)
def B (L : ℝ) : Pt := (L,0)
def C (x h : ℝ) : Pt := (x,h)
def D (x : ℝ) : Pt := (x,0)
def F (x h l : ℝ) : Pt := ((1-l)*x,(1-l)*h)
def E (L x h l : ℝ) : Pt := ((1-l)*x+l*L,(1-l)*h)
def M (L x h l : ℝ) : Pt := ((1-l)*x+l*L/2,(1-l)*h)
def center (L x h l d : ℝ) : Params := (l,(M L x h l).1,(M L x h l).2-d)

def core (L x h : ℝ) (p : Params) : Prop :=
  0<p.2.2 ∧ sqDist A (D x) < sqDist A p.2 ∧ sqDist (B L) (D x) < sqDist (B L) p.2 ∧
  sqDist (D x) p.2 < sqDist A p.2 ∧ sqDist (D x) p.2 < sqDist (B L) p.2 ∧
  sqDist (F x h p.1) p.2 < sqDist A p.2 ∧ sqDist (E L x h p.1) p.2 < sqDist (B L) p.2
def almost (L x h : ℝ) (p : Params) : Prop :=
  core L x h p ∧ 0<p.1 ∧ p.1<1 ∧
  0<turn (B L) (E L x h p.1) p.2 ∧ 0<turn (F x h p.1) A p.2 ∧
  sqDist A (F x h p.1) < sqDist A p.2 ∧ sqDist (B L) (E L x h p.1) < sqDist (B L) p.2 ∧
  sqDist (F x h p.1) p.2 < sqDist (F x h p.1) (E L x h p.1) ∧
  sqDist (E L x h p.1) p.2 < sqDist (F x h p.1) (E L x h p.1)
def good (L x h : ℝ) (p : Params) := almost L x h p ∧ p.2.2 < (1-p.1)*h
theorem opCore (L x h : ℝ) : IsOpen {p : Params | core L x h p} := by
  unfold core sqDist A B D E F
  simp only [Set.setOf_and]
  repeat' first | apply IsOpen.inter | apply isOpen_lt <;> fun_prop
theorem opAlmost (L x h : ℝ) : IsOpen {p : Params | almost L x h p} := by
  unfold almost
  apply (opCore L x h).inter
  change IsOpen {p : Params | _}
  unfold turn sqDist A B E F
  simp only [Set.setOf_and]
  repeat' first | apply IsOpen.inter | apply isOpen_lt <;> fun_prop
theorem opGood (L x h : ℝ) : IsOpen {p : Params | good L x h p} := by
  apply (opAlmost L x h).inter
  exact isOpen_lt (f:=fun p : Params => p.2.2) (g:=fun p : Params => (1-p.1)*h) (by fun_prop) (by fun_prop)
theorem init (L x h : ℝ) (hx : 0<x) (hL : x<L) (hh : 0<h) :
    ∃ p, good L x h p := by
  have hc : core L x h (center L x h 0 0) := by
    dsimp [core,center,F,E,M,A,B,D,sqDist]
    simp only [sub_zero,one_mul,zero_mul,zero_div,add_zero,zero_sub,neg_sq,sub_self,zero_pow,
      OfNat.ofNat_ne_zero,not_false_eq_true,zero_add]
    have z := sq_pos_of_pos (sub_pos.mpr hL)
    refine ⟨by linarith,?_,?_,?_,?_,?_,?_⟩ <;> nlinarith [sq_pos_of_pos hh,sq_pos_of_pos hx]
  have hct : Tendsto (fun l : ℝ => center L x h l 0) (𝓝[>] 0) (𝓝 (center L x h 0 0)) :=
    (show Continuous (fun l : ℝ => center L x h l 0) by unfold center M; fun_prop).continuousAt.tendsto.mono_left nhdsWithin_le_nhds
  have ev := hct ((opCore L x h).mem_nhds hc)
  have positiveSide : ∀ᶠ l : ℝ in 𝓝[>] 0,0<l := self_mem_nhdsWithin
  have below : ∀ᶠ l : ℝ in 𝓝[>] 0,l<1 :=
    Filter.Eventually.filter_mono nhdsWithin_le_nhds (Iio_mem_nhds (by norm_num : (0:ℝ)<1))
  obtain ⟨l,hl0,hl1,hlc⟩ := (positiveSide.and (below.and ev)).exists
  have hL0 : 0<L := lt_trans hx hL
  have hlL := mul_pos hl0 hL0
  have base := mul_pos (sub_pos.mpr hl1) hx
  have rem := mul_pos (sub_pos.mpr hl1) (sub_pos.mpr hL)
  have yy := mul_pos (sub_pos.mpr hl1) hh
  have half := mul_pos yy hlL
  have ha : almost L x h (center L x h l 0) := by
    refine ⟨hlc,hl0,hl1,?_,?_,?_,?_,?_,?_⟩
    all_goals dsimp [center,M,F,E,A,B,turn,sqDist]
    all_goals first | nlinarith [sq_pos_of_pos hlL,mul_pos base hlL,mul_pos rem hlL] | ring_nf at *; nlinarith
  have ht : Tendsto (center L x h l) (𝓝[>] 0) (𝓝 (center L x h l 0)) :=
    (show Continuous (center L x h l) by unfold center; fun_prop).continuousAt.tendsto.mono_left nhdsWithin_le_nhds
  obtain ⟨d,hd,hq⟩ := (positiveSide.and (ht ((opAlmost L x h).mem_nhds ha))).exists
  exact ⟨center L x h l d,hq,by change 0<d at hd; dsimp [center,M]; linarith⟩
end
end EqualDiam

namespace EqualDiam
open OMA.S_mo_392596 Set Real Filter Topology
noncomputable section
def rounded (a : ℝ) (m : ℕ) : ℝ := (⌈a*m⌉₊:ℝ)/m
theorem rounded_lim (a : ℝ) (ha : 0≤a) : Tendsto (rounded a) atTop (𝓝 a) :=
  (tendsto_nat_ceil_mul_div_atTop ha).comp tendsto_natCast_atTop_atTop
def xpos (L a b : ℝ) := (L^2+a^2-b^2)/(2*L)
def recovery (L a b e : ℝ) : Params := (e/L,xpos L a b,sqrt (a^2-(xpos L a b)^2))
theorem recover (L : ℝ) (hL : 0<L) (p : Params) (hy : 0<p.2.2) :
    recovery L (sqrt (sqDist A p.2)) (sqrt (sqDist (B L) p.2)) (p.1*L)=p := by
  have d1 : 0≤ sqDist A p.2 := add_nonneg (sq_nonneg _) (sq_nonneg _)
  have d2 : 0≤ sqDist (B L) p.2 := add_nonneg (sq_nonneg _) (sq_nonneg _)
  have xeq : xpos L (sqrt (sqDist A p.2)) (sqrt (sqDist (B L) p.2))=p.2.1 := by
    rw [xpos,sq_sqrt d1,sq_sqrt d2]; unfold sqDist A B; dsimp; field_simp; ring
  unfold recovery
  rw [xeq,sq_sqrt d1,mul_div_cancel_right₀ _ hL.ne']
  have r : sqDist A p.2-p.2.1^2=p.2.2^2 := by dsimp [sqDist,A]; ring
  rw [r,sqrt_sq hy.le]

theorem rounded_patch (L x h : ℝ) (hx : 0<x) (hL : x<L) (hh : 0<h) :
  ∀ᶠ m : ℕ in atTop, ∃ (p : Params) (i j k : ℕ), good L x h p ∧
    0 < i ∧ 0 < j ∧ 0 < k ∧ sqDist A p.2=((i:ℝ)/m)^2 ∧
    sqDist (B L) p.2=((j:ℝ)/m)^2 ∧ (p.1*L)^2=((k:ℝ)/m)^2 := by
  obtain ⟨p,hg⟩ := init L x h hx hL hh
  have hpos := hx.trans hL
  have hy := hg.1.1.1
  let a := sqrt (sqDist A p.2)
  let b := sqrt (sqDist (B L) p.2)
  let e := p.1*L
  have a0 : 0<a := by apply sqrt_pos.mpr; dsimp [sqDist,A]; nlinarith [sq_pos_of_pos hy,sq_nonneg p.2.1]
  have b0 : 0<b := by apply sqrt_pos.mpr; dsimp [sqDist,B]; nlinarith [sq_pos_of_pos hy,sq_nonneg (p.2.1-L)]
  have e0 : 0<e := mul_pos hg.1.2.1 hpos
  have ra := rounded_lim a a0.le
  have rb := rounded_lim b b0.le
  have re := rounded_lim e e0.le
  let seq (m : ℕ) := recovery L (rounded a m) (rounded b m) (rounded e m)
  have ix : Tendsto (fun m => xpos L (rounded a m) (rounded b m)) atTop (𝓝 (xpos L a b)) :=
    (((tendsto_const_nhds.add (ra.pow 2)).sub (rb.pow 2)).div_const (2*L))
  have hr0 := recover L hpos p hy
  change recovery L a b e = p at hr0
  have hseq : Tendsto seq atTop (𝓝 p) := by
    rw [←hr0]
    exact (re.div_const L).prodMk_nhds (ix.prodMk_nhds (((ra.pow 2).sub (ix.pow 2)).sqrt))
  have eqx : xpos L a b=p.2.1 := congrArg (fun r : Params => r.2.1) hr0
  have xlim : Tendsto (fun m => xpos L (rounded a m) (rounded b m)) atTop (𝓝 p.2.1) := eqx ▸ ix
  have rad := (ra.pow 2).sub (xlim.pow 2)
  have rpos : 0<a^2-p.2.1^2 := by
    rw [show a^2=sqDist A p.2 from sq_sqrt (add_nonneg (sq_nonneg _) (sq_nonneg _))]
    dsimp [sqDist,A]; nlinarith [sq_pos_of_pos hy]
  filter_upwards [hseq ((opGood L x h).mem_nhds hg), rad (Ioi_mem_nhds rpos),
    eventually_ge_atTop 1] with m hgood hr hm
  have mr : 0<(m:ℝ) := by exact_mod_cast hm
  have ip (v : ℝ) (hv : 0<v) : 0<⌈v*m⌉₊ := Nat.ceil_pos.mpr (mul_pos hv mr)
  refine ⟨seq m,⌈a*m⌉₊,⌈b*m⌉₊,⌈e*m⌉₊,hgood,ip a a0,ip b b0,ip e e0,?_,?_,?_⟩
  · change (xpos L _ _-0)^2+(sqrt _-0)^2=(rounded a m)^2
    rw [sub_zero,sub_zero,sq_sqrt (le_of_lt hr)]; ring
  · change (xpos L _ _-L)^2+(sqrt _-0)^2=(rounded b m)^2
    rw [sub_zero,sq_sqrt (le_of_lt hr)]; unfold xpos; field_simp; ring
  · change (rounded e m/L*L)^2=(rounded e m)^2
    rw [div_mul_cancel₀ _ hpos.ne']
end
end EqualDiam

namespace EqualDiam
open OMA.S_mo_392596
noncomputable section
def six (a b c d e f o : Pt) : List Tile :=
  [⟨o,a,d⟩,⟨b,o,d⟩,⟨o,b,e⟩,⟨e,f,o⟩,⟨a,o,f⟩,⟨f,e,c⟩]
theorem six_cov (a b c o z : Pt) (d l : ℝ) (hd : 0≤d) (hd' : d≤1)
    (hl : 0≤l) (hl' : l≤1) :
    coverage (six a b c (mix a b d) (mix c b l) (mix c a l) o) z=wind ⟨a,b,c⟩ z := by
  let D := mix a b d
  let E := mix c b l
  let F := mix c a l
  change coverage (six a b c D E F o) z=_
  have ad := subdiv a b z d hd hd'
  have be := subdiv c b z l hl hl'
  have cf := subdiv c a z l hl hl'
  change ray a D z + ray D b z=_ at ad
  change ray c E z + ray E b z=_ at be
  change ray c F z + ray F a z=_ at cf
  simp only [six,coverage,List.map_cons,List.map_nil,List.sum_cons,List.sum_nil,add_zero,wind]
  linear_combination ad - be + cf + rev o a z + rev o b z + rev o D z + rev o E z +
    rev o F z + rev E F z - rev c b z + rev E b z + rev c E z

theorem local_metrics (L x h : ℝ) (hL : 0<L) (hx : 0<x) (hx' : x<L)
    (hh : 0<h) (hC : x^2+h^2 ≤ L^2) (hC' : (x-L)^2+h^2 ≤ L^2)
    (p : Params) (hp : good L x h p) :
    ∀ t ∈ six A (B L) (C x h) (D x) (E L x h p.1) (F x h p.1) p.2,
      oriented t ∧ (sizeSq t=sqDist A p.2 ∨ sizeSq t=sqDist (B L) p.2 ∨ sizeSq t=(p.1*L)^2) := by
  obtain ⟨⟨⟨y,ad,bd,da,db,fa,eb⟩,l,l',be,fo,af,be',fe,ee⟩,oy⟩ := hp
  have top : sqDist (F x h p.1) (E L x h p.1)=(p.1*L)^2 := by dsimp [sqDist,F,E]; ring
  have hf : sqDist (C x h) (F x h p.1) ≤ (p.1*L)^2 := by
    dsimp [sqDist,F,C]
    calc
      _ = p.1^2*(x^2+h^2) := by ring
      _ ≤ _ := by rw [mul_pow]; exact mul_le_mul_of_nonneg_left hC (sq_nonneg _)
  have he : sqDist (E L x h p.1) (C x h) ≤ (p.1*L)^2 := by
    dsimp [sqDist,E,C]
    calc
      _ = p.1^2*((x-L)^2+h^2) := by ring
      _ ≤ _ := by rw [mul_pow]; exact mul_le_mul_of_nonneg_left hC' (sq_nonneg _)
  intro t ht
  simp only [six,List.mem_cons,List.not_mem_nil,or_false] at ht
  rcases ht with rfl|rfl|rfl|rfl|rfl|rfl
  · constructor
    · change 0<turn p.2 A (D x); rw [turn_cyc]; dsimp [turn,A,D]; nlinarith [mul_pos hx y]
    · left; rw [size_edge _ _ _ _ _,sq_rev p.2 A]
      · simpa only [sq_rev p.2 A] using ad.le
      · simpa only [sq_rev p.2 A] using da.le
  · constructor
    · change 0<turn (B L) p.2 (D x); dsimp [turn,B,D]; nlinarith [mul_pos (sub_pos.mpr hx') y]
    · right; left; apply size_edge
      · simpa only [sq_rev p.2 (D x)] using db.le
      · simpa only [sq_rev (D x) (B L)] using bd.le
  · refine ⟨?_, Or.inr (Or.inl ?_)⟩
    · change 0<turn p.2 (B L) (E L x h p.1); rwa [← turn_cyc]
    · rw [size_edge _ _ _ _ _,sq_rev p.2 (B L)]
      · simpa only [sq_rev p.2 (B L)] using be'.le
      · simpa only [sq_rev p.2 (B L)] using eb.le
  · constructor
    · change 0<turn (E L x h p.1) (F x h p.1) p.2
      dsimp [turn,F,E]; nlinarith [mul_pos (mul_pos l hL) (sub_pos.mpr oy)]
    · right; right
      calc
        _ = sqDist (E L x h p.1) (F x h p.1) := by
          apply size_edge
          · rw [sq_rev (F x h p.1) (E L x h p.1)]; exact fe.le
          · rw [sq_rev (F x h p.1) (E L x h p.1),sq_rev (E L x h p.1) p.2]; exact ee.le
        _ = _ := (sq_rev (F x h p.1) (E L x h p.1)).trans top
  · constructor
    · change 0<turn A p.2 (F x h p.1); rw [turn_cyc]; exact fo
    · left; apply size_edge
      · simpa only [sq_rev p.2 (F x h p.1)] using fa.le
      · simpa only [sq_rev (F x h p.1) A] using af.le
  · constructor
    · change 0<turn (F x h p.1) (E L x h p.1) (C x h)
      dsimp [turn,F,E,C]; nlinarith [mul_pos (mul_pos l hL) (mul_pos l hh)]
    · right; right; rw [size_edge _ _ _ _ _,top] <;> rwa [top]
end
end EqualDiam

namespace EqualDiam
open OMA.S_mo_392596 Filter
noncomputable section
def multiples (ts : List Tile) (m : ℕ) := ∀ t ∈ ts, oriented t ∧ ∃ k : ℕ, 0<k ∧ sizeSq t=((k:ℝ)/m)^2

theorem blocks (a b c : Pt) (ht : oriented ⟨a,b,c⟩) (h1 : sqDist b c ≤ sqDist a b)
    (h2 : sqDist c a ≤ sqDist a b) :
    ∀ᶠ m : ℕ in atTop, ∃ ts, multiples ts m ∧ ∀ z, coverage ts z=wind ⟨a,b,c⟩ z := by
  obtain ⟨L,x,h,u,v,Lpos,xpos,xlt,hpos,unit,wa,wb,wc,shortA,shortB⟩ := frame a b c ht h1 h2
  filter_upwards [rounded_patch L x h xpos xlt hpos] with m hm
  obtain ⟨p,i,j,k,hp,hi,hj,hk,hai,hbj,hek⟩ := hm
  let f := rigid a u v
  let ns := six A (B L) (C x h) (D x) (E L x h p.1) (F x h p.1) p.2
  refine ⟨ns.map (mapped f),?_,?_⟩
  · intro w hw
    obtain ⟨t,hm,rfl⟩ := List.mem_map.mp hw
    obtain ⟨ho,hsize⟩ := local_metrics L x h Lpos xpos xlt hpos shortA shortB p hp _ hm
    refine ⟨?_,?_⟩
    · change 0<turn (rigid a u v t.a) (rigid a u v t.b) (rigid a u v t.c)
      rw [move_turn _ _ _ unit];exact ho
    · rw [move_size _ _ _ unit]
      rcases hsize with hs|hs|hs
      · exact ⟨i,hi,hs.trans hai⟩
      · exact ⟨j,hj,hs.trans hbj⟩
      · exact ⟨k,hk,hs.trans hek⟩
  · intro z
    have hd : D x=mix A (B L) (x/L) := by ext <;> dsimp [D,mix,A,B] <;> field_simp <;> ring
    have he : E L x h p.1 = mix (C x h) (B L) p.1 := by ext <;> dsimp [E,C,B,mix] <;> ring
    have hf : F x h p.1 = mix (C x h) A p.1 := by ext <;> dsimp [F,C,A,mix] <;> ring
    change coverage (six (f A) (f (B L)) (f (C x h)) (f (D x)) (f (E L x h p.1))
      (f (F x h p.1)) (f p.2)) z=_
    change f A=a at wa;change f (B L)=b at wb;change f (C x h)=c at wc
    have mixf (q r : Pt) (t : ℝ) : f (mix q r t)=mix (f q) (f r) t := move_mix _ _ _ _ _ _
    rw [hd,he,hf,mixf,mixf,mixf,wa,wb,wc]
    exact six_cov a b c _ z (x/L) p.1 (by positivity) ((div_le_one Lpos).mpr xlt.le)
      hp.1.2.1.le hp.1.2.2.1.le

theorem uniformize (ts : List Tile) (m : ℕ) (hm : 0 < m) (hmul : multiples ts m) :
    ∃ out, valid ts out (1/m) := by
  induction ts with
  | nil => exact ⟨[],by positivity,by simp,fun _ => rfl⟩
  | cons t ts ih =>
    obtain ⟨ht,k,hk,hs⟩ := hmul t (by simp)
    obtain ⟨first,hc,hf⟩ := refinement t k hk ht
    obtain ⟨rest,hr,rp,rc⟩ := ih (fun s h => hmul s (List.mem_cons_of_mem _ h))
    refine ⟨first++rest,hr,?_,?_⟩
    · intro s h; rcases List.mem_append.mp h with h|h
      · obtain ⟨ho,hsize⟩ := hf s h
        refine ⟨ho,?_⟩; rw [hsize,hs]; have : (k:ℝ)≠0 := by exact_mod_cast hk.ne'
        field_simp
      · exact rp s h
    · intro z; rw [cov_append,hc,rc]; rfl

theorem one (t : Tile) (ht : oriented t) :
    ∀ᶠ m : ℕ in atTop, ∃ out, valid [t] out (1/m) := by
  obtain ⟨a,b,c⟩ := t
  have cover : ∀ᶠ m : ℕ in atTop, ∃ ts, multiples ts m ∧ ∀ z, coverage ts z=wind ⟨a,b,c⟩ z := by
    by_cases h1 : sqDist b c ≤ sqDist a b
    · by_cases h2 : sqDist c a ≤ sqDist a b
      · exact blocks a b c ht h1 h2
      · have h3 := le_of_not_ge h2
        have ho : oriented ⟨c,a,b⟩ := by unfold oriented at *; dsimp at *; rwa [← turn_cyc c a b]
        filter_upwards [blocks c a b ho h3 (h1.trans h3)] with m hm
        obtain ⟨ts,hs,hc⟩ := hm
        exact ⟨ts,hs,fun z => (hc z).trans ((wind_cyc c a b z).symm)⟩
    · have h3 := le_of_not_ge h1
      by_cases h2 : sqDist c a ≤ sqDist b c
      · have ho : oriented ⟨b,c,a⟩ := by unfold oriented at *; dsimp at *; rwa [turn_cyc]
        filter_upwards [blocks b c a ho h2 h3] with m hm
        obtain ⟨ts,hs,hc⟩ := hm
        exact ⟨ts,hs,fun z => (hc z).trans (wind_cyc a b c z)⟩
      · have h4 := le_of_not_ge h2
        have ho : oriented ⟨c,a,b⟩ := by unfold oriented at *; dsimp at *; rwa [←turn_cyc]
        filter_upwards [blocks c a b ho (h3.trans h4) h4] with m hm
        obtain ⟨ts,hs,hc⟩ := hm
        exact ⟨ts,hs,fun z => (hc z).trans ((wind_cyc c a b z).symm)⟩
  filter_upwards [cover,eventually_ge_atTop 1] with m he hm
  obtain ⟨ts,hs,hc⟩ := he
  obtain ⟨out,hd,ho,hcov⟩ := uniformize ts m hm hs
  exact ⟨out,hd,ho,fun z => by rw [hcov,hc];simp [coverage]⟩

theorem allTiles (input : List Tile) (ho : ∀ t∈input,oriented t) :
    ∀ᶠ m : ℕ in atTop, ∃ out, valid input out (1/m) := by
  induction input with
  | nil =>
    filter_upwards [eventually_ge_atTop 1] with m hm
    exact ⟨[],by positivity,by simp,fun _ => rfl⟩
  | cons t ts ih =>
    filter_upwards [one t (ho t (by simp)),ih (fun s h => ho s (List.mem_cons_of_mem _ h))] with m h1 h2
    obtain ⟨p,hp,hor,cov⟩ := h1
    obtain ⟨q,_,hqr,cq⟩ := h2
    refine ⟨p++q,hp,fun s h => (List.mem_append.mp h).elim (hor s) (hqr s),?_⟩
    intro z; rw [cov_append,cov,cq];simp [coverage]

theorem result : type_of% @OMA.S_mo_392596.main := by
  intro input ht
  have h := allTiles input ht
  refine ⟨h,?_⟩
  obtain ⟨m,out,hout⟩ := h.exists
  classical
  let P (n : ℕ) := ∃ (l : List Tile) (d : ℝ), valid input l d ∧ l.length=n
  have ex : ∃ n,P n := ⟨_,out,_,hout,rfl⟩
  obtain ⟨best,d,hbest,hlen⟩ := Nat.find_spec ex
  exact ⟨best,d,hbest,fun other e he => hlen ▸ Nat.find_min' ex ⟨other,e,he,rfl⟩⟩
end
end EqualDiam

theorem OMA.solution : type_of% @OMA.S_mo_392596.main := EqualDiam.result
