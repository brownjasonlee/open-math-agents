import OMAStatements.S_mo_473013
import Mathlib

namespace HexGallery
open OMA.S_mo_473013 Set
abbrev Form := ℝ × ℝ × ℝ
def castForm (q : ℚ × ℚ × ℚ) : Form := (q.1,q.2.1,q.2.2)
def ev (f : Form) (z : Pt) := f.1*z.1+f.2.1*z.2+f.2.2
def first (e : Gate) := toPt (start e)
def last (e : Gate) := toPt (finish e)
def strict (f : Form) (e : Gate) := ev f (first e)<0 ∧ 0<ev f (last e)
def detAt (e : Gate) (z : Pt) := turns (first e) (last e) (z-first e)
def lineForm (p d : Pt) : Form := (-d.2,d.1,d.2*p.1-d.1*p.2)
theorem ev_mix (f : Form) (a b : Pt) (s : ℝ) :
    ev f (mix a b s)=ev f a+s*(ev f b-ev f a) := by dsimp [ev,mix];ring
theorem line_zero (p d : Pt) (t : ℝ) : ev (lineForm p d) (pos p d t)=0 := by dsimp [ev,lineForm,pos];ring
theorem difference (p d : Pt) (e : Gate) :
    ev (lineForm p d) (last e)-ev (lineForm p d) (first e)= - turns (first e) (last e) d := by
  dsimp [ev,lineForm,turns];ring
theorem visit_strict {p d t e} (h : visits p d t e) : strict (lineForm p d) e := by
  obtain ⟨ht,s,hs,hs',eqn⟩ := h
  have a := line_zero p d t
  change pos p d t=mix (first e) (last e) s at eqn
  rw [eqn,ev_mix] at a
  have b := difference p d e
  change turns (first e) (last e) d<0 at ht
  have hp : 0 < ev (lineForm p d) (last e)-ev (lineForm p d) (first e) := by linarith
  exact ⟨by nlinarith [mul_pos hs hp],by nlinarith [mul_pos (sub_pos.mpr hs') hp]⟩
theorem ordered_all {p d es t} (h : ordered p d es t) : ∀ e∈es,strict (lineForm p d) e := by
  induction es generalizing t with
  | nil => simp
  | cons e es ih =>
    obtain ⟨u,_,h1,h2⟩ := h
    exact List.forall_mem_cons.mpr ⟨visit_strict h1,ih h2⟩
theorem open_strict (es : List Gate) : IsOpen {f : Form | ∀ e∈es,strict f e} := by
  induction es with
  | nil => simp
  | cons e es ih =>
    simp only [List.forall_mem_cons,Set.setOf_and]
    apply IsOpen.inter _ ih
    unfold strict;rw [Set.setOf_and];apply IsOpen.inter <;> apply isOpen_lt <;> try unfold ev
    all_goals fun_prop
theorem separates_iff (q : ℚ×ℚ×ℚ) (e : Gate) : separates q e ↔ strict (castForm q) e := by
  unfold separates strict score ev castForm first last toPt
  push_cast
  constructor <;> rintro ⟨a,b⟩ <;> constructor <;> first | exact_mod_cast a | exact_mod_cast b
theorem rational_sep {es : List Gate} {f : Form} (hf : ∀ e∈es,strict f e) :
    ∃ q,∀ e∈es,separates q e := by
  have dr : DenseRange castForm := Rat.denseRange_cast.prodMap
    (Rat.denseRange_cast.prodMap Rat.denseRange_cast)
  obtain ⟨q,hq⟩ := dr.exists_mem_open (open_strict es) ⟨f,hf⟩
  exact ⟨q,fun e he => (separates_iff q e).mpr (hq e he)⟩

def den (f : Form) := f.1^2+f.2.1^2
noncomputable def origin (f : Form) : Pt := (-f.1*f.2.2/den f,-f.2.1*f.2.2/den f)
noncomputable def dir (f : Form) : Pt := (f.2.1/den f,-f.1/den f)
def time (f : Form) (z : Pt) := f.2.1*z.1-f.1*z.2
noncomputable def ratio (f : Form) (e : Gate) := -ev f (first e)/(ev f (last e)-ev f (first e))
noncomputable def hit (f : Form) (e : Gate) := mix (first e) (last e) (ratio f e)

theorem den_pos {f : Form} {e : Gate} (h : strict f e) : 0<den f := by
  by_contra! hh
  have z : f.1=0 := by unfold den at hh;nlinarith [sq_nonneg f.2.1,sq_nonneg f.1]
  have z' : f.2.1=0 := by unfold den at hh;rw [z] at hh;nlinarith [sq_nonneg f.2.1]
  obtain ⟨a,b⟩ := h;simp [ev,z,z'] at a b;linarith

theorem ratio_pos {f e} (h : strict f e) : 0<ratio f e ∧ ratio f e<1 := by
  obtain ⟨h1,h2⟩ := h
  have pos : 0<ev f (last e)-ev f (first e) := by linarith
  exact ⟨div_pos (neg_pos.mpr h1) pos,(div_lt_one pos).mpr (by linarith)⟩
theorem hit_zero {f e} (h : strict f e) : ev f (hit f e)=0 := by
  have hd : ev f (last e)-ev f (first e)≠0 := ne_of_gt (sub_pos.mpr (h.1.trans h.2))
  rw [hit,ev_mix,ratio,div_mul_cancel₀ _ hd];ring
theorem at_time {f : Form} {z : Pt} (hd : 0<den f) (h : ev f z=0) :
    pos (origin f) (dir f) (time f z)=z := by
  have hn:=hd.ne'
  ext <;> dsimp [pos,origin,dir,time] <;> field_simp <;> unfold den ev at * <;>
    first | linear_combination -f.1*h | linear_combination -f.2.1*h
theorem hits {f e} (h : strict f e) : visits (origin f) (dir f) (time f (hit f e)) e := by
  have hd:=den_pos h
  have hr:=ratio_pos h
  refine ⟨?_,ratio f e,hr.1,hr.2,at_time hd (hit_zero h)⟩
  change turns (first e) (last e) (dir f)<0
  have : turns (first e) (last e) (dir f) = (ev f (first e)-ev f (last e))/den f := by
    dsimp [turns,dir,ev];ring
  rw [this];exact div_neg_of_neg_of_pos (sub_neg.mpr (h.1.trans h.2)) hd
theorem det_pos_shift (e : Gate) (p d : Pt) (s t : ℝ) :
    detAt e (pos p d t)-detAt e (pos p d s)=(t-s)*turns (first e) (last e) d := by
  dsimp [detAt,pos,turns];ring
theorem det_mix (e : Gate) (a b : Pt) (s : ℝ) :
    detAt e (mix a b s)=(1-s)*detAt e a+s*detAt e b := by dsimp [detAt,mix,turns];ring
theorem det_same (e : Gate) (s : ℝ) : detAt e (mix (first e) (last e) s)=0 := by
  dsimp [detAt,mix,turns];ring
end HexGallery

namespace HexGallery
open OMA.S_mo_473013
def edge (c : ZPt) (i : Dir) : Gate := ⟨c,i⟩
def shift (c : ZPt) : Pt := (3*c.1,3*c.2)
theorem first_shift (c b : ZPt) (i : Dir) :
    first (edge (c+b) i)=shift c+first (edge b i) := by
  ext <;> simp [first,edge,toPt,start,corner,shift] <;> ring
theorem last_shift (c b : ZPt) (i : Dir) :
    last (edge (c+b) i)=shift c+last (edge b i) := by
  ext <;> simp [last,edge,toPt,finish,corner,shift] <;> ring
theorem det_shift (c b : ZPt) (i : Dir) (z : Pt) :
    detAt (edge (c+b) i) (shift c+z)=detAt (edge b i) z := by
  unfold detAt
  rw [first_shift,last_shift]
  dsimp [turns];ring

def zdet (e : Gate) (z : ZPt) :=
  ((finish e).1-(start e).1)*(z.2-(start e).2)-((finish e).2-(start e).2)*(z.1-(start e).1)
theorem det_int (e : Gate) (z : ZPt) : detAt e (toPt z)=(zdet e z:ℝ) := by
  simp [detAt,first,last,toPt,zdet,turns]
theorem ztable : ∀ i j : Dir, let e:=edge 0 i; let f:=edge (step i) j
    (start e=finish f ∧ finish e=start f) ∨
    (0≤zdet f (start e) ∧ 0≤zdet f (finish e) ∧ 0<zdet f (start e)+zdet f (finish e)) := by decide
theorem table (i j : Dir) : let e:=edge 0 i; let f:=edge (step i) j
    (first e=last f ∧ last e=first f) ∨
    (0≤detAt f (first e) ∧ 0≤detAt f (last e) ∧ 0<detAt f (first e)+detAt f (last e)) := by
  rcases ztable i j with ⟨a,b⟩|⟨a,b,c⟩
  · exact Or.inl ⟨congrArg toPt a,congrArg toPt b⟩
  · right
    unfold first last
    rw [det_int,det_int]
    exact ⟨by exact_mod_cast a,by exact_mod_cast b,by exact_mod_cast c⟩

theorem local_table (c : ZPt) (i j : Dir) : let e:=edge c i;let f:=edge (c+step i) j
    (first e=last f ∧ last e=first f) ∨
    (0≤detAt f (first e) ∧ 0≤detAt f (last e) ∧ 0<detAt f (first e)+detAt f (last e)) := by
  dsimp only
  have h1 : first (edge c i)=shift c+first (edge 0 i) := by simpa using first_shift c 0 i
  have h2 : last (edge c i)=shift c+last (edge 0 i) := by simpa using last_shift c 0 i
  rw [h1,h2,det_shift,det_shift,first_shift c (step i),last_shift c (step i)]
  simpa using table i j

theorem advances {c i j f} (h : strict f (edge c i)) (h' : strict f (edge (c+step i) j)) :
    time f (hit f (edge c i)) < time f (hit f (edge (c+step i) j)) := by
  let a:=edge c i;let b:=edge (c+step i) j
  change time f (hit f a)<time f (hit f b)
  have ha : strict f a:=h;have hb : strict f b:=h'
  have side : 0 < detAt b (hit f a) := by
    rw [hit,det_mix]
    rcases local_table c i j with ⟨hx,_⟩|⟨hp,hq,ht⟩
    · have e1:=ha.1;have e2:=hb.2
      change first a=last b at hx;rw [hx] at e1;linarith
    · have hr:=ratio_pos ha
      change 0≤detAt b (first a) at hp;change 0≤detAt b (last a) at hq
      change 0<detAt b (first a)+detAt b (last a) at ht
      rcases hp.eq_or_lt with he|he
      · rw [←he] at ht ⊢;simp only [mul_zero,zero_add] at ht ⊢;exact mul_pos hr.1 ht
      · exact add_pos_of_pos_of_nonneg (mul_pos (sub_pos.mpr hr.2) he) (mul_nonneg hr.1.le hq)
  have hzero : detAt b (hit f b)=0 := det_same b _
  have eqn := det_pos_shift b (origin f) (dir f) (time f (hit f a)) (time f (hit f b))
  rw [at_time (den_pos ha) (hit_zero ha), at_time (den_pos hb) (hit_zero hb),hzero] at eqn
  have ht := (hits hb).1
  change turns (first b) (last b) (dir f)<0 at ht
  by_contra! hn
  nlinarith [mul_nonneg_of_nonpos_of_nonpos (sub_nonpos.mpr hn) ht.le]

theorem run_after {c i f} (ds : List Dir) (h : strict f (edge c i))
    (hall : ∀ e∈gates (c+step i) ds,strict f e) :
    ordered (origin f) (dir f) (gates (c+step i) ds) (time f (hit f (edge c i))) := by
  induction ds generalizing c i with
  | nil => trivial
  | cons j ds ih =>
    have hn := hall (edge (c+step i) j) (by simp [gates,edge])
    exact ⟨_,advances h hn,hits hn,ih hn (fun e he => hall e (List.mem_cons_of_mem _ he))⟩

theorem run {c} (ds : List Dir) {f} (h : ∀ e∈gates c ds,strict f e) :
    ∃ p d t,ordered p d (gates c ds) t := by
  cases ds with
  | nil => exact ⟨0,0,0,trivial⟩
  | cons i ds =>
    have hf := h (edge c i) (by simp [gates,edge])
    exact ⟨_,_,time f (hit f (edge c i))-1,time f (hit f (edge c i)),by linarith,hits hf,
      run_after ds hf (fun e he => h e (List.mem_cons_of_mem _ he))⟩
end HexGallery

namespace HexGallery
open OMA.S_mo_473013
def ax (i : Dir) : ℤ := 2*(step i).1+(step i).2
def ay (i : Dir) : ℤ := (step i).1+2*(step i).2
def amt (i : Dir) (c : ZPt) : ℤ := ax i*c.1 +ay i*c.2
def readWall (i : Dir) (x : Pt) : ℝ := (ax i:ℝ)*x.1+(ay i:ℝ)*x.2
def tag (e : Gate) := (e.side,amt e.side (start e))
def radius (c : ZPt) : ℤ := c.1.natAbs+c.2.natAbs
def cap (c : ZPt) : ℤ := 9*radius c+15

theorem constants : ∀ i j : Dir, |ax i|≤2 ∧ |ay i|≤2 ∧ |amt i (vtx j)|≤3 ∧ |amt i (step j)|≤2 ∧
  (vtx (i+1)).1-(vtx i).1= -(ay i) ∧ (vtx (i+1)).2-(vtx i).2=ax i := by decide
theorem corner_amt (i j : Dir) (c : ZPt) : amt i (corner c j)=3*amt i c+amt i (vtx j) := by
  dsimp [amt,corner];ring
theorem amt_add (i : Dir) (c q : ZPt) : amt i (c+q)=amt i c+amt i q := by
  dsimp [amt];ring
theorem at_corner (i : Dir) (z : ZPt) : readWall i (toPt z)=(amt i z:ℝ) := by simp [amt,readWall,toPt]
theorem covered_radius (i : Dir) (z : ZPt) : |amt i z|≤2*radius z := by
  obtain ⟨ha,hb,_⟩ := constants i i
  unfold amt radius
  calc _ ≤ |ax i*z.1|+|ay i*z.2| := abs_add_le .. 
       _ ≤ 2*|z.1|+2*|z.2| := by rw [abs_mul,abs_mul];gcongr
       _ = _ := by simp only [Int.natCast_natAbs,mul_add]
theorem bound_corner (i j : Dir) (c : ZPt) : |amt i (corner c j)|≤3*|amt i c|+3 := by
  rw [corner_amt]
  calc _ ≤ |3*amt i c|+|amt i (vtx j)| := abs_add_le ..
       _ ≤ _ := by rw [abs_mul];norm_num;linarith [(constants i j).2.2.1]

theorem interp_bound {a b s B : ℝ} (ha : |a|≤B) (hb : |b|≤B) (hs : 0 ≤ s) (hs' : s≤1) :
    |a+s*(b-a)|≤B := by
  rw [abs_le] at ha hb ⊢
  constructor
  · nlinarith [mul_nonneg (sub_nonneg.mpr ha.1) (sub_nonneg.mpr hs'),mul_nonneg (sub_nonneg.mpr hb.1) hs]
  · nlinarith [mul_nonneg (sub_nonneg.mpr ha.2) (sub_nonneg.mpr hs'),mul_nonneg (sub_nonneg.mpr hb.2) hs]
theorem amt_mix (i : Dir) (a b : ZPt) (s : ℝ) :
    readWall i (mix (toPt a) (toPt b) s)=(amt i a:ℝ)+s*((amt i b:ℝ)-(amt i a:ℝ)) := by
  dsimp [readWall,amt,mix,toPt];push_cast;ring
theorem pos_amt (i : Dir) (p d : Pt) (t : ℝ) : readWall i (pos p d t)=readWall i p+t*readWall i d := by
  dsimp [readWall,pos];ring
theorem same_level (e : Gate) : amt e.side (finish e)=amt e.side (start e) := by
  obtain ⟨_,_,_,_,hx,hy⟩ := constants e.side e.side
  unfold amt finish start corner;dsimp
  linear_combination ax e.side*hx+ay e.side*hy
theorem trans_dir (e : Gate) (d : Pt) : turns (first e) (last e) d= -readWall e.side d := by
  obtain ⟨_,_,_,_,hx,hy⟩ := constants e.side e.side
  have h1 : ((vtx (e.side+1)).1:ℝ)-(vtx e.side).1= -(ay e.side:ℝ) := by exact_mod_cast hx
  have h2 : ((vtx (e.side+1)).2:ℝ)-(vtx e.side).2= (ax e.side:ℝ) := by exact_mod_cast hy
  dsimp [turns,first,last,start,finish,corner,toPt,readWall];push_cast
  linear_combination d.2*h1-d.1*h2
theorem visit_level {p d u e} (h : visits p d u e) : readWall e.side (pos p d u)=(tag e).2 := by
  obtain ⟨_,s,_,_,hs⟩ := h
  rw [hs,amt_mix,same_level];simp [tag]
theorem visit_trans {p d u e} (h : visits p d u e) : 0<readWall e.side d := by
  have h' : turns (first e) (last e) d<0:=h.1;rw [trans_dir] at h';linarith
theorem visit_bound {p d u e} (h : visits p d u e) (i : Dir) :
    |readWall i (pos p d u)| ≤ (3*|amt i e.room|+3:ℤ) := by
  obtain ⟨_,s,hs,hs',eqn⟩ := h
  rw [eqn,amt_mix]
  apply interp_bound _ _ hs.le hs'.le
  · exact_mod_cast bound_corner i e.side e.room
  · exact_mod_cast bound_corner i (e.side+1) e.room
theorem last_bound {p d u e} (h : visits p d u e) (i : Dir) :
    |readWall i (pos p d u)| ≤ (cap (e.room+step e.side):ℝ) := by
  apply (visit_bound h i).trans;exact_mod_cast (show 3*|amt i e.room|+3≤cap (e.room+step e.side) from by
    have add:=amt_add i e.room (step e.side)
    have tri:=abs_sub (amt i (e.room+step e.side)) (amt i (step e.side))
    rw [add,add_sub_cancel_right] at tri
    have rr:=covered_radius i (e.room+step e.side)
    rw [←add] at tri
    unfold cap;linarith [(constants i e.side).2.2.2.1,abs_nonneg (amt i (e.room+step e.side))])
end HexGallery

namespace HexGallery
open OMA.S_mo_473013
abbrev Event := Gate × ℝ
theorem events {p d es t} (h : ordered p d es t) : ∃ xs : List Event,
    xs.map Prod.fst=es ∧ xs.Pairwise (fun a b => a.2<b.2) ∧
    ∀ z∈xs,t<z.2 ∧ visits p d z.2 z.1 := by
  induction es generalizing t with
  | nil => exact ⟨[],rfl,.nil,by simp⟩
  | cons e es ih =>
    obtain ⟨u,hu,hv,hr⟩ := h
    obtain ⟨xs,hmap,hp,hx⟩ := ih hr
    refine ⟨(e,u)::xs,by simp [hmap],List.pairwise_cons.mpr ⟨fun b hb => (hx b hb).1,hp⟩,?_⟩
    exact List.forall_mem_cons.mpr ⟨⟨hu,hv⟩,fun z hz => ⟨hu.trans (hx z hz).1,(hx z hz).2⟩⟩

theorem gates_head (c : ZPt) (ds : List Dir) {e : Gate} (h : (gates c ds).head?=some e) : e.room=c := by
  cases ds with
  | nil => simp [gates] at h
  | cons i ds => simpa [gates] using congrArg (Option.map Gate.room) h.symm

theorem gates_last (c : ZPt) (ds : List Dir) {e : Gate} (h : (gates c ds).getLast?=some e) :
    e.room+step e.side=dest c ds := by
  induction ds generalizing c with
  | nil => simp [gates] at h
  | cons i ds ih =>
    cases ds with
    | nil => simp [gates] at h;subst e;rfl
    | cons j ds =>
      apply ih (c+step i)
      exact h
theorem gates_len (c : ZPt) (ds : List Dir) : (gates c ds).length=ds.length := by
  induction ds generalizing c with
  | nil => rfl
  | cons i ds ih => simp [gates,ih]

theorem distinct_tags {p d} (xs : List Event) (pair : xs.Pairwise (fun a b => a.2<b.2))
    (h : ∀ z∈xs,visits p d z.2 z.1) : (xs.map (fun z => tag z.1)).Nodup := by
  change (xs.map _).Pairwise (·≠·)
  rw [List.pairwise_map]
  apply pair.imp_of_mem
  intro a b ha hb hab same
  have i : a.1.side=b.1.side:=congrArg Prod.fst same
  have j : (tag a.1).2=(tag b.1).2:=congrArg Prod.snd same
  have h1:=visit_level (h a ha);have h2:=visit_level (h b hb)
  have pos:=visit_trans (h b hb)
  rw [pos_amt,i,j] at h1;rw [pos_amt] at h2
  nlinarith [mul_pos (sub_pos.mpr hab) pos]

theorem range_line (i : Dir) (p d : Pt) {s t u B : ℝ} (hs : s≤u) (ht : u≤t)
    (h1 : |readWall i (pos p d s)|≤B) (h2 : |readWall i (pos p d t)|≤B) :
    |readWall i (pos p d u)|≤B := by
  simp only [pos_amt,abs_le] at *
  rcases le_total 0 (readWall i d) with hd|hd
  · constructor <;> nlinarith [mul_nonneg (sub_nonneg.mpr hs) hd,mul_nonneg (sub_nonneg.mpr ht) hd]
  · constructor <;> nlinarith [mul_nonpos_of_nonneg_of_nonpos (sub_nonneg.mpr hs) hd,
      mul_nonpos_of_nonneg_of_nonpos (sub_nonneg.mpr ht) hd]

theorem bounded {p d t ds} (h : ordered p d (gates 0 ds) t) : ds.length≤limit (dest 0 ds) := by
  obtain ⟨xs,hm,hp,hx⟩ := events h
  have len : xs.length=ds.length := by simpa [gates_len] using congrArg List.length hm
  by_cases hn : xs=[]
  · simp [hn] at len;omega
  let a := xs.head hn
  let b := xs.getLast hn
  have ah : (gates 0 ds).head?=some a.1 := by rw [←hm,List.head?_map,List.head?_eq_some_head hn];rfl
  have bh : (gates 0 ds).getLast?=some b.1 := by rw [←hm,List.getLast?_map,List.getLast?_eq_some_getLast hn];rfl
  have ar := gates_head 0 ds ah
  have br := gates_last 0 ds bh
  let c:=dest 0 ds
  have cap0 : 3≤cap c := by unfold cap radius;omega
  have adm := (hx a (List.head_mem hn)).2
  have bdm := (hx b (List.getLast_mem hn)).2
  let q : Event → Dir × ℤ := fun z => tag z.1
  let pool : Finset (Dir × ℤ) := Finset.univ ×ˢ Finset.Icc (-(cap c)) (cap c)
  have inc : (xs.map q).toFinset⊆pool := by
    intro z hz
    obtain ⟨v,hv,rfl⟩ := List.mem_map.mp (List.mem_toFinset.mp hz)
    let i:=v.1.side
    have firstbd := visit_bound adm i
    rw [ar] at firstbd
    simp [amt] at firstbd
    have lastbd := last_bound bdm i
    rw [br] at lastbd
    have pairle := hp.imp (fun {s u} hsu => le_of_lt hsu)
    letI : Std.Refl (fun s u : Event => s.2≤u.2) := ⟨fun _ => le_rfl⟩
    have h1 : a.2≤v.2 := pairle.rel_head hv
    have h2 : v.2≤b.2 := pairle.rel_getLast hv
    have B : |readWall i (pos p d v.2)|≤(cap c:ℝ) := range_line i p d h1 h2
      (firstbd.trans (by simpa only [Int.cast_ofNat] using (Int.cast_le (R:=ℝ)).mpr cap0)) lastbd
    change |readWall v.1.side (pos p d v.2)|≤(cap c:ℝ) at B
    rw [visit_level (hx v hv).2] at B
    have H : |(q v).2|≤cap c := by exact_mod_cast B
    simpa [pool,abs_le] using (abs_le.mp H)
  have nd := distinct_tags xs hp (fun z hz => (hx z hz).2)
  have card := Finset.card_le_card inc
  rw [List.toFinset_card_of_nodup nd,List.length_map,len] at card
  dsimp [pool] at card
  rw [Finset.card_product,Finset.card_univ,Fintype.card_fin,Int.card_Icc] at card
  have E : (cap c+1- -cap c).toNat=18*(c.1.natAbs+c.2.natAbs)+31 := by
    unfold cap radius;omega
  rw [E] at card;exact card
end HexGallery

namespace HexGallery
open OMA.S_mo_473013
theorem result : type_of% @OMA.S_mo_473013.main := by
  intro c a
  constructor
  · rintro ⟨ds,hm,p,d,t,h⟩
    obtain ⟨q,hq⟩ := rational_sep (ordered_all h)
    exact ⟨ds,hm.1 ▸ bounded h,hm,q,hq⟩
  · rintro ⟨ds,_,hm,q,hq⟩
    exact ⟨ds,hm,run ds (f:=castForm q) (fun e he => (separates_iff q e).mp (hq e he))⟩
end HexGallery

namespace FanAlgorithm
open Finset
class RealCoeff (K : Type*) [Field K] [LinearOrder K] [IsStrictOrderedRing K] where
  embed : K →+* ℝ
  inc : StrictMono embed
noncomputable instance : RealCoeff ℚ := ⟨Rat.castHom ℝ, Rat.cast_strictMono⟩
noncomputable instance : RealCoeff ℝ := ⟨RingHom.id ℝ,strictMono_id⟩
variable {K : Type*} [Field K] [LinearOrder K] [IsStrictOrderedRing K] [RealCoeff K]
abbrev E := RealCoeff.embed (K:=K)
theorem embed_pos (k : K) : 0<E k ↔ 0<k := by
  simpa using (RealCoeff.inc (K:=K)).lt_iff_lt (a:=0) (b:=k)
theorem embed_neg (k : K) : E k<0 ↔ k<0 := by
  simpa using (RealCoeff.inc (K:=K)).lt_iff_lt (a:=k) (b:=0)
theorem embed_nonneg (k : K) : 0≤E k ↔ 0≤k := by
  simpa using (RealCoeff.inc (K:=K)).le_iff_le (a:=0) (b:=k)
structure Row (K : Type*) (n : ℕ) where
  a : Fin n → K
  b : K
  deriving DecidableEq
def val {n} (r : Row K n) (x : Fin n → ℝ) : ℝ := E r.b + ∑ i, E (r.a i)*x i
def good {n} (rs : List (Row K n)) (x : Fin n → ℝ) := ∀ r∈rs,0≤val r x
def tail {n} (r : Row K (n+1)) : Row K n := ⟨fun i => r.a i.succ, r.b⟩
def head {n} (r : Row K (n+1)) := r.a 0
def combine {n} (r s : Row K (n+1)) : Row K n :=
  ⟨fun i => -head s * r.a i.succ + head r * s.a i.succ, -head s * r.b + head r * s.b⟩
def project {n} (rs : List (Row K (n+1))) :=
  ((rs.filter (fun r => decide (head r=0))).map tail) ++
  (rs.filter (fun r => decide (0<head r))).flatMap (fun r =>
    (rs.filter (fun s => decide (head s<0))).map (combine r))

theorem head_tail {n} (r : Row K (n+1)) (v : ℝ) (x : Fin n → ℝ) :
    val r (Fin.cons v x)=E (head r)*v+val (tail r) x := by
  simp [val,head,tail,Fin.sum_univ_succ];ring

theorem comb_val {n} (r s : Row K (n+1)) (x : Fin n → ℝ) :
    val (combine r s) x= -(E (head s))*val (tail r) x + (E (head r))*val (tail s) x := by
  simp only [val, combine, tail, map_add, map_mul, map_neg, add_mul, mul_add,
    Finset.sum_add_distrib,←mul_assoc,Finset.mul_sum]
  ring_nf

theorem project_iff {n} (rs : List (Row K (n+1))) (x : Fin n → ℝ) :
    good (project rs) x ↔
    (∀ r ∈ rs,head r=0 → 0≤ val (tail r) x) ∧
    (∀ r ∈ rs,0<head r → ∀ s∈rs,head s<0 →
      0≤ -(E (head s))*val (tail r) x + (E (head r))*val (tail s) x) := by
  simp only [good,project,List.mem_append,List.mem_map,List.mem_filter,List.mem_flatMap,
    decide_eq_true_eq]
  constructor
  · intro h
    exact ⟨fun r hr hz => h _ (Or.inl ⟨r,⟨hr,hz⟩,rfl⟩),fun r hr hp s hs hn =>
      (comb_val r s x) ▸ h _ (Or.inr ⟨r,⟨hr,hp⟩,s,⟨hs,hn⟩,rfl⟩)⟩
  · rintro ⟨hz,hp⟩ t (⟨r,⟨hr,h0⟩,rfl⟩|⟨r,⟨hr,h1⟩,s,⟨hs,h2⟩,rfl⟩)
    · exact hz r hr h0
    · rw [comb_val]; exact hp r hr h1 s hs h2

theorem gap (ls us : List ℝ) (h : ∀ l∈ls, ∀ u∈us,l≤u) :
    ∃ v : ℝ,(∀ l∈ls,l≤v) ∧ (∀ u∈us,v≤u) := by
  classical
  by_cases hl : ls.toFinset.Nonempty
  · exact ⟨ls.toFinset.max' hl,fun l h' => Finset.le_max' _ l (List.mem_toFinset.mpr h'),
      fun u hu => h _ (List.mem_toFinset.mp (Finset.max'_mem _ hl)) u hu⟩
  · by_cases hu : us.toFinset.Nonempty
    · exact ⟨us.toFinset.min' hu,fun l h' => (hl ⟨l,List.mem_toFinset.mpr h'⟩).elim,
        fun u h' => Finset.min'_le _ u (List.mem_toFinset.mpr h')⟩
    · exact ⟨0,fun l h' => (hl ⟨l,List.mem_toFinset.mpr h'⟩).elim,
        fun u h' => (hu ⟨u,List.mem_toFinset.mpr h'⟩).elim⟩

theorem eliminate {n} (rs : List (Row K (n+1))) (x : Fin n → ℝ) :
    good (project rs) x ↔ ∃ v,good rs (Fin.cons v x) := by
  rw [project_iff]
  constructor
  · rintro ⟨hz,hp⟩
    let bound (r : Row K (n+1)) := -val (tail r) x/(E (head r))
    let lows := (rs.filter (fun r => decide (0<head r))).map bound
    let ups := (rs.filter (fun r => decide (head r<0))).map bound
    have sep : ∀ l∈lows, ∀ u∈ups,l≤u := by
      intro l hl u hu
      obtain ⟨r,hr,rfl⟩ := List.mem_map.mp hl
      obtain ⟨s,hs,rfl⟩ := List.mem_map.mp hu
      simp only [List.mem_filter,decide_eq_true_eq] at hr hs
      have a := (embed_pos _).mpr hr.2
      have b : (E (head s))<0 := (embed_neg _).mpr hs.2
      change -val _ _ / _ ≤ -val _ _ / _
      rw [div_le_iff₀ a, mul_comm, ← mul_div_assoc, le_div_iff_of_neg b]
      nlinarith [hp r hr.1 hr.2 s hs.1 hs.2]
    obtain ⟨v,hlo,hup⟩ := gap lows ups sep
    refine ⟨v,fun r hr => ?_⟩
    rw [head_tail]
    rcases lt_trichotomy (head r) 0 with hn|he|hp'
    · have b : (E (head r))<0 := (embed_neg _).mpr hn
      have h := hup (bound r) (List.mem_map.mpr ⟨r,List.mem_filter.mpr ⟨hr,by simpa using hn⟩,rfl⟩)
      change v ≤ -val _ _ / _ at h
      rw [le_div_iff_of_neg b] at h
      nlinarith
    · simpa [he] using hz r hr he
    · have b : 0<(E (head r)) := (embed_pos _).mpr hp'
      have h := hlo (bound r) (List.mem_map.mpr ⟨r,List.mem_filter.mpr ⟨hr,by simpa using hp'⟩,rfl⟩)
      change -val _ _ / _ ≤ v at h
      rw [div_le_iff₀ b] at h
      nlinarith
  · rintro ⟨v,h⟩
    constructor
    · intro r hr h0
      simpa [head_tail,h0] using h r hr
    · intro r hr h1 s hs h2
      have a : 0<(E (head r)) := (embed_pos _).mpr h1
      have b : (E (head s))<0 := (embed_neg _).mpr h2
      have u := h r hr;have w := h s hs;rw [head_tail] at u w
      nlinarith [mul_nonneg u (neg_nonneg.mpr b.le),mul_nonneg w a.le]

def trim {n} (rs : List (Row K n)) : List (Row K n) :=
  (rs.filter (fun r => !(decide (∀ i,r.a i=0) && decide (0≤r.b)))).dedup

theorem trim_spec {n} (rs : List (Row K n)) (x : Fin n → ℝ) :
    good (trim rs) x ↔ good rs x := by
  constructor
  · intro h r hr
    by_cases e : (∀ i,r.a i=0) ∧ 0≤r.b
    · simpa [val,e.1] using (embed_nonneg _).mpr e.2
    · apply h
      by_cases h0 : ∀ i,r.a i=0
      · have hn : ¬ 0≤r.b := fun hb => e ⟨h0,hb⟩
        simp [trim,hr,h0,hn]
      · simp [trim,hr,h0]
  · intro h r hr
    exact h _ (List.mem_filter.mp (List.mem_dedup.mp hr)).1

def feasible : (n : ℕ) → List (Row K n) → Bool
  | 0,rs => rs.all (fun r => decide (0≤r.b))
  | n+1,rs => feasible n (trim (project rs))

theorem feasible_spec (n) (rs : List (Row K n)) :
    feasible n rs=true ↔ ∃ x,good rs x := by
  induction n with
  | zero =>
    simp only [feasible,List.all_eq_true,decide_eq_true_eq]
    constructor
    · exact fun h => ⟨Fin.elim0,fun r hr => by simpa [val] using ((embed_nonneg _).mpr (h r hr))⟩
    · rintro ⟨x,h⟩ r hr
      have e := h r hr;simpa [val,embed_nonneg] using e
  | succ n ih =>
    rw [feasible,ih]
    simp only [trim_spec]
    constructor
    · rintro ⟨x,h⟩;obtain ⟨v,hv⟩ := (eliminate rs x).mp h;exact ⟨_,hv⟩
    · rintro ⟨x,h⟩;exact ⟨Fin.tail x,(eliminate rs _).mpr ⟨x 0,by simpa using h⟩⟩
end FanAlgorithm

namespace HexGallery
open OMA.S_mo_473013 FanAlgorithm
def wallRow (z : ZPt) (k : ℚ) : Row ℚ 3 := ⟨![k*z.1,k*z.2,k],-1⟩
def affRows (es : List Gate) := es.flatMap (fun e => [wallRow (start e) (-1),wallRow (finish e) 1])
def passes (es : List Gate) := feasible 3 (affRows es)
def rationalValues (f : ℚ×ℚ×ℚ) : Fin 3 → ℝ := ![(f.1:ℝ),(f.2.1:ℝ),(f.2.2:ℝ)]
def toForm (x : Fin 3 → ℝ) : Form := (x 0,x 1,x 2)
theorem wall_val (x : Fin 3 → ℝ) (z : ZPt) (k : ℚ) :
    val (wallRow z k) x= -1+(k:ℝ)*ev (toForm x) (toPt z) := by
  simp [val,wallRow,ev,toForm,toPt,Fin.sum_univ_succ,E,RealCoeff.embed]
  ring
theorem rows_spec (es : List Gate) (x : Fin 3 → ℝ) :
    good (affRows es) x ↔ ∀ e∈es,ev (toForm x) (first e)≤ -1 ∧ 1≤ev (toForm x) (last e) := by
  constructor
  · intro h e he
    have a:=h (wallRow (start e) (-1)) (List.mem_flatMap.mpr ⟨e,he,by simp⟩)
    have b:=h (wallRow (finish e) 1) (List.mem_flatMap.mpr ⟨e,he,by simp⟩)
    rw [wall_val] at a b
    unfold first last;norm_num at a b;constructor <;> linarith
  · intro h r hr
    obtain ⟨e,he,hr⟩ := List.mem_flatMap.mp hr
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hr
    obtain ⟨a,b⟩:=h e he;unfold first at a;unfold last at b
    rcases hr with rfl|rfl <;> rw [wall_val] <;> norm_num <;> linarith

theorem uniform_pos (l : List ℝ) (h : ∀ a∈l,0<a) : ∃ k:ℝ,0<k ∧ ∀ a∈l,1≤k*a := by
  induction l with
  | nil => exact ⟨1,by norm_num,by simp⟩
  | cons a as ih =>
    obtain ⟨ha,hb⟩ := List.forall_mem_cons.mp h
    obtain ⟨k,hk,hr⟩ := ih hb
    refine ⟨max k (1/a),hk.trans_le (le_max_left ..),List.forall_mem_cons.mpr ⟨?_,?_⟩⟩
    · calc 1 = (1/a)*a := (div_mul_cancel₀ 1 ha.ne').symm
           _ ≤ _ := mul_le_mul_of_nonneg_right (le_max_right ..) ha.le
    · intro b he;exact (hr b he).trans (mul_le_mul_of_nonneg_right (le_max_left ..) (hb b he).le)

theorem passes_spec (es : List Gate) : passes es=true ↔ ∃ f,∀ e∈es,separates f e := by
  rw [passes,feasible_spec]
  constructor
  · rintro ⟨x,h⟩
    apply rational_sep (f:=toForm x)
    intro e he;obtain ⟨a,b⟩ := (rows_spec es x).mp h e he
    exact ⟨a.trans_lt (by norm_num),(by norm_num : (0:ℝ)<1).trans_le b⟩
  · rintro ⟨q,h⟩
    let f:=castForm q
    let l := es.flatMap (fun e => [-ev f (first e),ev f (last e)])
    have pos : ∀ a∈l,0<a := by
      intro a ha;obtain ⟨e,he,hv⟩:=List.mem_flatMap.mp ha
      obtain ⟨h1,h2⟩:=(separates_iff q e).mp (h e he)
      simp only [List.mem_cons,List.not_mem_nil,or_false] at hv
      rcases hv with rfl|rfl
      · exact neg_pos.mpr h1
      · exact h2
    obtain ⟨k,_,hm⟩:=uniform_pos l pos
    let x : Fin 3 → ℝ := ![k*f.1,k*f.2.1,k*f.2.2]
    refine ⟨x,(rows_spec es x).mpr ?_⟩
    intro e he
    have a:=hm (-ev f (first e)) (List.mem_flatMap.mpr ⟨e,he,by simp⟩)
    have b:=hm (ev f (last e)) (List.mem_flatMap.mpr ⟨e,he,by simp⟩)
    have evk (z : Pt) : ev (toForm x) z=k*ev f z := by simp [toForm,x,ev];ring
    rw [evk,evk];constructor <;> linarith

theorem finite_test (c : ZPt) (a : ZPt × ZPt) : realized c a ↔ ∃ ds : List Dir,
    ds.length≤limit c ∧ productMatches c a ds ∧ passes (gates 0 ds)=true := by simp_rw [passes_spec];exact result c a
end HexGallery

theorem OMA.solution : type_of% @OMA.S_mo_473013.main := HexGallery.result
