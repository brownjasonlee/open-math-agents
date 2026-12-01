import OMAStatements.S_oeis_a118767

/-!
# A fixed point of the greedy one-edit permutation above 100 million

The witness is 100000207. All smaller decimal widths are traversed by reusing
walks on blocks of fixed-width suffixes. Within a leading-prefix block, two
numbers have edit distance one exactly when they differ at one suffix digit.
If all earlier numbers have been used, each legal internal step is also the
global least available edit. Each cached walk proves its length, final suffix,
and the entire set it has visited. The last 208 choices are checked explicitly.

Sources: the registered statement, OEIS A118763 (Reinhard Zumkeller), and the
fixed-point question of Joshua Zucker in OEIS A118767. The numerical cross-check
uses the tables of Robert G. Wilson v and Michael S. Branicky; the proof below
establishes the prefix from zero independently of those tables.
-/

-- Realizing a finite greedy prefix and checking individual decimal edits

open OMA.S_oeis_a118767
namespace FixedPoint

def Reach (n x : ℕ) (V : ℕ → Prop) : Prop :=
  ∃ a, GreedyPrefix a n ∧ a n = x ∧ ∀ y, V y ↔ ∃ i ≤ n, a i = y

theorem Reach.step {n x y V} (h : Reach n x V)
    (hy : IsLeast {k | ¬ V k ∧ OneEdit (decimalDigits x) (decimalDigits k)} y) :
    Reach (n+1) y (fun k => k = y ∨ V k) := by
  obtain ⟨a, ⟨ha0, ha⟩, hax, hv⟩ := h
  let b := fun j => if j ≤ n then a j else y
  have hb (j : ℕ) (hj : j ≤ n) : b j = a j := if_pos hj
  have hby : b (n+1) = y := if_neg (by omega)
  refine ⟨b, ⟨(hb 0 (by omega)).trans ha0, ?_⟩, hby, ?_⟩
  · intro j hj
    by_cases hj' : j < n
    · have he : {k : ℕ | (∀ i ≤ j, b i ≠ k) ∧ OneEdit (decimalDigits (b j)) (decimalDigits k)} =
          {k : ℕ | (∀ i ≤ j, a i ≠ k) ∧ OneEdit (decimalDigits (a j)) (decimalDigits k)} := by
        ext k
        simp only [Set.mem_ofPred_eq, hb j (by omega)]
        constructor <;> rintro ⟨hp, he⟩ <;> refine ⟨?_, he⟩ <;> intro i hi <;>
          simpa only [hb i (by omega : i ≤ n)] using hp i hi
      rw [he, hb (j+1) (by omega)]
      exact ha j hj'
    · have : j = n := by omega
      subst j
      have he : {k : ℕ | (∀ i ≤ n, b i ≠ k) ∧ OneEdit (decimalDigits (b n)) (decimalDigits k)} =
          {k : ℕ | ¬ V k ∧ OneEdit (decimalDigits x) (decimalDigits k)} := by
        ext k
        simp only [Set.mem_ofPred_eq, hb n le_rfl, hax, hv, not_exists, not_and]
        constructor <;> rintro ⟨hp, he⟩ <;> refine ⟨?_, he⟩ <;> intro i hi <;>
          simpa only [hb i hi] using hp i hi
      rwa [he, hby]
  · intro k
    constructor
    · rintro (rfl | hk)
      · exact ⟨n+1, le_rfl, hby⟩
      · obtain ⟨i, hi, rfl⟩ := (hv k).1 hk
        exact ⟨i, by omega, hb i hi⟩
    · rintro ⟨i, hi, rfl⟩
      by_cases hin : i ≤ n
      · exact Or.inr ((hv _).2 ⟨i, hin, (hb i hin).symm⟩)
      · left
        exact if_neg hin

def forms (xs : List ℕ) : List (List ℕ) :=
  (List.range (xs.length+1)).flatMap fun j =>
    let a := xs.take j
    let b := xs.drop j
    (List.range 10).map (fun d => a ++ d :: b) ++
    match b with
    | [] => []
    | _ :: bs => [a ++ bs] ++ (List.range 10).map (fun d => a ++ d :: bs)

theorem digitsSmall (y : ℕ) (t : ℕ) (ht : t ∈ decimalDigits y) : t < 10 := by
  by_cases h : y=0
  · simp [decimalDigits,h] at ht
    omega
  · simp [decimalDigits,h] at ht
    exact Nat.digits_lt_base (by decide) ht

theorem forms_complete {x y : ℕ} (h : OneEdit (decimalDigits x) (decimalDigits y)) :
    decimalDigits y ∈ forms (decimalDigits x) := by
  obtain ⟨a,b,d,h | h | h⟩ := h
  · obtain ⟨hx,hy⟩ := h
    have hd : d < 10 := digitsSmall y d (by simp [hy])
    rw [hx,hy,forms,List.mem_flatMap]
    refine ⟨a.length, by simp, ?_⟩
    simp [hd]
  · obtain ⟨hx,hy⟩ := h
    rw [hx,hy,forms,List.mem_flatMap]
    refine ⟨a.length, by simp, ?_⟩
    simp
  · obtain ⟨e,_,hx,hy⟩ := h
    have he : e < 10 := digitsSmall y e (by simp [hy])
    rw [hx,hy,forms,List.mem_flatMap]
    refine ⟨a.length, by simp, ?_⟩
    simp [he]

def value (ds : List ℕ) := Nat.ofDigits 10 ds.reverse

theorem value_digits (y : ℕ) : value (decimalDigits y) = y := by
  by_cases h : y=0 <;> simp [decimalDigits, value, h, Nat.ofDigits_digits]

def editB : List ℕ → List ℕ → Bool
  | [], [] => false
  | [], ys => decide (ys.length = 1)
  | xs, [] => decide (xs.length = 1)
  | x::xs, y::ys => decide (xs = y::ys ∨ x::xs = ys ∨ (x ≠ y ∧ xs = ys)) ||
      (decide (x=y) && editB xs ys)

theorem editB_sound {xs ys} (h : editB xs ys) : OneEdit xs ys := by
  induction xs generalizing ys with
  | nil =>
    cases ys with
    | nil => contradiction
    | cons y ys =>
      cases ys <;> simp [editB] at h
      exact ⟨[], [], y, Or.inl ⟨rfl, rfl⟩⟩
  | cons x xs ih =>
    cases ys with
    | nil =>
      cases xs <;> simp [editB] at h
      exact ⟨[], [], x, Or.inr (Or.inl ⟨rfl,rfl⟩)⟩
    | cons y ys =>
      simp only [editB, Bool.or_eq_true, decide_eq_true_eq, Bool.and_eq_true] at h
      rcases h with (h | h | ⟨hne, rfl⟩) | ⟨rfl,h⟩
      · exact ⟨[],xs,x,Or.inr (Or.inl ⟨rfl,h.symm⟩)⟩
      · exact ⟨[],ys,y,Or.inl ⟨h,rfl⟩⟩
      · exact ⟨[],xs,x,Or.inr (Or.inr ⟨y,hne,rfl,rfl⟩)⟩
      · obtain ⟨a,b,d,hh⟩ := ih h
        refine ⟨x::a,b,d,?_⟩
        simpa only [List.cons_append, List.cons.injEq, true_and] using hh


def Vis (b : ℕ) (seen : List ℕ) (k : ℕ) : Prop := k < b ∨ k ∈ seen

def testStep (b : ℕ) (seen : List ℕ) (x y : ℕ) : Bool :=
  decide (b ≤ y ∧ y ∉ seen) && editB (decimalDigits x) (decimalDigits y) &&
  (forms (decimalDigits x)).all fun xs =>
    let k := value xs
    decide (y ≤ k ∨ k < b ∨ k ∈ seen)

theorem step_ok {b seen x y n} (h : Reach n x (Vis b seen)) (ht : testStep b seen x y) :
    Reach (n+1) y (Vis b (y::seen)) := by
  simp only [testStep, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true] at ht
  rcases ht with ⟨⟨⟨hle,hn⟩,he⟩,hmin⟩
  have hr := h.step (y := y) (by
    refine ⟨⟨by simp [Vis, not_lt.mpr hle, hn], editB_sound he⟩, ?_⟩
    intro k hk
    have hm := hmin _ (forms_complete hk.2)
    simp only [value_digits] at hm
    exact hm.resolve_right hk.1)
  convert hr using 2
  simp [Vis, or_left_comm]

def testTail (b : ℕ) (seen : List ℕ) (x : ℕ) : List ℕ → Bool
  | [] => true
  | y::ys => testStep b seen x y && testTail b (y::seen) y ys

def lastValue (x : ℕ) : List ℕ → ℕ
  | [] => x
  | y::ys => lastValue y ys

theorem tail_ok {b seen x n} (ys : List ℕ) (hr : Reach n x (Vis b seen))
    (ht : testTail b seen x ys) :
    ∃ V, Reach (n+ys.length) (lastValue x ys) V := by
  induction ys generalizing seen x n with
  | nil => exact ⟨_, by simpa [lastValue] using hr⟩
  | cons y ys ih =>
    obtain ⟨ha,hb⟩ := Bool.and_eq_true_iff.mp ht
    obtain ⟨V,hV⟩ := ih (step_ok hr ha) hb
    exact ⟨V, by simpa [lastValue, Nat.add_assoc, Nat.add_comm, Nat.add_left_comm] using hV⟩
end FixedPoint

-- Lifting a greedy walk from one contiguous block into a larger graph

open OMA.S_oeis_a118767
namespace FixedPoint

abbrev Pred := ℕ → Prop
abbrev Adj := ℕ → ℕ → Prop

inductive Walk (E : Adj) (x : ℕ) (V : Pred) : ℕ → ℕ → Pred → Prop where
  | nil : Walk E x V 0 x V
  | snoc {n z W y} : Walk E x V n z W →
      IsLeast {k | ¬ W k ∧ E z k} y →
      Walk E x V (n+1) y (fun k => k=y ∨ W k)

theorem Walk.thenWalk {E x V n y W m z U}
    (h : Walk E x V n y W) (g : Walk E y W m z U) : Walk E x V (n+m) z U := by
  induction g with
  | nil => simpa using h
  | snoc _ hs ih => exact ih.snoc hs

theorem Walk.realize {x V n y W j} (w : Walk (fun u v => OneEdit (decimalDigits u) (decimalDigits v)) x V n y W)
    (h : Reach j x V) : Reach (j+n) y W := by
  induction w with
  | nil => simpa using h
  | snoc _ hs ih => exact ih.step hs

def liftV (base cap : ℕ) (outer V : Pred) (k : ℕ) : Prop :=
  k < base ∨ (if k < base+cap then V (k-base) else outer k)

theorem Walk.lift {E F : Adj} {base cap x n y V W} {outer : Pred}
    (hb : ∀ a b, E a b → a < cap ∧ b < cap)
    (hc : ∀ a < cap, ∀ b < cap, F (base+a) (base+b) ↔ E a b)
    (hx : x < cap) (w : Walk E x V n y W) :
    Walk F (base+x) (liftV base cap outer V) n (base+y) (liftV base cap outer W) := by
  induction w with
  | nil => exact .nil
  | @snoc n z W y prev hs ih =>
    have hz := (hb z y hs.1.2).1
    have hy := (hb z y hs.1.2).2
    have step : IsLeast {k | ¬ liftV base cap outer W k ∧ F (base+z) k} (base+y) := by
      constructor
      · refine ⟨?_,(hc z hz y hy).2 hs.1.2⟩
        simpa [liftV,hy] using hs.1.1
      · intro k hk
        by_contra! hlt
        have hbase : base ≤ k := by
          by_contra! hlow
          exact hk.1 (Or.inl hlow)
        obtain ⟨j,rfl⟩ := Nat.exists_eq_add_of_le hbase
        have hj : j < cap := by omega
        have hw : ¬ W j := by simpa [liftV,hj] using hk.1
        have := hs.2 ⟨hw,(hc z hz j hj).1 hk.2⟩
        omega
    have ht := ih.snoc step
    convert ht using 2
    rename_i k
    by_cases hlow : k < base
    · simp [liftV, hlow]
    · have heq : (k-base=y) ↔ k=base+y := by omega
      by_cases hhigh : k<base+cap
      · simp [liftV, hlow, hhigh, heq]
      · have hne : k ≠ base+y := by omega
        simp [liftV, hlow, hhigh, hne]

end FixedPoint

-- Fixed-width suffixes and substitutions

open OMA.S_oeis_a118767
namespace FixedPoint

def padded : ℕ → ℕ → List ℕ
  | 0, _ => []
  | w+1, x => x / 10^w :: padded w (x % 10^w)

@[simp] theorem padded_length (w x) : (padded w x).length = w := by
  induction w generalizing x <;> simp [padded, *]

theorem value_cons (a : ℕ) (s : List ℕ) :
    value (a::s) = a * 10^s.length + value s := by
  simp [value, Nat.ofDigits_append, Nat.mul_comm, Nat.add_comm]

theorem padded_value (w x : ℕ) (hx : x < 10^w) : value (padded w x) = x := by
  induction w generalizing x with
  | zero => simp_all [padded,value]
  | succ w ih =>
    rw [padded,value_cons,padded_length,ih _ (Nat.mod_lt _ (by positivity))]
    exact Nat.div_add_mod' _ _

theorem padded_small {w x d : ℕ} (hx : x < 10^w) (hd : d ∈ padded w x) : d < 10 := by
  induction w generalizing x with
  | zero => simp [padded] at hd
  | succ w ih =>
    rcases List.mem_cons.mp hd with rfl | hd
    · exact (Nat.div_lt_iff_lt_mul (by positivity)).2 (by simpa [pow_succ, Nat.mul_comm] using hx)
    · exact ih (Nat.mod_lt _ (by positivity)) hd

def change (xs ys : List ℕ) : Prop :=
  ∃ (p t : List ℕ) (a b : ℕ), a ≠ b ∧ xs=p++a::t ∧ ys=p++b::t

theorem edit_iff_change {xs ys} (h : xs.length=ys.length) : OneEdit xs ys ↔ change xs ys := by
  constructor
  · rintro ⟨p,t,a,⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨b,hn,rfl,rfl⟩⟩
    · simp at h
    · simp at h
    · exact ⟨p,t,a,b,hn,rfl,rfl⟩
  · rintro ⟨p,t,a,b,hn,rfl,rfl⟩
    exact ⟨p,t,a,Or.inr (Or.inr ⟨b,hn,rfl,rfl⟩)⟩

theorem change_cons {xs ys} {d : ℕ} : change (d::xs) (d::ys) ↔ change xs ys := by
  constructor
  · rintro ⟨p,t,a,b,hn,hx,hy⟩
    cases p <;> simp_all [List.cons_append]
    rename_i c rest
    exact ⟨rest,t,a,b,hn,rfl,rfl⟩
  · rintro ⟨p,t,a,b,hn,rfl,rfl⟩
    exact ⟨d::p,t,a,b,hn,rfl,rfl⟩

def Edge (w : ℕ) (x y : ℕ) : Prop :=
  x < 10^w ∧ y < 10^w ∧ change (padded w x) (padded w y)

theorem edgeBounds (w x y) (h : Edge w x y) : x < 10^w ∧ y < 10^w := ⟨h.1,h.2.1⟩

theorem childPadded (w a x : ℕ) (hx : x < 10^w) :
    padded (w+1) (a*10^w+x) = a :: padded w x := by
  have hp : 0 < 10^w := by positivity
  rw [Nat.add_comm (a*10^w) x, Nat.mul_comm a (10^w)]
  simp [padded, Nat.add_mul_div_left _ _ hp, Nat.div_eq_of_lt hx, Nat.mod_eq_of_lt hx]

theorem childEdge (w a : ℕ) (ha : a<10) (x : ℕ) (hx : x<10^w) (y : ℕ) (hy : y<10^w) :
    Edge (w+1) (a*10^w+x) (a*10^w+y) ↔ Edge w x y := by
  have hb (t : ℕ) (ht : t < 10^w) : a*10^w+t < 10^(w+1) := by
    rw [pow_succ, Nat.mul_comm (10^w) 10]
    calc
      _ < (a+1)*10^w := by rw [Nat.add_mul,one_mul]; omega
      _ ≤ _ := Nat.mul_le_mul_right _ ha
  simp [Edge,hb _ hx,hb _ hy,childPadded _ _ _ hx,childPadded _ _ _ hy,change_cons,hx,hy]

end FixedPoint

-- Checking a substitution and completing the earliest unfinished child block

namespace FixedPoint

def replacements (xs : List ℕ) : List (List ℕ) :=
  (List.range xs.length).flatMap fun i =>
    (List.range 10).map fun d => xs.take i ++ d :: xs.drop (i+1)

theorem mem_replacements {xs ys} (h : change xs ys) (small : ∀ d ∈ ys, d<10) :
    ys ∈ replacements xs := by
  obtain ⟨p,t,a,b,_,rfl,rfl⟩ := h
  have hb : b<10 := small _ (by simp)
  apply List.mem_flatMap.mpr
  refine ⟨p.length,by simp,?_⟩
  exact List.mem_map.mpr ⟨b,List.mem_range.mpr hb,by simp⟩

def checkSub (w lo : ℕ) (ms : List ℕ) (x y : ℕ) :=
  decide (x<10^w ∧ y<10^w ∧ lo≤y ∧ y∉ms) &&
  editB (padded w x) (padded w y) &&
  (replacements (padded w x)).all fun s =>
    decide (y ≤ value s ∨ value s < lo ∨ value s ∈ ms)

theorem takeSub {w lo ms x y start V n}
    (h : Walk (Edge w) start V n x (Vis lo ms)) (ok : checkSub w lo ms x y) :
    Walk (Edge w) start V (n+1) y (Vis lo (y::ms)) := by
  simp only [checkSub, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true] at ok
  obtain ⟨⟨⟨hx,hy,hl,hm⟩,he⟩,hmin⟩ := ok
  have hs := h.snoc (y:=y) (by
    refine ⟨⟨by simp [Vis,not_lt.mpr hl,hm], hx, hy, (edit_iff_change (by simp)).1 (editB_sound he)⟩, ?_⟩
    intro k hk
    obtain ⟨hu,_,hk',hc⟩ := hk
    have ht := hmin _ (mem_replacements hc (fun _ hd => padded_small hk' hd))
    simp only [padded_value _ _ hk'] at ht
    exact ht.resolve_right hu)
  convert hs using 2
  simp [Vis, or_left_comm]

def inner (b c : ℕ) (ms : List ℕ) :=
  (ms.filter fun k => decide (b≤k ∧ k<b+c)).map (·-b)
def remaining (c : ℕ) (ms : List ℕ) := ms.filter fun k => decide (c≤k)

theorem liftIn (b c : ℕ) (ms : List ℕ) :
    liftV b c (Vis b ms) (Vis 0 (inner b c ms)) = Vis b ms := by
  funext k
  apply propext
  by_cases hl : k<b
  · simp [liftV,Vis,hl]
  by_cases hh : k<b+c
  · simp [liftV,Vis,hl,hh,inner]
    constructor
    · rintro ⟨a,⟨hm,ha,_⟩,he⟩
      have : a=k := by omega
      simpa [this] using hm
    · intro hm
      exact ⟨k,⟨hm,by omega,hh⟩,rfl⟩
  · simp [liftV,Vis,hl,hh]

theorem liftOut (b c : ℕ) (ms : List ℕ) :
    liftV b c (Vis b ms) (Vis c []) = Vis (b+c) (remaining (b+c) ms) := by
  funext k
  apply propext
  by_cases hl : k<b <;> by_cases hh : k<b+c <;>
    simp [liftV, Vis, remaining, hl, hh] <;> omega

theorem takeChild {w a ms n x V j last out} (ha : a<10) (hl : last<10^w)
    (h : Walk (Edge (w+1)) x V n (a*10^w+last) (Vis (a*10^w) ms))
    (child : Walk (Edge w) last (Vis 0 (inner (a*10^w) (10^w) ms)) j out (Vis (10^w) [])) :
    Walk (Edge (w+1)) x V (n+j) (a*10^w+out) (Vis (a*10^w+10^w) (remaining (a*10^w+10^w) ms)) := by
  have hw := child.lift (outer := Vis (a*10^w) ms) (edgeBounds w) (childEdge w a ha) hl
  rw [liftIn,liftOut] at hw
  exact h.thenWalk hw

theorem advanceOne {w x V n y b ms} (h : Walk (Edge w) x V n y (Vis b ms)) (hb : b∈ms) :
    Walk (Edge w) x V n y (Vis (b+1) (remaining (b+1) ms)) := by
  have he : Vis (b+1) (remaining (b+1) ms) = Vis b ms := by
    funext k
    apply propext
    by_cases hk : k=b
    · subst k
      simp [Vis,hb]
    · by_cases hlt : k < b
      · have hlt2 : k<b+1 := by omega
        simp [Vis,hlt,hlt2]
      · have hge : b+1 ≤ k := by omega
        simp [Vis,remaining,hlt,show b < k by omega,not_lt.mpr hge]
  rwa [he]

end FixedPoint

-- Identifying a leading-digit block with the registered decimal representations

open OMA.S_oeis_a118767
namespace FixedPoint

theorem block_digits {w a x : ℕ} (h1 : 0<a) (h2 : a<10) (hx : x<10^w) :
    decimalDigits (a*10^w+x) = a :: padded w x := by
  let ds := a :: padded w x
  have hval : value ds = a*10^w+x := by simp [ds,value_cons,padded_value w x hx]
  have hsmall : ∀ d ∈ ds.reverse, d<10 := by
    intro d hd
    rcases List.mem_cons.mp (List.mem_reverse.mp hd) with rfl | ht
    · exact h2
    · exact padded_small hx ht
  have hlast (h : ds.reverse ≠ []) : ds.reverse.getLast h ≠ 0 := by simpa [ds] using h1.ne'
  have hz : a*10^w+x ≠ 0 := by positivity
  rw [decimalDigits, if_neg hz, ← hval]
  exact congrArg List.reverse (Nat.digits_ofDigits 10 (by decide) ds.reverse hsmall hlast) |>.trans (List.reverse_reverse _)

theorem outerEdge {w a : ℕ} (ha : 0<a) (hb : a<10) (x : ℕ) (hx : x<10^w) (y : ℕ) (hy : y<10^w) :
    OneEdit (decimalDigits (a*10^w+x)) (decimalDigits (a*10^w+y)) ↔ Edge w x y := by
  rw [block_digits ha hb hx,block_digits ha hb hy,edit_iff_change (by simp),change_cons]
  simp [Edge,hx,hy]

theorem useBlock {a w ms i j last out} (ha : 0<a) (hb : a<10) (hl : last<10^w)
    (h : Reach i (a*10^w+last) (Vis (a*10^w) ms))
    (wc : Walk (Edge w) last (Vis 0 (inner (a*10^w) (10^w) ms)) j out (Vis (10^w) [])) :
    Reach (i+j) (a*10^w+out) (Vis (a*10^w+10^w) (remaining (a*10^w+10^w) ms)) := by
  have q := wc.lift (F:= fun u v => OneEdit (decimalDigits u) (decimalDigits v)) (base:=a*10^w) (outer:= Vis (a*10^w) ms) (edgeBounds w) (outerEdge ha hb) hl
  rw [liftIn,liftOut] at q
  exact q.realize h

theorem zeroReach : Reach 0 0 (Vis 1 []) := by
  refine ⟨fun _ => 0, ⟨rfl, by simp⟩, rfl, ?_⟩
  intro y
  simp [Vis]
  omega

end FixedPoint

-- Certified suffix walks of width 0

namespace FixedPoint
theorem case_0_0 : Walk (Edge 0) 0 (Vis 0 [0]) 0 0 (Vis 1 []) := by
  have h : Walk (Edge 0) 0 (Vis 0 [0]) 0 0 (Vis 0 [0]) := .nil
  exact advanceOne h (by decide)

end FixedPoint

-- Certified suffix walks of width 1

namespace FixedPoint
theorem case_1_0 : Walk (Edge 1) 9 (Vis 0 [9]) 9 8 (Vis 10 []) := by
  have h0 : Walk (Edge 1) 9 (Vis 0 [9]) 0 9 (Vis 0 [9]) := .nil
  have h1 : Walk (Edge 1) 9 (Vis 0 [9]) 1 0 (Vis 0 [0,9]) := takeSub (y:=0) h0 (by decide +kernel)
  have h2 : Walk (Edge 1) 9 (Vis 0 [9]) 1 0 (Vis 1 [9]) := takeChild (w:=0) (a:=0) (last:=0) (by decide) (by decide) h1 case_0_0
  have h3 : Walk (Edge 1) 9 (Vis 0 [9]) 2 1 (Vis 1 [1,9]) := takeSub (y:=1) h2 (by decide +kernel)
  have h4 : Walk (Edge 1) 9 (Vis 0 [9]) 2 1 (Vis 2 [9]) := takeChild (w:=0) (a:=1) (last:=0) (by decide) (by decide) h3 case_0_0
  have h5 : Walk (Edge 1) 9 (Vis 0 [9]) 3 2 (Vis 2 [2,9]) := takeSub (y:=2) h4 (by decide +kernel)
  have h6 : Walk (Edge 1) 9 (Vis 0 [9]) 3 2 (Vis 3 [9]) := takeChild (w:=0) (a:=2) (last:=0) (by decide) (by decide) h5 case_0_0
  have h7 : Walk (Edge 1) 9 (Vis 0 [9]) 4 3 (Vis 3 [3,9]) := takeSub (y:=3) h6 (by decide +kernel)
  have h8 : Walk (Edge 1) 9 (Vis 0 [9]) 4 3 (Vis 4 [9]) := takeChild (w:=0) (a:=3) (last:=0) (by decide) (by decide) h7 case_0_0
  have h9 : Walk (Edge 1) 9 (Vis 0 [9]) 5 4 (Vis 4 [4,9]) := takeSub (y:=4) h8 (by decide +kernel)
  have h10 : Walk (Edge 1) 9 (Vis 0 [9]) 5 4 (Vis 5 [9]) := takeChild (w:=0) (a:=4) (last:=0) (by decide) (by decide) h9 case_0_0
  have h11 : Walk (Edge 1) 9 (Vis 0 [9]) 6 5 (Vis 5 [5,9]) := takeSub (y:=5) h10 (by decide +kernel)
  have h12 : Walk (Edge 1) 9 (Vis 0 [9]) 6 5 (Vis 6 [9]) := takeChild (w:=0) (a:=5) (last:=0) (by decide) (by decide) h11 case_0_0
  have h13 : Walk (Edge 1) 9 (Vis 0 [9]) 7 6 (Vis 6 [6,9]) := takeSub (y:=6) h12 (by decide +kernel)
  have h14 : Walk (Edge 1) 9 (Vis 0 [9]) 7 6 (Vis 7 [9]) := takeChild (w:=0) (a:=6) (last:=0) (by decide) (by decide) h13 case_0_0
  have h15 : Walk (Edge 1) 9 (Vis 0 [9]) 8 7 (Vis 7 [7,9]) := takeSub (y:=7) h14 (by decide +kernel)
  have h16 : Walk (Edge 1) 9 (Vis 0 [9]) 8 7 (Vis 8 [9]) := takeChild (w:=0) (a:=7) (last:=0) (by decide) (by decide) h15 case_0_0
  have h17 : Walk (Edge 1) 9 (Vis 0 [9]) 9 8 (Vis 8 [8,9]) := takeSub (y:=8) h16 (by decide +kernel)
  have h18 : Walk (Edge 1) 9 (Vis 0 [9]) 9 8 (Vis 9 [9]) := takeChild (w:=0) (a:=8) (last:=0) (by decide) (by decide) h17 case_0_0
  have h19 : Walk (Edge 1) 9 (Vis 0 [9]) 9 8 (Vis 10 []) := advanceOne h18 (by decide)
  exact h19

theorem case_1_1 : Walk (Edge 1) 8 (Vis 0 [8]) 9 9 (Vis 10 []) := by
  have h0 : Walk (Edge 1) 8 (Vis 0 [8]) 0 8 (Vis 0 [8]) := .nil
  have h1 : Walk (Edge 1) 8 (Vis 0 [8]) 1 0 (Vis 0 [0,8]) := takeSub (y:=0) h0 (by decide +kernel)
  have h2 : Walk (Edge 1) 8 (Vis 0 [8]) 1 0 (Vis 1 [8]) := takeChild (w:=0) (a:=0) (last:=0) (by decide) (by decide) h1 case_0_0
  have h3 : Walk (Edge 1) 8 (Vis 0 [8]) 2 1 (Vis 1 [1,8]) := takeSub (y:=1) h2 (by decide +kernel)
  have h4 : Walk (Edge 1) 8 (Vis 0 [8]) 2 1 (Vis 2 [8]) := takeChild (w:=0) (a:=1) (last:=0) (by decide) (by decide) h3 case_0_0
  have h5 : Walk (Edge 1) 8 (Vis 0 [8]) 3 2 (Vis 2 [2,8]) := takeSub (y:=2) h4 (by decide +kernel)
  have h6 : Walk (Edge 1) 8 (Vis 0 [8]) 3 2 (Vis 3 [8]) := takeChild (w:=0) (a:=2) (last:=0) (by decide) (by decide) h5 case_0_0
  have h7 : Walk (Edge 1) 8 (Vis 0 [8]) 4 3 (Vis 3 [3,8]) := takeSub (y:=3) h6 (by decide +kernel)
  have h8 : Walk (Edge 1) 8 (Vis 0 [8]) 4 3 (Vis 4 [8]) := takeChild (w:=0) (a:=3) (last:=0) (by decide) (by decide) h7 case_0_0
  have h9 : Walk (Edge 1) 8 (Vis 0 [8]) 5 4 (Vis 4 [4,8]) := takeSub (y:=4) h8 (by decide +kernel)
  have h10 : Walk (Edge 1) 8 (Vis 0 [8]) 5 4 (Vis 5 [8]) := takeChild (w:=0) (a:=4) (last:=0) (by decide) (by decide) h9 case_0_0
  have h11 : Walk (Edge 1) 8 (Vis 0 [8]) 6 5 (Vis 5 [5,8]) := takeSub (y:=5) h10 (by decide +kernel)
  have h12 : Walk (Edge 1) 8 (Vis 0 [8]) 6 5 (Vis 6 [8]) := takeChild (w:=0) (a:=5) (last:=0) (by decide) (by decide) h11 case_0_0
  have h13 : Walk (Edge 1) 8 (Vis 0 [8]) 7 6 (Vis 6 [6,8]) := takeSub (y:=6) h12 (by decide +kernel)
  have h14 : Walk (Edge 1) 8 (Vis 0 [8]) 7 6 (Vis 7 [8]) := takeChild (w:=0) (a:=6) (last:=0) (by decide) (by decide) h13 case_0_0
  have h15 : Walk (Edge 1) 8 (Vis 0 [8]) 8 7 (Vis 7 [7,8]) := takeSub (y:=7) h14 (by decide +kernel)
  have h16 : Walk (Edge 1) 8 (Vis 0 [8]) 8 7 (Vis 8 [8]) := takeChild (w:=0) (a:=7) (last:=0) (by decide) (by decide) h15 case_0_0
  have h17 : Walk (Edge 1) 8 (Vis 0 [8]) 8 7 (Vis 9 []) := advanceOne h16 (by decide)
  have h18 : Walk (Edge 1) 8 (Vis 0 [8]) 9 9 (Vis 9 [9]) := takeSub (y:=9) h17 (by decide +kernel)
  have h19 : Walk (Edge 1) 8 (Vis 0 [8]) 9 9 (Vis 10 []) := takeChild (w:=0) (a:=9) (last:=0) (by decide) (by decide) h18 case_0_0
  exact h19

theorem case_1_2 : Walk (Edge 1) 9 (Vis 0 [9,8]) 8 7 (Vis 10 []) := by
  have h0 : Walk (Edge 1) 9 (Vis 0 [9,8]) 0 9 (Vis 0 [9,8]) := .nil
  have h1 : Walk (Edge 1) 9 (Vis 0 [9,8]) 1 0 (Vis 0 [0,9,8]) := takeSub (y:=0) h0 (by decide +kernel)
  have h2 : Walk (Edge 1) 9 (Vis 0 [9,8]) 1 0 (Vis 1 [9,8]) := takeChild (w:=0) (a:=0) (last:=0) (by decide) (by decide) h1 case_0_0
  have h3 : Walk (Edge 1) 9 (Vis 0 [9,8]) 2 1 (Vis 1 [1,9,8]) := takeSub (y:=1) h2 (by decide +kernel)
  have h4 : Walk (Edge 1) 9 (Vis 0 [9,8]) 2 1 (Vis 2 [9,8]) := takeChild (w:=0) (a:=1) (last:=0) (by decide) (by decide) h3 case_0_0
  have h5 : Walk (Edge 1) 9 (Vis 0 [9,8]) 3 2 (Vis 2 [2,9,8]) := takeSub (y:=2) h4 (by decide +kernel)
  have h6 : Walk (Edge 1) 9 (Vis 0 [9,8]) 3 2 (Vis 3 [9,8]) := takeChild (w:=0) (a:=2) (last:=0) (by decide) (by decide) h5 case_0_0
  have h7 : Walk (Edge 1) 9 (Vis 0 [9,8]) 4 3 (Vis 3 [3,9,8]) := takeSub (y:=3) h6 (by decide +kernel)
  have h8 : Walk (Edge 1) 9 (Vis 0 [9,8]) 4 3 (Vis 4 [9,8]) := takeChild (w:=0) (a:=3) (last:=0) (by decide) (by decide) h7 case_0_0
  have h9 : Walk (Edge 1) 9 (Vis 0 [9,8]) 5 4 (Vis 4 [4,9,8]) := takeSub (y:=4) h8 (by decide +kernel)
  have h10 : Walk (Edge 1) 9 (Vis 0 [9,8]) 5 4 (Vis 5 [9,8]) := takeChild (w:=0) (a:=4) (last:=0) (by decide) (by decide) h9 case_0_0
  have h11 : Walk (Edge 1) 9 (Vis 0 [9,8]) 6 5 (Vis 5 [5,9,8]) := takeSub (y:=5) h10 (by decide +kernel)
  have h12 : Walk (Edge 1) 9 (Vis 0 [9,8]) 6 5 (Vis 6 [9,8]) := takeChild (w:=0) (a:=5) (last:=0) (by decide) (by decide) h11 case_0_0
  have h13 : Walk (Edge 1) 9 (Vis 0 [9,8]) 7 6 (Vis 6 [6,9,8]) := takeSub (y:=6) h12 (by decide +kernel)
  have h14 : Walk (Edge 1) 9 (Vis 0 [9,8]) 7 6 (Vis 7 [9,8]) := takeChild (w:=0) (a:=6) (last:=0) (by decide) (by decide) h13 case_0_0
  have h15 : Walk (Edge 1) 9 (Vis 0 [9,8]) 8 7 (Vis 7 [7,9,8]) := takeSub (y:=7) h14 (by decide +kernel)
  have h16 : Walk (Edge 1) 9 (Vis 0 [9,8]) 8 7 (Vis 8 [9,8]) := takeChild (w:=0) (a:=7) (last:=0) (by decide) (by decide) h15 case_0_0
  have h17 : Walk (Edge 1) 9 (Vis 0 [9,8]) 8 7 (Vis 9 [9]) := advanceOne h16 (by decide)
  have h18 : Walk (Edge 1) 9 (Vis 0 [9,8]) 8 7 (Vis 10 []) := advanceOne h17 (by decide)
  exact h18

theorem case_1_3 : Walk (Edge 1) 7 (Vis 0 [7]) 9 9 (Vis 10 []) := by
  have h0 : Walk (Edge 1) 7 (Vis 0 [7]) 0 7 (Vis 0 [7]) := .nil
  have h1 : Walk (Edge 1) 7 (Vis 0 [7]) 1 0 (Vis 0 [0,7]) := takeSub (y:=0) h0 (by decide +kernel)
  have h2 : Walk (Edge 1) 7 (Vis 0 [7]) 1 0 (Vis 1 [7]) := takeChild (w:=0) (a:=0) (last:=0) (by decide) (by decide) h1 case_0_0
  have h3 : Walk (Edge 1) 7 (Vis 0 [7]) 2 1 (Vis 1 [1,7]) := takeSub (y:=1) h2 (by decide +kernel)
  have h4 : Walk (Edge 1) 7 (Vis 0 [7]) 2 1 (Vis 2 [7]) := takeChild (w:=0) (a:=1) (last:=0) (by decide) (by decide) h3 case_0_0
  have h5 : Walk (Edge 1) 7 (Vis 0 [7]) 3 2 (Vis 2 [2,7]) := takeSub (y:=2) h4 (by decide +kernel)
  have h6 : Walk (Edge 1) 7 (Vis 0 [7]) 3 2 (Vis 3 [7]) := takeChild (w:=0) (a:=2) (last:=0) (by decide) (by decide) h5 case_0_0
  have h7 : Walk (Edge 1) 7 (Vis 0 [7]) 4 3 (Vis 3 [3,7]) := takeSub (y:=3) h6 (by decide +kernel)
  have h8 : Walk (Edge 1) 7 (Vis 0 [7]) 4 3 (Vis 4 [7]) := takeChild (w:=0) (a:=3) (last:=0) (by decide) (by decide) h7 case_0_0
  have h9 : Walk (Edge 1) 7 (Vis 0 [7]) 5 4 (Vis 4 [4,7]) := takeSub (y:=4) h8 (by decide +kernel)
  have h10 : Walk (Edge 1) 7 (Vis 0 [7]) 5 4 (Vis 5 [7]) := takeChild (w:=0) (a:=4) (last:=0) (by decide) (by decide) h9 case_0_0
  have h11 : Walk (Edge 1) 7 (Vis 0 [7]) 6 5 (Vis 5 [5,7]) := takeSub (y:=5) h10 (by decide +kernel)
  have h12 : Walk (Edge 1) 7 (Vis 0 [7]) 6 5 (Vis 6 [7]) := takeChild (w:=0) (a:=5) (last:=0) (by decide) (by decide) h11 case_0_0
  have h13 : Walk (Edge 1) 7 (Vis 0 [7]) 7 6 (Vis 6 [6,7]) := takeSub (y:=6) h12 (by decide +kernel)
  have h14 : Walk (Edge 1) 7 (Vis 0 [7]) 7 6 (Vis 7 [7]) := takeChild (w:=0) (a:=6) (last:=0) (by decide) (by decide) h13 case_0_0
  have h15 : Walk (Edge 1) 7 (Vis 0 [7]) 7 6 (Vis 8 []) := advanceOne h14 (by decide)
  have h16 : Walk (Edge 1) 7 (Vis 0 [7]) 8 8 (Vis 8 [8]) := takeSub (y:=8) h15 (by decide +kernel)
  have h17 : Walk (Edge 1) 7 (Vis 0 [7]) 8 8 (Vis 9 []) := takeChild (w:=0) (a:=8) (last:=0) (by decide) (by decide) h16 case_0_0
  have h18 : Walk (Edge 1) 7 (Vis 0 [7]) 9 9 (Vis 9 [9]) := takeSub (y:=9) h17 (by decide +kernel)
  have h19 : Walk (Edge 1) 7 (Vis 0 [7]) 9 9 (Vis 10 []) := takeChild (w:=0) (a:=9) (last:=0) (by decide) (by decide) h18 case_0_0
  exact h19

theorem case_1_4 : Walk (Edge 1) 9 (Vis 0 [9,7]) 8 8 (Vis 10 []) := by
  have h0 : Walk (Edge 1) 9 (Vis 0 [9,7]) 0 9 (Vis 0 [9,7]) := .nil
  have h1 : Walk (Edge 1) 9 (Vis 0 [9,7]) 1 0 (Vis 0 [0,9,7]) := takeSub (y:=0) h0 (by decide +kernel)
  have h2 : Walk (Edge 1) 9 (Vis 0 [9,7]) 1 0 (Vis 1 [9,7]) := takeChild (w:=0) (a:=0) (last:=0) (by decide) (by decide) h1 case_0_0
  have h3 : Walk (Edge 1) 9 (Vis 0 [9,7]) 2 1 (Vis 1 [1,9,7]) := takeSub (y:=1) h2 (by decide +kernel)
  have h4 : Walk (Edge 1) 9 (Vis 0 [9,7]) 2 1 (Vis 2 [9,7]) := takeChild (w:=0) (a:=1) (last:=0) (by decide) (by decide) h3 case_0_0
  have h5 : Walk (Edge 1) 9 (Vis 0 [9,7]) 3 2 (Vis 2 [2,9,7]) := takeSub (y:=2) h4 (by decide +kernel)
  have h6 : Walk (Edge 1) 9 (Vis 0 [9,7]) 3 2 (Vis 3 [9,7]) := takeChild (w:=0) (a:=2) (last:=0) (by decide) (by decide) h5 case_0_0
  have h7 : Walk (Edge 1) 9 (Vis 0 [9,7]) 4 3 (Vis 3 [3,9,7]) := takeSub (y:=3) h6 (by decide +kernel)
  have h8 : Walk (Edge 1) 9 (Vis 0 [9,7]) 4 3 (Vis 4 [9,7]) := takeChild (w:=0) (a:=3) (last:=0) (by decide) (by decide) h7 case_0_0
  have h9 : Walk (Edge 1) 9 (Vis 0 [9,7]) 5 4 (Vis 4 [4,9,7]) := takeSub (y:=4) h8 (by decide +kernel)
  have h10 : Walk (Edge 1) 9 (Vis 0 [9,7]) 5 4 (Vis 5 [9,7]) := takeChild (w:=0) (a:=4) (last:=0) (by decide) (by decide) h9 case_0_0
  have h11 : Walk (Edge 1) 9 (Vis 0 [9,7]) 6 5 (Vis 5 [5,9,7]) := takeSub (y:=5) h10 (by decide +kernel)
  have h12 : Walk (Edge 1) 9 (Vis 0 [9,7]) 6 5 (Vis 6 [9,7]) := takeChild (w:=0) (a:=5) (last:=0) (by decide) (by decide) h11 case_0_0
  have h13 : Walk (Edge 1) 9 (Vis 0 [9,7]) 7 6 (Vis 6 [6,9,7]) := takeSub (y:=6) h12 (by decide +kernel)
  have h14 : Walk (Edge 1) 9 (Vis 0 [9,7]) 7 6 (Vis 7 [9,7]) := takeChild (w:=0) (a:=6) (last:=0) (by decide) (by decide) h13 case_0_0
  have h15 : Walk (Edge 1) 9 (Vis 0 [9,7]) 7 6 (Vis 8 [9]) := advanceOne h14 (by decide)
  have h16 : Walk (Edge 1) 9 (Vis 0 [9,7]) 8 8 (Vis 8 [8,9]) := takeSub (y:=8) h15 (by decide +kernel)
  have h17 : Walk (Edge 1) 9 (Vis 0 [9,7]) 8 8 (Vis 9 [9]) := takeChild (w:=0) (a:=8) (last:=0) (by decide) (by decide) h16 case_0_0
  have h18 : Walk (Edge 1) 9 (Vis 0 [9,7]) 8 8 (Vis 10 []) := advanceOne h17 (by decide)
  exact h18

theorem case_1_5 : Walk (Edge 1) 9 (Vis 0 [9,8,7]) 7 6 (Vis 10 []) := by
  have h0 : Walk (Edge 1) 9 (Vis 0 [9,8,7]) 0 9 (Vis 0 [9,8,7]) := .nil
  have h1 : Walk (Edge 1) 9 (Vis 0 [9,8,7]) 1 0 (Vis 0 [0,9,8,7]) := takeSub (y:=0) h0 (by decide +kernel)
  have h2 : Walk (Edge 1) 9 (Vis 0 [9,8,7]) 1 0 (Vis 1 [9,8,7]) := takeChild (w:=0) (a:=0) (last:=0) (by decide) (by decide) h1 case_0_0
  have h3 : Walk (Edge 1) 9 (Vis 0 [9,8,7]) 2 1 (Vis 1 [1,9,8,7]) := takeSub (y:=1) h2 (by decide +kernel)
  have h4 : Walk (Edge 1) 9 (Vis 0 [9,8,7]) 2 1 (Vis 2 [9,8,7]) := takeChild (w:=0) (a:=1) (last:=0) (by decide) (by decide) h3 case_0_0
  have h5 : Walk (Edge 1) 9 (Vis 0 [9,8,7]) 3 2 (Vis 2 [2,9,8,7]) := takeSub (y:=2) h4 (by decide +kernel)
  have h6 : Walk (Edge 1) 9 (Vis 0 [9,8,7]) 3 2 (Vis 3 [9,8,7]) := takeChild (w:=0) (a:=2) (last:=0) (by decide) (by decide) h5 case_0_0
  have h7 : Walk (Edge 1) 9 (Vis 0 [9,8,7]) 4 3 (Vis 3 [3,9,8,7]) := takeSub (y:=3) h6 (by decide +kernel)
  have h8 : Walk (Edge 1) 9 (Vis 0 [9,8,7]) 4 3 (Vis 4 [9,8,7]) := takeChild (w:=0) (a:=3) (last:=0) (by decide) (by decide) h7 case_0_0
  have h9 : Walk (Edge 1) 9 (Vis 0 [9,8,7]) 5 4 (Vis 4 [4,9,8,7]) := takeSub (y:=4) h8 (by decide +kernel)
  have h10 : Walk (Edge 1) 9 (Vis 0 [9,8,7]) 5 4 (Vis 5 [9,8,7]) := takeChild (w:=0) (a:=4) (last:=0) (by decide) (by decide) h9 case_0_0
  have h11 : Walk (Edge 1) 9 (Vis 0 [9,8,7]) 6 5 (Vis 5 [5,9,8,7]) := takeSub (y:=5) h10 (by decide +kernel)
  have h12 : Walk (Edge 1) 9 (Vis 0 [9,8,7]) 6 5 (Vis 6 [9,8,7]) := takeChild (w:=0) (a:=5) (last:=0) (by decide) (by decide) h11 case_0_0
  have h13 : Walk (Edge 1) 9 (Vis 0 [9,8,7]) 7 6 (Vis 6 [6,9,8,7]) := takeSub (y:=6) h12 (by decide +kernel)
  have h14 : Walk (Edge 1) 9 (Vis 0 [9,8,7]) 7 6 (Vis 7 [9,8,7]) := takeChild (w:=0) (a:=6) (last:=0) (by decide) (by decide) h13 case_0_0
  have h15 : Walk (Edge 1) 9 (Vis 0 [9,8,7]) 7 6 (Vis 8 [9,8]) := advanceOne h14 (by decide)
  have h16 : Walk (Edge 1) 9 (Vis 0 [9,8,7]) 7 6 (Vis 9 [9]) := advanceOne h15 (by decide)
  have h17 : Walk (Edge 1) 9 (Vis 0 [9,8,7]) 7 6 (Vis 10 []) := advanceOne h16 (by decide)
  exact h17

theorem case_1_6 : Walk (Edge 1) 6 (Vis 0 [6]) 9 9 (Vis 10 []) := by
  have h0 : Walk (Edge 1) 6 (Vis 0 [6]) 0 6 (Vis 0 [6]) := .nil
  have h1 : Walk (Edge 1) 6 (Vis 0 [6]) 1 0 (Vis 0 [0,6]) := takeSub (y:=0) h0 (by decide +kernel)
  have h2 : Walk (Edge 1) 6 (Vis 0 [6]) 1 0 (Vis 1 [6]) := takeChild (w:=0) (a:=0) (last:=0) (by decide) (by decide) h1 case_0_0
  have h3 : Walk (Edge 1) 6 (Vis 0 [6]) 2 1 (Vis 1 [1,6]) := takeSub (y:=1) h2 (by decide +kernel)
  have h4 : Walk (Edge 1) 6 (Vis 0 [6]) 2 1 (Vis 2 [6]) := takeChild (w:=0) (a:=1) (last:=0) (by decide) (by decide) h3 case_0_0
  have h5 : Walk (Edge 1) 6 (Vis 0 [6]) 3 2 (Vis 2 [2,6]) := takeSub (y:=2) h4 (by decide +kernel)
  have h6 : Walk (Edge 1) 6 (Vis 0 [6]) 3 2 (Vis 3 [6]) := takeChild (w:=0) (a:=2) (last:=0) (by decide) (by decide) h5 case_0_0
  have h7 : Walk (Edge 1) 6 (Vis 0 [6]) 4 3 (Vis 3 [3,6]) := takeSub (y:=3) h6 (by decide +kernel)
  have h8 : Walk (Edge 1) 6 (Vis 0 [6]) 4 3 (Vis 4 [6]) := takeChild (w:=0) (a:=3) (last:=0) (by decide) (by decide) h7 case_0_0
  have h9 : Walk (Edge 1) 6 (Vis 0 [6]) 5 4 (Vis 4 [4,6]) := takeSub (y:=4) h8 (by decide +kernel)
  have h10 : Walk (Edge 1) 6 (Vis 0 [6]) 5 4 (Vis 5 [6]) := takeChild (w:=0) (a:=4) (last:=0) (by decide) (by decide) h9 case_0_0
  have h11 : Walk (Edge 1) 6 (Vis 0 [6]) 6 5 (Vis 5 [5,6]) := takeSub (y:=5) h10 (by decide +kernel)
  have h12 : Walk (Edge 1) 6 (Vis 0 [6]) 6 5 (Vis 6 [6]) := takeChild (w:=0) (a:=5) (last:=0) (by decide) (by decide) h11 case_0_0
  have h13 : Walk (Edge 1) 6 (Vis 0 [6]) 6 5 (Vis 7 []) := advanceOne h12 (by decide)
  have h14 : Walk (Edge 1) 6 (Vis 0 [6]) 7 7 (Vis 7 [7]) := takeSub (y:=7) h13 (by decide +kernel)
  have h15 : Walk (Edge 1) 6 (Vis 0 [6]) 7 7 (Vis 8 []) := takeChild (w:=0) (a:=7) (last:=0) (by decide) (by decide) h14 case_0_0
  have h16 : Walk (Edge 1) 6 (Vis 0 [6]) 8 8 (Vis 8 [8]) := takeSub (y:=8) h15 (by decide +kernel)
  have h17 : Walk (Edge 1) 6 (Vis 0 [6]) 8 8 (Vis 9 []) := takeChild (w:=0) (a:=8) (last:=0) (by decide) (by decide) h16 case_0_0
  have h18 : Walk (Edge 1) 6 (Vis 0 [6]) 9 9 (Vis 9 [9]) := takeSub (y:=9) h17 (by decide +kernel)
  have h19 : Walk (Edge 1) 6 (Vis 0 [6]) 9 9 (Vis 10 []) := takeChild (w:=0) (a:=9) (last:=0) (by decide) (by decide) h18 case_0_0
  exact h19

theorem case_1_7 : Walk (Edge 1) 9 (Vis 0 [9,6]) 8 8 (Vis 10 []) := by
  have h0 : Walk (Edge 1) 9 (Vis 0 [9,6]) 0 9 (Vis 0 [9,6]) := .nil
  have h1 : Walk (Edge 1) 9 (Vis 0 [9,6]) 1 0 (Vis 0 [0,9,6]) := takeSub (y:=0) h0 (by decide +kernel)
  have h2 : Walk (Edge 1) 9 (Vis 0 [9,6]) 1 0 (Vis 1 [9,6]) := takeChild (w:=0) (a:=0) (last:=0) (by decide) (by decide) h1 case_0_0
  have h3 : Walk (Edge 1) 9 (Vis 0 [9,6]) 2 1 (Vis 1 [1,9,6]) := takeSub (y:=1) h2 (by decide +kernel)
  have h4 : Walk (Edge 1) 9 (Vis 0 [9,6]) 2 1 (Vis 2 [9,6]) := takeChild (w:=0) (a:=1) (last:=0) (by decide) (by decide) h3 case_0_0
  have h5 : Walk (Edge 1) 9 (Vis 0 [9,6]) 3 2 (Vis 2 [2,9,6]) := takeSub (y:=2) h4 (by decide +kernel)
  have h6 : Walk (Edge 1) 9 (Vis 0 [9,6]) 3 2 (Vis 3 [9,6]) := takeChild (w:=0) (a:=2) (last:=0) (by decide) (by decide) h5 case_0_0
  have h7 : Walk (Edge 1) 9 (Vis 0 [9,6]) 4 3 (Vis 3 [3,9,6]) := takeSub (y:=3) h6 (by decide +kernel)
  have h8 : Walk (Edge 1) 9 (Vis 0 [9,6]) 4 3 (Vis 4 [9,6]) := takeChild (w:=0) (a:=3) (last:=0) (by decide) (by decide) h7 case_0_0
  have h9 : Walk (Edge 1) 9 (Vis 0 [9,6]) 5 4 (Vis 4 [4,9,6]) := takeSub (y:=4) h8 (by decide +kernel)
  have h10 : Walk (Edge 1) 9 (Vis 0 [9,6]) 5 4 (Vis 5 [9,6]) := takeChild (w:=0) (a:=4) (last:=0) (by decide) (by decide) h9 case_0_0
  have h11 : Walk (Edge 1) 9 (Vis 0 [9,6]) 6 5 (Vis 5 [5,9,6]) := takeSub (y:=5) h10 (by decide +kernel)
  have h12 : Walk (Edge 1) 9 (Vis 0 [9,6]) 6 5 (Vis 6 [9,6]) := takeChild (w:=0) (a:=5) (last:=0) (by decide) (by decide) h11 case_0_0
  have h13 : Walk (Edge 1) 9 (Vis 0 [9,6]) 6 5 (Vis 7 [9]) := advanceOne h12 (by decide)
  have h14 : Walk (Edge 1) 9 (Vis 0 [9,6]) 7 7 (Vis 7 [7,9]) := takeSub (y:=7) h13 (by decide +kernel)
  have h15 : Walk (Edge 1) 9 (Vis 0 [9,6]) 7 7 (Vis 8 [9]) := takeChild (w:=0) (a:=7) (last:=0) (by decide) (by decide) h14 case_0_0
  have h16 : Walk (Edge 1) 9 (Vis 0 [9,6]) 8 8 (Vis 8 [8,9]) := takeSub (y:=8) h15 (by decide +kernel)
  have h17 : Walk (Edge 1) 9 (Vis 0 [9,6]) 8 8 (Vis 9 [9]) := takeChild (w:=0) (a:=8) (last:=0) (by decide) (by decide) h16 case_0_0
  have h18 : Walk (Edge 1) 9 (Vis 0 [9,6]) 8 8 (Vis 10 []) := advanceOne h17 (by decide)
  exact h18

theorem case_1_8 : Walk (Edge 1) 9 (Vis 0 [9,8,6]) 7 7 (Vis 10 []) := by
  have h0 : Walk (Edge 1) 9 (Vis 0 [9,8,6]) 0 9 (Vis 0 [9,8,6]) := .nil
  have h1 : Walk (Edge 1) 9 (Vis 0 [9,8,6]) 1 0 (Vis 0 [0,9,8,6]) := takeSub (y:=0) h0 (by decide +kernel)
  have h2 : Walk (Edge 1) 9 (Vis 0 [9,8,6]) 1 0 (Vis 1 [9,8,6]) := takeChild (w:=0) (a:=0) (last:=0) (by decide) (by decide) h1 case_0_0
  have h3 : Walk (Edge 1) 9 (Vis 0 [9,8,6]) 2 1 (Vis 1 [1,9,8,6]) := takeSub (y:=1) h2 (by decide +kernel)
  have h4 : Walk (Edge 1) 9 (Vis 0 [9,8,6]) 2 1 (Vis 2 [9,8,6]) := takeChild (w:=0) (a:=1) (last:=0) (by decide) (by decide) h3 case_0_0
  have h5 : Walk (Edge 1) 9 (Vis 0 [9,8,6]) 3 2 (Vis 2 [2,9,8,6]) := takeSub (y:=2) h4 (by decide +kernel)
  have h6 : Walk (Edge 1) 9 (Vis 0 [9,8,6]) 3 2 (Vis 3 [9,8,6]) := takeChild (w:=0) (a:=2) (last:=0) (by decide) (by decide) h5 case_0_0
  have h7 : Walk (Edge 1) 9 (Vis 0 [9,8,6]) 4 3 (Vis 3 [3,9,8,6]) := takeSub (y:=3) h6 (by decide +kernel)
  have h8 : Walk (Edge 1) 9 (Vis 0 [9,8,6]) 4 3 (Vis 4 [9,8,6]) := takeChild (w:=0) (a:=3) (last:=0) (by decide) (by decide) h7 case_0_0
  have h9 : Walk (Edge 1) 9 (Vis 0 [9,8,6]) 5 4 (Vis 4 [4,9,8,6]) := takeSub (y:=4) h8 (by decide +kernel)
  have h10 : Walk (Edge 1) 9 (Vis 0 [9,8,6]) 5 4 (Vis 5 [9,8,6]) := takeChild (w:=0) (a:=4) (last:=0) (by decide) (by decide) h9 case_0_0
  have h11 : Walk (Edge 1) 9 (Vis 0 [9,8,6]) 6 5 (Vis 5 [5,9,8,6]) := takeSub (y:=5) h10 (by decide +kernel)
  have h12 : Walk (Edge 1) 9 (Vis 0 [9,8,6]) 6 5 (Vis 6 [9,8,6]) := takeChild (w:=0) (a:=5) (last:=0) (by decide) (by decide) h11 case_0_0
  have h13 : Walk (Edge 1) 9 (Vis 0 [9,8,6]) 6 5 (Vis 7 [9,8]) := advanceOne h12 (by decide)
  have h14 : Walk (Edge 1) 9 (Vis 0 [9,8,6]) 7 7 (Vis 7 [7,9,8]) := takeSub (y:=7) h13 (by decide +kernel)
  have h15 : Walk (Edge 1) 9 (Vis 0 [9,8,6]) 7 7 (Vis 8 [9,8]) := takeChild (w:=0) (a:=7) (last:=0) (by decide) (by decide) h14 case_0_0
  have h16 : Walk (Edge 1) 9 (Vis 0 [9,8,6]) 7 7 (Vis 9 [9]) := advanceOne h15 (by decide)
  have h17 : Walk (Edge 1) 9 (Vis 0 [9,8,6]) 7 7 (Vis 10 []) := advanceOne h16 (by decide)
  exact h17

theorem case_1_9 : Walk (Edge 1) 9 (Vis 0 [9,8,7,6]) 6 5 (Vis 10 []) := by
  have h0 : Walk (Edge 1) 9 (Vis 0 [9,8,7,6]) 0 9 (Vis 0 [9,8,7,6]) := .nil
  have h1 : Walk (Edge 1) 9 (Vis 0 [9,8,7,6]) 1 0 (Vis 0 [0,9,8,7,6]) := takeSub (y:=0) h0 (by decide +kernel)
  have h2 : Walk (Edge 1) 9 (Vis 0 [9,8,7,6]) 1 0 (Vis 1 [9,8,7,6]) := takeChild (w:=0) (a:=0) (last:=0) (by decide) (by decide) h1 case_0_0
  have h3 : Walk (Edge 1) 9 (Vis 0 [9,8,7,6]) 2 1 (Vis 1 [1,9,8,7,6]) := takeSub (y:=1) h2 (by decide +kernel)
  have h4 : Walk (Edge 1) 9 (Vis 0 [9,8,7,6]) 2 1 (Vis 2 [9,8,7,6]) := takeChild (w:=0) (a:=1) (last:=0) (by decide) (by decide) h3 case_0_0
  have h5 : Walk (Edge 1) 9 (Vis 0 [9,8,7,6]) 3 2 (Vis 2 [2,9,8,7,6]) := takeSub (y:=2) h4 (by decide +kernel)
  have h6 : Walk (Edge 1) 9 (Vis 0 [9,8,7,6]) 3 2 (Vis 3 [9,8,7,6]) := takeChild (w:=0) (a:=2) (last:=0) (by decide) (by decide) h5 case_0_0
  have h7 : Walk (Edge 1) 9 (Vis 0 [9,8,7,6]) 4 3 (Vis 3 [3,9,8,7,6]) := takeSub (y:=3) h6 (by decide +kernel)
  have h8 : Walk (Edge 1) 9 (Vis 0 [9,8,7,6]) 4 3 (Vis 4 [9,8,7,6]) := takeChild (w:=0) (a:=3) (last:=0) (by decide) (by decide) h7 case_0_0
  have h9 : Walk (Edge 1) 9 (Vis 0 [9,8,7,6]) 5 4 (Vis 4 [4,9,8,7,6]) := takeSub (y:=4) h8 (by decide +kernel)
  have h10 : Walk (Edge 1) 9 (Vis 0 [9,8,7,6]) 5 4 (Vis 5 [9,8,7,6]) := takeChild (w:=0) (a:=4) (last:=0) (by decide) (by decide) h9 case_0_0
  have h11 : Walk (Edge 1) 9 (Vis 0 [9,8,7,6]) 6 5 (Vis 5 [5,9,8,7,6]) := takeSub (y:=5) h10 (by decide +kernel)
  have h12 : Walk (Edge 1) 9 (Vis 0 [9,8,7,6]) 6 5 (Vis 6 [9,8,7,6]) := takeChild (w:=0) (a:=5) (last:=0) (by decide) (by decide) h11 case_0_0
  have h13 : Walk (Edge 1) 9 (Vis 0 [9,8,7,6]) 6 5 (Vis 7 [9,8,7]) := advanceOne h12 (by decide)
  have h14 : Walk (Edge 1) 9 (Vis 0 [9,8,7,6]) 6 5 (Vis 8 [9,8]) := advanceOne h13 (by decide)
  have h15 : Walk (Edge 1) 9 (Vis 0 [9,8,7,6]) 6 5 (Vis 9 [9]) := advanceOne h14 (by decide)
  have h16 : Walk (Edge 1) 9 (Vis 0 [9,8,7,6]) 6 5 (Vis 10 []) := advanceOne h15 (by decide)
  exact h16

theorem case_1_10 : Walk (Edge 1) 5 (Vis 0 [5]) 9 9 (Vis 10 []) := by
  have h0 : Walk (Edge 1) 5 (Vis 0 [5]) 0 5 (Vis 0 [5]) := .nil
  have h1 : Walk (Edge 1) 5 (Vis 0 [5]) 1 0 (Vis 0 [0,5]) := takeSub (y:=0) h0 (by decide +kernel)
  have h2 : Walk (Edge 1) 5 (Vis 0 [5]) 1 0 (Vis 1 [5]) := takeChild (w:=0) (a:=0) (last:=0) (by decide) (by decide) h1 case_0_0
  have h3 : Walk (Edge 1) 5 (Vis 0 [5]) 2 1 (Vis 1 [1,5]) := takeSub (y:=1) h2 (by decide +kernel)
  have h4 : Walk (Edge 1) 5 (Vis 0 [5]) 2 1 (Vis 2 [5]) := takeChild (w:=0) (a:=1) (last:=0) (by decide) (by decide) h3 case_0_0
  have h5 : Walk (Edge 1) 5 (Vis 0 [5]) 3 2 (Vis 2 [2,5]) := takeSub (y:=2) h4 (by decide +kernel)
  have h6 : Walk (Edge 1) 5 (Vis 0 [5]) 3 2 (Vis 3 [5]) := takeChild (w:=0) (a:=2) (last:=0) (by decide) (by decide) h5 case_0_0
  have h7 : Walk (Edge 1) 5 (Vis 0 [5]) 4 3 (Vis 3 [3,5]) := takeSub (y:=3) h6 (by decide +kernel)
  have h8 : Walk (Edge 1) 5 (Vis 0 [5]) 4 3 (Vis 4 [5]) := takeChild (w:=0) (a:=3) (last:=0) (by decide) (by decide) h7 case_0_0
  have h9 : Walk (Edge 1) 5 (Vis 0 [5]) 5 4 (Vis 4 [4,5]) := takeSub (y:=4) h8 (by decide +kernel)
  have h10 : Walk (Edge 1) 5 (Vis 0 [5]) 5 4 (Vis 5 [5]) := takeChild (w:=0) (a:=4) (last:=0) (by decide) (by decide) h9 case_0_0
  have h11 : Walk (Edge 1) 5 (Vis 0 [5]) 5 4 (Vis 6 []) := advanceOne h10 (by decide)
  have h12 : Walk (Edge 1) 5 (Vis 0 [5]) 6 6 (Vis 6 [6]) := takeSub (y:=6) h11 (by decide +kernel)
  have h13 : Walk (Edge 1) 5 (Vis 0 [5]) 6 6 (Vis 7 []) := takeChild (w:=0) (a:=6) (last:=0) (by decide) (by decide) h12 case_0_0
  have h14 : Walk (Edge 1) 5 (Vis 0 [5]) 7 7 (Vis 7 [7]) := takeSub (y:=7) h13 (by decide +kernel)
  have h15 : Walk (Edge 1) 5 (Vis 0 [5]) 7 7 (Vis 8 []) := takeChild (w:=0) (a:=7) (last:=0) (by decide) (by decide) h14 case_0_0
  have h16 : Walk (Edge 1) 5 (Vis 0 [5]) 8 8 (Vis 8 [8]) := takeSub (y:=8) h15 (by decide +kernel)
  have h17 : Walk (Edge 1) 5 (Vis 0 [5]) 8 8 (Vis 9 []) := takeChild (w:=0) (a:=8) (last:=0) (by decide) (by decide) h16 case_0_0
  have h18 : Walk (Edge 1) 5 (Vis 0 [5]) 9 9 (Vis 9 [9]) := takeSub (y:=9) h17 (by decide +kernel)
  have h19 : Walk (Edge 1) 5 (Vis 0 [5]) 9 9 (Vis 10 []) := takeChild (w:=0) (a:=9) (last:=0) (by decide) (by decide) h18 case_0_0
  exact h19

theorem case_1_11 : Walk (Edge 1) 9 (Vis 0 [9,5]) 8 8 (Vis 10 []) := by
  have h0 : Walk (Edge 1) 9 (Vis 0 [9,5]) 0 9 (Vis 0 [9,5]) := .nil
  have h1 : Walk (Edge 1) 9 (Vis 0 [9,5]) 1 0 (Vis 0 [0,9,5]) := takeSub (y:=0) h0 (by decide +kernel)
  have h2 : Walk (Edge 1) 9 (Vis 0 [9,5]) 1 0 (Vis 1 [9,5]) := takeChild (w:=0) (a:=0) (last:=0) (by decide) (by decide) h1 case_0_0
  have h3 : Walk (Edge 1) 9 (Vis 0 [9,5]) 2 1 (Vis 1 [1,9,5]) := takeSub (y:=1) h2 (by decide +kernel)
  have h4 : Walk (Edge 1) 9 (Vis 0 [9,5]) 2 1 (Vis 2 [9,5]) := takeChild (w:=0) (a:=1) (last:=0) (by decide) (by decide) h3 case_0_0
  have h5 : Walk (Edge 1) 9 (Vis 0 [9,5]) 3 2 (Vis 2 [2,9,5]) := takeSub (y:=2) h4 (by decide +kernel)
  have h6 : Walk (Edge 1) 9 (Vis 0 [9,5]) 3 2 (Vis 3 [9,5]) := takeChild (w:=0) (a:=2) (last:=0) (by decide) (by decide) h5 case_0_0
  have h7 : Walk (Edge 1) 9 (Vis 0 [9,5]) 4 3 (Vis 3 [3,9,5]) := takeSub (y:=3) h6 (by decide +kernel)
  have h8 : Walk (Edge 1) 9 (Vis 0 [9,5]) 4 3 (Vis 4 [9,5]) := takeChild (w:=0) (a:=3) (last:=0) (by decide) (by decide) h7 case_0_0
  have h9 : Walk (Edge 1) 9 (Vis 0 [9,5]) 5 4 (Vis 4 [4,9,5]) := takeSub (y:=4) h8 (by decide +kernel)
  have h10 : Walk (Edge 1) 9 (Vis 0 [9,5]) 5 4 (Vis 5 [9,5]) := takeChild (w:=0) (a:=4) (last:=0) (by decide) (by decide) h9 case_0_0
  have h11 : Walk (Edge 1) 9 (Vis 0 [9,5]) 5 4 (Vis 6 [9]) := advanceOne h10 (by decide)
  have h12 : Walk (Edge 1) 9 (Vis 0 [9,5]) 6 6 (Vis 6 [6,9]) := takeSub (y:=6) h11 (by decide +kernel)
  have h13 : Walk (Edge 1) 9 (Vis 0 [9,5]) 6 6 (Vis 7 [9]) := takeChild (w:=0) (a:=6) (last:=0) (by decide) (by decide) h12 case_0_0
  have h14 : Walk (Edge 1) 9 (Vis 0 [9,5]) 7 7 (Vis 7 [7,9]) := takeSub (y:=7) h13 (by decide +kernel)
  have h15 : Walk (Edge 1) 9 (Vis 0 [9,5]) 7 7 (Vis 8 [9]) := takeChild (w:=0) (a:=7) (last:=0) (by decide) (by decide) h14 case_0_0
  have h16 : Walk (Edge 1) 9 (Vis 0 [9,5]) 8 8 (Vis 8 [8,9]) := takeSub (y:=8) h15 (by decide +kernel)
  have h17 : Walk (Edge 1) 9 (Vis 0 [9,5]) 8 8 (Vis 9 [9]) := takeChild (w:=0) (a:=8) (last:=0) (by decide) (by decide) h16 case_0_0
  have h18 : Walk (Edge 1) 9 (Vis 0 [9,5]) 8 8 (Vis 10 []) := advanceOne h17 (by decide)
  exact h18

theorem case_1_12 : Walk (Edge 1) 9 (Vis 0 [9,8,5]) 7 7 (Vis 10 []) := by
  have h0 : Walk (Edge 1) 9 (Vis 0 [9,8,5]) 0 9 (Vis 0 [9,8,5]) := .nil
  have h1 : Walk (Edge 1) 9 (Vis 0 [9,8,5]) 1 0 (Vis 0 [0,9,8,5]) := takeSub (y:=0) h0 (by decide +kernel)
  have h2 : Walk (Edge 1) 9 (Vis 0 [9,8,5]) 1 0 (Vis 1 [9,8,5]) := takeChild (w:=0) (a:=0) (last:=0) (by decide) (by decide) h1 case_0_0
  have h3 : Walk (Edge 1) 9 (Vis 0 [9,8,5]) 2 1 (Vis 1 [1,9,8,5]) := takeSub (y:=1) h2 (by decide +kernel)
  have h4 : Walk (Edge 1) 9 (Vis 0 [9,8,5]) 2 1 (Vis 2 [9,8,5]) := takeChild (w:=0) (a:=1) (last:=0) (by decide) (by decide) h3 case_0_0
  have h5 : Walk (Edge 1) 9 (Vis 0 [9,8,5]) 3 2 (Vis 2 [2,9,8,5]) := takeSub (y:=2) h4 (by decide +kernel)
  have h6 : Walk (Edge 1) 9 (Vis 0 [9,8,5]) 3 2 (Vis 3 [9,8,5]) := takeChild (w:=0) (a:=2) (last:=0) (by decide) (by decide) h5 case_0_0
  have h7 : Walk (Edge 1) 9 (Vis 0 [9,8,5]) 4 3 (Vis 3 [3,9,8,5]) := takeSub (y:=3) h6 (by decide +kernel)
  have h8 : Walk (Edge 1) 9 (Vis 0 [9,8,5]) 4 3 (Vis 4 [9,8,5]) := takeChild (w:=0) (a:=3) (last:=0) (by decide) (by decide) h7 case_0_0
  have h9 : Walk (Edge 1) 9 (Vis 0 [9,8,5]) 5 4 (Vis 4 [4,9,8,5]) := takeSub (y:=4) h8 (by decide +kernel)
  have h10 : Walk (Edge 1) 9 (Vis 0 [9,8,5]) 5 4 (Vis 5 [9,8,5]) := takeChild (w:=0) (a:=4) (last:=0) (by decide) (by decide) h9 case_0_0
  have h11 : Walk (Edge 1) 9 (Vis 0 [9,8,5]) 5 4 (Vis 6 [9,8]) := advanceOne h10 (by decide)
  have h12 : Walk (Edge 1) 9 (Vis 0 [9,8,5]) 6 6 (Vis 6 [6,9,8]) := takeSub (y:=6) h11 (by decide +kernel)
  have h13 : Walk (Edge 1) 9 (Vis 0 [9,8,5]) 6 6 (Vis 7 [9,8]) := takeChild (w:=0) (a:=6) (last:=0) (by decide) (by decide) h12 case_0_0
  have h14 : Walk (Edge 1) 9 (Vis 0 [9,8,5]) 7 7 (Vis 7 [7,9,8]) := takeSub (y:=7) h13 (by decide +kernel)
  have h15 : Walk (Edge 1) 9 (Vis 0 [9,8,5]) 7 7 (Vis 8 [9,8]) := takeChild (w:=0) (a:=7) (last:=0) (by decide) (by decide) h14 case_0_0
  have h16 : Walk (Edge 1) 9 (Vis 0 [9,8,5]) 7 7 (Vis 9 [9]) := advanceOne h15 (by decide)
  have h17 : Walk (Edge 1) 9 (Vis 0 [9,8,5]) 7 7 (Vis 10 []) := advanceOne h16 (by decide)
  exact h17

theorem case_1_13 : Walk (Edge 1) 9 (Vis 0 [9,8,7,5]) 6 6 (Vis 10 []) := by
  have h0 : Walk (Edge 1) 9 (Vis 0 [9,8,7,5]) 0 9 (Vis 0 [9,8,7,5]) := .nil
  have h1 : Walk (Edge 1) 9 (Vis 0 [9,8,7,5]) 1 0 (Vis 0 [0,9,8,7,5]) := takeSub (y:=0) h0 (by decide +kernel)
  have h2 : Walk (Edge 1) 9 (Vis 0 [9,8,7,5]) 1 0 (Vis 1 [9,8,7,5]) := takeChild (w:=0) (a:=0) (last:=0) (by decide) (by decide) h1 case_0_0
  have h3 : Walk (Edge 1) 9 (Vis 0 [9,8,7,5]) 2 1 (Vis 1 [1,9,8,7,5]) := takeSub (y:=1) h2 (by decide +kernel)
  have h4 : Walk (Edge 1) 9 (Vis 0 [9,8,7,5]) 2 1 (Vis 2 [9,8,7,5]) := takeChild (w:=0) (a:=1) (last:=0) (by decide) (by decide) h3 case_0_0
  have h5 : Walk (Edge 1) 9 (Vis 0 [9,8,7,5]) 3 2 (Vis 2 [2,9,8,7,5]) := takeSub (y:=2) h4 (by decide +kernel)
  have h6 : Walk (Edge 1) 9 (Vis 0 [9,8,7,5]) 3 2 (Vis 3 [9,8,7,5]) := takeChild (w:=0) (a:=2) (last:=0) (by decide) (by decide) h5 case_0_0
  have h7 : Walk (Edge 1) 9 (Vis 0 [9,8,7,5]) 4 3 (Vis 3 [3,9,8,7,5]) := takeSub (y:=3) h6 (by decide +kernel)
  have h8 : Walk (Edge 1) 9 (Vis 0 [9,8,7,5]) 4 3 (Vis 4 [9,8,7,5]) := takeChild (w:=0) (a:=3) (last:=0) (by decide) (by decide) h7 case_0_0
  have h9 : Walk (Edge 1) 9 (Vis 0 [9,8,7,5]) 5 4 (Vis 4 [4,9,8,7,5]) := takeSub (y:=4) h8 (by decide +kernel)
  have h10 : Walk (Edge 1) 9 (Vis 0 [9,8,7,5]) 5 4 (Vis 5 [9,8,7,5]) := takeChild (w:=0) (a:=4) (last:=0) (by decide) (by decide) h9 case_0_0
  have h11 : Walk (Edge 1) 9 (Vis 0 [9,8,7,5]) 5 4 (Vis 6 [9,8,7]) := advanceOne h10 (by decide)
  have h12 : Walk (Edge 1) 9 (Vis 0 [9,8,7,5]) 6 6 (Vis 6 [6,9,8,7]) := takeSub (y:=6) h11 (by decide +kernel)
  have h13 : Walk (Edge 1) 9 (Vis 0 [9,8,7,5]) 6 6 (Vis 7 [9,8,7]) := takeChild (w:=0) (a:=6) (last:=0) (by decide) (by decide) h12 case_0_0
  have h14 : Walk (Edge 1) 9 (Vis 0 [9,8,7,5]) 6 6 (Vis 8 [9,8]) := advanceOne h13 (by decide)
  have h15 : Walk (Edge 1) 9 (Vis 0 [9,8,7,5]) 6 6 (Vis 9 [9]) := advanceOne h14 (by decide)
  have h16 : Walk (Edge 1) 9 (Vis 0 [9,8,7,5]) 6 6 (Vis 10 []) := advanceOne h15 (by decide)
  exact h16

theorem case_1_14 : Walk (Edge 1) 9 (Vis 0 [9,8,7,6,5]) 5 4 (Vis 10 []) := by
  have h0 : Walk (Edge 1) 9 (Vis 0 [9,8,7,6,5]) 0 9 (Vis 0 [9,8,7,6,5]) := .nil
  have h1 : Walk (Edge 1) 9 (Vis 0 [9,8,7,6,5]) 1 0 (Vis 0 [0,9,8,7,6,5]) := takeSub (y:=0) h0 (by decide +kernel)
  have h2 : Walk (Edge 1) 9 (Vis 0 [9,8,7,6,5]) 1 0 (Vis 1 [9,8,7,6,5]) := takeChild (w:=0) (a:=0) (last:=0) (by decide) (by decide) h1 case_0_0
  have h3 : Walk (Edge 1) 9 (Vis 0 [9,8,7,6,5]) 2 1 (Vis 1 [1,9,8,7,6,5]) := takeSub (y:=1) h2 (by decide +kernel)
  have h4 : Walk (Edge 1) 9 (Vis 0 [9,8,7,6,5]) 2 1 (Vis 2 [9,8,7,6,5]) := takeChild (w:=0) (a:=1) (last:=0) (by decide) (by decide) h3 case_0_0
  have h5 : Walk (Edge 1) 9 (Vis 0 [9,8,7,6,5]) 3 2 (Vis 2 [2,9,8,7,6,5]) := takeSub (y:=2) h4 (by decide +kernel)
  have h6 : Walk (Edge 1) 9 (Vis 0 [9,8,7,6,5]) 3 2 (Vis 3 [9,8,7,6,5]) := takeChild (w:=0) (a:=2) (last:=0) (by decide) (by decide) h5 case_0_0
  have h7 : Walk (Edge 1) 9 (Vis 0 [9,8,7,6,5]) 4 3 (Vis 3 [3,9,8,7,6,5]) := takeSub (y:=3) h6 (by decide +kernel)
  have h8 : Walk (Edge 1) 9 (Vis 0 [9,8,7,6,5]) 4 3 (Vis 4 [9,8,7,6,5]) := takeChild (w:=0) (a:=3) (last:=0) (by decide) (by decide) h7 case_0_0
  have h9 : Walk (Edge 1) 9 (Vis 0 [9,8,7,6,5]) 5 4 (Vis 4 [4,9,8,7,6,5]) := takeSub (y:=4) h8 (by decide +kernel)
  have h10 : Walk (Edge 1) 9 (Vis 0 [9,8,7,6,5]) 5 4 (Vis 5 [9,8,7,6,5]) := takeChild (w:=0) (a:=4) (last:=0) (by decide) (by decide) h9 case_0_0
  have h11 : Walk (Edge 1) 9 (Vis 0 [9,8,7,6,5]) 5 4 (Vis 6 [9,8,7,6]) := advanceOne h10 (by decide)
  have h12 : Walk (Edge 1) 9 (Vis 0 [9,8,7,6,5]) 5 4 (Vis 7 [9,8,7]) := advanceOne h11 (by decide)
  have h13 : Walk (Edge 1) 9 (Vis 0 [9,8,7,6,5]) 5 4 (Vis 8 [9,8]) := advanceOne h12 (by decide)
  have h14 : Walk (Edge 1) 9 (Vis 0 [9,8,7,6,5]) 5 4 (Vis 9 [9]) := advanceOne h13 (by decide)
  have h15 : Walk (Edge 1) 9 (Vis 0 [9,8,7,6,5]) 5 4 (Vis 10 []) := advanceOne h14 (by decide)
  exact h15

theorem case_1_15 : Walk (Edge 1) 4 (Vis 0 [4]) 9 9 (Vis 10 []) := by
  have h0 : Walk (Edge 1) 4 (Vis 0 [4]) 0 4 (Vis 0 [4]) := .nil
  have h1 : Walk (Edge 1) 4 (Vis 0 [4]) 1 0 (Vis 0 [0,4]) := takeSub (y:=0) h0 (by decide +kernel)
  have h2 : Walk (Edge 1) 4 (Vis 0 [4]) 1 0 (Vis 1 [4]) := takeChild (w:=0) (a:=0) (last:=0) (by decide) (by decide) h1 case_0_0
  have h3 : Walk (Edge 1) 4 (Vis 0 [4]) 2 1 (Vis 1 [1,4]) := takeSub (y:=1) h2 (by decide +kernel)
  have h4 : Walk (Edge 1) 4 (Vis 0 [4]) 2 1 (Vis 2 [4]) := takeChild (w:=0) (a:=1) (last:=0) (by decide) (by decide) h3 case_0_0
  have h5 : Walk (Edge 1) 4 (Vis 0 [4]) 3 2 (Vis 2 [2,4]) := takeSub (y:=2) h4 (by decide +kernel)
  have h6 : Walk (Edge 1) 4 (Vis 0 [4]) 3 2 (Vis 3 [4]) := takeChild (w:=0) (a:=2) (last:=0) (by decide) (by decide) h5 case_0_0
  have h7 : Walk (Edge 1) 4 (Vis 0 [4]) 4 3 (Vis 3 [3,4]) := takeSub (y:=3) h6 (by decide +kernel)
  have h8 : Walk (Edge 1) 4 (Vis 0 [4]) 4 3 (Vis 4 [4]) := takeChild (w:=0) (a:=3) (last:=0) (by decide) (by decide) h7 case_0_0
  have h9 : Walk (Edge 1) 4 (Vis 0 [4]) 4 3 (Vis 5 []) := advanceOne h8 (by decide)
  have h10 : Walk (Edge 1) 4 (Vis 0 [4]) 5 5 (Vis 5 [5]) := takeSub (y:=5) h9 (by decide +kernel)
  have h11 : Walk (Edge 1) 4 (Vis 0 [4]) 5 5 (Vis 6 []) := takeChild (w:=0) (a:=5) (last:=0) (by decide) (by decide) h10 case_0_0
  have h12 : Walk (Edge 1) 4 (Vis 0 [4]) 6 6 (Vis 6 [6]) := takeSub (y:=6) h11 (by decide +kernel)
  have h13 : Walk (Edge 1) 4 (Vis 0 [4]) 6 6 (Vis 7 []) := takeChild (w:=0) (a:=6) (last:=0) (by decide) (by decide) h12 case_0_0
  have h14 : Walk (Edge 1) 4 (Vis 0 [4]) 7 7 (Vis 7 [7]) := takeSub (y:=7) h13 (by decide +kernel)
  have h15 : Walk (Edge 1) 4 (Vis 0 [4]) 7 7 (Vis 8 []) := takeChild (w:=0) (a:=7) (last:=0) (by decide) (by decide) h14 case_0_0
  have h16 : Walk (Edge 1) 4 (Vis 0 [4]) 8 8 (Vis 8 [8]) := takeSub (y:=8) h15 (by decide +kernel)
  have h17 : Walk (Edge 1) 4 (Vis 0 [4]) 8 8 (Vis 9 []) := takeChild (w:=0) (a:=8) (last:=0) (by decide) (by decide) h16 case_0_0
  have h18 : Walk (Edge 1) 4 (Vis 0 [4]) 9 9 (Vis 9 [9]) := takeSub (y:=9) h17 (by decide +kernel)
  have h19 : Walk (Edge 1) 4 (Vis 0 [4]) 9 9 (Vis 10 []) := takeChild (w:=0) (a:=9) (last:=0) (by decide) (by decide) h18 case_0_0
  exact h19

theorem case_1_16 : Walk (Edge 1) 9 (Vis 0 [9,4]) 8 8 (Vis 10 []) := by
  have h0 : Walk (Edge 1) 9 (Vis 0 [9,4]) 0 9 (Vis 0 [9,4]) := .nil
  have h1 : Walk (Edge 1) 9 (Vis 0 [9,4]) 1 0 (Vis 0 [0,9,4]) := takeSub (y:=0) h0 (by decide +kernel)
  have h2 : Walk (Edge 1) 9 (Vis 0 [9,4]) 1 0 (Vis 1 [9,4]) := takeChild (w:=0) (a:=0) (last:=0) (by decide) (by decide) h1 case_0_0
  have h3 : Walk (Edge 1) 9 (Vis 0 [9,4]) 2 1 (Vis 1 [1,9,4]) := takeSub (y:=1) h2 (by decide +kernel)
  have h4 : Walk (Edge 1) 9 (Vis 0 [9,4]) 2 1 (Vis 2 [9,4]) := takeChild (w:=0) (a:=1) (last:=0) (by decide) (by decide) h3 case_0_0
  have h5 : Walk (Edge 1) 9 (Vis 0 [9,4]) 3 2 (Vis 2 [2,9,4]) := takeSub (y:=2) h4 (by decide +kernel)
  have h6 : Walk (Edge 1) 9 (Vis 0 [9,4]) 3 2 (Vis 3 [9,4]) := takeChild (w:=0) (a:=2) (last:=0) (by decide) (by decide) h5 case_0_0
  have h7 : Walk (Edge 1) 9 (Vis 0 [9,4]) 4 3 (Vis 3 [3,9,4]) := takeSub (y:=3) h6 (by decide +kernel)
  have h8 : Walk (Edge 1) 9 (Vis 0 [9,4]) 4 3 (Vis 4 [9,4]) := takeChild (w:=0) (a:=3) (last:=0) (by decide) (by decide) h7 case_0_0
  have h9 : Walk (Edge 1) 9 (Vis 0 [9,4]) 4 3 (Vis 5 [9]) := advanceOne h8 (by decide)
  have h10 : Walk (Edge 1) 9 (Vis 0 [9,4]) 5 5 (Vis 5 [5,9]) := takeSub (y:=5) h9 (by decide +kernel)
  have h11 : Walk (Edge 1) 9 (Vis 0 [9,4]) 5 5 (Vis 6 [9]) := takeChild (w:=0) (a:=5) (last:=0) (by decide) (by decide) h10 case_0_0
  have h12 : Walk (Edge 1) 9 (Vis 0 [9,4]) 6 6 (Vis 6 [6,9]) := takeSub (y:=6) h11 (by decide +kernel)
  have h13 : Walk (Edge 1) 9 (Vis 0 [9,4]) 6 6 (Vis 7 [9]) := takeChild (w:=0) (a:=6) (last:=0) (by decide) (by decide) h12 case_0_0
  have h14 : Walk (Edge 1) 9 (Vis 0 [9,4]) 7 7 (Vis 7 [7,9]) := takeSub (y:=7) h13 (by decide +kernel)
  have h15 : Walk (Edge 1) 9 (Vis 0 [9,4]) 7 7 (Vis 8 [9]) := takeChild (w:=0) (a:=7) (last:=0) (by decide) (by decide) h14 case_0_0
  have h16 : Walk (Edge 1) 9 (Vis 0 [9,4]) 8 8 (Vis 8 [8,9]) := takeSub (y:=8) h15 (by decide +kernel)
  have h17 : Walk (Edge 1) 9 (Vis 0 [9,4]) 8 8 (Vis 9 [9]) := takeChild (w:=0) (a:=8) (last:=0) (by decide) (by decide) h16 case_0_0
  have h18 : Walk (Edge 1) 9 (Vis 0 [9,4]) 8 8 (Vis 10 []) := advanceOne h17 (by decide)
  exact h18

theorem case_1_17 : Walk (Edge 1) 9 (Vis 0 [9,8,4]) 7 7 (Vis 10 []) := by
  have h0 : Walk (Edge 1) 9 (Vis 0 [9,8,4]) 0 9 (Vis 0 [9,8,4]) := .nil
  have h1 : Walk (Edge 1) 9 (Vis 0 [9,8,4]) 1 0 (Vis 0 [0,9,8,4]) := takeSub (y:=0) h0 (by decide +kernel)
  have h2 : Walk (Edge 1) 9 (Vis 0 [9,8,4]) 1 0 (Vis 1 [9,8,4]) := takeChild (w:=0) (a:=0) (last:=0) (by decide) (by decide) h1 case_0_0
  have h3 : Walk (Edge 1) 9 (Vis 0 [9,8,4]) 2 1 (Vis 1 [1,9,8,4]) := takeSub (y:=1) h2 (by decide +kernel)
  have h4 : Walk (Edge 1) 9 (Vis 0 [9,8,4]) 2 1 (Vis 2 [9,8,4]) := takeChild (w:=0) (a:=1) (last:=0) (by decide) (by decide) h3 case_0_0
  have h5 : Walk (Edge 1) 9 (Vis 0 [9,8,4]) 3 2 (Vis 2 [2,9,8,4]) := takeSub (y:=2) h4 (by decide +kernel)
  have h6 : Walk (Edge 1) 9 (Vis 0 [9,8,4]) 3 2 (Vis 3 [9,8,4]) := takeChild (w:=0) (a:=2) (last:=0) (by decide) (by decide) h5 case_0_0
  have h7 : Walk (Edge 1) 9 (Vis 0 [9,8,4]) 4 3 (Vis 3 [3,9,8,4]) := takeSub (y:=3) h6 (by decide +kernel)
  have h8 : Walk (Edge 1) 9 (Vis 0 [9,8,4]) 4 3 (Vis 4 [9,8,4]) := takeChild (w:=0) (a:=3) (last:=0) (by decide) (by decide) h7 case_0_0
  have h9 : Walk (Edge 1) 9 (Vis 0 [9,8,4]) 4 3 (Vis 5 [9,8]) := advanceOne h8 (by decide)
  have h10 : Walk (Edge 1) 9 (Vis 0 [9,8,4]) 5 5 (Vis 5 [5,9,8]) := takeSub (y:=5) h9 (by decide +kernel)
  have h11 : Walk (Edge 1) 9 (Vis 0 [9,8,4]) 5 5 (Vis 6 [9,8]) := takeChild (w:=0) (a:=5) (last:=0) (by decide) (by decide) h10 case_0_0
  have h12 : Walk (Edge 1) 9 (Vis 0 [9,8,4]) 6 6 (Vis 6 [6,9,8]) := takeSub (y:=6) h11 (by decide +kernel)
  have h13 : Walk (Edge 1) 9 (Vis 0 [9,8,4]) 6 6 (Vis 7 [9,8]) := takeChild (w:=0) (a:=6) (last:=0) (by decide) (by decide) h12 case_0_0
  have h14 : Walk (Edge 1) 9 (Vis 0 [9,8,4]) 7 7 (Vis 7 [7,9,8]) := takeSub (y:=7) h13 (by decide +kernel)
  have h15 : Walk (Edge 1) 9 (Vis 0 [9,8,4]) 7 7 (Vis 8 [9,8]) := takeChild (w:=0) (a:=7) (last:=0) (by decide) (by decide) h14 case_0_0
  have h16 : Walk (Edge 1) 9 (Vis 0 [9,8,4]) 7 7 (Vis 9 [9]) := advanceOne h15 (by decide)
  have h17 : Walk (Edge 1) 9 (Vis 0 [9,8,4]) 7 7 (Vis 10 []) := advanceOne h16 (by decide)
  exact h17

theorem case_1_18 : Walk (Edge 1) 9 (Vis 0 [9,8,7,4]) 6 6 (Vis 10 []) := by
  have h0 : Walk (Edge 1) 9 (Vis 0 [9,8,7,4]) 0 9 (Vis 0 [9,8,7,4]) := .nil
  have h1 : Walk (Edge 1) 9 (Vis 0 [9,8,7,4]) 1 0 (Vis 0 [0,9,8,7,4]) := takeSub (y:=0) h0 (by decide +kernel)
  have h2 : Walk (Edge 1) 9 (Vis 0 [9,8,7,4]) 1 0 (Vis 1 [9,8,7,4]) := takeChild (w:=0) (a:=0) (last:=0) (by decide) (by decide) h1 case_0_0
  have h3 : Walk (Edge 1) 9 (Vis 0 [9,8,7,4]) 2 1 (Vis 1 [1,9,8,7,4]) := takeSub (y:=1) h2 (by decide +kernel)
  have h4 : Walk (Edge 1) 9 (Vis 0 [9,8,7,4]) 2 1 (Vis 2 [9,8,7,4]) := takeChild (w:=0) (a:=1) (last:=0) (by decide) (by decide) h3 case_0_0
  have h5 : Walk (Edge 1) 9 (Vis 0 [9,8,7,4]) 3 2 (Vis 2 [2,9,8,7,4]) := takeSub (y:=2) h4 (by decide +kernel)
  have h6 : Walk (Edge 1) 9 (Vis 0 [9,8,7,4]) 3 2 (Vis 3 [9,8,7,4]) := takeChild (w:=0) (a:=2) (last:=0) (by decide) (by decide) h5 case_0_0
  have h7 : Walk (Edge 1) 9 (Vis 0 [9,8,7,4]) 4 3 (Vis 3 [3,9,8,7,4]) := takeSub (y:=3) h6 (by decide +kernel)
  have h8 : Walk (Edge 1) 9 (Vis 0 [9,8,7,4]) 4 3 (Vis 4 [9,8,7,4]) := takeChild (w:=0) (a:=3) (last:=0) (by decide) (by decide) h7 case_0_0
  have h9 : Walk (Edge 1) 9 (Vis 0 [9,8,7,4]) 4 3 (Vis 5 [9,8,7]) := advanceOne h8 (by decide)
  have h10 : Walk (Edge 1) 9 (Vis 0 [9,8,7,4]) 5 5 (Vis 5 [5,9,8,7]) := takeSub (y:=5) h9 (by decide +kernel)
  have h11 : Walk (Edge 1) 9 (Vis 0 [9,8,7,4]) 5 5 (Vis 6 [9,8,7]) := takeChild (w:=0) (a:=5) (last:=0) (by decide) (by decide) h10 case_0_0
  have h12 : Walk (Edge 1) 9 (Vis 0 [9,8,7,4]) 6 6 (Vis 6 [6,9,8,7]) := takeSub (y:=6) h11 (by decide +kernel)
  have h13 : Walk (Edge 1) 9 (Vis 0 [9,8,7,4]) 6 6 (Vis 7 [9,8,7]) := takeChild (w:=0) (a:=6) (last:=0) (by decide) (by decide) h12 case_0_0
  have h14 : Walk (Edge 1) 9 (Vis 0 [9,8,7,4]) 6 6 (Vis 8 [9,8]) := advanceOne h13 (by decide)
  have h15 : Walk (Edge 1) 9 (Vis 0 [9,8,7,4]) 6 6 (Vis 9 [9]) := advanceOne h14 (by decide)
  have h16 : Walk (Edge 1) 9 (Vis 0 [9,8,7,4]) 6 6 (Vis 10 []) := advanceOne h15 (by decide)
  exact h16

theorem case_1_19 : Walk (Edge 1) 9 (Vis 0 [9,8,7,6,4]) 5 5 (Vis 10 []) := by
  have h0 : Walk (Edge 1) 9 (Vis 0 [9,8,7,6,4]) 0 9 (Vis 0 [9,8,7,6,4]) := .nil
  have h1 : Walk (Edge 1) 9 (Vis 0 [9,8,7,6,4]) 1 0 (Vis 0 [0,9,8,7,6,4]) := takeSub (y:=0) h0 (by decide +kernel)
  have h2 : Walk (Edge 1) 9 (Vis 0 [9,8,7,6,4]) 1 0 (Vis 1 [9,8,7,6,4]) := takeChild (w:=0) (a:=0) (last:=0) (by decide) (by decide) h1 case_0_0
  have h3 : Walk (Edge 1) 9 (Vis 0 [9,8,7,6,4]) 2 1 (Vis 1 [1,9,8,7,6,4]) := takeSub (y:=1) h2 (by decide +kernel)
  have h4 : Walk (Edge 1) 9 (Vis 0 [9,8,7,6,4]) 2 1 (Vis 2 [9,8,7,6,4]) := takeChild (w:=0) (a:=1) (last:=0) (by decide) (by decide) h3 case_0_0
  have h5 : Walk (Edge 1) 9 (Vis 0 [9,8,7,6,4]) 3 2 (Vis 2 [2,9,8,7,6,4]) := takeSub (y:=2) h4 (by decide +kernel)
  have h6 : Walk (Edge 1) 9 (Vis 0 [9,8,7,6,4]) 3 2 (Vis 3 [9,8,7,6,4]) := takeChild (w:=0) (a:=2) (last:=0) (by decide) (by decide) h5 case_0_0
  have h7 : Walk (Edge 1) 9 (Vis 0 [9,8,7,6,4]) 4 3 (Vis 3 [3,9,8,7,6,4]) := takeSub (y:=3) h6 (by decide +kernel)
  have h8 : Walk (Edge 1) 9 (Vis 0 [9,8,7,6,4]) 4 3 (Vis 4 [9,8,7,6,4]) := takeChild (w:=0) (a:=3) (last:=0) (by decide) (by decide) h7 case_0_0
  have h9 : Walk (Edge 1) 9 (Vis 0 [9,8,7,6,4]) 4 3 (Vis 5 [9,8,7,6]) := advanceOne h8 (by decide)
  have h10 : Walk (Edge 1) 9 (Vis 0 [9,8,7,6,4]) 5 5 (Vis 5 [5,9,8,7,6]) := takeSub (y:=5) h9 (by decide +kernel)
  have h11 : Walk (Edge 1) 9 (Vis 0 [9,8,7,6,4]) 5 5 (Vis 6 [9,8,7,6]) := takeChild (w:=0) (a:=5) (last:=0) (by decide) (by decide) h10 case_0_0
  have h12 : Walk (Edge 1) 9 (Vis 0 [9,8,7,6,4]) 5 5 (Vis 7 [9,8,7]) := advanceOne h11 (by decide)
  have h13 : Walk (Edge 1) 9 (Vis 0 [9,8,7,6,4]) 5 5 (Vis 8 [9,8]) := advanceOne h12 (by decide)
  have h14 : Walk (Edge 1) 9 (Vis 0 [9,8,7,6,4]) 5 5 (Vis 9 [9]) := advanceOne h13 (by decide)
  have h15 : Walk (Edge 1) 9 (Vis 0 [9,8,7,6,4]) 5 5 (Vis 10 []) := advanceOne h14 (by decide)
  exact h15

theorem case_1_20 : Walk (Edge 1) 9 (Vis 0 [9,8,7,6,5,4]) 4 3 (Vis 10 []) := by
  have h0 : Walk (Edge 1) 9 (Vis 0 [9,8,7,6,5,4]) 0 9 (Vis 0 [9,8,7,6,5,4]) := .nil
  have h1 : Walk (Edge 1) 9 (Vis 0 [9,8,7,6,5,4]) 1 0 (Vis 0 [0,9,8,7,6,5,4]) := takeSub (y:=0) h0 (by decide +kernel)
  have h2 : Walk (Edge 1) 9 (Vis 0 [9,8,7,6,5,4]) 1 0 (Vis 1 [9,8,7,6,5,4]) := takeChild (w:=0) (a:=0) (last:=0) (by decide) (by decide) h1 case_0_0
  have h3 : Walk (Edge 1) 9 (Vis 0 [9,8,7,6,5,4]) 2 1 (Vis 1 [1,9,8,7,6,5,4]) := takeSub (y:=1) h2 (by decide +kernel)
  have h4 : Walk (Edge 1) 9 (Vis 0 [9,8,7,6,5,4]) 2 1 (Vis 2 [9,8,7,6,5,4]) := takeChild (w:=0) (a:=1) (last:=0) (by decide) (by decide) h3 case_0_0
  have h5 : Walk (Edge 1) 9 (Vis 0 [9,8,7,6,5,4]) 3 2 (Vis 2 [2,9,8,7,6,5,4]) := takeSub (y:=2) h4 (by decide +kernel)
  have h6 : Walk (Edge 1) 9 (Vis 0 [9,8,7,6,5,4]) 3 2 (Vis 3 [9,8,7,6,5,4]) := takeChild (w:=0) (a:=2) (last:=0) (by decide) (by decide) h5 case_0_0
  have h7 : Walk (Edge 1) 9 (Vis 0 [9,8,7,6,5,4]) 4 3 (Vis 3 [3,9,8,7,6,5,4]) := takeSub (y:=3) h6 (by decide +kernel)
  have h8 : Walk (Edge 1) 9 (Vis 0 [9,8,7,6,5,4]) 4 3 (Vis 4 [9,8,7,6,5,4]) := takeChild (w:=0) (a:=3) (last:=0) (by decide) (by decide) h7 case_0_0
  have h9 : Walk (Edge 1) 9 (Vis 0 [9,8,7,6,5,4]) 4 3 (Vis 5 [9,8,7,6,5]) := advanceOne h8 (by decide)
  have h10 : Walk (Edge 1) 9 (Vis 0 [9,8,7,6,5,4]) 4 3 (Vis 6 [9,8,7,6]) := advanceOne h9 (by decide)
  have h11 : Walk (Edge 1) 9 (Vis 0 [9,8,7,6,5,4]) 4 3 (Vis 7 [9,8,7]) := advanceOne h10 (by decide)
  have h12 : Walk (Edge 1) 9 (Vis 0 [9,8,7,6,5,4]) 4 3 (Vis 8 [9,8]) := advanceOne h11 (by decide)
  have h13 : Walk (Edge 1) 9 (Vis 0 [9,8,7,6,5,4]) 4 3 (Vis 9 [9]) := advanceOne h12 (by decide)
  have h14 : Walk (Edge 1) 9 (Vis 0 [9,8,7,6,5,4]) 4 3 (Vis 10 []) := advanceOne h13 (by decide)
  exact h14

theorem case_1_21 : Walk (Edge 1) 3 (Vis 0 [3]) 9 9 (Vis 10 []) := by
  have h0 : Walk (Edge 1) 3 (Vis 0 [3]) 0 3 (Vis 0 [3]) := .nil
  have h1 : Walk (Edge 1) 3 (Vis 0 [3]) 1 0 (Vis 0 [0,3]) := takeSub (y:=0) h0 (by decide +kernel)
  have h2 : Walk (Edge 1) 3 (Vis 0 [3]) 1 0 (Vis 1 [3]) := takeChild (w:=0) (a:=0) (last:=0) (by decide) (by decide) h1 case_0_0
  have h3 : Walk (Edge 1) 3 (Vis 0 [3]) 2 1 (Vis 1 [1,3]) := takeSub (y:=1) h2 (by decide +kernel)
  have h4 : Walk (Edge 1) 3 (Vis 0 [3]) 2 1 (Vis 2 [3]) := takeChild (w:=0) (a:=1) (last:=0) (by decide) (by decide) h3 case_0_0
  have h5 : Walk (Edge 1) 3 (Vis 0 [3]) 3 2 (Vis 2 [2,3]) := takeSub (y:=2) h4 (by decide +kernel)
  have h6 : Walk (Edge 1) 3 (Vis 0 [3]) 3 2 (Vis 3 [3]) := takeChild (w:=0) (a:=2) (last:=0) (by decide) (by decide) h5 case_0_0
  have h7 : Walk (Edge 1) 3 (Vis 0 [3]) 3 2 (Vis 4 []) := advanceOne h6 (by decide)
  have h8 : Walk (Edge 1) 3 (Vis 0 [3]) 4 4 (Vis 4 [4]) := takeSub (y:=4) h7 (by decide +kernel)
  have h9 : Walk (Edge 1) 3 (Vis 0 [3]) 4 4 (Vis 5 []) := takeChild (w:=0) (a:=4) (last:=0) (by decide) (by decide) h8 case_0_0
  have h10 : Walk (Edge 1) 3 (Vis 0 [3]) 5 5 (Vis 5 [5]) := takeSub (y:=5) h9 (by decide +kernel)
  have h11 : Walk (Edge 1) 3 (Vis 0 [3]) 5 5 (Vis 6 []) := takeChild (w:=0) (a:=5) (last:=0) (by decide) (by decide) h10 case_0_0
  have h12 : Walk (Edge 1) 3 (Vis 0 [3]) 6 6 (Vis 6 [6]) := takeSub (y:=6) h11 (by decide +kernel)
  have h13 : Walk (Edge 1) 3 (Vis 0 [3]) 6 6 (Vis 7 []) := takeChild (w:=0) (a:=6) (last:=0) (by decide) (by decide) h12 case_0_0
  have h14 : Walk (Edge 1) 3 (Vis 0 [3]) 7 7 (Vis 7 [7]) := takeSub (y:=7) h13 (by decide +kernel)
  have h15 : Walk (Edge 1) 3 (Vis 0 [3]) 7 7 (Vis 8 []) := takeChild (w:=0) (a:=7) (last:=0) (by decide) (by decide) h14 case_0_0
  have h16 : Walk (Edge 1) 3 (Vis 0 [3]) 8 8 (Vis 8 [8]) := takeSub (y:=8) h15 (by decide +kernel)
  have h17 : Walk (Edge 1) 3 (Vis 0 [3]) 8 8 (Vis 9 []) := takeChild (w:=0) (a:=8) (last:=0) (by decide) (by decide) h16 case_0_0
  have h18 : Walk (Edge 1) 3 (Vis 0 [3]) 9 9 (Vis 9 [9]) := takeSub (y:=9) h17 (by decide +kernel)
  have h19 : Walk (Edge 1) 3 (Vis 0 [3]) 9 9 (Vis 10 []) := takeChild (w:=0) (a:=9) (last:=0) (by decide) (by decide) h18 case_0_0
  exact h19

theorem case_1_22 : Walk (Edge 1) 9 (Vis 0 [9,3]) 8 8 (Vis 10 []) := by
  have h0 : Walk (Edge 1) 9 (Vis 0 [9,3]) 0 9 (Vis 0 [9,3]) := .nil
  have h1 : Walk (Edge 1) 9 (Vis 0 [9,3]) 1 0 (Vis 0 [0,9,3]) := takeSub (y:=0) h0 (by decide +kernel)
  have h2 : Walk (Edge 1) 9 (Vis 0 [9,3]) 1 0 (Vis 1 [9,3]) := takeChild (w:=0) (a:=0) (last:=0) (by decide) (by decide) h1 case_0_0
  have h3 : Walk (Edge 1) 9 (Vis 0 [9,3]) 2 1 (Vis 1 [1,9,3]) := takeSub (y:=1) h2 (by decide +kernel)
  have h4 : Walk (Edge 1) 9 (Vis 0 [9,3]) 2 1 (Vis 2 [9,3]) := takeChild (w:=0) (a:=1) (last:=0) (by decide) (by decide) h3 case_0_0
  have h5 : Walk (Edge 1) 9 (Vis 0 [9,3]) 3 2 (Vis 2 [2,9,3]) := takeSub (y:=2) h4 (by decide +kernel)
  have h6 : Walk (Edge 1) 9 (Vis 0 [9,3]) 3 2 (Vis 3 [9,3]) := takeChild (w:=0) (a:=2) (last:=0) (by decide) (by decide) h5 case_0_0
  have h7 : Walk (Edge 1) 9 (Vis 0 [9,3]) 3 2 (Vis 4 [9]) := advanceOne h6 (by decide)
  have h8 : Walk (Edge 1) 9 (Vis 0 [9,3]) 4 4 (Vis 4 [4,9]) := takeSub (y:=4) h7 (by decide +kernel)
  have h9 : Walk (Edge 1) 9 (Vis 0 [9,3]) 4 4 (Vis 5 [9]) := takeChild (w:=0) (a:=4) (last:=0) (by decide) (by decide) h8 case_0_0
  have h10 : Walk (Edge 1) 9 (Vis 0 [9,3]) 5 5 (Vis 5 [5,9]) := takeSub (y:=5) h9 (by decide +kernel)
  have h11 : Walk (Edge 1) 9 (Vis 0 [9,3]) 5 5 (Vis 6 [9]) := takeChild (w:=0) (a:=5) (last:=0) (by decide) (by decide) h10 case_0_0
  have h12 : Walk (Edge 1) 9 (Vis 0 [9,3]) 6 6 (Vis 6 [6,9]) := takeSub (y:=6) h11 (by decide +kernel)
  have h13 : Walk (Edge 1) 9 (Vis 0 [9,3]) 6 6 (Vis 7 [9]) := takeChild (w:=0) (a:=6) (last:=0) (by decide) (by decide) h12 case_0_0
  have h14 : Walk (Edge 1) 9 (Vis 0 [9,3]) 7 7 (Vis 7 [7,9]) := takeSub (y:=7) h13 (by decide +kernel)
  have h15 : Walk (Edge 1) 9 (Vis 0 [9,3]) 7 7 (Vis 8 [9]) := takeChild (w:=0) (a:=7) (last:=0) (by decide) (by decide) h14 case_0_0
  have h16 : Walk (Edge 1) 9 (Vis 0 [9,3]) 8 8 (Vis 8 [8,9]) := takeSub (y:=8) h15 (by decide +kernel)
  have h17 : Walk (Edge 1) 9 (Vis 0 [9,3]) 8 8 (Vis 9 [9]) := takeChild (w:=0) (a:=8) (last:=0) (by decide) (by decide) h16 case_0_0
  have h18 : Walk (Edge 1) 9 (Vis 0 [9,3]) 8 8 (Vis 10 []) := advanceOne h17 (by decide)
  exact h18

theorem case_1_23 : Walk (Edge 1) 9 (Vis 0 [9,8,3]) 7 7 (Vis 10 []) := by
  have h0 : Walk (Edge 1) 9 (Vis 0 [9,8,3]) 0 9 (Vis 0 [9,8,3]) := .nil
  have h1 : Walk (Edge 1) 9 (Vis 0 [9,8,3]) 1 0 (Vis 0 [0,9,8,3]) := takeSub (y:=0) h0 (by decide +kernel)
  have h2 : Walk (Edge 1) 9 (Vis 0 [9,8,3]) 1 0 (Vis 1 [9,8,3]) := takeChild (w:=0) (a:=0) (last:=0) (by decide) (by decide) h1 case_0_0
  have h3 : Walk (Edge 1) 9 (Vis 0 [9,8,3]) 2 1 (Vis 1 [1,9,8,3]) := takeSub (y:=1) h2 (by decide +kernel)
  have h4 : Walk (Edge 1) 9 (Vis 0 [9,8,3]) 2 1 (Vis 2 [9,8,3]) := takeChild (w:=0) (a:=1) (last:=0) (by decide) (by decide) h3 case_0_0
  have h5 : Walk (Edge 1) 9 (Vis 0 [9,8,3]) 3 2 (Vis 2 [2,9,8,3]) := takeSub (y:=2) h4 (by decide +kernel)
  have h6 : Walk (Edge 1) 9 (Vis 0 [9,8,3]) 3 2 (Vis 3 [9,8,3]) := takeChild (w:=0) (a:=2) (last:=0) (by decide) (by decide) h5 case_0_0
  have h7 : Walk (Edge 1) 9 (Vis 0 [9,8,3]) 3 2 (Vis 4 [9,8]) := advanceOne h6 (by decide)
  have h8 : Walk (Edge 1) 9 (Vis 0 [9,8,3]) 4 4 (Vis 4 [4,9,8]) := takeSub (y:=4) h7 (by decide +kernel)
  have h9 : Walk (Edge 1) 9 (Vis 0 [9,8,3]) 4 4 (Vis 5 [9,8]) := takeChild (w:=0) (a:=4) (last:=0) (by decide) (by decide) h8 case_0_0
  have h10 : Walk (Edge 1) 9 (Vis 0 [9,8,3]) 5 5 (Vis 5 [5,9,8]) := takeSub (y:=5) h9 (by decide +kernel)
  have h11 : Walk (Edge 1) 9 (Vis 0 [9,8,3]) 5 5 (Vis 6 [9,8]) := takeChild (w:=0) (a:=5) (last:=0) (by decide) (by decide) h10 case_0_0
  have h12 : Walk (Edge 1) 9 (Vis 0 [9,8,3]) 6 6 (Vis 6 [6,9,8]) := takeSub (y:=6) h11 (by decide +kernel)
  have h13 : Walk (Edge 1) 9 (Vis 0 [9,8,3]) 6 6 (Vis 7 [9,8]) := takeChild (w:=0) (a:=6) (last:=0) (by decide) (by decide) h12 case_0_0
  have h14 : Walk (Edge 1) 9 (Vis 0 [9,8,3]) 7 7 (Vis 7 [7,9,8]) := takeSub (y:=7) h13 (by decide +kernel)
  have h15 : Walk (Edge 1) 9 (Vis 0 [9,8,3]) 7 7 (Vis 8 [9,8]) := takeChild (w:=0) (a:=7) (last:=0) (by decide) (by decide) h14 case_0_0
  have h16 : Walk (Edge 1) 9 (Vis 0 [9,8,3]) 7 7 (Vis 9 [9]) := advanceOne h15 (by decide)
  have h17 : Walk (Edge 1) 9 (Vis 0 [9,8,3]) 7 7 (Vis 10 []) := advanceOne h16 (by decide)
  exact h17

theorem case_1_24 : Walk (Edge 1) 9 (Vis 0 [9,8,7,3]) 6 6 (Vis 10 []) := by
  have h0 : Walk (Edge 1) 9 (Vis 0 [9,8,7,3]) 0 9 (Vis 0 [9,8,7,3]) := .nil
  have h1 : Walk (Edge 1) 9 (Vis 0 [9,8,7,3]) 1 0 (Vis 0 [0,9,8,7,3]) := takeSub (y:=0) h0 (by decide +kernel)
  have h2 : Walk (Edge 1) 9 (Vis 0 [9,8,7,3]) 1 0 (Vis 1 [9,8,7,3]) := takeChild (w:=0) (a:=0) (last:=0) (by decide) (by decide) h1 case_0_0
  have h3 : Walk (Edge 1) 9 (Vis 0 [9,8,7,3]) 2 1 (Vis 1 [1,9,8,7,3]) := takeSub (y:=1) h2 (by decide +kernel)
  have h4 : Walk (Edge 1) 9 (Vis 0 [9,8,7,3]) 2 1 (Vis 2 [9,8,7,3]) := takeChild (w:=0) (a:=1) (last:=0) (by decide) (by decide) h3 case_0_0
  have h5 : Walk (Edge 1) 9 (Vis 0 [9,8,7,3]) 3 2 (Vis 2 [2,9,8,7,3]) := takeSub (y:=2) h4 (by decide +kernel)
  have h6 : Walk (Edge 1) 9 (Vis 0 [9,8,7,3]) 3 2 (Vis 3 [9,8,7,3]) := takeChild (w:=0) (a:=2) (last:=0) (by decide) (by decide) h5 case_0_0
  have h7 : Walk (Edge 1) 9 (Vis 0 [9,8,7,3]) 3 2 (Vis 4 [9,8,7]) := advanceOne h6 (by decide)
  have h8 : Walk (Edge 1) 9 (Vis 0 [9,8,7,3]) 4 4 (Vis 4 [4,9,8,7]) := takeSub (y:=4) h7 (by decide +kernel)
  have h9 : Walk (Edge 1) 9 (Vis 0 [9,8,7,3]) 4 4 (Vis 5 [9,8,7]) := takeChild (w:=0) (a:=4) (last:=0) (by decide) (by decide) h8 case_0_0
  have h10 : Walk (Edge 1) 9 (Vis 0 [9,8,7,3]) 5 5 (Vis 5 [5,9,8,7]) := takeSub (y:=5) h9 (by decide +kernel)
  have h11 : Walk (Edge 1) 9 (Vis 0 [9,8,7,3]) 5 5 (Vis 6 [9,8,7]) := takeChild (w:=0) (a:=5) (last:=0) (by decide) (by decide) h10 case_0_0
  have h12 : Walk (Edge 1) 9 (Vis 0 [9,8,7,3]) 6 6 (Vis 6 [6,9,8,7]) := takeSub (y:=6) h11 (by decide +kernel)
  have h13 : Walk (Edge 1) 9 (Vis 0 [9,8,7,3]) 6 6 (Vis 7 [9,8,7]) := takeChild (w:=0) (a:=6) (last:=0) (by decide) (by decide) h12 case_0_0
  have h14 : Walk (Edge 1) 9 (Vis 0 [9,8,7,3]) 6 6 (Vis 8 [9,8]) := advanceOne h13 (by decide)
  have h15 : Walk (Edge 1) 9 (Vis 0 [9,8,7,3]) 6 6 (Vis 9 [9]) := advanceOne h14 (by decide)
  have h16 : Walk (Edge 1) 9 (Vis 0 [9,8,7,3]) 6 6 (Vis 10 []) := advanceOne h15 (by decide)
  exact h16

theorem case_1_25 : Walk (Edge 1) 9 (Vis 0 [9,8,7,6,3]) 5 5 (Vis 10 []) := by
  have h0 : Walk (Edge 1) 9 (Vis 0 [9,8,7,6,3]) 0 9 (Vis 0 [9,8,7,6,3]) := .nil
  have h1 : Walk (Edge 1) 9 (Vis 0 [9,8,7,6,3]) 1 0 (Vis 0 [0,9,8,7,6,3]) := takeSub (y:=0) h0 (by decide +kernel)
  have h2 : Walk (Edge 1) 9 (Vis 0 [9,8,7,6,3]) 1 0 (Vis 1 [9,8,7,6,3]) := takeChild (w:=0) (a:=0) (last:=0) (by decide) (by decide) h1 case_0_0
  have h3 : Walk (Edge 1) 9 (Vis 0 [9,8,7,6,3]) 2 1 (Vis 1 [1,9,8,7,6,3]) := takeSub (y:=1) h2 (by decide +kernel)
  have h4 : Walk (Edge 1) 9 (Vis 0 [9,8,7,6,3]) 2 1 (Vis 2 [9,8,7,6,3]) := takeChild (w:=0) (a:=1) (last:=0) (by decide) (by decide) h3 case_0_0
  have h5 : Walk (Edge 1) 9 (Vis 0 [9,8,7,6,3]) 3 2 (Vis 2 [2,9,8,7,6,3]) := takeSub (y:=2) h4 (by decide +kernel)
  have h6 : Walk (Edge 1) 9 (Vis 0 [9,8,7,6,3]) 3 2 (Vis 3 [9,8,7,6,3]) := takeChild (w:=0) (a:=2) (last:=0) (by decide) (by decide) h5 case_0_0
  have h7 : Walk (Edge 1) 9 (Vis 0 [9,8,7,6,3]) 3 2 (Vis 4 [9,8,7,6]) := advanceOne h6 (by decide)
  have h8 : Walk (Edge 1) 9 (Vis 0 [9,8,7,6,3]) 4 4 (Vis 4 [4,9,8,7,6]) := takeSub (y:=4) h7 (by decide +kernel)
  have h9 : Walk (Edge 1) 9 (Vis 0 [9,8,7,6,3]) 4 4 (Vis 5 [9,8,7,6]) := takeChild (w:=0) (a:=4) (last:=0) (by decide) (by decide) h8 case_0_0
  have h10 : Walk (Edge 1) 9 (Vis 0 [9,8,7,6,3]) 5 5 (Vis 5 [5,9,8,7,6]) := takeSub (y:=5) h9 (by decide +kernel)
  have h11 : Walk (Edge 1) 9 (Vis 0 [9,8,7,6,3]) 5 5 (Vis 6 [9,8,7,6]) := takeChild (w:=0) (a:=5) (last:=0) (by decide) (by decide) h10 case_0_0
  have h12 : Walk (Edge 1) 9 (Vis 0 [9,8,7,6,3]) 5 5 (Vis 7 [9,8,7]) := advanceOne h11 (by decide)
  have h13 : Walk (Edge 1) 9 (Vis 0 [9,8,7,6,3]) 5 5 (Vis 8 [9,8]) := advanceOne h12 (by decide)
  have h14 : Walk (Edge 1) 9 (Vis 0 [9,8,7,6,3]) 5 5 (Vis 9 [9]) := advanceOne h13 (by decide)
  have h15 : Walk (Edge 1) 9 (Vis 0 [9,8,7,6,3]) 5 5 (Vis 10 []) := advanceOne h14 (by decide)
  exact h15

theorem case_1_26 : Walk (Edge 1) 9 (Vis 0 [9,8,7,6,5,3]) 4 4 (Vis 10 []) := by
  have h0 : Walk (Edge 1) 9 (Vis 0 [9,8,7,6,5,3]) 0 9 (Vis 0 [9,8,7,6,5,3]) := .nil
  have h1 : Walk (Edge 1) 9 (Vis 0 [9,8,7,6,5,3]) 1 0 (Vis 0 [0,9,8,7,6,5,3]) := takeSub (y:=0) h0 (by decide +kernel)
  have h2 : Walk (Edge 1) 9 (Vis 0 [9,8,7,6,5,3]) 1 0 (Vis 1 [9,8,7,6,5,3]) := takeChild (w:=0) (a:=0) (last:=0) (by decide) (by decide) h1 case_0_0
  have h3 : Walk (Edge 1) 9 (Vis 0 [9,8,7,6,5,3]) 2 1 (Vis 1 [1,9,8,7,6,5,3]) := takeSub (y:=1) h2 (by decide +kernel)
  have h4 : Walk (Edge 1) 9 (Vis 0 [9,8,7,6,5,3]) 2 1 (Vis 2 [9,8,7,6,5,3]) := takeChild (w:=0) (a:=1) (last:=0) (by decide) (by decide) h3 case_0_0
  have h5 : Walk (Edge 1) 9 (Vis 0 [9,8,7,6,5,3]) 3 2 (Vis 2 [2,9,8,7,6,5,3]) := takeSub (y:=2) h4 (by decide +kernel)
  have h6 : Walk (Edge 1) 9 (Vis 0 [9,8,7,6,5,3]) 3 2 (Vis 3 [9,8,7,6,5,3]) := takeChild (w:=0) (a:=2) (last:=0) (by decide) (by decide) h5 case_0_0
  have h7 : Walk (Edge 1) 9 (Vis 0 [9,8,7,6,5,3]) 3 2 (Vis 4 [9,8,7,6,5]) := advanceOne h6 (by decide)
  have h8 : Walk (Edge 1) 9 (Vis 0 [9,8,7,6,5,3]) 4 4 (Vis 4 [4,9,8,7,6,5]) := takeSub (y:=4) h7 (by decide +kernel)
  have h9 : Walk (Edge 1) 9 (Vis 0 [9,8,7,6,5,3]) 4 4 (Vis 5 [9,8,7,6,5]) := takeChild (w:=0) (a:=4) (last:=0) (by decide) (by decide) h8 case_0_0
  have h10 : Walk (Edge 1) 9 (Vis 0 [9,8,7,6,5,3]) 4 4 (Vis 6 [9,8,7,6]) := advanceOne h9 (by decide)
  have h11 : Walk (Edge 1) 9 (Vis 0 [9,8,7,6,5,3]) 4 4 (Vis 7 [9,8,7]) := advanceOne h10 (by decide)
  have h12 : Walk (Edge 1) 9 (Vis 0 [9,8,7,6,5,3]) 4 4 (Vis 8 [9,8]) := advanceOne h11 (by decide)
  have h13 : Walk (Edge 1) 9 (Vis 0 [9,8,7,6,5,3]) 4 4 (Vis 9 [9]) := advanceOne h12 (by decide)
  have h14 : Walk (Edge 1) 9 (Vis 0 [9,8,7,6,5,3]) 4 4 (Vis 10 []) := advanceOne h13 (by decide)
  exact h14

theorem case_1_27 : Walk (Edge 1) 9 (Vis 0 [9,8,7,6,5,4,3]) 3 2 (Vis 10 []) := by
  have h0 : Walk (Edge 1) 9 (Vis 0 [9,8,7,6,5,4,3]) 0 9 (Vis 0 [9,8,7,6,5,4,3]) := .nil
  have h1 : Walk (Edge 1) 9 (Vis 0 [9,8,7,6,5,4,3]) 1 0 (Vis 0 [0,9,8,7,6,5,4,3]) := takeSub (y:=0) h0 (by decide +kernel)
  have h2 : Walk (Edge 1) 9 (Vis 0 [9,8,7,6,5,4,3]) 1 0 (Vis 1 [9,8,7,6,5,4,3]) := takeChild (w:=0) (a:=0) (last:=0) (by decide) (by decide) h1 case_0_0
  have h3 : Walk (Edge 1) 9 (Vis 0 [9,8,7,6,5,4,3]) 2 1 (Vis 1 [1,9,8,7,6,5,4,3]) := takeSub (y:=1) h2 (by decide +kernel)
  have h4 : Walk (Edge 1) 9 (Vis 0 [9,8,7,6,5,4,3]) 2 1 (Vis 2 [9,8,7,6,5,4,3]) := takeChild (w:=0) (a:=1) (last:=0) (by decide) (by decide) h3 case_0_0
  have h5 : Walk (Edge 1) 9 (Vis 0 [9,8,7,6,5,4,3]) 3 2 (Vis 2 [2,9,8,7,6,5,4,3]) := takeSub (y:=2) h4 (by decide +kernel)
  have h6 : Walk (Edge 1) 9 (Vis 0 [9,8,7,6,5,4,3]) 3 2 (Vis 3 [9,8,7,6,5,4,3]) := takeChild (w:=0) (a:=2) (last:=0) (by decide) (by decide) h5 case_0_0
  have h7 : Walk (Edge 1) 9 (Vis 0 [9,8,7,6,5,4,3]) 3 2 (Vis 4 [9,8,7,6,5,4]) := advanceOne h6 (by decide)
  have h8 : Walk (Edge 1) 9 (Vis 0 [9,8,7,6,5,4,3]) 3 2 (Vis 5 [9,8,7,6,5]) := advanceOne h7 (by decide)
  have h9 : Walk (Edge 1) 9 (Vis 0 [9,8,7,6,5,4,3]) 3 2 (Vis 6 [9,8,7,6]) := advanceOne h8 (by decide)
  have h10 : Walk (Edge 1) 9 (Vis 0 [9,8,7,6,5,4,3]) 3 2 (Vis 7 [9,8,7]) := advanceOne h9 (by decide)
  have h11 : Walk (Edge 1) 9 (Vis 0 [9,8,7,6,5,4,3]) 3 2 (Vis 8 [9,8]) := advanceOne h10 (by decide)
  have h12 : Walk (Edge 1) 9 (Vis 0 [9,8,7,6,5,4,3]) 3 2 (Vis 9 [9]) := advanceOne h11 (by decide)
  have h13 : Walk (Edge 1) 9 (Vis 0 [9,8,7,6,5,4,3]) 3 2 (Vis 10 []) := advanceOne h12 (by decide)
  exact h13

theorem case_1_28 : Walk (Edge 1) 2 (Vis 0 [2]) 9 9 (Vis 10 []) := by
  have h0 : Walk (Edge 1) 2 (Vis 0 [2]) 0 2 (Vis 0 [2]) := .nil
  have h1 : Walk (Edge 1) 2 (Vis 0 [2]) 1 0 (Vis 0 [0,2]) := takeSub (y:=0) h0 (by decide +kernel)
  have h2 : Walk (Edge 1) 2 (Vis 0 [2]) 1 0 (Vis 1 [2]) := takeChild (w:=0) (a:=0) (last:=0) (by decide) (by decide) h1 case_0_0
  have h3 : Walk (Edge 1) 2 (Vis 0 [2]) 2 1 (Vis 1 [1,2]) := takeSub (y:=1) h2 (by decide +kernel)
  have h4 : Walk (Edge 1) 2 (Vis 0 [2]) 2 1 (Vis 2 [2]) := takeChild (w:=0) (a:=1) (last:=0) (by decide) (by decide) h3 case_0_0
  have h5 : Walk (Edge 1) 2 (Vis 0 [2]) 2 1 (Vis 3 []) := advanceOne h4 (by decide)
  have h6 : Walk (Edge 1) 2 (Vis 0 [2]) 3 3 (Vis 3 [3]) := takeSub (y:=3) h5 (by decide +kernel)
  have h7 : Walk (Edge 1) 2 (Vis 0 [2]) 3 3 (Vis 4 []) := takeChild (w:=0) (a:=3) (last:=0) (by decide) (by decide) h6 case_0_0
  have h8 : Walk (Edge 1) 2 (Vis 0 [2]) 4 4 (Vis 4 [4]) := takeSub (y:=4) h7 (by decide +kernel)
  have h9 : Walk (Edge 1) 2 (Vis 0 [2]) 4 4 (Vis 5 []) := takeChild (w:=0) (a:=4) (last:=0) (by decide) (by decide) h8 case_0_0
  have h10 : Walk (Edge 1) 2 (Vis 0 [2]) 5 5 (Vis 5 [5]) := takeSub (y:=5) h9 (by decide +kernel)
  have h11 : Walk (Edge 1) 2 (Vis 0 [2]) 5 5 (Vis 6 []) := takeChild (w:=0) (a:=5) (last:=0) (by decide) (by decide) h10 case_0_0
  have h12 : Walk (Edge 1) 2 (Vis 0 [2]) 6 6 (Vis 6 [6]) := takeSub (y:=6) h11 (by decide +kernel)
  have h13 : Walk (Edge 1) 2 (Vis 0 [2]) 6 6 (Vis 7 []) := takeChild (w:=0) (a:=6) (last:=0) (by decide) (by decide) h12 case_0_0
  have h14 : Walk (Edge 1) 2 (Vis 0 [2]) 7 7 (Vis 7 [7]) := takeSub (y:=7) h13 (by decide +kernel)
  have h15 : Walk (Edge 1) 2 (Vis 0 [2]) 7 7 (Vis 8 []) := takeChild (w:=0) (a:=7) (last:=0) (by decide) (by decide) h14 case_0_0
  have h16 : Walk (Edge 1) 2 (Vis 0 [2]) 8 8 (Vis 8 [8]) := takeSub (y:=8) h15 (by decide +kernel)
  have h17 : Walk (Edge 1) 2 (Vis 0 [2]) 8 8 (Vis 9 []) := takeChild (w:=0) (a:=8) (last:=0) (by decide) (by decide) h16 case_0_0
  have h18 : Walk (Edge 1) 2 (Vis 0 [2]) 9 9 (Vis 9 [9]) := takeSub (y:=9) h17 (by decide +kernel)
  have h19 : Walk (Edge 1) 2 (Vis 0 [2]) 9 9 (Vis 10 []) := takeChild (w:=0) (a:=9) (last:=0) (by decide) (by decide) h18 case_0_0
  exact h19

theorem case_1_29 : Walk (Edge 1) 9 (Vis 0 [9,2]) 8 8 (Vis 10 []) := by
  have h0 : Walk (Edge 1) 9 (Vis 0 [9,2]) 0 9 (Vis 0 [9,2]) := .nil
  have h1 : Walk (Edge 1) 9 (Vis 0 [9,2]) 1 0 (Vis 0 [0,9,2]) := takeSub (y:=0) h0 (by decide +kernel)
  have h2 : Walk (Edge 1) 9 (Vis 0 [9,2]) 1 0 (Vis 1 [9,2]) := takeChild (w:=0) (a:=0) (last:=0) (by decide) (by decide) h1 case_0_0
  have h3 : Walk (Edge 1) 9 (Vis 0 [9,2]) 2 1 (Vis 1 [1,9,2]) := takeSub (y:=1) h2 (by decide +kernel)
  have h4 : Walk (Edge 1) 9 (Vis 0 [9,2]) 2 1 (Vis 2 [9,2]) := takeChild (w:=0) (a:=1) (last:=0) (by decide) (by decide) h3 case_0_0
  have h5 : Walk (Edge 1) 9 (Vis 0 [9,2]) 2 1 (Vis 3 [9]) := advanceOne h4 (by decide)
  have h6 : Walk (Edge 1) 9 (Vis 0 [9,2]) 3 3 (Vis 3 [3,9]) := takeSub (y:=3) h5 (by decide +kernel)
  have h7 : Walk (Edge 1) 9 (Vis 0 [9,2]) 3 3 (Vis 4 [9]) := takeChild (w:=0) (a:=3) (last:=0) (by decide) (by decide) h6 case_0_0
  have h8 : Walk (Edge 1) 9 (Vis 0 [9,2]) 4 4 (Vis 4 [4,9]) := takeSub (y:=4) h7 (by decide +kernel)
  have h9 : Walk (Edge 1) 9 (Vis 0 [9,2]) 4 4 (Vis 5 [9]) := takeChild (w:=0) (a:=4) (last:=0) (by decide) (by decide) h8 case_0_0
  have h10 : Walk (Edge 1) 9 (Vis 0 [9,2]) 5 5 (Vis 5 [5,9]) := takeSub (y:=5) h9 (by decide +kernel)
  have h11 : Walk (Edge 1) 9 (Vis 0 [9,2]) 5 5 (Vis 6 [9]) := takeChild (w:=0) (a:=5) (last:=0) (by decide) (by decide) h10 case_0_0
  have h12 : Walk (Edge 1) 9 (Vis 0 [9,2]) 6 6 (Vis 6 [6,9]) := takeSub (y:=6) h11 (by decide +kernel)
  have h13 : Walk (Edge 1) 9 (Vis 0 [9,2]) 6 6 (Vis 7 [9]) := takeChild (w:=0) (a:=6) (last:=0) (by decide) (by decide) h12 case_0_0
  have h14 : Walk (Edge 1) 9 (Vis 0 [9,2]) 7 7 (Vis 7 [7,9]) := takeSub (y:=7) h13 (by decide +kernel)
  have h15 : Walk (Edge 1) 9 (Vis 0 [9,2]) 7 7 (Vis 8 [9]) := takeChild (w:=0) (a:=7) (last:=0) (by decide) (by decide) h14 case_0_0
  have h16 : Walk (Edge 1) 9 (Vis 0 [9,2]) 8 8 (Vis 8 [8,9]) := takeSub (y:=8) h15 (by decide +kernel)
  have h17 : Walk (Edge 1) 9 (Vis 0 [9,2]) 8 8 (Vis 9 [9]) := takeChild (w:=0) (a:=8) (last:=0) (by decide) (by decide) h16 case_0_0
  have h18 : Walk (Edge 1) 9 (Vis 0 [9,2]) 8 8 (Vis 10 []) := advanceOne h17 (by decide)
  exact h18

theorem case_1_30 : Walk (Edge 1) 9 (Vis 0 [9,8,2]) 7 7 (Vis 10 []) := by
  have h0 : Walk (Edge 1) 9 (Vis 0 [9,8,2]) 0 9 (Vis 0 [9,8,2]) := .nil
  have h1 : Walk (Edge 1) 9 (Vis 0 [9,8,2]) 1 0 (Vis 0 [0,9,8,2]) := takeSub (y:=0) h0 (by decide +kernel)
  have h2 : Walk (Edge 1) 9 (Vis 0 [9,8,2]) 1 0 (Vis 1 [9,8,2]) := takeChild (w:=0) (a:=0) (last:=0) (by decide) (by decide) h1 case_0_0
  have h3 : Walk (Edge 1) 9 (Vis 0 [9,8,2]) 2 1 (Vis 1 [1,9,8,2]) := takeSub (y:=1) h2 (by decide +kernel)
  have h4 : Walk (Edge 1) 9 (Vis 0 [9,8,2]) 2 1 (Vis 2 [9,8,2]) := takeChild (w:=0) (a:=1) (last:=0) (by decide) (by decide) h3 case_0_0
  have h5 : Walk (Edge 1) 9 (Vis 0 [9,8,2]) 2 1 (Vis 3 [9,8]) := advanceOne h4 (by decide)
  have h6 : Walk (Edge 1) 9 (Vis 0 [9,8,2]) 3 3 (Vis 3 [3,9,8]) := takeSub (y:=3) h5 (by decide +kernel)
  have h7 : Walk (Edge 1) 9 (Vis 0 [9,8,2]) 3 3 (Vis 4 [9,8]) := takeChild (w:=0) (a:=3) (last:=0) (by decide) (by decide) h6 case_0_0
  have h8 : Walk (Edge 1) 9 (Vis 0 [9,8,2]) 4 4 (Vis 4 [4,9,8]) := takeSub (y:=4) h7 (by decide +kernel)
  have h9 : Walk (Edge 1) 9 (Vis 0 [9,8,2]) 4 4 (Vis 5 [9,8]) := takeChild (w:=0) (a:=4) (last:=0) (by decide) (by decide) h8 case_0_0
  have h10 : Walk (Edge 1) 9 (Vis 0 [9,8,2]) 5 5 (Vis 5 [5,9,8]) := takeSub (y:=5) h9 (by decide +kernel)
  have h11 : Walk (Edge 1) 9 (Vis 0 [9,8,2]) 5 5 (Vis 6 [9,8]) := takeChild (w:=0) (a:=5) (last:=0) (by decide) (by decide) h10 case_0_0
  have h12 : Walk (Edge 1) 9 (Vis 0 [9,8,2]) 6 6 (Vis 6 [6,9,8]) := takeSub (y:=6) h11 (by decide +kernel)
  have h13 : Walk (Edge 1) 9 (Vis 0 [9,8,2]) 6 6 (Vis 7 [9,8]) := takeChild (w:=0) (a:=6) (last:=0) (by decide) (by decide) h12 case_0_0
  have h14 : Walk (Edge 1) 9 (Vis 0 [9,8,2]) 7 7 (Vis 7 [7,9,8]) := takeSub (y:=7) h13 (by decide +kernel)
  have h15 : Walk (Edge 1) 9 (Vis 0 [9,8,2]) 7 7 (Vis 8 [9,8]) := takeChild (w:=0) (a:=7) (last:=0) (by decide) (by decide) h14 case_0_0
  have h16 : Walk (Edge 1) 9 (Vis 0 [9,8,2]) 7 7 (Vis 9 [9]) := advanceOne h15 (by decide)
  have h17 : Walk (Edge 1) 9 (Vis 0 [9,8,2]) 7 7 (Vis 10 []) := advanceOne h16 (by decide)
  exact h17

theorem case_1_31 : Walk (Edge 1) 9 (Vis 0 [9,8,7,2]) 6 6 (Vis 10 []) := by
  have h0 : Walk (Edge 1) 9 (Vis 0 [9,8,7,2]) 0 9 (Vis 0 [9,8,7,2]) := .nil
  have h1 : Walk (Edge 1) 9 (Vis 0 [9,8,7,2]) 1 0 (Vis 0 [0,9,8,7,2]) := takeSub (y:=0) h0 (by decide +kernel)
  have h2 : Walk (Edge 1) 9 (Vis 0 [9,8,7,2]) 1 0 (Vis 1 [9,8,7,2]) := takeChild (w:=0) (a:=0) (last:=0) (by decide) (by decide) h1 case_0_0
  have h3 : Walk (Edge 1) 9 (Vis 0 [9,8,7,2]) 2 1 (Vis 1 [1,9,8,7,2]) := takeSub (y:=1) h2 (by decide +kernel)
  have h4 : Walk (Edge 1) 9 (Vis 0 [9,8,7,2]) 2 1 (Vis 2 [9,8,7,2]) := takeChild (w:=0) (a:=1) (last:=0) (by decide) (by decide) h3 case_0_0
  have h5 : Walk (Edge 1) 9 (Vis 0 [9,8,7,2]) 2 1 (Vis 3 [9,8,7]) := advanceOne h4 (by decide)
  have h6 : Walk (Edge 1) 9 (Vis 0 [9,8,7,2]) 3 3 (Vis 3 [3,9,8,7]) := takeSub (y:=3) h5 (by decide +kernel)
  have h7 : Walk (Edge 1) 9 (Vis 0 [9,8,7,2]) 3 3 (Vis 4 [9,8,7]) := takeChild (w:=0) (a:=3) (last:=0) (by decide) (by decide) h6 case_0_0
  have h8 : Walk (Edge 1) 9 (Vis 0 [9,8,7,2]) 4 4 (Vis 4 [4,9,8,7]) := takeSub (y:=4) h7 (by decide +kernel)
  have h9 : Walk (Edge 1) 9 (Vis 0 [9,8,7,2]) 4 4 (Vis 5 [9,8,7]) := takeChild (w:=0) (a:=4) (last:=0) (by decide) (by decide) h8 case_0_0
  have h10 : Walk (Edge 1) 9 (Vis 0 [9,8,7,2]) 5 5 (Vis 5 [5,9,8,7]) := takeSub (y:=5) h9 (by decide +kernel)
  have h11 : Walk (Edge 1) 9 (Vis 0 [9,8,7,2]) 5 5 (Vis 6 [9,8,7]) := takeChild (w:=0) (a:=5) (last:=0) (by decide) (by decide) h10 case_0_0
  have h12 : Walk (Edge 1) 9 (Vis 0 [9,8,7,2]) 6 6 (Vis 6 [6,9,8,7]) := takeSub (y:=6) h11 (by decide +kernel)
  have h13 : Walk (Edge 1) 9 (Vis 0 [9,8,7,2]) 6 6 (Vis 7 [9,8,7]) := takeChild (w:=0) (a:=6) (last:=0) (by decide) (by decide) h12 case_0_0
  have h14 : Walk (Edge 1) 9 (Vis 0 [9,8,7,2]) 6 6 (Vis 8 [9,8]) := advanceOne h13 (by decide)
  have h15 : Walk (Edge 1) 9 (Vis 0 [9,8,7,2]) 6 6 (Vis 9 [9]) := advanceOne h14 (by decide)
  have h16 : Walk (Edge 1) 9 (Vis 0 [9,8,7,2]) 6 6 (Vis 10 []) := advanceOne h15 (by decide)
  exact h16

theorem case_1_32 : Walk (Edge 1) 9 (Vis 0 [9,8,7,6,2]) 5 5 (Vis 10 []) := by
  have h0 : Walk (Edge 1) 9 (Vis 0 [9,8,7,6,2]) 0 9 (Vis 0 [9,8,7,6,2]) := .nil
  have h1 : Walk (Edge 1) 9 (Vis 0 [9,8,7,6,2]) 1 0 (Vis 0 [0,9,8,7,6,2]) := takeSub (y:=0) h0 (by decide +kernel)
  have h2 : Walk (Edge 1) 9 (Vis 0 [9,8,7,6,2]) 1 0 (Vis 1 [9,8,7,6,2]) := takeChild (w:=0) (a:=0) (last:=0) (by decide) (by decide) h1 case_0_0
  have h3 : Walk (Edge 1) 9 (Vis 0 [9,8,7,6,2]) 2 1 (Vis 1 [1,9,8,7,6,2]) := takeSub (y:=1) h2 (by decide +kernel)
  have h4 : Walk (Edge 1) 9 (Vis 0 [9,8,7,6,2]) 2 1 (Vis 2 [9,8,7,6,2]) := takeChild (w:=0) (a:=1) (last:=0) (by decide) (by decide) h3 case_0_0
  have h5 : Walk (Edge 1) 9 (Vis 0 [9,8,7,6,2]) 2 1 (Vis 3 [9,8,7,6]) := advanceOne h4 (by decide)
  have h6 : Walk (Edge 1) 9 (Vis 0 [9,8,7,6,2]) 3 3 (Vis 3 [3,9,8,7,6]) := takeSub (y:=3) h5 (by decide +kernel)
  have h7 : Walk (Edge 1) 9 (Vis 0 [9,8,7,6,2]) 3 3 (Vis 4 [9,8,7,6]) := takeChild (w:=0) (a:=3) (last:=0) (by decide) (by decide) h6 case_0_0
  have h8 : Walk (Edge 1) 9 (Vis 0 [9,8,7,6,2]) 4 4 (Vis 4 [4,9,8,7,6]) := takeSub (y:=4) h7 (by decide +kernel)
  have h9 : Walk (Edge 1) 9 (Vis 0 [9,8,7,6,2]) 4 4 (Vis 5 [9,8,7,6]) := takeChild (w:=0) (a:=4) (last:=0) (by decide) (by decide) h8 case_0_0
  have h10 : Walk (Edge 1) 9 (Vis 0 [9,8,7,6,2]) 5 5 (Vis 5 [5,9,8,7,6]) := takeSub (y:=5) h9 (by decide +kernel)
  have h11 : Walk (Edge 1) 9 (Vis 0 [9,8,7,6,2]) 5 5 (Vis 6 [9,8,7,6]) := takeChild (w:=0) (a:=5) (last:=0) (by decide) (by decide) h10 case_0_0
  have h12 : Walk (Edge 1) 9 (Vis 0 [9,8,7,6,2]) 5 5 (Vis 7 [9,8,7]) := advanceOne h11 (by decide)
  have h13 : Walk (Edge 1) 9 (Vis 0 [9,8,7,6,2]) 5 5 (Vis 8 [9,8]) := advanceOne h12 (by decide)
  have h14 : Walk (Edge 1) 9 (Vis 0 [9,8,7,6,2]) 5 5 (Vis 9 [9]) := advanceOne h13 (by decide)
  have h15 : Walk (Edge 1) 9 (Vis 0 [9,8,7,6,2]) 5 5 (Vis 10 []) := advanceOne h14 (by decide)
  exact h15

theorem case_1_33 : Walk (Edge 1) 9 (Vis 0 [9,8,7,6,5,2]) 4 4 (Vis 10 []) := by
  have h0 : Walk (Edge 1) 9 (Vis 0 [9,8,7,6,5,2]) 0 9 (Vis 0 [9,8,7,6,5,2]) := .nil
  have h1 : Walk (Edge 1) 9 (Vis 0 [9,8,7,6,5,2]) 1 0 (Vis 0 [0,9,8,7,6,5,2]) := takeSub (y:=0) h0 (by decide +kernel)
  have h2 : Walk (Edge 1) 9 (Vis 0 [9,8,7,6,5,2]) 1 0 (Vis 1 [9,8,7,6,5,2]) := takeChild (w:=0) (a:=0) (last:=0) (by decide) (by decide) h1 case_0_0
  have h3 : Walk (Edge 1) 9 (Vis 0 [9,8,7,6,5,2]) 2 1 (Vis 1 [1,9,8,7,6,5,2]) := takeSub (y:=1) h2 (by decide +kernel)
  have h4 : Walk (Edge 1) 9 (Vis 0 [9,8,7,6,5,2]) 2 1 (Vis 2 [9,8,7,6,5,2]) := takeChild (w:=0) (a:=1) (last:=0) (by decide) (by decide) h3 case_0_0
  have h5 : Walk (Edge 1) 9 (Vis 0 [9,8,7,6,5,2]) 2 1 (Vis 3 [9,8,7,6,5]) := advanceOne h4 (by decide)
  have h6 : Walk (Edge 1) 9 (Vis 0 [9,8,7,6,5,2]) 3 3 (Vis 3 [3,9,8,7,6,5]) := takeSub (y:=3) h5 (by decide +kernel)
  have h7 : Walk (Edge 1) 9 (Vis 0 [9,8,7,6,5,2]) 3 3 (Vis 4 [9,8,7,6,5]) := takeChild (w:=0) (a:=3) (last:=0) (by decide) (by decide) h6 case_0_0
  have h8 : Walk (Edge 1) 9 (Vis 0 [9,8,7,6,5,2]) 4 4 (Vis 4 [4,9,8,7,6,5]) := takeSub (y:=4) h7 (by decide +kernel)
  have h9 : Walk (Edge 1) 9 (Vis 0 [9,8,7,6,5,2]) 4 4 (Vis 5 [9,8,7,6,5]) := takeChild (w:=0) (a:=4) (last:=0) (by decide) (by decide) h8 case_0_0
  have h10 : Walk (Edge 1) 9 (Vis 0 [9,8,7,6,5,2]) 4 4 (Vis 6 [9,8,7,6]) := advanceOne h9 (by decide)
  have h11 : Walk (Edge 1) 9 (Vis 0 [9,8,7,6,5,2]) 4 4 (Vis 7 [9,8,7]) := advanceOne h10 (by decide)
  have h12 : Walk (Edge 1) 9 (Vis 0 [9,8,7,6,5,2]) 4 4 (Vis 8 [9,8]) := advanceOne h11 (by decide)
  have h13 : Walk (Edge 1) 9 (Vis 0 [9,8,7,6,5,2]) 4 4 (Vis 9 [9]) := advanceOne h12 (by decide)
  have h14 : Walk (Edge 1) 9 (Vis 0 [9,8,7,6,5,2]) 4 4 (Vis 10 []) := advanceOne h13 (by decide)
  exact h14

theorem case_1_34 : Walk (Edge 1) 9 (Vis 0 [9,8,7,6,5,4,2]) 3 3 (Vis 10 []) := by
  have h0 : Walk (Edge 1) 9 (Vis 0 [9,8,7,6,5,4,2]) 0 9 (Vis 0 [9,8,7,6,5,4,2]) := .nil
  have h1 : Walk (Edge 1) 9 (Vis 0 [9,8,7,6,5,4,2]) 1 0 (Vis 0 [0,9,8,7,6,5,4,2]) := takeSub (y:=0) h0 (by decide +kernel)
  have h2 : Walk (Edge 1) 9 (Vis 0 [9,8,7,6,5,4,2]) 1 0 (Vis 1 [9,8,7,6,5,4,2]) := takeChild (w:=0) (a:=0) (last:=0) (by decide) (by decide) h1 case_0_0
  have h3 : Walk (Edge 1) 9 (Vis 0 [9,8,7,6,5,4,2]) 2 1 (Vis 1 [1,9,8,7,6,5,4,2]) := takeSub (y:=1) h2 (by decide +kernel)
  have h4 : Walk (Edge 1) 9 (Vis 0 [9,8,7,6,5,4,2]) 2 1 (Vis 2 [9,8,7,6,5,4,2]) := takeChild (w:=0) (a:=1) (last:=0) (by decide) (by decide) h3 case_0_0
  have h5 : Walk (Edge 1) 9 (Vis 0 [9,8,7,6,5,4,2]) 2 1 (Vis 3 [9,8,7,6,5,4]) := advanceOne h4 (by decide)
  have h6 : Walk (Edge 1) 9 (Vis 0 [9,8,7,6,5,4,2]) 3 3 (Vis 3 [3,9,8,7,6,5,4]) := takeSub (y:=3) h5 (by decide +kernel)
  have h7 : Walk (Edge 1) 9 (Vis 0 [9,8,7,6,5,4,2]) 3 3 (Vis 4 [9,8,7,6,5,4]) := takeChild (w:=0) (a:=3) (last:=0) (by decide) (by decide) h6 case_0_0
  have h8 : Walk (Edge 1) 9 (Vis 0 [9,8,7,6,5,4,2]) 3 3 (Vis 5 [9,8,7,6,5]) := advanceOne h7 (by decide)
  have h9 : Walk (Edge 1) 9 (Vis 0 [9,8,7,6,5,4,2]) 3 3 (Vis 6 [9,8,7,6]) := advanceOne h8 (by decide)
  have h10 : Walk (Edge 1) 9 (Vis 0 [9,8,7,6,5,4,2]) 3 3 (Vis 7 [9,8,7]) := advanceOne h9 (by decide)
  have h11 : Walk (Edge 1) 9 (Vis 0 [9,8,7,6,5,4,2]) 3 3 (Vis 8 [9,8]) := advanceOne h10 (by decide)
  have h12 : Walk (Edge 1) 9 (Vis 0 [9,8,7,6,5,4,2]) 3 3 (Vis 9 [9]) := advanceOne h11 (by decide)
  have h13 : Walk (Edge 1) 9 (Vis 0 [9,8,7,6,5,4,2]) 3 3 (Vis 10 []) := advanceOne h12 (by decide)
  exact h13

end FixedPoint

-- Certified suffix walks of width 2

namespace FixedPoint
theorem case_2_0 : Walk (Edge 2) 98 (Vis 0 [98]) 99 97 (Vis 100 []) := by
  have h0 : Walk (Edge 2) 98 (Vis 0 [98]) 0 98 (Vis 0 [98]) := .nil
  have h1 : Walk (Edge 2) 98 (Vis 0 [98]) 1 8 (Vis 0 [8,98]) := takeSub (y:=8) h0 (by decide +kernel)
  have h2 : Walk (Edge 2) 98 (Vis 0 [98]) 10 9 (Vis 10 [98]) := takeChild (w:=1) (a:=0) (last:=8) (by decide) (by decide) h1 case_1_1
  have h3 : Walk (Edge 2) 98 (Vis 0 [98]) 11 19 (Vis 10 [19,98]) := takeSub (y:=19) h2 (by decide +kernel)
  have h4 : Walk (Edge 2) 98 (Vis 0 [98]) 20 18 (Vis 20 [98]) := takeChild (w:=1) (a:=1) (last:=9) (by decide) (by decide) h3 case_1_0
  have h5 : Walk (Edge 2) 98 (Vis 0 [98]) 21 28 (Vis 20 [28,98]) := takeSub (y:=28) h4 (by decide +kernel)
  have h6 : Walk (Edge 2) 98 (Vis 0 [98]) 30 29 (Vis 30 [98]) := takeChild (w:=1) (a:=2) (last:=8) (by decide) (by decide) h5 case_1_1
  have h7 : Walk (Edge 2) 98 (Vis 0 [98]) 31 39 (Vis 30 [39,98]) := takeSub (y:=39) h6 (by decide +kernel)
  have h8 : Walk (Edge 2) 98 (Vis 0 [98]) 40 38 (Vis 40 [98]) := takeChild (w:=1) (a:=3) (last:=9) (by decide) (by decide) h7 case_1_0
  have h9 : Walk (Edge 2) 98 (Vis 0 [98]) 41 48 (Vis 40 [48,98]) := takeSub (y:=48) h8 (by decide +kernel)
  have h10 : Walk (Edge 2) 98 (Vis 0 [98]) 50 49 (Vis 50 [98]) := takeChild (w:=1) (a:=4) (last:=8) (by decide) (by decide) h9 case_1_1
  have h11 : Walk (Edge 2) 98 (Vis 0 [98]) 51 59 (Vis 50 [59,98]) := takeSub (y:=59) h10 (by decide +kernel)
  have h12 : Walk (Edge 2) 98 (Vis 0 [98]) 60 58 (Vis 60 [98]) := takeChild (w:=1) (a:=5) (last:=9) (by decide) (by decide) h11 case_1_0
  have h13 : Walk (Edge 2) 98 (Vis 0 [98]) 61 68 (Vis 60 [68,98]) := takeSub (y:=68) h12 (by decide +kernel)
  have h14 : Walk (Edge 2) 98 (Vis 0 [98]) 70 69 (Vis 70 [98]) := takeChild (w:=1) (a:=6) (last:=8) (by decide) (by decide) h13 case_1_1
  have h15 : Walk (Edge 2) 98 (Vis 0 [98]) 71 79 (Vis 70 [79,98]) := takeSub (y:=79) h14 (by decide +kernel)
  have h16 : Walk (Edge 2) 98 (Vis 0 [98]) 80 78 (Vis 80 [98]) := takeChild (w:=1) (a:=7) (last:=9) (by decide) (by decide) h15 case_1_0
  have h17 : Walk (Edge 2) 98 (Vis 0 [98]) 81 88 (Vis 80 [88,98]) := takeSub (y:=88) h16 (by decide +kernel)
  have h18 : Walk (Edge 2) 98 (Vis 0 [98]) 90 89 (Vis 90 [98]) := takeChild (w:=1) (a:=8) (last:=8) (by decide) (by decide) h17 case_1_1
  have h19 : Walk (Edge 2) 98 (Vis 0 [98]) 91 99 (Vis 90 [99,98]) := takeSub (y:=99) h18 (by decide +kernel)
  have h20 : Walk (Edge 2) 98 (Vis 0 [98]) 99 97 (Vis 100 []) := takeChild (w:=1) (a:=9) (last:=9) (by decide) (by decide) h19 case_1_2
  exact h20

theorem case_2_1 : Walk (Edge 2) 97 (Vis 0 [97]) 99 98 (Vis 100 []) := by
  have h0 : Walk (Edge 2) 97 (Vis 0 [97]) 0 97 (Vis 0 [97]) := .nil
  have h1 : Walk (Edge 2) 97 (Vis 0 [97]) 1 7 (Vis 0 [7,97]) := takeSub (y:=7) h0 (by decide +kernel)
  have h2 : Walk (Edge 2) 97 (Vis 0 [97]) 10 9 (Vis 10 [97]) := takeChild (w:=1) (a:=0) (last:=7) (by decide) (by decide) h1 case_1_3
  have h3 : Walk (Edge 2) 97 (Vis 0 [97]) 11 19 (Vis 10 [19,97]) := takeSub (y:=19) h2 (by decide +kernel)
  have h4 : Walk (Edge 2) 97 (Vis 0 [97]) 20 18 (Vis 20 [97]) := takeChild (w:=1) (a:=1) (last:=9) (by decide) (by decide) h3 case_1_0
  have h5 : Walk (Edge 2) 97 (Vis 0 [97]) 21 28 (Vis 20 [28,97]) := takeSub (y:=28) h4 (by decide +kernel)
  have h6 : Walk (Edge 2) 97 (Vis 0 [97]) 30 29 (Vis 30 [97]) := takeChild (w:=1) (a:=2) (last:=8) (by decide) (by decide) h5 case_1_1
  have h7 : Walk (Edge 2) 97 (Vis 0 [97]) 31 39 (Vis 30 [39,97]) := takeSub (y:=39) h6 (by decide +kernel)
  have h8 : Walk (Edge 2) 97 (Vis 0 [97]) 40 38 (Vis 40 [97]) := takeChild (w:=1) (a:=3) (last:=9) (by decide) (by decide) h7 case_1_0
  have h9 : Walk (Edge 2) 97 (Vis 0 [97]) 41 48 (Vis 40 [48,97]) := takeSub (y:=48) h8 (by decide +kernel)
  have h10 : Walk (Edge 2) 97 (Vis 0 [97]) 50 49 (Vis 50 [97]) := takeChild (w:=1) (a:=4) (last:=8) (by decide) (by decide) h9 case_1_1
  have h11 : Walk (Edge 2) 97 (Vis 0 [97]) 51 59 (Vis 50 [59,97]) := takeSub (y:=59) h10 (by decide +kernel)
  have h12 : Walk (Edge 2) 97 (Vis 0 [97]) 60 58 (Vis 60 [97]) := takeChild (w:=1) (a:=5) (last:=9) (by decide) (by decide) h11 case_1_0
  have h13 : Walk (Edge 2) 97 (Vis 0 [97]) 61 68 (Vis 60 [68,97]) := takeSub (y:=68) h12 (by decide +kernel)
  have h14 : Walk (Edge 2) 97 (Vis 0 [97]) 70 69 (Vis 70 [97]) := takeChild (w:=1) (a:=6) (last:=8) (by decide) (by decide) h13 case_1_1
  have h15 : Walk (Edge 2) 97 (Vis 0 [97]) 71 79 (Vis 70 [79,97]) := takeSub (y:=79) h14 (by decide +kernel)
  have h16 : Walk (Edge 2) 97 (Vis 0 [97]) 80 78 (Vis 80 [97]) := takeChild (w:=1) (a:=7) (last:=9) (by decide) (by decide) h15 case_1_0
  have h17 : Walk (Edge 2) 97 (Vis 0 [97]) 81 88 (Vis 80 [88,97]) := takeSub (y:=88) h16 (by decide +kernel)
  have h18 : Walk (Edge 2) 97 (Vis 0 [97]) 90 89 (Vis 90 [97]) := takeChild (w:=1) (a:=8) (last:=8) (by decide) (by decide) h17 case_1_1
  have h19 : Walk (Edge 2) 97 (Vis 0 [97]) 91 99 (Vis 90 [99,97]) := takeSub (y:=99) h18 (by decide +kernel)
  have h20 : Walk (Edge 2) 97 (Vis 0 [97]) 99 98 (Vis 100 []) := takeChild (w:=1) (a:=9) (last:=9) (by decide) (by decide) h19 case_1_4
  exact h20

theorem case_2_2 : Walk (Edge 2) 98 (Vis 0 [98,97]) 98 96 (Vis 100 []) := by
  have h0 : Walk (Edge 2) 98 (Vis 0 [98,97]) 0 98 (Vis 0 [98,97]) := .nil
  have h1 : Walk (Edge 2) 98 (Vis 0 [98,97]) 1 8 (Vis 0 [8,98,97]) := takeSub (y:=8) h0 (by decide +kernel)
  have h2 : Walk (Edge 2) 98 (Vis 0 [98,97]) 10 9 (Vis 10 [98,97]) := takeChild (w:=1) (a:=0) (last:=8) (by decide) (by decide) h1 case_1_1
  have h3 : Walk (Edge 2) 98 (Vis 0 [98,97]) 11 19 (Vis 10 [19,98,97]) := takeSub (y:=19) h2 (by decide +kernel)
  have h4 : Walk (Edge 2) 98 (Vis 0 [98,97]) 20 18 (Vis 20 [98,97]) := takeChild (w:=1) (a:=1) (last:=9) (by decide) (by decide) h3 case_1_0
  have h5 : Walk (Edge 2) 98 (Vis 0 [98,97]) 21 28 (Vis 20 [28,98,97]) := takeSub (y:=28) h4 (by decide +kernel)
  have h6 : Walk (Edge 2) 98 (Vis 0 [98,97]) 30 29 (Vis 30 [98,97]) := takeChild (w:=1) (a:=2) (last:=8) (by decide) (by decide) h5 case_1_1
  have h7 : Walk (Edge 2) 98 (Vis 0 [98,97]) 31 39 (Vis 30 [39,98,97]) := takeSub (y:=39) h6 (by decide +kernel)
  have h8 : Walk (Edge 2) 98 (Vis 0 [98,97]) 40 38 (Vis 40 [98,97]) := takeChild (w:=1) (a:=3) (last:=9) (by decide) (by decide) h7 case_1_0
  have h9 : Walk (Edge 2) 98 (Vis 0 [98,97]) 41 48 (Vis 40 [48,98,97]) := takeSub (y:=48) h8 (by decide +kernel)
  have h10 : Walk (Edge 2) 98 (Vis 0 [98,97]) 50 49 (Vis 50 [98,97]) := takeChild (w:=1) (a:=4) (last:=8) (by decide) (by decide) h9 case_1_1
  have h11 : Walk (Edge 2) 98 (Vis 0 [98,97]) 51 59 (Vis 50 [59,98,97]) := takeSub (y:=59) h10 (by decide +kernel)
  have h12 : Walk (Edge 2) 98 (Vis 0 [98,97]) 60 58 (Vis 60 [98,97]) := takeChild (w:=1) (a:=5) (last:=9) (by decide) (by decide) h11 case_1_0
  have h13 : Walk (Edge 2) 98 (Vis 0 [98,97]) 61 68 (Vis 60 [68,98,97]) := takeSub (y:=68) h12 (by decide +kernel)
  have h14 : Walk (Edge 2) 98 (Vis 0 [98,97]) 70 69 (Vis 70 [98,97]) := takeChild (w:=1) (a:=6) (last:=8) (by decide) (by decide) h13 case_1_1
  have h15 : Walk (Edge 2) 98 (Vis 0 [98,97]) 71 79 (Vis 70 [79,98,97]) := takeSub (y:=79) h14 (by decide +kernel)
  have h16 : Walk (Edge 2) 98 (Vis 0 [98,97]) 80 78 (Vis 80 [98,97]) := takeChild (w:=1) (a:=7) (last:=9) (by decide) (by decide) h15 case_1_0
  have h17 : Walk (Edge 2) 98 (Vis 0 [98,97]) 81 88 (Vis 80 [88,98,97]) := takeSub (y:=88) h16 (by decide +kernel)
  have h18 : Walk (Edge 2) 98 (Vis 0 [98,97]) 90 89 (Vis 90 [98,97]) := takeChild (w:=1) (a:=8) (last:=8) (by decide) (by decide) h17 case_1_1
  have h19 : Walk (Edge 2) 98 (Vis 0 [98,97]) 91 99 (Vis 90 [99,98,97]) := takeSub (y:=99) h18 (by decide +kernel)
  have h20 : Walk (Edge 2) 98 (Vis 0 [98,97]) 98 96 (Vis 100 []) := takeChild (w:=1) (a:=9) (last:=9) (by decide) (by decide) h19 case_1_5
  exact h20

theorem case_2_3 : Walk (Edge 2) 96 (Vis 0 [96]) 99 98 (Vis 100 []) := by
  have h0 : Walk (Edge 2) 96 (Vis 0 [96]) 0 96 (Vis 0 [96]) := .nil
  have h1 : Walk (Edge 2) 96 (Vis 0 [96]) 1 6 (Vis 0 [6,96]) := takeSub (y:=6) h0 (by decide +kernel)
  have h2 : Walk (Edge 2) 96 (Vis 0 [96]) 10 9 (Vis 10 [96]) := takeChild (w:=1) (a:=0) (last:=6) (by decide) (by decide) h1 case_1_6
  have h3 : Walk (Edge 2) 96 (Vis 0 [96]) 11 19 (Vis 10 [19,96]) := takeSub (y:=19) h2 (by decide +kernel)
  have h4 : Walk (Edge 2) 96 (Vis 0 [96]) 20 18 (Vis 20 [96]) := takeChild (w:=1) (a:=1) (last:=9) (by decide) (by decide) h3 case_1_0
  have h5 : Walk (Edge 2) 96 (Vis 0 [96]) 21 28 (Vis 20 [28,96]) := takeSub (y:=28) h4 (by decide +kernel)
  have h6 : Walk (Edge 2) 96 (Vis 0 [96]) 30 29 (Vis 30 [96]) := takeChild (w:=1) (a:=2) (last:=8) (by decide) (by decide) h5 case_1_1
  have h7 : Walk (Edge 2) 96 (Vis 0 [96]) 31 39 (Vis 30 [39,96]) := takeSub (y:=39) h6 (by decide +kernel)
  have h8 : Walk (Edge 2) 96 (Vis 0 [96]) 40 38 (Vis 40 [96]) := takeChild (w:=1) (a:=3) (last:=9) (by decide) (by decide) h7 case_1_0
  have h9 : Walk (Edge 2) 96 (Vis 0 [96]) 41 48 (Vis 40 [48,96]) := takeSub (y:=48) h8 (by decide +kernel)
  have h10 : Walk (Edge 2) 96 (Vis 0 [96]) 50 49 (Vis 50 [96]) := takeChild (w:=1) (a:=4) (last:=8) (by decide) (by decide) h9 case_1_1
  have h11 : Walk (Edge 2) 96 (Vis 0 [96]) 51 59 (Vis 50 [59,96]) := takeSub (y:=59) h10 (by decide +kernel)
  have h12 : Walk (Edge 2) 96 (Vis 0 [96]) 60 58 (Vis 60 [96]) := takeChild (w:=1) (a:=5) (last:=9) (by decide) (by decide) h11 case_1_0
  have h13 : Walk (Edge 2) 96 (Vis 0 [96]) 61 68 (Vis 60 [68,96]) := takeSub (y:=68) h12 (by decide +kernel)
  have h14 : Walk (Edge 2) 96 (Vis 0 [96]) 70 69 (Vis 70 [96]) := takeChild (w:=1) (a:=6) (last:=8) (by decide) (by decide) h13 case_1_1
  have h15 : Walk (Edge 2) 96 (Vis 0 [96]) 71 79 (Vis 70 [79,96]) := takeSub (y:=79) h14 (by decide +kernel)
  have h16 : Walk (Edge 2) 96 (Vis 0 [96]) 80 78 (Vis 80 [96]) := takeChild (w:=1) (a:=7) (last:=9) (by decide) (by decide) h15 case_1_0
  have h17 : Walk (Edge 2) 96 (Vis 0 [96]) 81 88 (Vis 80 [88,96]) := takeSub (y:=88) h16 (by decide +kernel)
  have h18 : Walk (Edge 2) 96 (Vis 0 [96]) 90 89 (Vis 90 [96]) := takeChild (w:=1) (a:=8) (last:=8) (by decide) (by decide) h17 case_1_1
  have h19 : Walk (Edge 2) 96 (Vis 0 [96]) 91 99 (Vis 90 [99,96]) := takeSub (y:=99) h18 (by decide +kernel)
  have h20 : Walk (Edge 2) 96 (Vis 0 [96]) 99 98 (Vis 100 []) := takeChild (w:=1) (a:=9) (last:=9) (by decide) (by decide) h19 case_1_7
  exact h20

theorem case_2_4 : Walk (Edge 2) 98 (Vis 0 [98,96]) 98 97 (Vis 100 []) := by
  have h0 : Walk (Edge 2) 98 (Vis 0 [98,96]) 0 98 (Vis 0 [98,96]) := .nil
  have h1 : Walk (Edge 2) 98 (Vis 0 [98,96]) 1 8 (Vis 0 [8,98,96]) := takeSub (y:=8) h0 (by decide +kernel)
  have h2 : Walk (Edge 2) 98 (Vis 0 [98,96]) 10 9 (Vis 10 [98,96]) := takeChild (w:=1) (a:=0) (last:=8) (by decide) (by decide) h1 case_1_1
  have h3 : Walk (Edge 2) 98 (Vis 0 [98,96]) 11 19 (Vis 10 [19,98,96]) := takeSub (y:=19) h2 (by decide +kernel)
  have h4 : Walk (Edge 2) 98 (Vis 0 [98,96]) 20 18 (Vis 20 [98,96]) := takeChild (w:=1) (a:=1) (last:=9) (by decide) (by decide) h3 case_1_0
  have h5 : Walk (Edge 2) 98 (Vis 0 [98,96]) 21 28 (Vis 20 [28,98,96]) := takeSub (y:=28) h4 (by decide +kernel)
  have h6 : Walk (Edge 2) 98 (Vis 0 [98,96]) 30 29 (Vis 30 [98,96]) := takeChild (w:=1) (a:=2) (last:=8) (by decide) (by decide) h5 case_1_1
  have h7 : Walk (Edge 2) 98 (Vis 0 [98,96]) 31 39 (Vis 30 [39,98,96]) := takeSub (y:=39) h6 (by decide +kernel)
  have h8 : Walk (Edge 2) 98 (Vis 0 [98,96]) 40 38 (Vis 40 [98,96]) := takeChild (w:=1) (a:=3) (last:=9) (by decide) (by decide) h7 case_1_0
  have h9 : Walk (Edge 2) 98 (Vis 0 [98,96]) 41 48 (Vis 40 [48,98,96]) := takeSub (y:=48) h8 (by decide +kernel)
  have h10 : Walk (Edge 2) 98 (Vis 0 [98,96]) 50 49 (Vis 50 [98,96]) := takeChild (w:=1) (a:=4) (last:=8) (by decide) (by decide) h9 case_1_1
  have h11 : Walk (Edge 2) 98 (Vis 0 [98,96]) 51 59 (Vis 50 [59,98,96]) := takeSub (y:=59) h10 (by decide +kernel)
  have h12 : Walk (Edge 2) 98 (Vis 0 [98,96]) 60 58 (Vis 60 [98,96]) := takeChild (w:=1) (a:=5) (last:=9) (by decide) (by decide) h11 case_1_0
  have h13 : Walk (Edge 2) 98 (Vis 0 [98,96]) 61 68 (Vis 60 [68,98,96]) := takeSub (y:=68) h12 (by decide +kernel)
  have h14 : Walk (Edge 2) 98 (Vis 0 [98,96]) 70 69 (Vis 70 [98,96]) := takeChild (w:=1) (a:=6) (last:=8) (by decide) (by decide) h13 case_1_1
  have h15 : Walk (Edge 2) 98 (Vis 0 [98,96]) 71 79 (Vis 70 [79,98,96]) := takeSub (y:=79) h14 (by decide +kernel)
  have h16 : Walk (Edge 2) 98 (Vis 0 [98,96]) 80 78 (Vis 80 [98,96]) := takeChild (w:=1) (a:=7) (last:=9) (by decide) (by decide) h15 case_1_0
  have h17 : Walk (Edge 2) 98 (Vis 0 [98,96]) 81 88 (Vis 80 [88,98,96]) := takeSub (y:=88) h16 (by decide +kernel)
  have h18 : Walk (Edge 2) 98 (Vis 0 [98,96]) 90 89 (Vis 90 [98,96]) := takeChild (w:=1) (a:=8) (last:=8) (by decide) (by decide) h17 case_1_1
  have h19 : Walk (Edge 2) 98 (Vis 0 [98,96]) 91 99 (Vis 90 [99,98,96]) := takeSub (y:=99) h18 (by decide +kernel)
  have h20 : Walk (Edge 2) 98 (Vis 0 [98,96]) 98 97 (Vis 100 []) := takeChild (w:=1) (a:=9) (last:=9) (by decide) (by decide) h19 case_1_8
  exact h20

theorem case_2_5 : Walk (Edge 2) 98 (Vis 0 [98,97,96]) 97 95 (Vis 100 []) := by
  have h0 : Walk (Edge 2) 98 (Vis 0 [98,97,96]) 0 98 (Vis 0 [98,97,96]) := .nil
  have h1 : Walk (Edge 2) 98 (Vis 0 [98,97,96]) 1 8 (Vis 0 [8,98,97,96]) := takeSub (y:=8) h0 (by decide +kernel)
  have h2 : Walk (Edge 2) 98 (Vis 0 [98,97,96]) 10 9 (Vis 10 [98,97,96]) := takeChild (w:=1) (a:=0) (last:=8) (by decide) (by decide) h1 case_1_1
  have h3 : Walk (Edge 2) 98 (Vis 0 [98,97,96]) 11 19 (Vis 10 [19,98,97,96]) := takeSub (y:=19) h2 (by decide +kernel)
  have h4 : Walk (Edge 2) 98 (Vis 0 [98,97,96]) 20 18 (Vis 20 [98,97,96]) := takeChild (w:=1) (a:=1) (last:=9) (by decide) (by decide) h3 case_1_0
  have h5 : Walk (Edge 2) 98 (Vis 0 [98,97,96]) 21 28 (Vis 20 [28,98,97,96]) := takeSub (y:=28) h4 (by decide +kernel)
  have h6 : Walk (Edge 2) 98 (Vis 0 [98,97,96]) 30 29 (Vis 30 [98,97,96]) := takeChild (w:=1) (a:=2) (last:=8) (by decide) (by decide) h5 case_1_1
  have h7 : Walk (Edge 2) 98 (Vis 0 [98,97,96]) 31 39 (Vis 30 [39,98,97,96]) := takeSub (y:=39) h6 (by decide +kernel)
  have h8 : Walk (Edge 2) 98 (Vis 0 [98,97,96]) 40 38 (Vis 40 [98,97,96]) := takeChild (w:=1) (a:=3) (last:=9) (by decide) (by decide) h7 case_1_0
  have h9 : Walk (Edge 2) 98 (Vis 0 [98,97,96]) 41 48 (Vis 40 [48,98,97,96]) := takeSub (y:=48) h8 (by decide +kernel)
  have h10 : Walk (Edge 2) 98 (Vis 0 [98,97,96]) 50 49 (Vis 50 [98,97,96]) := takeChild (w:=1) (a:=4) (last:=8) (by decide) (by decide) h9 case_1_1
  have h11 : Walk (Edge 2) 98 (Vis 0 [98,97,96]) 51 59 (Vis 50 [59,98,97,96]) := takeSub (y:=59) h10 (by decide +kernel)
  have h12 : Walk (Edge 2) 98 (Vis 0 [98,97,96]) 60 58 (Vis 60 [98,97,96]) := takeChild (w:=1) (a:=5) (last:=9) (by decide) (by decide) h11 case_1_0
  have h13 : Walk (Edge 2) 98 (Vis 0 [98,97,96]) 61 68 (Vis 60 [68,98,97,96]) := takeSub (y:=68) h12 (by decide +kernel)
  have h14 : Walk (Edge 2) 98 (Vis 0 [98,97,96]) 70 69 (Vis 70 [98,97,96]) := takeChild (w:=1) (a:=6) (last:=8) (by decide) (by decide) h13 case_1_1
  have h15 : Walk (Edge 2) 98 (Vis 0 [98,97,96]) 71 79 (Vis 70 [79,98,97,96]) := takeSub (y:=79) h14 (by decide +kernel)
  have h16 : Walk (Edge 2) 98 (Vis 0 [98,97,96]) 80 78 (Vis 80 [98,97,96]) := takeChild (w:=1) (a:=7) (last:=9) (by decide) (by decide) h15 case_1_0
  have h17 : Walk (Edge 2) 98 (Vis 0 [98,97,96]) 81 88 (Vis 80 [88,98,97,96]) := takeSub (y:=88) h16 (by decide +kernel)
  have h18 : Walk (Edge 2) 98 (Vis 0 [98,97,96]) 90 89 (Vis 90 [98,97,96]) := takeChild (w:=1) (a:=8) (last:=8) (by decide) (by decide) h17 case_1_1
  have h19 : Walk (Edge 2) 98 (Vis 0 [98,97,96]) 91 99 (Vis 90 [99,98,97,96]) := takeSub (y:=99) h18 (by decide +kernel)
  have h20 : Walk (Edge 2) 98 (Vis 0 [98,97,96]) 97 95 (Vis 100 []) := takeChild (w:=1) (a:=9) (last:=9) (by decide) (by decide) h19 case_1_9
  exact h20

theorem case_2_6 : Walk (Edge 2) 95 (Vis 0 [95]) 99 98 (Vis 100 []) := by
  have h0 : Walk (Edge 2) 95 (Vis 0 [95]) 0 95 (Vis 0 [95]) := .nil
  have h1 : Walk (Edge 2) 95 (Vis 0 [95]) 1 5 (Vis 0 [5,95]) := takeSub (y:=5) h0 (by decide +kernel)
  have h2 : Walk (Edge 2) 95 (Vis 0 [95]) 10 9 (Vis 10 [95]) := takeChild (w:=1) (a:=0) (last:=5) (by decide) (by decide) h1 case_1_10
  have h3 : Walk (Edge 2) 95 (Vis 0 [95]) 11 19 (Vis 10 [19,95]) := takeSub (y:=19) h2 (by decide +kernel)
  have h4 : Walk (Edge 2) 95 (Vis 0 [95]) 20 18 (Vis 20 [95]) := takeChild (w:=1) (a:=1) (last:=9) (by decide) (by decide) h3 case_1_0
  have h5 : Walk (Edge 2) 95 (Vis 0 [95]) 21 28 (Vis 20 [28,95]) := takeSub (y:=28) h4 (by decide +kernel)
  have h6 : Walk (Edge 2) 95 (Vis 0 [95]) 30 29 (Vis 30 [95]) := takeChild (w:=1) (a:=2) (last:=8) (by decide) (by decide) h5 case_1_1
  have h7 : Walk (Edge 2) 95 (Vis 0 [95]) 31 39 (Vis 30 [39,95]) := takeSub (y:=39) h6 (by decide +kernel)
  have h8 : Walk (Edge 2) 95 (Vis 0 [95]) 40 38 (Vis 40 [95]) := takeChild (w:=1) (a:=3) (last:=9) (by decide) (by decide) h7 case_1_0
  have h9 : Walk (Edge 2) 95 (Vis 0 [95]) 41 48 (Vis 40 [48,95]) := takeSub (y:=48) h8 (by decide +kernel)
  have h10 : Walk (Edge 2) 95 (Vis 0 [95]) 50 49 (Vis 50 [95]) := takeChild (w:=1) (a:=4) (last:=8) (by decide) (by decide) h9 case_1_1
  have h11 : Walk (Edge 2) 95 (Vis 0 [95]) 51 59 (Vis 50 [59,95]) := takeSub (y:=59) h10 (by decide +kernel)
  have h12 : Walk (Edge 2) 95 (Vis 0 [95]) 60 58 (Vis 60 [95]) := takeChild (w:=1) (a:=5) (last:=9) (by decide) (by decide) h11 case_1_0
  have h13 : Walk (Edge 2) 95 (Vis 0 [95]) 61 68 (Vis 60 [68,95]) := takeSub (y:=68) h12 (by decide +kernel)
  have h14 : Walk (Edge 2) 95 (Vis 0 [95]) 70 69 (Vis 70 [95]) := takeChild (w:=1) (a:=6) (last:=8) (by decide) (by decide) h13 case_1_1
  have h15 : Walk (Edge 2) 95 (Vis 0 [95]) 71 79 (Vis 70 [79,95]) := takeSub (y:=79) h14 (by decide +kernel)
  have h16 : Walk (Edge 2) 95 (Vis 0 [95]) 80 78 (Vis 80 [95]) := takeChild (w:=1) (a:=7) (last:=9) (by decide) (by decide) h15 case_1_0
  have h17 : Walk (Edge 2) 95 (Vis 0 [95]) 81 88 (Vis 80 [88,95]) := takeSub (y:=88) h16 (by decide +kernel)
  have h18 : Walk (Edge 2) 95 (Vis 0 [95]) 90 89 (Vis 90 [95]) := takeChild (w:=1) (a:=8) (last:=8) (by decide) (by decide) h17 case_1_1
  have h19 : Walk (Edge 2) 95 (Vis 0 [95]) 91 99 (Vis 90 [99,95]) := takeSub (y:=99) h18 (by decide +kernel)
  have h20 : Walk (Edge 2) 95 (Vis 0 [95]) 99 98 (Vis 100 []) := takeChild (w:=1) (a:=9) (last:=9) (by decide) (by decide) h19 case_1_11
  exact h20

theorem case_2_7 : Walk (Edge 2) 98 (Vis 0 [98,95]) 98 97 (Vis 100 []) := by
  have h0 : Walk (Edge 2) 98 (Vis 0 [98,95]) 0 98 (Vis 0 [98,95]) := .nil
  have h1 : Walk (Edge 2) 98 (Vis 0 [98,95]) 1 8 (Vis 0 [8,98,95]) := takeSub (y:=8) h0 (by decide +kernel)
  have h2 : Walk (Edge 2) 98 (Vis 0 [98,95]) 10 9 (Vis 10 [98,95]) := takeChild (w:=1) (a:=0) (last:=8) (by decide) (by decide) h1 case_1_1
  have h3 : Walk (Edge 2) 98 (Vis 0 [98,95]) 11 19 (Vis 10 [19,98,95]) := takeSub (y:=19) h2 (by decide +kernel)
  have h4 : Walk (Edge 2) 98 (Vis 0 [98,95]) 20 18 (Vis 20 [98,95]) := takeChild (w:=1) (a:=1) (last:=9) (by decide) (by decide) h3 case_1_0
  have h5 : Walk (Edge 2) 98 (Vis 0 [98,95]) 21 28 (Vis 20 [28,98,95]) := takeSub (y:=28) h4 (by decide +kernel)
  have h6 : Walk (Edge 2) 98 (Vis 0 [98,95]) 30 29 (Vis 30 [98,95]) := takeChild (w:=1) (a:=2) (last:=8) (by decide) (by decide) h5 case_1_1
  have h7 : Walk (Edge 2) 98 (Vis 0 [98,95]) 31 39 (Vis 30 [39,98,95]) := takeSub (y:=39) h6 (by decide +kernel)
  have h8 : Walk (Edge 2) 98 (Vis 0 [98,95]) 40 38 (Vis 40 [98,95]) := takeChild (w:=1) (a:=3) (last:=9) (by decide) (by decide) h7 case_1_0
  have h9 : Walk (Edge 2) 98 (Vis 0 [98,95]) 41 48 (Vis 40 [48,98,95]) := takeSub (y:=48) h8 (by decide +kernel)
  have h10 : Walk (Edge 2) 98 (Vis 0 [98,95]) 50 49 (Vis 50 [98,95]) := takeChild (w:=1) (a:=4) (last:=8) (by decide) (by decide) h9 case_1_1
  have h11 : Walk (Edge 2) 98 (Vis 0 [98,95]) 51 59 (Vis 50 [59,98,95]) := takeSub (y:=59) h10 (by decide +kernel)
  have h12 : Walk (Edge 2) 98 (Vis 0 [98,95]) 60 58 (Vis 60 [98,95]) := takeChild (w:=1) (a:=5) (last:=9) (by decide) (by decide) h11 case_1_0
  have h13 : Walk (Edge 2) 98 (Vis 0 [98,95]) 61 68 (Vis 60 [68,98,95]) := takeSub (y:=68) h12 (by decide +kernel)
  have h14 : Walk (Edge 2) 98 (Vis 0 [98,95]) 70 69 (Vis 70 [98,95]) := takeChild (w:=1) (a:=6) (last:=8) (by decide) (by decide) h13 case_1_1
  have h15 : Walk (Edge 2) 98 (Vis 0 [98,95]) 71 79 (Vis 70 [79,98,95]) := takeSub (y:=79) h14 (by decide +kernel)
  have h16 : Walk (Edge 2) 98 (Vis 0 [98,95]) 80 78 (Vis 80 [98,95]) := takeChild (w:=1) (a:=7) (last:=9) (by decide) (by decide) h15 case_1_0
  have h17 : Walk (Edge 2) 98 (Vis 0 [98,95]) 81 88 (Vis 80 [88,98,95]) := takeSub (y:=88) h16 (by decide +kernel)
  have h18 : Walk (Edge 2) 98 (Vis 0 [98,95]) 90 89 (Vis 90 [98,95]) := takeChild (w:=1) (a:=8) (last:=8) (by decide) (by decide) h17 case_1_1
  have h19 : Walk (Edge 2) 98 (Vis 0 [98,95]) 91 99 (Vis 90 [99,98,95]) := takeSub (y:=99) h18 (by decide +kernel)
  have h20 : Walk (Edge 2) 98 (Vis 0 [98,95]) 98 97 (Vis 100 []) := takeChild (w:=1) (a:=9) (last:=9) (by decide) (by decide) h19 case_1_12
  exact h20

theorem case_2_8 : Walk (Edge 2) 98 (Vis 0 [98,97,95]) 97 96 (Vis 100 []) := by
  have h0 : Walk (Edge 2) 98 (Vis 0 [98,97,95]) 0 98 (Vis 0 [98,97,95]) := .nil
  have h1 : Walk (Edge 2) 98 (Vis 0 [98,97,95]) 1 8 (Vis 0 [8,98,97,95]) := takeSub (y:=8) h0 (by decide +kernel)
  have h2 : Walk (Edge 2) 98 (Vis 0 [98,97,95]) 10 9 (Vis 10 [98,97,95]) := takeChild (w:=1) (a:=0) (last:=8) (by decide) (by decide) h1 case_1_1
  have h3 : Walk (Edge 2) 98 (Vis 0 [98,97,95]) 11 19 (Vis 10 [19,98,97,95]) := takeSub (y:=19) h2 (by decide +kernel)
  have h4 : Walk (Edge 2) 98 (Vis 0 [98,97,95]) 20 18 (Vis 20 [98,97,95]) := takeChild (w:=1) (a:=1) (last:=9) (by decide) (by decide) h3 case_1_0
  have h5 : Walk (Edge 2) 98 (Vis 0 [98,97,95]) 21 28 (Vis 20 [28,98,97,95]) := takeSub (y:=28) h4 (by decide +kernel)
  have h6 : Walk (Edge 2) 98 (Vis 0 [98,97,95]) 30 29 (Vis 30 [98,97,95]) := takeChild (w:=1) (a:=2) (last:=8) (by decide) (by decide) h5 case_1_1
  have h7 : Walk (Edge 2) 98 (Vis 0 [98,97,95]) 31 39 (Vis 30 [39,98,97,95]) := takeSub (y:=39) h6 (by decide +kernel)
  have h8 : Walk (Edge 2) 98 (Vis 0 [98,97,95]) 40 38 (Vis 40 [98,97,95]) := takeChild (w:=1) (a:=3) (last:=9) (by decide) (by decide) h7 case_1_0
  have h9 : Walk (Edge 2) 98 (Vis 0 [98,97,95]) 41 48 (Vis 40 [48,98,97,95]) := takeSub (y:=48) h8 (by decide +kernel)
  have h10 : Walk (Edge 2) 98 (Vis 0 [98,97,95]) 50 49 (Vis 50 [98,97,95]) := takeChild (w:=1) (a:=4) (last:=8) (by decide) (by decide) h9 case_1_1
  have h11 : Walk (Edge 2) 98 (Vis 0 [98,97,95]) 51 59 (Vis 50 [59,98,97,95]) := takeSub (y:=59) h10 (by decide +kernel)
  have h12 : Walk (Edge 2) 98 (Vis 0 [98,97,95]) 60 58 (Vis 60 [98,97,95]) := takeChild (w:=1) (a:=5) (last:=9) (by decide) (by decide) h11 case_1_0
  have h13 : Walk (Edge 2) 98 (Vis 0 [98,97,95]) 61 68 (Vis 60 [68,98,97,95]) := takeSub (y:=68) h12 (by decide +kernel)
  have h14 : Walk (Edge 2) 98 (Vis 0 [98,97,95]) 70 69 (Vis 70 [98,97,95]) := takeChild (w:=1) (a:=6) (last:=8) (by decide) (by decide) h13 case_1_1
  have h15 : Walk (Edge 2) 98 (Vis 0 [98,97,95]) 71 79 (Vis 70 [79,98,97,95]) := takeSub (y:=79) h14 (by decide +kernel)
  have h16 : Walk (Edge 2) 98 (Vis 0 [98,97,95]) 80 78 (Vis 80 [98,97,95]) := takeChild (w:=1) (a:=7) (last:=9) (by decide) (by decide) h15 case_1_0
  have h17 : Walk (Edge 2) 98 (Vis 0 [98,97,95]) 81 88 (Vis 80 [88,98,97,95]) := takeSub (y:=88) h16 (by decide +kernel)
  have h18 : Walk (Edge 2) 98 (Vis 0 [98,97,95]) 90 89 (Vis 90 [98,97,95]) := takeChild (w:=1) (a:=8) (last:=8) (by decide) (by decide) h17 case_1_1
  have h19 : Walk (Edge 2) 98 (Vis 0 [98,97,95]) 91 99 (Vis 90 [99,98,97,95]) := takeSub (y:=99) h18 (by decide +kernel)
  have h20 : Walk (Edge 2) 98 (Vis 0 [98,97,95]) 97 96 (Vis 100 []) := takeChild (w:=1) (a:=9) (last:=9) (by decide) (by decide) h19 case_1_13
  exact h20

theorem case_2_9 : Walk (Edge 2) 98 (Vis 0 [98,97,96,95]) 96 94 (Vis 100 []) := by
  have h0 : Walk (Edge 2) 98 (Vis 0 [98,97,96,95]) 0 98 (Vis 0 [98,97,96,95]) := .nil
  have h1 : Walk (Edge 2) 98 (Vis 0 [98,97,96,95]) 1 8 (Vis 0 [8,98,97,96,95]) := takeSub (y:=8) h0 (by decide +kernel)
  have h2 : Walk (Edge 2) 98 (Vis 0 [98,97,96,95]) 10 9 (Vis 10 [98,97,96,95]) := takeChild (w:=1) (a:=0) (last:=8) (by decide) (by decide) h1 case_1_1
  have h3 : Walk (Edge 2) 98 (Vis 0 [98,97,96,95]) 11 19 (Vis 10 [19,98,97,96,95]) := takeSub (y:=19) h2 (by decide +kernel)
  have h4 : Walk (Edge 2) 98 (Vis 0 [98,97,96,95]) 20 18 (Vis 20 [98,97,96,95]) := takeChild (w:=1) (a:=1) (last:=9) (by decide) (by decide) h3 case_1_0
  have h5 : Walk (Edge 2) 98 (Vis 0 [98,97,96,95]) 21 28 (Vis 20 [28,98,97,96,95]) := takeSub (y:=28) h4 (by decide +kernel)
  have h6 : Walk (Edge 2) 98 (Vis 0 [98,97,96,95]) 30 29 (Vis 30 [98,97,96,95]) := takeChild (w:=1) (a:=2) (last:=8) (by decide) (by decide) h5 case_1_1
  have h7 : Walk (Edge 2) 98 (Vis 0 [98,97,96,95]) 31 39 (Vis 30 [39,98,97,96,95]) := takeSub (y:=39) h6 (by decide +kernel)
  have h8 : Walk (Edge 2) 98 (Vis 0 [98,97,96,95]) 40 38 (Vis 40 [98,97,96,95]) := takeChild (w:=1) (a:=3) (last:=9) (by decide) (by decide) h7 case_1_0
  have h9 : Walk (Edge 2) 98 (Vis 0 [98,97,96,95]) 41 48 (Vis 40 [48,98,97,96,95]) := takeSub (y:=48) h8 (by decide +kernel)
  have h10 : Walk (Edge 2) 98 (Vis 0 [98,97,96,95]) 50 49 (Vis 50 [98,97,96,95]) := takeChild (w:=1) (a:=4) (last:=8) (by decide) (by decide) h9 case_1_1
  have h11 : Walk (Edge 2) 98 (Vis 0 [98,97,96,95]) 51 59 (Vis 50 [59,98,97,96,95]) := takeSub (y:=59) h10 (by decide +kernel)
  have h12 : Walk (Edge 2) 98 (Vis 0 [98,97,96,95]) 60 58 (Vis 60 [98,97,96,95]) := takeChild (w:=1) (a:=5) (last:=9) (by decide) (by decide) h11 case_1_0
  have h13 : Walk (Edge 2) 98 (Vis 0 [98,97,96,95]) 61 68 (Vis 60 [68,98,97,96,95]) := takeSub (y:=68) h12 (by decide +kernel)
  have h14 : Walk (Edge 2) 98 (Vis 0 [98,97,96,95]) 70 69 (Vis 70 [98,97,96,95]) := takeChild (w:=1) (a:=6) (last:=8) (by decide) (by decide) h13 case_1_1
  have h15 : Walk (Edge 2) 98 (Vis 0 [98,97,96,95]) 71 79 (Vis 70 [79,98,97,96,95]) := takeSub (y:=79) h14 (by decide +kernel)
  have h16 : Walk (Edge 2) 98 (Vis 0 [98,97,96,95]) 80 78 (Vis 80 [98,97,96,95]) := takeChild (w:=1) (a:=7) (last:=9) (by decide) (by decide) h15 case_1_0
  have h17 : Walk (Edge 2) 98 (Vis 0 [98,97,96,95]) 81 88 (Vis 80 [88,98,97,96,95]) := takeSub (y:=88) h16 (by decide +kernel)
  have h18 : Walk (Edge 2) 98 (Vis 0 [98,97,96,95]) 90 89 (Vis 90 [98,97,96,95]) := takeChild (w:=1) (a:=8) (last:=8) (by decide) (by decide) h17 case_1_1
  have h19 : Walk (Edge 2) 98 (Vis 0 [98,97,96,95]) 91 99 (Vis 90 [99,98,97,96,95]) := takeSub (y:=99) h18 (by decide +kernel)
  have h20 : Walk (Edge 2) 98 (Vis 0 [98,97,96,95]) 96 94 (Vis 100 []) := takeChild (w:=1) (a:=9) (last:=9) (by decide) (by decide) h19 case_1_14
  exact h20

theorem case_2_10 : Walk (Edge 2) 94 (Vis 0 [94]) 99 98 (Vis 100 []) := by
  have h0 : Walk (Edge 2) 94 (Vis 0 [94]) 0 94 (Vis 0 [94]) := .nil
  have h1 : Walk (Edge 2) 94 (Vis 0 [94]) 1 4 (Vis 0 [4,94]) := takeSub (y:=4) h0 (by decide +kernel)
  have h2 : Walk (Edge 2) 94 (Vis 0 [94]) 10 9 (Vis 10 [94]) := takeChild (w:=1) (a:=0) (last:=4) (by decide) (by decide) h1 case_1_15
  have h3 : Walk (Edge 2) 94 (Vis 0 [94]) 11 19 (Vis 10 [19,94]) := takeSub (y:=19) h2 (by decide +kernel)
  have h4 : Walk (Edge 2) 94 (Vis 0 [94]) 20 18 (Vis 20 [94]) := takeChild (w:=1) (a:=1) (last:=9) (by decide) (by decide) h3 case_1_0
  have h5 : Walk (Edge 2) 94 (Vis 0 [94]) 21 28 (Vis 20 [28,94]) := takeSub (y:=28) h4 (by decide +kernel)
  have h6 : Walk (Edge 2) 94 (Vis 0 [94]) 30 29 (Vis 30 [94]) := takeChild (w:=1) (a:=2) (last:=8) (by decide) (by decide) h5 case_1_1
  have h7 : Walk (Edge 2) 94 (Vis 0 [94]) 31 39 (Vis 30 [39,94]) := takeSub (y:=39) h6 (by decide +kernel)
  have h8 : Walk (Edge 2) 94 (Vis 0 [94]) 40 38 (Vis 40 [94]) := takeChild (w:=1) (a:=3) (last:=9) (by decide) (by decide) h7 case_1_0
  have h9 : Walk (Edge 2) 94 (Vis 0 [94]) 41 48 (Vis 40 [48,94]) := takeSub (y:=48) h8 (by decide +kernel)
  have h10 : Walk (Edge 2) 94 (Vis 0 [94]) 50 49 (Vis 50 [94]) := takeChild (w:=1) (a:=4) (last:=8) (by decide) (by decide) h9 case_1_1
  have h11 : Walk (Edge 2) 94 (Vis 0 [94]) 51 59 (Vis 50 [59,94]) := takeSub (y:=59) h10 (by decide +kernel)
  have h12 : Walk (Edge 2) 94 (Vis 0 [94]) 60 58 (Vis 60 [94]) := takeChild (w:=1) (a:=5) (last:=9) (by decide) (by decide) h11 case_1_0
  have h13 : Walk (Edge 2) 94 (Vis 0 [94]) 61 68 (Vis 60 [68,94]) := takeSub (y:=68) h12 (by decide +kernel)
  have h14 : Walk (Edge 2) 94 (Vis 0 [94]) 70 69 (Vis 70 [94]) := takeChild (w:=1) (a:=6) (last:=8) (by decide) (by decide) h13 case_1_1
  have h15 : Walk (Edge 2) 94 (Vis 0 [94]) 71 79 (Vis 70 [79,94]) := takeSub (y:=79) h14 (by decide +kernel)
  have h16 : Walk (Edge 2) 94 (Vis 0 [94]) 80 78 (Vis 80 [94]) := takeChild (w:=1) (a:=7) (last:=9) (by decide) (by decide) h15 case_1_0
  have h17 : Walk (Edge 2) 94 (Vis 0 [94]) 81 88 (Vis 80 [88,94]) := takeSub (y:=88) h16 (by decide +kernel)
  have h18 : Walk (Edge 2) 94 (Vis 0 [94]) 90 89 (Vis 90 [94]) := takeChild (w:=1) (a:=8) (last:=8) (by decide) (by decide) h17 case_1_1
  have h19 : Walk (Edge 2) 94 (Vis 0 [94]) 91 99 (Vis 90 [99,94]) := takeSub (y:=99) h18 (by decide +kernel)
  have h20 : Walk (Edge 2) 94 (Vis 0 [94]) 99 98 (Vis 100 []) := takeChild (w:=1) (a:=9) (last:=9) (by decide) (by decide) h19 case_1_16
  exact h20

theorem case_2_11 : Walk (Edge 2) 98 (Vis 0 [98,94]) 98 97 (Vis 100 []) := by
  have h0 : Walk (Edge 2) 98 (Vis 0 [98,94]) 0 98 (Vis 0 [98,94]) := .nil
  have h1 : Walk (Edge 2) 98 (Vis 0 [98,94]) 1 8 (Vis 0 [8,98,94]) := takeSub (y:=8) h0 (by decide +kernel)
  have h2 : Walk (Edge 2) 98 (Vis 0 [98,94]) 10 9 (Vis 10 [98,94]) := takeChild (w:=1) (a:=0) (last:=8) (by decide) (by decide) h1 case_1_1
  have h3 : Walk (Edge 2) 98 (Vis 0 [98,94]) 11 19 (Vis 10 [19,98,94]) := takeSub (y:=19) h2 (by decide +kernel)
  have h4 : Walk (Edge 2) 98 (Vis 0 [98,94]) 20 18 (Vis 20 [98,94]) := takeChild (w:=1) (a:=1) (last:=9) (by decide) (by decide) h3 case_1_0
  have h5 : Walk (Edge 2) 98 (Vis 0 [98,94]) 21 28 (Vis 20 [28,98,94]) := takeSub (y:=28) h4 (by decide +kernel)
  have h6 : Walk (Edge 2) 98 (Vis 0 [98,94]) 30 29 (Vis 30 [98,94]) := takeChild (w:=1) (a:=2) (last:=8) (by decide) (by decide) h5 case_1_1
  have h7 : Walk (Edge 2) 98 (Vis 0 [98,94]) 31 39 (Vis 30 [39,98,94]) := takeSub (y:=39) h6 (by decide +kernel)
  have h8 : Walk (Edge 2) 98 (Vis 0 [98,94]) 40 38 (Vis 40 [98,94]) := takeChild (w:=1) (a:=3) (last:=9) (by decide) (by decide) h7 case_1_0
  have h9 : Walk (Edge 2) 98 (Vis 0 [98,94]) 41 48 (Vis 40 [48,98,94]) := takeSub (y:=48) h8 (by decide +kernel)
  have h10 : Walk (Edge 2) 98 (Vis 0 [98,94]) 50 49 (Vis 50 [98,94]) := takeChild (w:=1) (a:=4) (last:=8) (by decide) (by decide) h9 case_1_1
  have h11 : Walk (Edge 2) 98 (Vis 0 [98,94]) 51 59 (Vis 50 [59,98,94]) := takeSub (y:=59) h10 (by decide +kernel)
  have h12 : Walk (Edge 2) 98 (Vis 0 [98,94]) 60 58 (Vis 60 [98,94]) := takeChild (w:=1) (a:=5) (last:=9) (by decide) (by decide) h11 case_1_0
  have h13 : Walk (Edge 2) 98 (Vis 0 [98,94]) 61 68 (Vis 60 [68,98,94]) := takeSub (y:=68) h12 (by decide +kernel)
  have h14 : Walk (Edge 2) 98 (Vis 0 [98,94]) 70 69 (Vis 70 [98,94]) := takeChild (w:=1) (a:=6) (last:=8) (by decide) (by decide) h13 case_1_1
  have h15 : Walk (Edge 2) 98 (Vis 0 [98,94]) 71 79 (Vis 70 [79,98,94]) := takeSub (y:=79) h14 (by decide +kernel)
  have h16 : Walk (Edge 2) 98 (Vis 0 [98,94]) 80 78 (Vis 80 [98,94]) := takeChild (w:=1) (a:=7) (last:=9) (by decide) (by decide) h15 case_1_0
  have h17 : Walk (Edge 2) 98 (Vis 0 [98,94]) 81 88 (Vis 80 [88,98,94]) := takeSub (y:=88) h16 (by decide +kernel)
  have h18 : Walk (Edge 2) 98 (Vis 0 [98,94]) 90 89 (Vis 90 [98,94]) := takeChild (w:=1) (a:=8) (last:=8) (by decide) (by decide) h17 case_1_1
  have h19 : Walk (Edge 2) 98 (Vis 0 [98,94]) 91 99 (Vis 90 [99,98,94]) := takeSub (y:=99) h18 (by decide +kernel)
  have h20 : Walk (Edge 2) 98 (Vis 0 [98,94]) 98 97 (Vis 100 []) := takeChild (w:=1) (a:=9) (last:=9) (by decide) (by decide) h19 case_1_17
  exact h20

theorem case_2_12 : Walk (Edge 2) 98 (Vis 0 [98,97,94]) 97 96 (Vis 100 []) := by
  have h0 : Walk (Edge 2) 98 (Vis 0 [98,97,94]) 0 98 (Vis 0 [98,97,94]) := .nil
  have h1 : Walk (Edge 2) 98 (Vis 0 [98,97,94]) 1 8 (Vis 0 [8,98,97,94]) := takeSub (y:=8) h0 (by decide +kernel)
  have h2 : Walk (Edge 2) 98 (Vis 0 [98,97,94]) 10 9 (Vis 10 [98,97,94]) := takeChild (w:=1) (a:=0) (last:=8) (by decide) (by decide) h1 case_1_1
  have h3 : Walk (Edge 2) 98 (Vis 0 [98,97,94]) 11 19 (Vis 10 [19,98,97,94]) := takeSub (y:=19) h2 (by decide +kernel)
  have h4 : Walk (Edge 2) 98 (Vis 0 [98,97,94]) 20 18 (Vis 20 [98,97,94]) := takeChild (w:=1) (a:=1) (last:=9) (by decide) (by decide) h3 case_1_0
  have h5 : Walk (Edge 2) 98 (Vis 0 [98,97,94]) 21 28 (Vis 20 [28,98,97,94]) := takeSub (y:=28) h4 (by decide +kernel)
  have h6 : Walk (Edge 2) 98 (Vis 0 [98,97,94]) 30 29 (Vis 30 [98,97,94]) := takeChild (w:=1) (a:=2) (last:=8) (by decide) (by decide) h5 case_1_1
  have h7 : Walk (Edge 2) 98 (Vis 0 [98,97,94]) 31 39 (Vis 30 [39,98,97,94]) := takeSub (y:=39) h6 (by decide +kernel)
  have h8 : Walk (Edge 2) 98 (Vis 0 [98,97,94]) 40 38 (Vis 40 [98,97,94]) := takeChild (w:=1) (a:=3) (last:=9) (by decide) (by decide) h7 case_1_0
  have h9 : Walk (Edge 2) 98 (Vis 0 [98,97,94]) 41 48 (Vis 40 [48,98,97,94]) := takeSub (y:=48) h8 (by decide +kernel)
  have h10 : Walk (Edge 2) 98 (Vis 0 [98,97,94]) 50 49 (Vis 50 [98,97,94]) := takeChild (w:=1) (a:=4) (last:=8) (by decide) (by decide) h9 case_1_1
  have h11 : Walk (Edge 2) 98 (Vis 0 [98,97,94]) 51 59 (Vis 50 [59,98,97,94]) := takeSub (y:=59) h10 (by decide +kernel)
  have h12 : Walk (Edge 2) 98 (Vis 0 [98,97,94]) 60 58 (Vis 60 [98,97,94]) := takeChild (w:=1) (a:=5) (last:=9) (by decide) (by decide) h11 case_1_0
  have h13 : Walk (Edge 2) 98 (Vis 0 [98,97,94]) 61 68 (Vis 60 [68,98,97,94]) := takeSub (y:=68) h12 (by decide +kernel)
  have h14 : Walk (Edge 2) 98 (Vis 0 [98,97,94]) 70 69 (Vis 70 [98,97,94]) := takeChild (w:=1) (a:=6) (last:=8) (by decide) (by decide) h13 case_1_1
  have h15 : Walk (Edge 2) 98 (Vis 0 [98,97,94]) 71 79 (Vis 70 [79,98,97,94]) := takeSub (y:=79) h14 (by decide +kernel)
  have h16 : Walk (Edge 2) 98 (Vis 0 [98,97,94]) 80 78 (Vis 80 [98,97,94]) := takeChild (w:=1) (a:=7) (last:=9) (by decide) (by decide) h15 case_1_0
  have h17 : Walk (Edge 2) 98 (Vis 0 [98,97,94]) 81 88 (Vis 80 [88,98,97,94]) := takeSub (y:=88) h16 (by decide +kernel)
  have h18 : Walk (Edge 2) 98 (Vis 0 [98,97,94]) 90 89 (Vis 90 [98,97,94]) := takeChild (w:=1) (a:=8) (last:=8) (by decide) (by decide) h17 case_1_1
  have h19 : Walk (Edge 2) 98 (Vis 0 [98,97,94]) 91 99 (Vis 90 [99,98,97,94]) := takeSub (y:=99) h18 (by decide +kernel)
  have h20 : Walk (Edge 2) 98 (Vis 0 [98,97,94]) 97 96 (Vis 100 []) := takeChild (w:=1) (a:=9) (last:=9) (by decide) (by decide) h19 case_1_18
  exact h20

theorem case_2_13 : Walk (Edge 2) 98 (Vis 0 [98,97,96,94]) 96 95 (Vis 100 []) := by
  have h0 : Walk (Edge 2) 98 (Vis 0 [98,97,96,94]) 0 98 (Vis 0 [98,97,96,94]) := .nil
  have h1 : Walk (Edge 2) 98 (Vis 0 [98,97,96,94]) 1 8 (Vis 0 [8,98,97,96,94]) := takeSub (y:=8) h0 (by decide +kernel)
  have h2 : Walk (Edge 2) 98 (Vis 0 [98,97,96,94]) 10 9 (Vis 10 [98,97,96,94]) := takeChild (w:=1) (a:=0) (last:=8) (by decide) (by decide) h1 case_1_1
  have h3 : Walk (Edge 2) 98 (Vis 0 [98,97,96,94]) 11 19 (Vis 10 [19,98,97,96,94]) := takeSub (y:=19) h2 (by decide +kernel)
  have h4 : Walk (Edge 2) 98 (Vis 0 [98,97,96,94]) 20 18 (Vis 20 [98,97,96,94]) := takeChild (w:=1) (a:=1) (last:=9) (by decide) (by decide) h3 case_1_0
  have h5 : Walk (Edge 2) 98 (Vis 0 [98,97,96,94]) 21 28 (Vis 20 [28,98,97,96,94]) := takeSub (y:=28) h4 (by decide +kernel)
  have h6 : Walk (Edge 2) 98 (Vis 0 [98,97,96,94]) 30 29 (Vis 30 [98,97,96,94]) := takeChild (w:=1) (a:=2) (last:=8) (by decide) (by decide) h5 case_1_1
  have h7 : Walk (Edge 2) 98 (Vis 0 [98,97,96,94]) 31 39 (Vis 30 [39,98,97,96,94]) := takeSub (y:=39) h6 (by decide +kernel)
  have h8 : Walk (Edge 2) 98 (Vis 0 [98,97,96,94]) 40 38 (Vis 40 [98,97,96,94]) := takeChild (w:=1) (a:=3) (last:=9) (by decide) (by decide) h7 case_1_0
  have h9 : Walk (Edge 2) 98 (Vis 0 [98,97,96,94]) 41 48 (Vis 40 [48,98,97,96,94]) := takeSub (y:=48) h8 (by decide +kernel)
  have h10 : Walk (Edge 2) 98 (Vis 0 [98,97,96,94]) 50 49 (Vis 50 [98,97,96,94]) := takeChild (w:=1) (a:=4) (last:=8) (by decide) (by decide) h9 case_1_1
  have h11 : Walk (Edge 2) 98 (Vis 0 [98,97,96,94]) 51 59 (Vis 50 [59,98,97,96,94]) := takeSub (y:=59) h10 (by decide +kernel)
  have h12 : Walk (Edge 2) 98 (Vis 0 [98,97,96,94]) 60 58 (Vis 60 [98,97,96,94]) := takeChild (w:=1) (a:=5) (last:=9) (by decide) (by decide) h11 case_1_0
  have h13 : Walk (Edge 2) 98 (Vis 0 [98,97,96,94]) 61 68 (Vis 60 [68,98,97,96,94]) := takeSub (y:=68) h12 (by decide +kernel)
  have h14 : Walk (Edge 2) 98 (Vis 0 [98,97,96,94]) 70 69 (Vis 70 [98,97,96,94]) := takeChild (w:=1) (a:=6) (last:=8) (by decide) (by decide) h13 case_1_1
  have h15 : Walk (Edge 2) 98 (Vis 0 [98,97,96,94]) 71 79 (Vis 70 [79,98,97,96,94]) := takeSub (y:=79) h14 (by decide +kernel)
  have h16 : Walk (Edge 2) 98 (Vis 0 [98,97,96,94]) 80 78 (Vis 80 [98,97,96,94]) := takeChild (w:=1) (a:=7) (last:=9) (by decide) (by decide) h15 case_1_0
  have h17 : Walk (Edge 2) 98 (Vis 0 [98,97,96,94]) 81 88 (Vis 80 [88,98,97,96,94]) := takeSub (y:=88) h16 (by decide +kernel)
  have h18 : Walk (Edge 2) 98 (Vis 0 [98,97,96,94]) 90 89 (Vis 90 [98,97,96,94]) := takeChild (w:=1) (a:=8) (last:=8) (by decide) (by decide) h17 case_1_1
  have h19 : Walk (Edge 2) 98 (Vis 0 [98,97,96,94]) 91 99 (Vis 90 [99,98,97,96,94]) := takeSub (y:=99) h18 (by decide +kernel)
  have h20 : Walk (Edge 2) 98 (Vis 0 [98,97,96,94]) 96 95 (Vis 100 []) := takeChild (w:=1) (a:=9) (last:=9) (by decide) (by decide) h19 case_1_19
  exact h20

theorem case_2_14 : Walk (Edge 2) 98 (Vis 0 [98,97,96,95,94]) 95 93 (Vis 100 []) := by
  have h0 : Walk (Edge 2) 98 (Vis 0 [98,97,96,95,94]) 0 98 (Vis 0 [98,97,96,95,94]) := .nil
  have h1 : Walk (Edge 2) 98 (Vis 0 [98,97,96,95,94]) 1 8 (Vis 0 [8,98,97,96,95,94]) := takeSub (y:=8) h0 (by decide +kernel)
  have h2 : Walk (Edge 2) 98 (Vis 0 [98,97,96,95,94]) 10 9 (Vis 10 [98,97,96,95,94]) := takeChild (w:=1) (a:=0) (last:=8) (by decide) (by decide) h1 case_1_1
  have h3 : Walk (Edge 2) 98 (Vis 0 [98,97,96,95,94]) 11 19 (Vis 10 [19,98,97,96,95,94]) := takeSub (y:=19) h2 (by decide +kernel)
  have h4 : Walk (Edge 2) 98 (Vis 0 [98,97,96,95,94]) 20 18 (Vis 20 [98,97,96,95,94]) := takeChild (w:=1) (a:=1) (last:=9) (by decide) (by decide) h3 case_1_0
  have h5 : Walk (Edge 2) 98 (Vis 0 [98,97,96,95,94]) 21 28 (Vis 20 [28,98,97,96,95,94]) := takeSub (y:=28) h4 (by decide +kernel)
  have h6 : Walk (Edge 2) 98 (Vis 0 [98,97,96,95,94]) 30 29 (Vis 30 [98,97,96,95,94]) := takeChild (w:=1) (a:=2) (last:=8) (by decide) (by decide) h5 case_1_1
  have h7 : Walk (Edge 2) 98 (Vis 0 [98,97,96,95,94]) 31 39 (Vis 30 [39,98,97,96,95,94]) := takeSub (y:=39) h6 (by decide +kernel)
  have h8 : Walk (Edge 2) 98 (Vis 0 [98,97,96,95,94]) 40 38 (Vis 40 [98,97,96,95,94]) := takeChild (w:=1) (a:=3) (last:=9) (by decide) (by decide) h7 case_1_0
  have h9 : Walk (Edge 2) 98 (Vis 0 [98,97,96,95,94]) 41 48 (Vis 40 [48,98,97,96,95,94]) := takeSub (y:=48) h8 (by decide +kernel)
  have h10 : Walk (Edge 2) 98 (Vis 0 [98,97,96,95,94]) 50 49 (Vis 50 [98,97,96,95,94]) := takeChild (w:=1) (a:=4) (last:=8) (by decide) (by decide) h9 case_1_1
  have h11 : Walk (Edge 2) 98 (Vis 0 [98,97,96,95,94]) 51 59 (Vis 50 [59,98,97,96,95,94]) := takeSub (y:=59) h10 (by decide +kernel)
  have h12 : Walk (Edge 2) 98 (Vis 0 [98,97,96,95,94]) 60 58 (Vis 60 [98,97,96,95,94]) := takeChild (w:=1) (a:=5) (last:=9) (by decide) (by decide) h11 case_1_0
  have h13 : Walk (Edge 2) 98 (Vis 0 [98,97,96,95,94]) 61 68 (Vis 60 [68,98,97,96,95,94]) := takeSub (y:=68) h12 (by decide +kernel)
  have h14 : Walk (Edge 2) 98 (Vis 0 [98,97,96,95,94]) 70 69 (Vis 70 [98,97,96,95,94]) := takeChild (w:=1) (a:=6) (last:=8) (by decide) (by decide) h13 case_1_1
  have h15 : Walk (Edge 2) 98 (Vis 0 [98,97,96,95,94]) 71 79 (Vis 70 [79,98,97,96,95,94]) := takeSub (y:=79) h14 (by decide +kernel)
  have h16 : Walk (Edge 2) 98 (Vis 0 [98,97,96,95,94]) 80 78 (Vis 80 [98,97,96,95,94]) := takeChild (w:=1) (a:=7) (last:=9) (by decide) (by decide) h15 case_1_0
  have h17 : Walk (Edge 2) 98 (Vis 0 [98,97,96,95,94]) 81 88 (Vis 80 [88,98,97,96,95,94]) := takeSub (y:=88) h16 (by decide +kernel)
  have h18 : Walk (Edge 2) 98 (Vis 0 [98,97,96,95,94]) 90 89 (Vis 90 [98,97,96,95,94]) := takeChild (w:=1) (a:=8) (last:=8) (by decide) (by decide) h17 case_1_1
  have h19 : Walk (Edge 2) 98 (Vis 0 [98,97,96,95,94]) 91 99 (Vis 90 [99,98,97,96,95,94]) := takeSub (y:=99) h18 (by decide +kernel)
  have h20 : Walk (Edge 2) 98 (Vis 0 [98,97,96,95,94]) 95 93 (Vis 100 []) := takeChild (w:=1) (a:=9) (last:=9) (by decide) (by decide) h19 case_1_20
  exact h20

theorem case_2_15 : Walk (Edge 2) 93 (Vis 0 [93]) 99 98 (Vis 100 []) := by
  have h0 : Walk (Edge 2) 93 (Vis 0 [93]) 0 93 (Vis 0 [93]) := .nil
  have h1 : Walk (Edge 2) 93 (Vis 0 [93]) 1 3 (Vis 0 [3,93]) := takeSub (y:=3) h0 (by decide +kernel)
  have h2 : Walk (Edge 2) 93 (Vis 0 [93]) 10 9 (Vis 10 [93]) := takeChild (w:=1) (a:=0) (last:=3) (by decide) (by decide) h1 case_1_21
  have h3 : Walk (Edge 2) 93 (Vis 0 [93]) 11 19 (Vis 10 [19,93]) := takeSub (y:=19) h2 (by decide +kernel)
  have h4 : Walk (Edge 2) 93 (Vis 0 [93]) 20 18 (Vis 20 [93]) := takeChild (w:=1) (a:=1) (last:=9) (by decide) (by decide) h3 case_1_0
  have h5 : Walk (Edge 2) 93 (Vis 0 [93]) 21 28 (Vis 20 [28,93]) := takeSub (y:=28) h4 (by decide +kernel)
  have h6 : Walk (Edge 2) 93 (Vis 0 [93]) 30 29 (Vis 30 [93]) := takeChild (w:=1) (a:=2) (last:=8) (by decide) (by decide) h5 case_1_1
  have h7 : Walk (Edge 2) 93 (Vis 0 [93]) 31 39 (Vis 30 [39,93]) := takeSub (y:=39) h6 (by decide +kernel)
  have h8 : Walk (Edge 2) 93 (Vis 0 [93]) 40 38 (Vis 40 [93]) := takeChild (w:=1) (a:=3) (last:=9) (by decide) (by decide) h7 case_1_0
  have h9 : Walk (Edge 2) 93 (Vis 0 [93]) 41 48 (Vis 40 [48,93]) := takeSub (y:=48) h8 (by decide +kernel)
  have h10 : Walk (Edge 2) 93 (Vis 0 [93]) 50 49 (Vis 50 [93]) := takeChild (w:=1) (a:=4) (last:=8) (by decide) (by decide) h9 case_1_1
  have h11 : Walk (Edge 2) 93 (Vis 0 [93]) 51 59 (Vis 50 [59,93]) := takeSub (y:=59) h10 (by decide +kernel)
  have h12 : Walk (Edge 2) 93 (Vis 0 [93]) 60 58 (Vis 60 [93]) := takeChild (w:=1) (a:=5) (last:=9) (by decide) (by decide) h11 case_1_0
  have h13 : Walk (Edge 2) 93 (Vis 0 [93]) 61 68 (Vis 60 [68,93]) := takeSub (y:=68) h12 (by decide +kernel)
  have h14 : Walk (Edge 2) 93 (Vis 0 [93]) 70 69 (Vis 70 [93]) := takeChild (w:=1) (a:=6) (last:=8) (by decide) (by decide) h13 case_1_1
  have h15 : Walk (Edge 2) 93 (Vis 0 [93]) 71 79 (Vis 70 [79,93]) := takeSub (y:=79) h14 (by decide +kernel)
  have h16 : Walk (Edge 2) 93 (Vis 0 [93]) 80 78 (Vis 80 [93]) := takeChild (w:=1) (a:=7) (last:=9) (by decide) (by decide) h15 case_1_0
  have h17 : Walk (Edge 2) 93 (Vis 0 [93]) 81 88 (Vis 80 [88,93]) := takeSub (y:=88) h16 (by decide +kernel)
  have h18 : Walk (Edge 2) 93 (Vis 0 [93]) 90 89 (Vis 90 [93]) := takeChild (w:=1) (a:=8) (last:=8) (by decide) (by decide) h17 case_1_1
  have h19 : Walk (Edge 2) 93 (Vis 0 [93]) 91 99 (Vis 90 [99,93]) := takeSub (y:=99) h18 (by decide +kernel)
  have h20 : Walk (Edge 2) 93 (Vis 0 [93]) 99 98 (Vis 100 []) := takeChild (w:=1) (a:=9) (last:=9) (by decide) (by decide) h19 case_1_22
  exact h20

theorem case_2_16 : Walk (Edge 2) 98 (Vis 0 [98,93]) 98 97 (Vis 100 []) := by
  have h0 : Walk (Edge 2) 98 (Vis 0 [98,93]) 0 98 (Vis 0 [98,93]) := .nil
  have h1 : Walk (Edge 2) 98 (Vis 0 [98,93]) 1 8 (Vis 0 [8,98,93]) := takeSub (y:=8) h0 (by decide +kernel)
  have h2 : Walk (Edge 2) 98 (Vis 0 [98,93]) 10 9 (Vis 10 [98,93]) := takeChild (w:=1) (a:=0) (last:=8) (by decide) (by decide) h1 case_1_1
  have h3 : Walk (Edge 2) 98 (Vis 0 [98,93]) 11 19 (Vis 10 [19,98,93]) := takeSub (y:=19) h2 (by decide +kernel)
  have h4 : Walk (Edge 2) 98 (Vis 0 [98,93]) 20 18 (Vis 20 [98,93]) := takeChild (w:=1) (a:=1) (last:=9) (by decide) (by decide) h3 case_1_0
  have h5 : Walk (Edge 2) 98 (Vis 0 [98,93]) 21 28 (Vis 20 [28,98,93]) := takeSub (y:=28) h4 (by decide +kernel)
  have h6 : Walk (Edge 2) 98 (Vis 0 [98,93]) 30 29 (Vis 30 [98,93]) := takeChild (w:=1) (a:=2) (last:=8) (by decide) (by decide) h5 case_1_1
  have h7 : Walk (Edge 2) 98 (Vis 0 [98,93]) 31 39 (Vis 30 [39,98,93]) := takeSub (y:=39) h6 (by decide +kernel)
  have h8 : Walk (Edge 2) 98 (Vis 0 [98,93]) 40 38 (Vis 40 [98,93]) := takeChild (w:=1) (a:=3) (last:=9) (by decide) (by decide) h7 case_1_0
  have h9 : Walk (Edge 2) 98 (Vis 0 [98,93]) 41 48 (Vis 40 [48,98,93]) := takeSub (y:=48) h8 (by decide +kernel)
  have h10 : Walk (Edge 2) 98 (Vis 0 [98,93]) 50 49 (Vis 50 [98,93]) := takeChild (w:=1) (a:=4) (last:=8) (by decide) (by decide) h9 case_1_1
  have h11 : Walk (Edge 2) 98 (Vis 0 [98,93]) 51 59 (Vis 50 [59,98,93]) := takeSub (y:=59) h10 (by decide +kernel)
  have h12 : Walk (Edge 2) 98 (Vis 0 [98,93]) 60 58 (Vis 60 [98,93]) := takeChild (w:=1) (a:=5) (last:=9) (by decide) (by decide) h11 case_1_0
  have h13 : Walk (Edge 2) 98 (Vis 0 [98,93]) 61 68 (Vis 60 [68,98,93]) := takeSub (y:=68) h12 (by decide +kernel)
  have h14 : Walk (Edge 2) 98 (Vis 0 [98,93]) 70 69 (Vis 70 [98,93]) := takeChild (w:=1) (a:=6) (last:=8) (by decide) (by decide) h13 case_1_1
  have h15 : Walk (Edge 2) 98 (Vis 0 [98,93]) 71 79 (Vis 70 [79,98,93]) := takeSub (y:=79) h14 (by decide +kernel)
  have h16 : Walk (Edge 2) 98 (Vis 0 [98,93]) 80 78 (Vis 80 [98,93]) := takeChild (w:=1) (a:=7) (last:=9) (by decide) (by decide) h15 case_1_0
  have h17 : Walk (Edge 2) 98 (Vis 0 [98,93]) 81 88 (Vis 80 [88,98,93]) := takeSub (y:=88) h16 (by decide +kernel)
  have h18 : Walk (Edge 2) 98 (Vis 0 [98,93]) 90 89 (Vis 90 [98,93]) := takeChild (w:=1) (a:=8) (last:=8) (by decide) (by decide) h17 case_1_1
  have h19 : Walk (Edge 2) 98 (Vis 0 [98,93]) 91 99 (Vis 90 [99,98,93]) := takeSub (y:=99) h18 (by decide +kernel)
  have h20 : Walk (Edge 2) 98 (Vis 0 [98,93]) 98 97 (Vis 100 []) := takeChild (w:=1) (a:=9) (last:=9) (by decide) (by decide) h19 case_1_23
  exact h20

theorem case_2_17 : Walk (Edge 2) 98 (Vis 0 [98,97,93]) 97 96 (Vis 100 []) := by
  have h0 : Walk (Edge 2) 98 (Vis 0 [98,97,93]) 0 98 (Vis 0 [98,97,93]) := .nil
  have h1 : Walk (Edge 2) 98 (Vis 0 [98,97,93]) 1 8 (Vis 0 [8,98,97,93]) := takeSub (y:=8) h0 (by decide +kernel)
  have h2 : Walk (Edge 2) 98 (Vis 0 [98,97,93]) 10 9 (Vis 10 [98,97,93]) := takeChild (w:=1) (a:=0) (last:=8) (by decide) (by decide) h1 case_1_1
  have h3 : Walk (Edge 2) 98 (Vis 0 [98,97,93]) 11 19 (Vis 10 [19,98,97,93]) := takeSub (y:=19) h2 (by decide +kernel)
  have h4 : Walk (Edge 2) 98 (Vis 0 [98,97,93]) 20 18 (Vis 20 [98,97,93]) := takeChild (w:=1) (a:=1) (last:=9) (by decide) (by decide) h3 case_1_0
  have h5 : Walk (Edge 2) 98 (Vis 0 [98,97,93]) 21 28 (Vis 20 [28,98,97,93]) := takeSub (y:=28) h4 (by decide +kernel)
  have h6 : Walk (Edge 2) 98 (Vis 0 [98,97,93]) 30 29 (Vis 30 [98,97,93]) := takeChild (w:=1) (a:=2) (last:=8) (by decide) (by decide) h5 case_1_1
  have h7 : Walk (Edge 2) 98 (Vis 0 [98,97,93]) 31 39 (Vis 30 [39,98,97,93]) := takeSub (y:=39) h6 (by decide +kernel)
  have h8 : Walk (Edge 2) 98 (Vis 0 [98,97,93]) 40 38 (Vis 40 [98,97,93]) := takeChild (w:=1) (a:=3) (last:=9) (by decide) (by decide) h7 case_1_0
  have h9 : Walk (Edge 2) 98 (Vis 0 [98,97,93]) 41 48 (Vis 40 [48,98,97,93]) := takeSub (y:=48) h8 (by decide +kernel)
  have h10 : Walk (Edge 2) 98 (Vis 0 [98,97,93]) 50 49 (Vis 50 [98,97,93]) := takeChild (w:=1) (a:=4) (last:=8) (by decide) (by decide) h9 case_1_1
  have h11 : Walk (Edge 2) 98 (Vis 0 [98,97,93]) 51 59 (Vis 50 [59,98,97,93]) := takeSub (y:=59) h10 (by decide +kernel)
  have h12 : Walk (Edge 2) 98 (Vis 0 [98,97,93]) 60 58 (Vis 60 [98,97,93]) := takeChild (w:=1) (a:=5) (last:=9) (by decide) (by decide) h11 case_1_0
  have h13 : Walk (Edge 2) 98 (Vis 0 [98,97,93]) 61 68 (Vis 60 [68,98,97,93]) := takeSub (y:=68) h12 (by decide +kernel)
  have h14 : Walk (Edge 2) 98 (Vis 0 [98,97,93]) 70 69 (Vis 70 [98,97,93]) := takeChild (w:=1) (a:=6) (last:=8) (by decide) (by decide) h13 case_1_1
  have h15 : Walk (Edge 2) 98 (Vis 0 [98,97,93]) 71 79 (Vis 70 [79,98,97,93]) := takeSub (y:=79) h14 (by decide +kernel)
  have h16 : Walk (Edge 2) 98 (Vis 0 [98,97,93]) 80 78 (Vis 80 [98,97,93]) := takeChild (w:=1) (a:=7) (last:=9) (by decide) (by decide) h15 case_1_0
  have h17 : Walk (Edge 2) 98 (Vis 0 [98,97,93]) 81 88 (Vis 80 [88,98,97,93]) := takeSub (y:=88) h16 (by decide +kernel)
  have h18 : Walk (Edge 2) 98 (Vis 0 [98,97,93]) 90 89 (Vis 90 [98,97,93]) := takeChild (w:=1) (a:=8) (last:=8) (by decide) (by decide) h17 case_1_1
  have h19 : Walk (Edge 2) 98 (Vis 0 [98,97,93]) 91 99 (Vis 90 [99,98,97,93]) := takeSub (y:=99) h18 (by decide +kernel)
  have h20 : Walk (Edge 2) 98 (Vis 0 [98,97,93]) 97 96 (Vis 100 []) := takeChild (w:=1) (a:=9) (last:=9) (by decide) (by decide) h19 case_1_24
  exact h20

theorem case_2_18 : Walk (Edge 2) 98 (Vis 0 [98,97,96,93]) 96 95 (Vis 100 []) := by
  have h0 : Walk (Edge 2) 98 (Vis 0 [98,97,96,93]) 0 98 (Vis 0 [98,97,96,93]) := .nil
  have h1 : Walk (Edge 2) 98 (Vis 0 [98,97,96,93]) 1 8 (Vis 0 [8,98,97,96,93]) := takeSub (y:=8) h0 (by decide +kernel)
  have h2 : Walk (Edge 2) 98 (Vis 0 [98,97,96,93]) 10 9 (Vis 10 [98,97,96,93]) := takeChild (w:=1) (a:=0) (last:=8) (by decide) (by decide) h1 case_1_1
  have h3 : Walk (Edge 2) 98 (Vis 0 [98,97,96,93]) 11 19 (Vis 10 [19,98,97,96,93]) := takeSub (y:=19) h2 (by decide +kernel)
  have h4 : Walk (Edge 2) 98 (Vis 0 [98,97,96,93]) 20 18 (Vis 20 [98,97,96,93]) := takeChild (w:=1) (a:=1) (last:=9) (by decide) (by decide) h3 case_1_0
  have h5 : Walk (Edge 2) 98 (Vis 0 [98,97,96,93]) 21 28 (Vis 20 [28,98,97,96,93]) := takeSub (y:=28) h4 (by decide +kernel)
  have h6 : Walk (Edge 2) 98 (Vis 0 [98,97,96,93]) 30 29 (Vis 30 [98,97,96,93]) := takeChild (w:=1) (a:=2) (last:=8) (by decide) (by decide) h5 case_1_1
  have h7 : Walk (Edge 2) 98 (Vis 0 [98,97,96,93]) 31 39 (Vis 30 [39,98,97,96,93]) := takeSub (y:=39) h6 (by decide +kernel)
  have h8 : Walk (Edge 2) 98 (Vis 0 [98,97,96,93]) 40 38 (Vis 40 [98,97,96,93]) := takeChild (w:=1) (a:=3) (last:=9) (by decide) (by decide) h7 case_1_0
  have h9 : Walk (Edge 2) 98 (Vis 0 [98,97,96,93]) 41 48 (Vis 40 [48,98,97,96,93]) := takeSub (y:=48) h8 (by decide +kernel)
  have h10 : Walk (Edge 2) 98 (Vis 0 [98,97,96,93]) 50 49 (Vis 50 [98,97,96,93]) := takeChild (w:=1) (a:=4) (last:=8) (by decide) (by decide) h9 case_1_1
  have h11 : Walk (Edge 2) 98 (Vis 0 [98,97,96,93]) 51 59 (Vis 50 [59,98,97,96,93]) := takeSub (y:=59) h10 (by decide +kernel)
  have h12 : Walk (Edge 2) 98 (Vis 0 [98,97,96,93]) 60 58 (Vis 60 [98,97,96,93]) := takeChild (w:=1) (a:=5) (last:=9) (by decide) (by decide) h11 case_1_0
  have h13 : Walk (Edge 2) 98 (Vis 0 [98,97,96,93]) 61 68 (Vis 60 [68,98,97,96,93]) := takeSub (y:=68) h12 (by decide +kernel)
  have h14 : Walk (Edge 2) 98 (Vis 0 [98,97,96,93]) 70 69 (Vis 70 [98,97,96,93]) := takeChild (w:=1) (a:=6) (last:=8) (by decide) (by decide) h13 case_1_1
  have h15 : Walk (Edge 2) 98 (Vis 0 [98,97,96,93]) 71 79 (Vis 70 [79,98,97,96,93]) := takeSub (y:=79) h14 (by decide +kernel)
  have h16 : Walk (Edge 2) 98 (Vis 0 [98,97,96,93]) 80 78 (Vis 80 [98,97,96,93]) := takeChild (w:=1) (a:=7) (last:=9) (by decide) (by decide) h15 case_1_0
  have h17 : Walk (Edge 2) 98 (Vis 0 [98,97,96,93]) 81 88 (Vis 80 [88,98,97,96,93]) := takeSub (y:=88) h16 (by decide +kernel)
  have h18 : Walk (Edge 2) 98 (Vis 0 [98,97,96,93]) 90 89 (Vis 90 [98,97,96,93]) := takeChild (w:=1) (a:=8) (last:=8) (by decide) (by decide) h17 case_1_1
  have h19 : Walk (Edge 2) 98 (Vis 0 [98,97,96,93]) 91 99 (Vis 90 [99,98,97,96,93]) := takeSub (y:=99) h18 (by decide +kernel)
  have h20 : Walk (Edge 2) 98 (Vis 0 [98,97,96,93]) 96 95 (Vis 100 []) := takeChild (w:=1) (a:=9) (last:=9) (by decide) (by decide) h19 case_1_25
  exact h20

theorem case_2_19 : Walk (Edge 2) 98 (Vis 0 [98,97,96,95,93]) 95 94 (Vis 100 []) := by
  have h0 : Walk (Edge 2) 98 (Vis 0 [98,97,96,95,93]) 0 98 (Vis 0 [98,97,96,95,93]) := .nil
  have h1 : Walk (Edge 2) 98 (Vis 0 [98,97,96,95,93]) 1 8 (Vis 0 [8,98,97,96,95,93]) := takeSub (y:=8) h0 (by decide +kernel)
  have h2 : Walk (Edge 2) 98 (Vis 0 [98,97,96,95,93]) 10 9 (Vis 10 [98,97,96,95,93]) := takeChild (w:=1) (a:=0) (last:=8) (by decide) (by decide) h1 case_1_1
  have h3 : Walk (Edge 2) 98 (Vis 0 [98,97,96,95,93]) 11 19 (Vis 10 [19,98,97,96,95,93]) := takeSub (y:=19) h2 (by decide +kernel)
  have h4 : Walk (Edge 2) 98 (Vis 0 [98,97,96,95,93]) 20 18 (Vis 20 [98,97,96,95,93]) := takeChild (w:=1) (a:=1) (last:=9) (by decide) (by decide) h3 case_1_0
  have h5 : Walk (Edge 2) 98 (Vis 0 [98,97,96,95,93]) 21 28 (Vis 20 [28,98,97,96,95,93]) := takeSub (y:=28) h4 (by decide +kernel)
  have h6 : Walk (Edge 2) 98 (Vis 0 [98,97,96,95,93]) 30 29 (Vis 30 [98,97,96,95,93]) := takeChild (w:=1) (a:=2) (last:=8) (by decide) (by decide) h5 case_1_1
  have h7 : Walk (Edge 2) 98 (Vis 0 [98,97,96,95,93]) 31 39 (Vis 30 [39,98,97,96,95,93]) := takeSub (y:=39) h6 (by decide +kernel)
  have h8 : Walk (Edge 2) 98 (Vis 0 [98,97,96,95,93]) 40 38 (Vis 40 [98,97,96,95,93]) := takeChild (w:=1) (a:=3) (last:=9) (by decide) (by decide) h7 case_1_0
  have h9 : Walk (Edge 2) 98 (Vis 0 [98,97,96,95,93]) 41 48 (Vis 40 [48,98,97,96,95,93]) := takeSub (y:=48) h8 (by decide +kernel)
  have h10 : Walk (Edge 2) 98 (Vis 0 [98,97,96,95,93]) 50 49 (Vis 50 [98,97,96,95,93]) := takeChild (w:=1) (a:=4) (last:=8) (by decide) (by decide) h9 case_1_1
  have h11 : Walk (Edge 2) 98 (Vis 0 [98,97,96,95,93]) 51 59 (Vis 50 [59,98,97,96,95,93]) := takeSub (y:=59) h10 (by decide +kernel)
  have h12 : Walk (Edge 2) 98 (Vis 0 [98,97,96,95,93]) 60 58 (Vis 60 [98,97,96,95,93]) := takeChild (w:=1) (a:=5) (last:=9) (by decide) (by decide) h11 case_1_0
  have h13 : Walk (Edge 2) 98 (Vis 0 [98,97,96,95,93]) 61 68 (Vis 60 [68,98,97,96,95,93]) := takeSub (y:=68) h12 (by decide +kernel)
  have h14 : Walk (Edge 2) 98 (Vis 0 [98,97,96,95,93]) 70 69 (Vis 70 [98,97,96,95,93]) := takeChild (w:=1) (a:=6) (last:=8) (by decide) (by decide) h13 case_1_1
  have h15 : Walk (Edge 2) 98 (Vis 0 [98,97,96,95,93]) 71 79 (Vis 70 [79,98,97,96,95,93]) := takeSub (y:=79) h14 (by decide +kernel)
  have h16 : Walk (Edge 2) 98 (Vis 0 [98,97,96,95,93]) 80 78 (Vis 80 [98,97,96,95,93]) := takeChild (w:=1) (a:=7) (last:=9) (by decide) (by decide) h15 case_1_0
  have h17 : Walk (Edge 2) 98 (Vis 0 [98,97,96,95,93]) 81 88 (Vis 80 [88,98,97,96,95,93]) := takeSub (y:=88) h16 (by decide +kernel)
  have h18 : Walk (Edge 2) 98 (Vis 0 [98,97,96,95,93]) 90 89 (Vis 90 [98,97,96,95,93]) := takeChild (w:=1) (a:=8) (last:=8) (by decide) (by decide) h17 case_1_1
  have h19 : Walk (Edge 2) 98 (Vis 0 [98,97,96,95,93]) 91 99 (Vis 90 [99,98,97,96,95,93]) := takeSub (y:=99) h18 (by decide +kernel)
  have h20 : Walk (Edge 2) 98 (Vis 0 [98,97,96,95,93]) 95 94 (Vis 100 []) := takeChild (w:=1) (a:=9) (last:=9) (by decide) (by decide) h19 case_1_26
  exact h20

theorem case_2_20 : Walk (Edge 2) 98 (Vis 0 [98,97,96,95,94,93]) 94 92 (Vis 100 []) := by
  have h0 : Walk (Edge 2) 98 (Vis 0 [98,97,96,95,94,93]) 0 98 (Vis 0 [98,97,96,95,94,93]) := .nil
  have h1 : Walk (Edge 2) 98 (Vis 0 [98,97,96,95,94,93]) 1 8 (Vis 0 [8,98,97,96,95,94,93]) := takeSub (y:=8) h0 (by decide +kernel)
  have h2 : Walk (Edge 2) 98 (Vis 0 [98,97,96,95,94,93]) 10 9 (Vis 10 [98,97,96,95,94,93]) := takeChild (w:=1) (a:=0) (last:=8) (by decide) (by decide) h1 case_1_1
  have h3 : Walk (Edge 2) 98 (Vis 0 [98,97,96,95,94,93]) 11 19 (Vis 10 [19,98,97,96,95,94,93]) := takeSub (y:=19) h2 (by decide +kernel)
  have h4 : Walk (Edge 2) 98 (Vis 0 [98,97,96,95,94,93]) 20 18 (Vis 20 [98,97,96,95,94,93]) := takeChild (w:=1) (a:=1) (last:=9) (by decide) (by decide) h3 case_1_0
  have h5 : Walk (Edge 2) 98 (Vis 0 [98,97,96,95,94,93]) 21 28 (Vis 20 [28,98,97,96,95,94,93]) := takeSub (y:=28) h4 (by decide +kernel)
  have h6 : Walk (Edge 2) 98 (Vis 0 [98,97,96,95,94,93]) 30 29 (Vis 30 [98,97,96,95,94,93]) := takeChild (w:=1) (a:=2) (last:=8) (by decide) (by decide) h5 case_1_1
  have h7 : Walk (Edge 2) 98 (Vis 0 [98,97,96,95,94,93]) 31 39 (Vis 30 [39,98,97,96,95,94,93]) := takeSub (y:=39) h6 (by decide +kernel)
  have h8 : Walk (Edge 2) 98 (Vis 0 [98,97,96,95,94,93]) 40 38 (Vis 40 [98,97,96,95,94,93]) := takeChild (w:=1) (a:=3) (last:=9) (by decide) (by decide) h7 case_1_0
  have h9 : Walk (Edge 2) 98 (Vis 0 [98,97,96,95,94,93]) 41 48 (Vis 40 [48,98,97,96,95,94,93]) := takeSub (y:=48) h8 (by decide +kernel)
  have h10 : Walk (Edge 2) 98 (Vis 0 [98,97,96,95,94,93]) 50 49 (Vis 50 [98,97,96,95,94,93]) := takeChild (w:=1) (a:=4) (last:=8) (by decide) (by decide) h9 case_1_1
  have h11 : Walk (Edge 2) 98 (Vis 0 [98,97,96,95,94,93]) 51 59 (Vis 50 [59,98,97,96,95,94,93]) := takeSub (y:=59) h10 (by decide +kernel)
  have h12 : Walk (Edge 2) 98 (Vis 0 [98,97,96,95,94,93]) 60 58 (Vis 60 [98,97,96,95,94,93]) := takeChild (w:=1) (a:=5) (last:=9) (by decide) (by decide) h11 case_1_0
  have h13 : Walk (Edge 2) 98 (Vis 0 [98,97,96,95,94,93]) 61 68 (Vis 60 [68,98,97,96,95,94,93]) := takeSub (y:=68) h12 (by decide +kernel)
  have h14 : Walk (Edge 2) 98 (Vis 0 [98,97,96,95,94,93]) 70 69 (Vis 70 [98,97,96,95,94,93]) := takeChild (w:=1) (a:=6) (last:=8) (by decide) (by decide) h13 case_1_1
  have h15 : Walk (Edge 2) 98 (Vis 0 [98,97,96,95,94,93]) 71 79 (Vis 70 [79,98,97,96,95,94,93]) := takeSub (y:=79) h14 (by decide +kernel)
  have h16 : Walk (Edge 2) 98 (Vis 0 [98,97,96,95,94,93]) 80 78 (Vis 80 [98,97,96,95,94,93]) := takeChild (w:=1) (a:=7) (last:=9) (by decide) (by decide) h15 case_1_0
  have h17 : Walk (Edge 2) 98 (Vis 0 [98,97,96,95,94,93]) 81 88 (Vis 80 [88,98,97,96,95,94,93]) := takeSub (y:=88) h16 (by decide +kernel)
  have h18 : Walk (Edge 2) 98 (Vis 0 [98,97,96,95,94,93]) 90 89 (Vis 90 [98,97,96,95,94,93]) := takeChild (w:=1) (a:=8) (last:=8) (by decide) (by decide) h17 case_1_1
  have h19 : Walk (Edge 2) 98 (Vis 0 [98,97,96,95,94,93]) 91 99 (Vis 90 [99,98,97,96,95,94,93]) := takeSub (y:=99) h18 (by decide +kernel)
  have h20 : Walk (Edge 2) 98 (Vis 0 [98,97,96,95,94,93]) 94 92 (Vis 100 []) := takeChild (w:=1) (a:=9) (last:=9) (by decide) (by decide) h19 case_1_27
  exact h20

theorem case_2_21 : Walk (Edge 2) 92 (Vis 0 [92]) 99 98 (Vis 100 []) := by
  have h0 : Walk (Edge 2) 92 (Vis 0 [92]) 0 92 (Vis 0 [92]) := .nil
  have h1 : Walk (Edge 2) 92 (Vis 0 [92]) 1 2 (Vis 0 [2,92]) := takeSub (y:=2) h0 (by decide +kernel)
  have h2 : Walk (Edge 2) 92 (Vis 0 [92]) 10 9 (Vis 10 [92]) := takeChild (w:=1) (a:=0) (last:=2) (by decide) (by decide) h1 case_1_28
  have h3 : Walk (Edge 2) 92 (Vis 0 [92]) 11 19 (Vis 10 [19,92]) := takeSub (y:=19) h2 (by decide +kernel)
  have h4 : Walk (Edge 2) 92 (Vis 0 [92]) 20 18 (Vis 20 [92]) := takeChild (w:=1) (a:=1) (last:=9) (by decide) (by decide) h3 case_1_0
  have h5 : Walk (Edge 2) 92 (Vis 0 [92]) 21 28 (Vis 20 [28,92]) := takeSub (y:=28) h4 (by decide +kernel)
  have h6 : Walk (Edge 2) 92 (Vis 0 [92]) 30 29 (Vis 30 [92]) := takeChild (w:=1) (a:=2) (last:=8) (by decide) (by decide) h5 case_1_1
  have h7 : Walk (Edge 2) 92 (Vis 0 [92]) 31 39 (Vis 30 [39,92]) := takeSub (y:=39) h6 (by decide +kernel)
  have h8 : Walk (Edge 2) 92 (Vis 0 [92]) 40 38 (Vis 40 [92]) := takeChild (w:=1) (a:=3) (last:=9) (by decide) (by decide) h7 case_1_0
  have h9 : Walk (Edge 2) 92 (Vis 0 [92]) 41 48 (Vis 40 [48,92]) := takeSub (y:=48) h8 (by decide +kernel)
  have h10 : Walk (Edge 2) 92 (Vis 0 [92]) 50 49 (Vis 50 [92]) := takeChild (w:=1) (a:=4) (last:=8) (by decide) (by decide) h9 case_1_1
  have h11 : Walk (Edge 2) 92 (Vis 0 [92]) 51 59 (Vis 50 [59,92]) := takeSub (y:=59) h10 (by decide +kernel)
  have h12 : Walk (Edge 2) 92 (Vis 0 [92]) 60 58 (Vis 60 [92]) := takeChild (w:=1) (a:=5) (last:=9) (by decide) (by decide) h11 case_1_0
  have h13 : Walk (Edge 2) 92 (Vis 0 [92]) 61 68 (Vis 60 [68,92]) := takeSub (y:=68) h12 (by decide +kernel)
  have h14 : Walk (Edge 2) 92 (Vis 0 [92]) 70 69 (Vis 70 [92]) := takeChild (w:=1) (a:=6) (last:=8) (by decide) (by decide) h13 case_1_1
  have h15 : Walk (Edge 2) 92 (Vis 0 [92]) 71 79 (Vis 70 [79,92]) := takeSub (y:=79) h14 (by decide +kernel)
  have h16 : Walk (Edge 2) 92 (Vis 0 [92]) 80 78 (Vis 80 [92]) := takeChild (w:=1) (a:=7) (last:=9) (by decide) (by decide) h15 case_1_0
  have h17 : Walk (Edge 2) 92 (Vis 0 [92]) 81 88 (Vis 80 [88,92]) := takeSub (y:=88) h16 (by decide +kernel)
  have h18 : Walk (Edge 2) 92 (Vis 0 [92]) 90 89 (Vis 90 [92]) := takeChild (w:=1) (a:=8) (last:=8) (by decide) (by decide) h17 case_1_1
  have h19 : Walk (Edge 2) 92 (Vis 0 [92]) 91 99 (Vis 90 [99,92]) := takeSub (y:=99) h18 (by decide +kernel)
  have h20 : Walk (Edge 2) 92 (Vis 0 [92]) 99 98 (Vis 100 []) := takeChild (w:=1) (a:=9) (last:=9) (by decide) (by decide) h19 case_1_29
  exact h20

theorem case_2_22 : Walk (Edge 2) 98 (Vis 0 [98,92]) 98 97 (Vis 100 []) := by
  have h0 : Walk (Edge 2) 98 (Vis 0 [98,92]) 0 98 (Vis 0 [98,92]) := .nil
  have h1 : Walk (Edge 2) 98 (Vis 0 [98,92]) 1 8 (Vis 0 [8,98,92]) := takeSub (y:=8) h0 (by decide +kernel)
  have h2 : Walk (Edge 2) 98 (Vis 0 [98,92]) 10 9 (Vis 10 [98,92]) := takeChild (w:=1) (a:=0) (last:=8) (by decide) (by decide) h1 case_1_1
  have h3 : Walk (Edge 2) 98 (Vis 0 [98,92]) 11 19 (Vis 10 [19,98,92]) := takeSub (y:=19) h2 (by decide +kernel)
  have h4 : Walk (Edge 2) 98 (Vis 0 [98,92]) 20 18 (Vis 20 [98,92]) := takeChild (w:=1) (a:=1) (last:=9) (by decide) (by decide) h3 case_1_0
  have h5 : Walk (Edge 2) 98 (Vis 0 [98,92]) 21 28 (Vis 20 [28,98,92]) := takeSub (y:=28) h4 (by decide +kernel)
  have h6 : Walk (Edge 2) 98 (Vis 0 [98,92]) 30 29 (Vis 30 [98,92]) := takeChild (w:=1) (a:=2) (last:=8) (by decide) (by decide) h5 case_1_1
  have h7 : Walk (Edge 2) 98 (Vis 0 [98,92]) 31 39 (Vis 30 [39,98,92]) := takeSub (y:=39) h6 (by decide +kernel)
  have h8 : Walk (Edge 2) 98 (Vis 0 [98,92]) 40 38 (Vis 40 [98,92]) := takeChild (w:=1) (a:=3) (last:=9) (by decide) (by decide) h7 case_1_0
  have h9 : Walk (Edge 2) 98 (Vis 0 [98,92]) 41 48 (Vis 40 [48,98,92]) := takeSub (y:=48) h8 (by decide +kernel)
  have h10 : Walk (Edge 2) 98 (Vis 0 [98,92]) 50 49 (Vis 50 [98,92]) := takeChild (w:=1) (a:=4) (last:=8) (by decide) (by decide) h9 case_1_1
  have h11 : Walk (Edge 2) 98 (Vis 0 [98,92]) 51 59 (Vis 50 [59,98,92]) := takeSub (y:=59) h10 (by decide +kernel)
  have h12 : Walk (Edge 2) 98 (Vis 0 [98,92]) 60 58 (Vis 60 [98,92]) := takeChild (w:=1) (a:=5) (last:=9) (by decide) (by decide) h11 case_1_0
  have h13 : Walk (Edge 2) 98 (Vis 0 [98,92]) 61 68 (Vis 60 [68,98,92]) := takeSub (y:=68) h12 (by decide +kernel)
  have h14 : Walk (Edge 2) 98 (Vis 0 [98,92]) 70 69 (Vis 70 [98,92]) := takeChild (w:=1) (a:=6) (last:=8) (by decide) (by decide) h13 case_1_1
  have h15 : Walk (Edge 2) 98 (Vis 0 [98,92]) 71 79 (Vis 70 [79,98,92]) := takeSub (y:=79) h14 (by decide +kernel)
  have h16 : Walk (Edge 2) 98 (Vis 0 [98,92]) 80 78 (Vis 80 [98,92]) := takeChild (w:=1) (a:=7) (last:=9) (by decide) (by decide) h15 case_1_0
  have h17 : Walk (Edge 2) 98 (Vis 0 [98,92]) 81 88 (Vis 80 [88,98,92]) := takeSub (y:=88) h16 (by decide +kernel)
  have h18 : Walk (Edge 2) 98 (Vis 0 [98,92]) 90 89 (Vis 90 [98,92]) := takeChild (w:=1) (a:=8) (last:=8) (by decide) (by decide) h17 case_1_1
  have h19 : Walk (Edge 2) 98 (Vis 0 [98,92]) 91 99 (Vis 90 [99,98,92]) := takeSub (y:=99) h18 (by decide +kernel)
  have h20 : Walk (Edge 2) 98 (Vis 0 [98,92]) 98 97 (Vis 100 []) := takeChild (w:=1) (a:=9) (last:=9) (by decide) (by decide) h19 case_1_30
  exact h20

theorem case_2_23 : Walk (Edge 2) 98 (Vis 0 [98,97,92]) 97 96 (Vis 100 []) := by
  have h0 : Walk (Edge 2) 98 (Vis 0 [98,97,92]) 0 98 (Vis 0 [98,97,92]) := .nil
  have h1 : Walk (Edge 2) 98 (Vis 0 [98,97,92]) 1 8 (Vis 0 [8,98,97,92]) := takeSub (y:=8) h0 (by decide +kernel)
  have h2 : Walk (Edge 2) 98 (Vis 0 [98,97,92]) 10 9 (Vis 10 [98,97,92]) := takeChild (w:=1) (a:=0) (last:=8) (by decide) (by decide) h1 case_1_1
  have h3 : Walk (Edge 2) 98 (Vis 0 [98,97,92]) 11 19 (Vis 10 [19,98,97,92]) := takeSub (y:=19) h2 (by decide +kernel)
  have h4 : Walk (Edge 2) 98 (Vis 0 [98,97,92]) 20 18 (Vis 20 [98,97,92]) := takeChild (w:=1) (a:=1) (last:=9) (by decide) (by decide) h3 case_1_0
  have h5 : Walk (Edge 2) 98 (Vis 0 [98,97,92]) 21 28 (Vis 20 [28,98,97,92]) := takeSub (y:=28) h4 (by decide +kernel)
  have h6 : Walk (Edge 2) 98 (Vis 0 [98,97,92]) 30 29 (Vis 30 [98,97,92]) := takeChild (w:=1) (a:=2) (last:=8) (by decide) (by decide) h5 case_1_1
  have h7 : Walk (Edge 2) 98 (Vis 0 [98,97,92]) 31 39 (Vis 30 [39,98,97,92]) := takeSub (y:=39) h6 (by decide +kernel)
  have h8 : Walk (Edge 2) 98 (Vis 0 [98,97,92]) 40 38 (Vis 40 [98,97,92]) := takeChild (w:=1) (a:=3) (last:=9) (by decide) (by decide) h7 case_1_0
  have h9 : Walk (Edge 2) 98 (Vis 0 [98,97,92]) 41 48 (Vis 40 [48,98,97,92]) := takeSub (y:=48) h8 (by decide +kernel)
  have h10 : Walk (Edge 2) 98 (Vis 0 [98,97,92]) 50 49 (Vis 50 [98,97,92]) := takeChild (w:=1) (a:=4) (last:=8) (by decide) (by decide) h9 case_1_1
  have h11 : Walk (Edge 2) 98 (Vis 0 [98,97,92]) 51 59 (Vis 50 [59,98,97,92]) := takeSub (y:=59) h10 (by decide +kernel)
  have h12 : Walk (Edge 2) 98 (Vis 0 [98,97,92]) 60 58 (Vis 60 [98,97,92]) := takeChild (w:=1) (a:=5) (last:=9) (by decide) (by decide) h11 case_1_0
  have h13 : Walk (Edge 2) 98 (Vis 0 [98,97,92]) 61 68 (Vis 60 [68,98,97,92]) := takeSub (y:=68) h12 (by decide +kernel)
  have h14 : Walk (Edge 2) 98 (Vis 0 [98,97,92]) 70 69 (Vis 70 [98,97,92]) := takeChild (w:=1) (a:=6) (last:=8) (by decide) (by decide) h13 case_1_1
  have h15 : Walk (Edge 2) 98 (Vis 0 [98,97,92]) 71 79 (Vis 70 [79,98,97,92]) := takeSub (y:=79) h14 (by decide +kernel)
  have h16 : Walk (Edge 2) 98 (Vis 0 [98,97,92]) 80 78 (Vis 80 [98,97,92]) := takeChild (w:=1) (a:=7) (last:=9) (by decide) (by decide) h15 case_1_0
  have h17 : Walk (Edge 2) 98 (Vis 0 [98,97,92]) 81 88 (Vis 80 [88,98,97,92]) := takeSub (y:=88) h16 (by decide +kernel)
  have h18 : Walk (Edge 2) 98 (Vis 0 [98,97,92]) 90 89 (Vis 90 [98,97,92]) := takeChild (w:=1) (a:=8) (last:=8) (by decide) (by decide) h17 case_1_1
  have h19 : Walk (Edge 2) 98 (Vis 0 [98,97,92]) 91 99 (Vis 90 [99,98,97,92]) := takeSub (y:=99) h18 (by decide +kernel)
  have h20 : Walk (Edge 2) 98 (Vis 0 [98,97,92]) 97 96 (Vis 100 []) := takeChild (w:=1) (a:=9) (last:=9) (by decide) (by decide) h19 case_1_31
  exact h20

theorem case_2_24 : Walk (Edge 2) 98 (Vis 0 [98,97,96,92]) 96 95 (Vis 100 []) := by
  have h0 : Walk (Edge 2) 98 (Vis 0 [98,97,96,92]) 0 98 (Vis 0 [98,97,96,92]) := .nil
  have h1 : Walk (Edge 2) 98 (Vis 0 [98,97,96,92]) 1 8 (Vis 0 [8,98,97,96,92]) := takeSub (y:=8) h0 (by decide +kernel)
  have h2 : Walk (Edge 2) 98 (Vis 0 [98,97,96,92]) 10 9 (Vis 10 [98,97,96,92]) := takeChild (w:=1) (a:=0) (last:=8) (by decide) (by decide) h1 case_1_1
  have h3 : Walk (Edge 2) 98 (Vis 0 [98,97,96,92]) 11 19 (Vis 10 [19,98,97,96,92]) := takeSub (y:=19) h2 (by decide +kernel)
  have h4 : Walk (Edge 2) 98 (Vis 0 [98,97,96,92]) 20 18 (Vis 20 [98,97,96,92]) := takeChild (w:=1) (a:=1) (last:=9) (by decide) (by decide) h3 case_1_0
  have h5 : Walk (Edge 2) 98 (Vis 0 [98,97,96,92]) 21 28 (Vis 20 [28,98,97,96,92]) := takeSub (y:=28) h4 (by decide +kernel)
  have h6 : Walk (Edge 2) 98 (Vis 0 [98,97,96,92]) 30 29 (Vis 30 [98,97,96,92]) := takeChild (w:=1) (a:=2) (last:=8) (by decide) (by decide) h5 case_1_1
  have h7 : Walk (Edge 2) 98 (Vis 0 [98,97,96,92]) 31 39 (Vis 30 [39,98,97,96,92]) := takeSub (y:=39) h6 (by decide +kernel)
  have h8 : Walk (Edge 2) 98 (Vis 0 [98,97,96,92]) 40 38 (Vis 40 [98,97,96,92]) := takeChild (w:=1) (a:=3) (last:=9) (by decide) (by decide) h7 case_1_0
  have h9 : Walk (Edge 2) 98 (Vis 0 [98,97,96,92]) 41 48 (Vis 40 [48,98,97,96,92]) := takeSub (y:=48) h8 (by decide +kernel)
  have h10 : Walk (Edge 2) 98 (Vis 0 [98,97,96,92]) 50 49 (Vis 50 [98,97,96,92]) := takeChild (w:=1) (a:=4) (last:=8) (by decide) (by decide) h9 case_1_1
  have h11 : Walk (Edge 2) 98 (Vis 0 [98,97,96,92]) 51 59 (Vis 50 [59,98,97,96,92]) := takeSub (y:=59) h10 (by decide +kernel)
  have h12 : Walk (Edge 2) 98 (Vis 0 [98,97,96,92]) 60 58 (Vis 60 [98,97,96,92]) := takeChild (w:=1) (a:=5) (last:=9) (by decide) (by decide) h11 case_1_0
  have h13 : Walk (Edge 2) 98 (Vis 0 [98,97,96,92]) 61 68 (Vis 60 [68,98,97,96,92]) := takeSub (y:=68) h12 (by decide +kernel)
  have h14 : Walk (Edge 2) 98 (Vis 0 [98,97,96,92]) 70 69 (Vis 70 [98,97,96,92]) := takeChild (w:=1) (a:=6) (last:=8) (by decide) (by decide) h13 case_1_1
  have h15 : Walk (Edge 2) 98 (Vis 0 [98,97,96,92]) 71 79 (Vis 70 [79,98,97,96,92]) := takeSub (y:=79) h14 (by decide +kernel)
  have h16 : Walk (Edge 2) 98 (Vis 0 [98,97,96,92]) 80 78 (Vis 80 [98,97,96,92]) := takeChild (w:=1) (a:=7) (last:=9) (by decide) (by decide) h15 case_1_0
  have h17 : Walk (Edge 2) 98 (Vis 0 [98,97,96,92]) 81 88 (Vis 80 [88,98,97,96,92]) := takeSub (y:=88) h16 (by decide +kernel)
  have h18 : Walk (Edge 2) 98 (Vis 0 [98,97,96,92]) 90 89 (Vis 90 [98,97,96,92]) := takeChild (w:=1) (a:=8) (last:=8) (by decide) (by decide) h17 case_1_1
  have h19 : Walk (Edge 2) 98 (Vis 0 [98,97,96,92]) 91 99 (Vis 90 [99,98,97,96,92]) := takeSub (y:=99) h18 (by decide +kernel)
  have h20 : Walk (Edge 2) 98 (Vis 0 [98,97,96,92]) 96 95 (Vis 100 []) := takeChild (w:=1) (a:=9) (last:=9) (by decide) (by decide) h19 case_1_32
  exact h20

theorem case_2_25 : Walk (Edge 2) 98 (Vis 0 [98,97,96,95,92]) 95 94 (Vis 100 []) := by
  have h0 : Walk (Edge 2) 98 (Vis 0 [98,97,96,95,92]) 0 98 (Vis 0 [98,97,96,95,92]) := .nil
  have h1 : Walk (Edge 2) 98 (Vis 0 [98,97,96,95,92]) 1 8 (Vis 0 [8,98,97,96,95,92]) := takeSub (y:=8) h0 (by decide +kernel)
  have h2 : Walk (Edge 2) 98 (Vis 0 [98,97,96,95,92]) 10 9 (Vis 10 [98,97,96,95,92]) := takeChild (w:=1) (a:=0) (last:=8) (by decide) (by decide) h1 case_1_1
  have h3 : Walk (Edge 2) 98 (Vis 0 [98,97,96,95,92]) 11 19 (Vis 10 [19,98,97,96,95,92]) := takeSub (y:=19) h2 (by decide +kernel)
  have h4 : Walk (Edge 2) 98 (Vis 0 [98,97,96,95,92]) 20 18 (Vis 20 [98,97,96,95,92]) := takeChild (w:=1) (a:=1) (last:=9) (by decide) (by decide) h3 case_1_0
  have h5 : Walk (Edge 2) 98 (Vis 0 [98,97,96,95,92]) 21 28 (Vis 20 [28,98,97,96,95,92]) := takeSub (y:=28) h4 (by decide +kernel)
  have h6 : Walk (Edge 2) 98 (Vis 0 [98,97,96,95,92]) 30 29 (Vis 30 [98,97,96,95,92]) := takeChild (w:=1) (a:=2) (last:=8) (by decide) (by decide) h5 case_1_1
  have h7 : Walk (Edge 2) 98 (Vis 0 [98,97,96,95,92]) 31 39 (Vis 30 [39,98,97,96,95,92]) := takeSub (y:=39) h6 (by decide +kernel)
  have h8 : Walk (Edge 2) 98 (Vis 0 [98,97,96,95,92]) 40 38 (Vis 40 [98,97,96,95,92]) := takeChild (w:=1) (a:=3) (last:=9) (by decide) (by decide) h7 case_1_0
  have h9 : Walk (Edge 2) 98 (Vis 0 [98,97,96,95,92]) 41 48 (Vis 40 [48,98,97,96,95,92]) := takeSub (y:=48) h8 (by decide +kernel)
  have h10 : Walk (Edge 2) 98 (Vis 0 [98,97,96,95,92]) 50 49 (Vis 50 [98,97,96,95,92]) := takeChild (w:=1) (a:=4) (last:=8) (by decide) (by decide) h9 case_1_1
  have h11 : Walk (Edge 2) 98 (Vis 0 [98,97,96,95,92]) 51 59 (Vis 50 [59,98,97,96,95,92]) := takeSub (y:=59) h10 (by decide +kernel)
  have h12 : Walk (Edge 2) 98 (Vis 0 [98,97,96,95,92]) 60 58 (Vis 60 [98,97,96,95,92]) := takeChild (w:=1) (a:=5) (last:=9) (by decide) (by decide) h11 case_1_0
  have h13 : Walk (Edge 2) 98 (Vis 0 [98,97,96,95,92]) 61 68 (Vis 60 [68,98,97,96,95,92]) := takeSub (y:=68) h12 (by decide +kernel)
  have h14 : Walk (Edge 2) 98 (Vis 0 [98,97,96,95,92]) 70 69 (Vis 70 [98,97,96,95,92]) := takeChild (w:=1) (a:=6) (last:=8) (by decide) (by decide) h13 case_1_1
  have h15 : Walk (Edge 2) 98 (Vis 0 [98,97,96,95,92]) 71 79 (Vis 70 [79,98,97,96,95,92]) := takeSub (y:=79) h14 (by decide +kernel)
  have h16 : Walk (Edge 2) 98 (Vis 0 [98,97,96,95,92]) 80 78 (Vis 80 [98,97,96,95,92]) := takeChild (w:=1) (a:=7) (last:=9) (by decide) (by decide) h15 case_1_0
  have h17 : Walk (Edge 2) 98 (Vis 0 [98,97,96,95,92]) 81 88 (Vis 80 [88,98,97,96,95,92]) := takeSub (y:=88) h16 (by decide +kernel)
  have h18 : Walk (Edge 2) 98 (Vis 0 [98,97,96,95,92]) 90 89 (Vis 90 [98,97,96,95,92]) := takeChild (w:=1) (a:=8) (last:=8) (by decide) (by decide) h17 case_1_1
  have h19 : Walk (Edge 2) 98 (Vis 0 [98,97,96,95,92]) 91 99 (Vis 90 [99,98,97,96,95,92]) := takeSub (y:=99) h18 (by decide +kernel)
  have h20 : Walk (Edge 2) 98 (Vis 0 [98,97,96,95,92]) 95 94 (Vis 100 []) := takeChild (w:=1) (a:=9) (last:=9) (by decide) (by decide) h19 case_1_33
  exact h20

theorem case_2_26 : Walk (Edge 2) 98 (Vis 0 [98,97,96,95,94,92]) 94 93 (Vis 100 []) := by
  have h0 : Walk (Edge 2) 98 (Vis 0 [98,97,96,95,94,92]) 0 98 (Vis 0 [98,97,96,95,94,92]) := .nil
  have h1 : Walk (Edge 2) 98 (Vis 0 [98,97,96,95,94,92]) 1 8 (Vis 0 [8,98,97,96,95,94,92]) := takeSub (y:=8) h0 (by decide +kernel)
  have h2 : Walk (Edge 2) 98 (Vis 0 [98,97,96,95,94,92]) 10 9 (Vis 10 [98,97,96,95,94,92]) := takeChild (w:=1) (a:=0) (last:=8) (by decide) (by decide) h1 case_1_1
  have h3 : Walk (Edge 2) 98 (Vis 0 [98,97,96,95,94,92]) 11 19 (Vis 10 [19,98,97,96,95,94,92]) := takeSub (y:=19) h2 (by decide +kernel)
  have h4 : Walk (Edge 2) 98 (Vis 0 [98,97,96,95,94,92]) 20 18 (Vis 20 [98,97,96,95,94,92]) := takeChild (w:=1) (a:=1) (last:=9) (by decide) (by decide) h3 case_1_0
  have h5 : Walk (Edge 2) 98 (Vis 0 [98,97,96,95,94,92]) 21 28 (Vis 20 [28,98,97,96,95,94,92]) := takeSub (y:=28) h4 (by decide +kernel)
  have h6 : Walk (Edge 2) 98 (Vis 0 [98,97,96,95,94,92]) 30 29 (Vis 30 [98,97,96,95,94,92]) := takeChild (w:=1) (a:=2) (last:=8) (by decide) (by decide) h5 case_1_1
  have h7 : Walk (Edge 2) 98 (Vis 0 [98,97,96,95,94,92]) 31 39 (Vis 30 [39,98,97,96,95,94,92]) := takeSub (y:=39) h6 (by decide +kernel)
  have h8 : Walk (Edge 2) 98 (Vis 0 [98,97,96,95,94,92]) 40 38 (Vis 40 [98,97,96,95,94,92]) := takeChild (w:=1) (a:=3) (last:=9) (by decide) (by decide) h7 case_1_0
  have h9 : Walk (Edge 2) 98 (Vis 0 [98,97,96,95,94,92]) 41 48 (Vis 40 [48,98,97,96,95,94,92]) := takeSub (y:=48) h8 (by decide +kernel)
  have h10 : Walk (Edge 2) 98 (Vis 0 [98,97,96,95,94,92]) 50 49 (Vis 50 [98,97,96,95,94,92]) := takeChild (w:=1) (a:=4) (last:=8) (by decide) (by decide) h9 case_1_1
  have h11 : Walk (Edge 2) 98 (Vis 0 [98,97,96,95,94,92]) 51 59 (Vis 50 [59,98,97,96,95,94,92]) := takeSub (y:=59) h10 (by decide +kernel)
  have h12 : Walk (Edge 2) 98 (Vis 0 [98,97,96,95,94,92]) 60 58 (Vis 60 [98,97,96,95,94,92]) := takeChild (w:=1) (a:=5) (last:=9) (by decide) (by decide) h11 case_1_0
  have h13 : Walk (Edge 2) 98 (Vis 0 [98,97,96,95,94,92]) 61 68 (Vis 60 [68,98,97,96,95,94,92]) := takeSub (y:=68) h12 (by decide +kernel)
  have h14 : Walk (Edge 2) 98 (Vis 0 [98,97,96,95,94,92]) 70 69 (Vis 70 [98,97,96,95,94,92]) := takeChild (w:=1) (a:=6) (last:=8) (by decide) (by decide) h13 case_1_1
  have h15 : Walk (Edge 2) 98 (Vis 0 [98,97,96,95,94,92]) 71 79 (Vis 70 [79,98,97,96,95,94,92]) := takeSub (y:=79) h14 (by decide +kernel)
  have h16 : Walk (Edge 2) 98 (Vis 0 [98,97,96,95,94,92]) 80 78 (Vis 80 [98,97,96,95,94,92]) := takeChild (w:=1) (a:=7) (last:=9) (by decide) (by decide) h15 case_1_0
  have h17 : Walk (Edge 2) 98 (Vis 0 [98,97,96,95,94,92]) 81 88 (Vis 80 [88,98,97,96,95,94,92]) := takeSub (y:=88) h16 (by decide +kernel)
  have h18 : Walk (Edge 2) 98 (Vis 0 [98,97,96,95,94,92]) 90 89 (Vis 90 [98,97,96,95,94,92]) := takeChild (w:=1) (a:=8) (last:=8) (by decide) (by decide) h17 case_1_1
  have h19 : Walk (Edge 2) 98 (Vis 0 [98,97,96,95,94,92]) 91 99 (Vis 90 [99,98,97,96,95,94,92]) := takeSub (y:=99) h18 (by decide +kernel)
  have h20 : Walk (Edge 2) 98 (Vis 0 [98,97,96,95,94,92]) 94 93 (Vis 100 []) := takeChild (w:=1) (a:=9) (last:=9) (by decide) (by decide) h19 case_1_34
  exact h20

end FixedPoint

-- Certified suffix walks of width 3

namespace FixedPoint
theorem case_3_0 : Walk (Edge 3) 997 (Vis 0 [997]) 999 996 (Vis 1000 []) := by
  have h0 : Walk (Edge 3) 997 (Vis 0 [997]) 0 997 (Vis 0 [997]) := .nil
  have h1 : Walk (Edge 3) 997 (Vis 0 [997]) 1 97 (Vis 0 [97,997]) := takeSub (y:=97) h0 (by decide +kernel)
  have h2 : Walk (Edge 3) 997 (Vis 0 [997]) 100 98 (Vis 100 [997]) := takeChild (w:=2) (a:=0) (last:=97) (by decide) (by decide) h1 case_2_1
  have h3 : Walk (Edge 3) 997 (Vis 0 [997]) 101 198 (Vis 100 [198,997]) := takeSub (y:=198) h2 (by decide +kernel)
  have h4 : Walk (Edge 3) 997 (Vis 0 [997]) 200 197 (Vis 200 [997]) := takeChild (w:=2) (a:=1) (last:=98) (by decide) (by decide) h3 case_2_0
  have h5 : Walk (Edge 3) 997 (Vis 0 [997]) 201 297 (Vis 200 [297,997]) := takeSub (y:=297) h4 (by decide +kernel)
  have h6 : Walk (Edge 3) 997 (Vis 0 [997]) 300 298 (Vis 300 [997]) := takeChild (w:=2) (a:=2) (last:=97) (by decide) (by decide) h5 case_2_1
  have h7 : Walk (Edge 3) 997 (Vis 0 [997]) 301 398 (Vis 300 [398,997]) := takeSub (y:=398) h6 (by decide +kernel)
  have h8 : Walk (Edge 3) 997 (Vis 0 [997]) 400 397 (Vis 400 [997]) := takeChild (w:=2) (a:=3) (last:=98) (by decide) (by decide) h7 case_2_0
  have h9 : Walk (Edge 3) 997 (Vis 0 [997]) 401 497 (Vis 400 [497,997]) := takeSub (y:=497) h8 (by decide +kernel)
  have h10 : Walk (Edge 3) 997 (Vis 0 [997]) 500 498 (Vis 500 [997]) := takeChild (w:=2) (a:=4) (last:=97) (by decide) (by decide) h9 case_2_1
  have h11 : Walk (Edge 3) 997 (Vis 0 [997]) 501 598 (Vis 500 [598,997]) := takeSub (y:=598) h10 (by decide +kernel)
  have h12 : Walk (Edge 3) 997 (Vis 0 [997]) 600 597 (Vis 600 [997]) := takeChild (w:=2) (a:=5) (last:=98) (by decide) (by decide) h11 case_2_0
  have h13 : Walk (Edge 3) 997 (Vis 0 [997]) 601 697 (Vis 600 [697,997]) := takeSub (y:=697) h12 (by decide +kernel)
  have h14 : Walk (Edge 3) 997 (Vis 0 [997]) 700 698 (Vis 700 [997]) := takeChild (w:=2) (a:=6) (last:=97) (by decide) (by decide) h13 case_2_1
  have h15 : Walk (Edge 3) 997 (Vis 0 [997]) 701 798 (Vis 700 [798,997]) := takeSub (y:=798) h14 (by decide +kernel)
  have h16 : Walk (Edge 3) 997 (Vis 0 [997]) 800 797 (Vis 800 [997]) := takeChild (w:=2) (a:=7) (last:=98) (by decide) (by decide) h15 case_2_0
  have h17 : Walk (Edge 3) 997 (Vis 0 [997]) 801 897 (Vis 800 [897,997]) := takeSub (y:=897) h16 (by decide +kernel)
  have h18 : Walk (Edge 3) 997 (Vis 0 [997]) 900 898 (Vis 900 [997]) := takeChild (w:=2) (a:=8) (last:=97) (by decide) (by decide) h17 case_2_1
  have h19 : Walk (Edge 3) 997 (Vis 0 [997]) 901 998 (Vis 900 [998,997]) := takeSub (y:=998) h18 (by decide +kernel)
  have h20 : Walk (Edge 3) 997 (Vis 0 [997]) 999 996 (Vis 1000 []) := takeChild (w:=2) (a:=9) (last:=98) (by decide) (by decide) h19 case_2_2
  exact h20

theorem case_3_1 : Walk (Edge 3) 996 (Vis 0 [996]) 999 997 (Vis 1000 []) := by
  have h0 : Walk (Edge 3) 996 (Vis 0 [996]) 0 996 (Vis 0 [996]) := .nil
  have h1 : Walk (Edge 3) 996 (Vis 0 [996]) 1 96 (Vis 0 [96,996]) := takeSub (y:=96) h0 (by decide +kernel)
  have h2 : Walk (Edge 3) 996 (Vis 0 [996]) 100 98 (Vis 100 [996]) := takeChild (w:=2) (a:=0) (last:=96) (by decide) (by decide) h1 case_2_3
  have h3 : Walk (Edge 3) 996 (Vis 0 [996]) 101 198 (Vis 100 [198,996]) := takeSub (y:=198) h2 (by decide +kernel)
  have h4 : Walk (Edge 3) 996 (Vis 0 [996]) 200 197 (Vis 200 [996]) := takeChild (w:=2) (a:=1) (last:=98) (by decide) (by decide) h3 case_2_0
  have h5 : Walk (Edge 3) 996 (Vis 0 [996]) 201 297 (Vis 200 [297,996]) := takeSub (y:=297) h4 (by decide +kernel)
  have h6 : Walk (Edge 3) 996 (Vis 0 [996]) 300 298 (Vis 300 [996]) := takeChild (w:=2) (a:=2) (last:=97) (by decide) (by decide) h5 case_2_1
  have h7 : Walk (Edge 3) 996 (Vis 0 [996]) 301 398 (Vis 300 [398,996]) := takeSub (y:=398) h6 (by decide +kernel)
  have h8 : Walk (Edge 3) 996 (Vis 0 [996]) 400 397 (Vis 400 [996]) := takeChild (w:=2) (a:=3) (last:=98) (by decide) (by decide) h7 case_2_0
  have h9 : Walk (Edge 3) 996 (Vis 0 [996]) 401 497 (Vis 400 [497,996]) := takeSub (y:=497) h8 (by decide +kernel)
  have h10 : Walk (Edge 3) 996 (Vis 0 [996]) 500 498 (Vis 500 [996]) := takeChild (w:=2) (a:=4) (last:=97) (by decide) (by decide) h9 case_2_1
  have h11 : Walk (Edge 3) 996 (Vis 0 [996]) 501 598 (Vis 500 [598,996]) := takeSub (y:=598) h10 (by decide +kernel)
  have h12 : Walk (Edge 3) 996 (Vis 0 [996]) 600 597 (Vis 600 [996]) := takeChild (w:=2) (a:=5) (last:=98) (by decide) (by decide) h11 case_2_0
  have h13 : Walk (Edge 3) 996 (Vis 0 [996]) 601 697 (Vis 600 [697,996]) := takeSub (y:=697) h12 (by decide +kernel)
  have h14 : Walk (Edge 3) 996 (Vis 0 [996]) 700 698 (Vis 700 [996]) := takeChild (w:=2) (a:=6) (last:=97) (by decide) (by decide) h13 case_2_1
  have h15 : Walk (Edge 3) 996 (Vis 0 [996]) 701 798 (Vis 700 [798,996]) := takeSub (y:=798) h14 (by decide +kernel)
  have h16 : Walk (Edge 3) 996 (Vis 0 [996]) 800 797 (Vis 800 [996]) := takeChild (w:=2) (a:=7) (last:=98) (by decide) (by decide) h15 case_2_0
  have h17 : Walk (Edge 3) 996 (Vis 0 [996]) 801 897 (Vis 800 [897,996]) := takeSub (y:=897) h16 (by decide +kernel)
  have h18 : Walk (Edge 3) 996 (Vis 0 [996]) 900 898 (Vis 900 [996]) := takeChild (w:=2) (a:=8) (last:=97) (by decide) (by decide) h17 case_2_1
  have h19 : Walk (Edge 3) 996 (Vis 0 [996]) 901 998 (Vis 900 [998,996]) := takeSub (y:=998) h18 (by decide +kernel)
  have h20 : Walk (Edge 3) 996 (Vis 0 [996]) 999 997 (Vis 1000 []) := takeChild (w:=2) (a:=9) (last:=98) (by decide) (by decide) h19 case_2_4
  exact h20

theorem case_3_2 : Walk (Edge 3) 997 (Vis 0 [997,996]) 998 995 (Vis 1000 []) := by
  have h0 : Walk (Edge 3) 997 (Vis 0 [997,996]) 0 997 (Vis 0 [997,996]) := .nil
  have h1 : Walk (Edge 3) 997 (Vis 0 [997,996]) 1 97 (Vis 0 [97,997,996]) := takeSub (y:=97) h0 (by decide +kernel)
  have h2 : Walk (Edge 3) 997 (Vis 0 [997,996]) 100 98 (Vis 100 [997,996]) := takeChild (w:=2) (a:=0) (last:=97) (by decide) (by decide) h1 case_2_1
  have h3 : Walk (Edge 3) 997 (Vis 0 [997,996]) 101 198 (Vis 100 [198,997,996]) := takeSub (y:=198) h2 (by decide +kernel)
  have h4 : Walk (Edge 3) 997 (Vis 0 [997,996]) 200 197 (Vis 200 [997,996]) := takeChild (w:=2) (a:=1) (last:=98) (by decide) (by decide) h3 case_2_0
  have h5 : Walk (Edge 3) 997 (Vis 0 [997,996]) 201 297 (Vis 200 [297,997,996]) := takeSub (y:=297) h4 (by decide +kernel)
  have h6 : Walk (Edge 3) 997 (Vis 0 [997,996]) 300 298 (Vis 300 [997,996]) := takeChild (w:=2) (a:=2) (last:=97) (by decide) (by decide) h5 case_2_1
  have h7 : Walk (Edge 3) 997 (Vis 0 [997,996]) 301 398 (Vis 300 [398,997,996]) := takeSub (y:=398) h6 (by decide +kernel)
  have h8 : Walk (Edge 3) 997 (Vis 0 [997,996]) 400 397 (Vis 400 [997,996]) := takeChild (w:=2) (a:=3) (last:=98) (by decide) (by decide) h7 case_2_0
  have h9 : Walk (Edge 3) 997 (Vis 0 [997,996]) 401 497 (Vis 400 [497,997,996]) := takeSub (y:=497) h8 (by decide +kernel)
  have h10 : Walk (Edge 3) 997 (Vis 0 [997,996]) 500 498 (Vis 500 [997,996]) := takeChild (w:=2) (a:=4) (last:=97) (by decide) (by decide) h9 case_2_1
  have h11 : Walk (Edge 3) 997 (Vis 0 [997,996]) 501 598 (Vis 500 [598,997,996]) := takeSub (y:=598) h10 (by decide +kernel)
  have h12 : Walk (Edge 3) 997 (Vis 0 [997,996]) 600 597 (Vis 600 [997,996]) := takeChild (w:=2) (a:=5) (last:=98) (by decide) (by decide) h11 case_2_0
  have h13 : Walk (Edge 3) 997 (Vis 0 [997,996]) 601 697 (Vis 600 [697,997,996]) := takeSub (y:=697) h12 (by decide +kernel)
  have h14 : Walk (Edge 3) 997 (Vis 0 [997,996]) 700 698 (Vis 700 [997,996]) := takeChild (w:=2) (a:=6) (last:=97) (by decide) (by decide) h13 case_2_1
  have h15 : Walk (Edge 3) 997 (Vis 0 [997,996]) 701 798 (Vis 700 [798,997,996]) := takeSub (y:=798) h14 (by decide +kernel)
  have h16 : Walk (Edge 3) 997 (Vis 0 [997,996]) 800 797 (Vis 800 [997,996]) := takeChild (w:=2) (a:=7) (last:=98) (by decide) (by decide) h15 case_2_0
  have h17 : Walk (Edge 3) 997 (Vis 0 [997,996]) 801 897 (Vis 800 [897,997,996]) := takeSub (y:=897) h16 (by decide +kernel)
  have h18 : Walk (Edge 3) 997 (Vis 0 [997,996]) 900 898 (Vis 900 [997,996]) := takeChild (w:=2) (a:=8) (last:=97) (by decide) (by decide) h17 case_2_1
  have h19 : Walk (Edge 3) 997 (Vis 0 [997,996]) 901 998 (Vis 900 [998,997,996]) := takeSub (y:=998) h18 (by decide +kernel)
  have h20 : Walk (Edge 3) 997 (Vis 0 [997,996]) 998 995 (Vis 1000 []) := takeChild (w:=2) (a:=9) (last:=98) (by decide) (by decide) h19 case_2_5
  exact h20

theorem case_3_3 : Walk (Edge 3) 995 (Vis 0 [995]) 999 997 (Vis 1000 []) := by
  have h0 : Walk (Edge 3) 995 (Vis 0 [995]) 0 995 (Vis 0 [995]) := .nil
  have h1 : Walk (Edge 3) 995 (Vis 0 [995]) 1 95 (Vis 0 [95,995]) := takeSub (y:=95) h0 (by decide +kernel)
  have h2 : Walk (Edge 3) 995 (Vis 0 [995]) 100 98 (Vis 100 [995]) := takeChild (w:=2) (a:=0) (last:=95) (by decide) (by decide) h1 case_2_6
  have h3 : Walk (Edge 3) 995 (Vis 0 [995]) 101 198 (Vis 100 [198,995]) := takeSub (y:=198) h2 (by decide +kernel)
  have h4 : Walk (Edge 3) 995 (Vis 0 [995]) 200 197 (Vis 200 [995]) := takeChild (w:=2) (a:=1) (last:=98) (by decide) (by decide) h3 case_2_0
  have h5 : Walk (Edge 3) 995 (Vis 0 [995]) 201 297 (Vis 200 [297,995]) := takeSub (y:=297) h4 (by decide +kernel)
  have h6 : Walk (Edge 3) 995 (Vis 0 [995]) 300 298 (Vis 300 [995]) := takeChild (w:=2) (a:=2) (last:=97) (by decide) (by decide) h5 case_2_1
  have h7 : Walk (Edge 3) 995 (Vis 0 [995]) 301 398 (Vis 300 [398,995]) := takeSub (y:=398) h6 (by decide +kernel)
  have h8 : Walk (Edge 3) 995 (Vis 0 [995]) 400 397 (Vis 400 [995]) := takeChild (w:=2) (a:=3) (last:=98) (by decide) (by decide) h7 case_2_0
  have h9 : Walk (Edge 3) 995 (Vis 0 [995]) 401 497 (Vis 400 [497,995]) := takeSub (y:=497) h8 (by decide +kernel)
  have h10 : Walk (Edge 3) 995 (Vis 0 [995]) 500 498 (Vis 500 [995]) := takeChild (w:=2) (a:=4) (last:=97) (by decide) (by decide) h9 case_2_1
  have h11 : Walk (Edge 3) 995 (Vis 0 [995]) 501 598 (Vis 500 [598,995]) := takeSub (y:=598) h10 (by decide +kernel)
  have h12 : Walk (Edge 3) 995 (Vis 0 [995]) 600 597 (Vis 600 [995]) := takeChild (w:=2) (a:=5) (last:=98) (by decide) (by decide) h11 case_2_0
  have h13 : Walk (Edge 3) 995 (Vis 0 [995]) 601 697 (Vis 600 [697,995]) := takeSub (y:=697) h12 (by decide +kernel)
  have h14 : Walk (Edge 3) 995 (Vis 0 [995]) 700 698 (Vis 700 [995]) := takeChild (w:=2) (a:=6) (last:=97) (by decide) (by decide) h13 case_2_1
  have h15 : Walk (Edge 3) 995 (Vis 0 [995]) 701 798 (Vis 700 [798,995]) := takeSub (y:=798) h14 (by decide +kernel)
  have h16 : Walk (Edge 3) 995 (Vis 0 [995]) 800 797 (Vis 800 [995]) := takeChild (w:=2) (a:=7) (last:=98) (by decide) (by decide) h15 case_2_0
  have h17 : Walk (Edge 3) 995 (Vis 0 [995]) 801 897 (Vis 800 [897,995]) := takeSub (y:=897) h16 (by decide +kernel)
  have h18 : Walk (Edge 3) 995 (Vis 0 [995]) 900 898 (Vis 900 [995]) := takeChild (w:=2) (a:=8) (last:=97) (by decide) (by decide) h17 case_2_1
  have h19 : Walk (Edge 3) 995 (Vis 0 [995]) 901 998 (Vis 900 [998,995]) := takeSub (y:=998) h18 (by decide +kernel)
  have h20 : Walk (Edge 3) 995 (Vis 0 [995]) 999 997 (Vis 1000 []) := takeChild (w:=2) (a:=9) (last:=98) (by decide) (by decide) h19 case_2_7
  exact h20

theorem case_3_4 : Walk (Edge 3) 997 (Vis 0 [997,995]) 998 996 (Vis 1000 []) := by
  have h0 : Walk (Edge 3) 997 (Vis 0 [997,995]) 0 997 (Vis 0 [997,995]) := .nil
  have h1 : Walk (Edge 3) 997 (Vis 0 [997,995]) 1 97 (Vis 0 [97,997,995]) := takeSub (y:=97) h0 (by decide +kernel)
  have h2 : Walk (Edge 3) 997 (Vis 0 [997,995]) 100 98 (Vis 100 [997,995]) := takeChild (w:=2) (a:=0) (last:=97) (by decide) (by decide) h1 case_2_1
  have h3 : Walk (Edge 3) 997 (Vis 0 [997,995]) 101 198 (Vis 100 [198,997,995]) := takeSub (y:=198) h2 (by decide +kernel)
  have h4 : Walk (Edge 3) 997 (Vis 0 [997,995]) 200 197 (Vis 200 [997,995]) := takeChild (w:=2) (a:=1) (last:=98) (by decide) (by decide) h3 case_2_0
  have h5 : Walk (Edge 3) 997 (Vis 0 [997,995]) 201 297 (Vis 200 [297,997,995]) := takeSub (y:=297) h4 (by decide +kernel)
  have h6 : Walk (Edge 3) 997 (Vis 0 [997,995]) 300 298 (Vis 300 [997,995]) := takeChild (w:=2) (a:=2) (last:=97) (by decide) (by decide) h5 case_2_1
  have h7 : Walk (Edge 3) 997 (Vis 0 [997,995]) 301 398 (Vis 300 [398,997,995]) := takeSub (y:=398) h6 (by decide +kernel)
  have h8 : Walk (Edge 3) 997 (Vis 0 [997,995]) 400 397 (Vis 400 [997,995]) := takeChild (w:=2) (a:=3) (last:=98) (by decide) (by decide) h7 case_2_0
  have h9 : Walk (Edge 3) 997 (Vis 0 [997,995]) 401 497 (Vis 400 [497,997,995]) := takeSub (y:=497) h8 (by decide +kernel)
  have h10 : Walk (Edge 3) 997 (Vis 0 [997,995]) 500 498 (Vis 500 [997,995]) := takeChild (w:=2) (a:=4) (last:=97) (by decide) (by decide) h9 case_2_1
  have h11 : Walk (Edge 3) 997 (Vis 0 [997,995]) 501 598 (Vis 500 [598,997,995]) := takeSub (y:=598) h10 (by decide +kernel)
  have h12 : Walk (Edge 3) 997 (Vis 0 [997,995]) 600 597 (Vis 600 [997,995]) := takeChild (w:=2) (a:=5) (last:=98) (by decide) (by decide) h11 case_2_0
  have h13 : Walk (Edge 3) 997 (Vis 0 [997,995]) 601 697 (Vis 600 [697,997,995]) := takeSub (y:=697) h12 (by decide +kernel)
  have h14 : Walk (Edge 3) 997 (Vis 0 [997,995]) 700 698 (Vis 700 [997,995]) := takeChild (w:=2) (a:=6) (last:=97) (by decide) (by decide) h13 case_2_1
  have h15 : Walk (Edge 3) 997 (Vis 0 [997,995]) 701 798 (Vis 700 [798,997,995]) := takeSub (y:=798) h14 (by decide +kernel)
  have h16 : Walk (Edge 3) 997 (Vis 0 [997,995]) 800 797 (Vis 800 [997,995]) := takeChild (w:=2) (a:=7) (last:=98) (by decide) (by decide) h15 case_2_0
  have h17 : Walk (Edge 3) 997 (Vis 0 [997,995]) 801 897 (Vis 800 [897,997,995]) := takeSub (y:=897) h16 (by decide +kernel)
  have h18 : Walk (Edge 3) 997 (Vis 0 [997,995]) 900 898 (Vis 900 [997,995]) := takeChild (w:=2) (a:=8) (last:=97) (by decide) (by decide) h17 case_2_1
  have h19 : Walk (Edge 3) 997 (Vis 0 [997,995]) 901 998 (Vis 900 [998,997,995]) := takeSub (y:=998) h18 (by decide +kernel)
  have h20 : Walk (Edge 3) 997 (Vis 0 [997,995]) 998 996 (Vis 1000 []) := takeChild (w:=2) (a:=9) (last:=98) (by decide) (by decide) h19 case_2_8
  exact h20

theorem case_3_5 : Walk (Edge 3) 997 (Vis 0 [997,996,995]) 997 994 (Vis 1000 []) := by
  have h0 : Walk (Edge 3) 997 (Vis 0 [997,996,995]) 0 997 (Vis 0 [997,996,995]) := .nil
  have h1 : Walk (Edge 3) 997 (Vis 0 [997,996,995]) 1 97 (Vis 0 [97,997,996,995]) := takeSub (y:=97) h0 (by decide +kernel)
  have h2 : Walk (Edge 3) 997 (Vis 0 [997,996,995]) 100 98 (Vis 100 [997,996,995]) := takeChild (w:=2) (a:=0) (last:=97) (by decide) (by decide) h1 case_2_1
  have h3 : Walk (Edge 3) 997 (Vis 0 [997,996,995]) 101 198 (Vis 100 [198,997,996,995]) := takeSub (y:=198) h2 (by decide +kernel)
  have h4 : Walk (Edge 3) 997 (Vis 0 [997,996,995]) 200 197 (Vis 200 [997,996,995]) := takeChild (w:=2) (a:=1) (last:=98) (by decide) (by decide) h3 case_2_0
  have h5 : Walk (Edge 3) 997 (Vis 0 [997,996,995]) 201 297 (Vis 200 [297,997,996,995]) := takeSub (y:=297) h4 (by decide +kernel)
  have h6 : Walk (Edge 3) 997 (Vis 0 [997,996,995]) 300 298 (Vis 300 [997,996,995]) := takeChild (w:=2) (a:=2) (last:=97) (by decide) (by decide) h5 case_2_1
  have h7 : Walk (Edge 3) 997 (Vis 0 [997,996,995]) 301 398 (Vis 300 [398,997,996,995]) := takeSub (y:=398) h6 (by decide +kernel)
  have h8 : Walk (Edge 3) 997 (Vis 0 [997,996,995]) 400 397 (Vis 400 [997,996,995]) := takeChild (w:=2) (a:=3) (last:=98) (by decide) (by decide) h7 case_2_0
  have h9 : Walk (Edge 3) 997 (Vis 0 [997,996,995]) 401 497 (Vis 400 [497,997,996,995]) := takeSub (y:=497) h8 (by decide +kernel)
  have h10 : Walk (Edge 3) 997 (Vis 0 [997,996,995]) 500 498 (Vis 500 [997,996,995]) := takeChild (w:=2) (a:=4) (last:=97) (by decide) (by decide) h9 case_2_1
  have h11 : Walk (Edge 3) 997 (Vis 0 [997,996,995]) 501 598 (Vis 500 [598,997,996,995]) := takeSub (y:=598) h10 (by decide +kernel)
  have h12 : Walk (Edge 3) 997 (Vis 0 [997,996,995]) 600 597 (Vis 600 [997,996,995]) := takeChild (w:=2) (a:=5) (last:=98) (by decide) (by decide) h11 case_2_0
  have h13 : Walk (Edge 3) 997 (Vis 0 [997,996,995]) 601 697 (Vis 600 [697,997,996,995]) := takeSub (y:=697) h12 (by decide +kernel)
  have h14 : Walk (Edge 3) 997 (Vis 0 [997,996,995]) 700 698 (Vis 700 [997,996,995]) := takeChild (w:=2) (a:=6) (last:=97) (by decide) (by decide) h13 case_2_1
  have h15 : Walk (Edge 3) 997 (Vis 0 [997,996,995]) 701 798 (Vis 700 [798,997,996,995]) := takeSub (y:=798) h14 (by decide +kernel)
  have h16 : Walk (Edge 3) 997 (Vis 0 [997,996,995]) 800 797 (Vis 800 [997,996,995]) := takeChild (w:=2) (a:=7) (last:=98) (by decide) (by decide) h15 case_2_0
  have h17 : Walk (Edge 3) 997 (Vis 0 [997,996,995]) 801 897 (Vis 800 [897,997,996,995]) := takeSub (y:=897) h16 (by decide +kernel)
  have h18 : Walk (Edge 3) 997 (Vis 0 [997,996,995]) 900 898 (Vis 900 [997,996,995]) := takeChild (w:=2) (a:=8) (last:=97) (by decide) (by decide) h17 case_2_1
  have h19 : Walk (Edge 3) 997 (Vis 0 [997,996,995]) 901 998 (Vis 900 [998,997,996,995]) := takeSub (y:=998) h18 (by decide +kernel)
  have h20 : Walk (Edge 3) 997 (Vis 0 [997,996,995]) 997 994 (Vis 1000 []) := takeChild (w:=2) (a:=9) (last:=98) (by decide) (by decide) h19 case_2_9
  exact h20

theorem case_3_6 : Walk (Edge 3) 994 (Vis 0 [994]) 999 997 (Vis 1000 []) := by
  have h0 : Walk (Edge 3) 994 (Vis 0 [994]) 0 994 (Vis 0 [994]) := .nil
  have h1 : Walk (Edge 3) 994 (Vis 0 [994]) 1 94 (Vis 0 [94,994]) := takeSub (y:=94) h0 (by decide +kernel)
  have h2 : Walk (Edge 3) 994 (Vis 0 [994]) 100 98 (Vis 100 [994]) := takeChild (w:=2) (a:=0) (last:=94) (by decide) (by decide) h1 case_2_10
  have h3 : Walk (Edge 3) 994 (Vis 0 [994]) 101 198 (Vis 100 [198,994]) := takeSub (y:=198) h2 (by decide +kernel)
  have h4 : Walk (Edge 3) 994 (Vis 0 [994]) 200 197 (Vis 200 [994]) := takeChild (w:=2) (a:=1) (last:=98) (by decide) (by decide) h3 case_2_0
  have h5 : Walk (Edge 3) 994 (Vis 0 [994]) 201 297 (Vis 200 [297,994]) := takeSub (y:=297) h4 (by decide +kernel)
  have h6 : Walk (Edge 3) 994 (Vis 0 [994]) 300 298 (Vis 300 [994]) := takeChild (w:=2) (a:=2) (last:=97) (by decide) (by decide) h5 case_2_1
  have h7 : Walk (Edge 3) 994 (Vis 0 [994]) 301 398 (Vis 300 [398,994]) := takeSub (y:=398) h6 (by decide +kernel)
  have h8 : Walk (Edge 3) 994 (Vis 0 [994]) 400 397 (Vis 400 [994]) := takeChild (w:=2) (a:=3) (last:=98) (by decide) (by decide) h7 case_2_0
  have h9 : Walk (Edge 3) 994 (Vis 0 [994]) 401 497 (Vis 400 [497,994]) := takeSub (y:=497) h8 (by decide +kernel)
  have h10 : Walk (Edge 3) 994 (Vis 0 [994]) 500 498 (Vis 500 [994]) := takeChild (w:=2) (a:=4) (last:=97) (by decide) (by decide) h9 case_2_1
  have h11 : Walk (Edge 3) 994 (Vis 0 [994]) 501 598 (Vis 500 [598,994]) := takeSub (y:=598) h10 (by decide +kernel)
  have h12 : Walk (Edge 3) 994 (Vis 0 [994]) 600 597 (Vis 600 [994]) := takeChild (w:=2) (a:=5) (last:=98) (by decide) (by decide) h11 case_2_0
  have h13 : Walk (Edge 3) 994 (Vis 0 [994]) 601 697 (Vis 600 [697,994]) := takeSub (y:=697) h12 (by decide +kernel)
  have h14 : Walk (Edge 3) 994 (Vis 0 [994]) 700 698 (Vis 700 [994]) := takeChild (w:=2) (a:=6) (last:=97) (by decide) (by decide) h13 case_2_1
  have h15 : Walk (Edge 3) 994 (Vis 0 [994]) 701 798 (Vis 700 [798,994]) := takeSub (y:=798) h14 (by decide +kernel)
  have h16 : Walk (Edge 3) 994 (Vis 0 [994]) 800 797 (Vis 800 [994]) := takeChild (w:=2) (a:=7) (last:=98) (by decide) (by decide) h15 case_2_0
  have h17 : Walk (Edge 3) 994 (Vis 0 [994]) 801 897 (Vis 800 [897,994]) := takeSub (y:=897) h16 (by decide +kernel)
  have h18 : Walk (Edge 3) 994 (Vis 0 [994]) 900 898 (Vis 900 [994]) := takeChild (w:=2) (a:=8) (last:=97) (by decide) (by decide) h17 case_2_1
  have h19 : Walk (Edge 3) 994 (Vis 0 [994]) 901 998 (Vis 900 [998,994]) := takeSub (y:=998) h18 (by decide +kernel)
  have h20 : Walk (Edge 3) 994 (Vis 0 [994]) 999 997 (Vis 1000 []) := takeChild (w:=2) (a:=9) (last:=98) (by decide) (by decide) h19 case_2_11
  exact h20

theorem case_3_7 : Walk (Edge 3) 997 (Vis 0 [997,994]) 998 996 (Vis 1000 []) := by
  have h0 : Walk (Edge 3) 997 (Vis 0 [997,994]) 0 997 (Vis 0 [997,994]) := .nil
  have h1 : Walk (Edge 3) 997 (Vis 0 [997,994]) 1 97 (Vis 0 [97,997,994]) := takeSub (y:=97) h0 (by decide +kernel)
  have h2 : Walk (Edge 3) 997 (Vis 0 [997,994]) 100 98 (Vis 100 [997,994]) := takeChild (w:=2) (a:=0) (last:=97) (by decide) (by decide) h1 case_2_1
  have h3 : Walk (Edge 3) 997 (Vis 0 [997,994]) 101 198 (Vis 100 [198,997,994]) := takeSub (y:=198) h2 (by decide +kernel)
  have h4 : Walk (Edge 3) 997 (Vis 0 [997,994]) 200 197 (Vis 200 [997,994]) := takeChild (w:=2) (a:=1) (last:=98) (by decide) (by decide) h3 case_2_0
  have h5 : Walk (Edge 3) 997 (Vis 0 [997,994]) 201 297 (Vis 200 [297,997,994]) := takeSub (y:=297) h4 (by decide +kernel)
  have h6 : Walk (Edge 3) 997 (Vis 0 [997,994]) 300 298 (Vis 300 [997,994]) := takeChild (w:=2) (a:=2) (last:=97) (by decide) (by decide) h5 case_2_1
  have h7 : Walk (Edge 3) 997 (Vis 0 [997,994]) 301 398 (Vis 300 [398,997,994]) := takeSub (y:=398) h6 (by decide +kernel)
  have h8 : Walk (Edge 3) 997 (Vis 0 [997,994]) 400 397 (Vis 400 [997,994]) := takeChild (w:=2) (a:=3) (last:=98) (by decide) (by decide) h7 case_2_0
  have h9 : Walk (Edge 3) 997 (Vis 0 [997,994]) 401 497 (Vis 400 [497,997,994]) := takeSub (y:=497) h8 (by decide +kernel)
  have h10 : Walk (Edge 3) 997 (Vis 0 [997,994]) 500 498 (Vis 500 [997,994]) := takeChild (w:=2) (a:=4) (last:=97) (by decide) (by decide) h9 case_2_1
  have h11 : Walk (Edge 3) 997 (Vis 0 [997,994]) 501 598 (Vis 500 [598,997,994]) := takeSub (y:=598) h10 (by decide +kernel)
  have h12 : Walk (Edge 3) 997 (Vis 0 [997,994]) 600 597 (Vis 600 [997,994]) := takeChild (w:=2) (a:=5) (last:=98) (by decide) (by decide) h11 case_2_0
  have h13 : Walk (Edge 3) 997 (Vis 0 [997,994]) 601 697 (Vis 600 [697,997,994]) := takeSub (y:=697) h12 (by decide +kernel)
  have h14 : Walk (Edge 3) 997 (Vis 0 [997,994]) 700 698 (Vis 700 [997,994]) := takeChild (w:=2) (a:=6) (last:=97) (by decide) (by decide) h13 case_2_1
  have h15 : Walk (Edge 3) 997 (Vis 0 [997,994]) 701 798 (Vis 700 [798,997,994]) := takeSub (y:=798) h14 (by decide +kernel)
  have h16 : Walk (Edge 3) 997 (Vis 0 [997,994]) 800 797 (Vis 800 [997,994]) := takeChild (w:=2) (a:=7) (last:=98) (by decide) (by decide) h15 case_2_0
  have h17 : Walk (Edge 3) 997 (Vis 0 [997,994]) 801 897 (Vis 800 [897,997,994]) := takeSub (y:=897) h16 (by decide +kernel)
  have h18 : Walk (Edge 3) 997 (Vis 0 [997,994]) 900 898 (Vis 900 [997,994]) := takeChild (w:=2) (a:=8) (last:=97) (by decide) (by decide) h17 case_2_1
  have h19 : Walk (Edge 3) 997 (Vis 0 [997,994]) 901 998 (Vis 900 [998,997,994]) := takeSub (y:=998) h18 (by decide +kernel)
  have h20 : Walk (Edge 3) 997 (Vis 0 [997,994]) 998 996 (Vis 1000 []) := takeChild (w:=2) (a:=9) (last:=98) (by decide) (by decide) h19 case_2_12
  exact h20

theorem case_3_8 : Walk (Edge 3) 997 (Vis 0 [997,996,994]) 997 995 (Vis 1000 []) := by
  have h0 : Walk (Edge 3) 997 (Vis 0 [997,996,994]) 0 997 (Vis 0 [997,996,994]) := .nil
  have h1 : Walk (Edge 3) 997 (Vis 0 [997,996,994]) 1 97 (Vis 0 [97,997,996,994]) := takeSub (y:=97) h0 (by decide +kernel)
  have h2 : Walk (Edge 3) 997 (Vis 0 [997,996,994]) 100 98 (Vis 100 [997,996,994]) := takeChild (w:=2) (a:=0) (last:=97) (by decide) (by decide) h1 case_2_1
  have h3 : Walk (Edge 3) 997 (Vis 0 [997,996,994]) 101 198 (Vis 100 [198,997,996,994]) := takeSub (y:=198) h2 (by decide +kernel)
  have h4 : Walk (Edge 3) 997 (Vis 0 [997,996,994]) 200 197 (Vis 200 [997,996,994]) := takeChild (w:=2) (a:=1) (last:=98) (by decide) (by decide) h3 case_2_0
  have h5 : Walk (Edge 3) 997 (Vis 0 [997,996,994]) 201 297 (Vis 200 [297,997,996,994]) := takeSub (y:=297) h4 (by decide +kernel)
  have h6 : Walk (Edge 3) 997 (Vis 0 [997,996,994]) 300 298 (Vis 300 [997,996,994]) := takeChild (w:=2) (a:=2) (last:=97) (by decide) (by decide) h5 case_2_1
  have h7 : Walk (Edge 3) 997 (Vis 0 [997,996,994]) 301 398 (Vis 300 [398,997,996,994]) := takeSub (y:=398) h6 (by decide +kernel)
  have h8 : Walk (Edge 3) 997 (Vis 0 [997,996,994]) 400 397 (Vis 400 [997,996,994]) := takeChild (w:=2) (a:=3) (last:=98) (by decide) (by decide) h7 case_2_0
  have h9 : Walk (Edge 3) 997 (Vis 0 [997,996,994]) 401 497 (Vis 400 [497,997,996,994]) := takeSub (y:=497) h8 (by decide +kernel)
  have h10 : Walk (Edge 3) 997 (Vis 0 [997,996,994]) 500 498 (Vis 500 [997,996,994]) := takeChild (w:=2) (a:=4) (last:=97) (by decide) (by decide) h9 case_2_1
  have h11 : Walk (Edge 3) 997 (Vis 0 [997,996,994]) 501 598 (Vis 500 [598,997,996,994]) := takeSub (y:=598) h10 (by decide +kernel)
  have h12 : Walk (Edge 3) 997 (Vis 0 [997,996,994]) 600 597 (Vis 600 [997,996,994]) := takeChild (w:=2) (a:=5) (last:=98) (by decide) (by decide) h11 case_2_0
  have h13 : Walk (Edge 3) 997 (Vis 0 [997,996,994]) 601 697 (Vis 600 [697,997,996,994]) := takeSub (y:=697) h12 (by decide +kernel)
  have h14 : Walk (Edge 3) 997 (Vis 0 [997,996,994]) 700 698 (Vis 700 [997,996,994]) := takeChild (w:=2) (a:=6) (last:=97) (by decide) (by decide) h13 case_2_1
  have h15 : Walk (Edge 3) 997 (Vis 0 [997,996,994]) 701 798 (Vis 700 [798,997,996,994]) := takeSub (y:=798) h14 (by decide +kernel)
  have h16 : Walk (Edge 3) 997 (Vis 0 [997,996,994]) 800 797 (Vis 800 [997,996,994]) := takeChild (w:=2) (a:=7) (last:=98) (by decide) (by decide) h15 case_2_0
  have h17 : Walk (Edge 3) 997 (Vis 0 [997,996,994]) 801 897 (Vis 800 [897,997,996,994]) := takeSub (y:=897) h16 (by decide +kernel)
  have h18 : Walk (Edge 3) 997 (Vis 0 [997,996,994]) 900 898 (Vis 900 [997,996,994]) := takeChild (w:=2) (a:=8) (last:=97) (by decide) (by decide) h17 case_2_1
  have h19 : Walk (Edge 3) 997 (Vis 0 [997,996,994]) 901 998 (Vis 900 [998,997,996,994]) := takeSub (y:=998) h18 (by decide +kernel)
  have h20 : Walk (Edge 3) 997 (Vis 0 [997,996,994]) 997 995 (Vis 1000 []) := takeChild (w:=2) (a:=9) (last:=98) (by decide) (by decide) h19 case_2_13
  exact h20

theorem case_3_9 : Walk (Edge 3) 997 (Vis 0 [997,996,995,994]) 996 993 (Vis 1000 []) := by
  have h0 : Walk (Edge 3) 997 (Vis 0 [997,996,995,994]) 0 997 (Vis 0 [997,996,995,994]) := .nil
  have h1 : Walk (Edge 3) 997 (Vis 0 [997,996,995,994]) 1 97 (Vis 0 [97,997,996,995,994]) := takeSub (y:=97) h0 (by decide +kernel)
  have h2 : Walk (Edge 3) 997 (Vis 0 [997,996,995,994]) 100 98 (Vis 100 [997,996,995,994]) := takeChild (w:=2) (a:=0) (last:=97) (by decide) (by decide) h1 case_2_1
  have h3 : Walk (Edge 3) 997 (Vis 0 [997,996,995,994]) 101 198 (Vis 100 [198,997,996,995,994]) := takeSub (y:=198) h2 (by decide +kernel)
  have h4 : Walk (Edge 3) 997 (Vis 0 [997,996,995,994]) 200 197 (Vis 200 [997,996,995,994]) := takeChild (w:=2) (a:=1) (last:=98) (by decide) (by decide) h3 case_2_0
  have h5 : Walk (Edge 3) 997 (Vis 0 [997,996,995,994]) 201 297 (Vis 200 [297,997,996,995,994]) := takeSub (y:=297) h4 (by decide +kernel)
  have h6 : Walk (Edge 3) 997 (Vis 0 [997,996,995,994]) 300 298 (Vis 300 [997,996,995,994]) := takeChild (w:=2) (a:=2) (last:=97) (by decide) (by decide) h5 case_2_1
  have h7 : Walk (Edge 3) 997 (Vis 0 [997,996,995,994]) 301 398 (Vis 300 [398,997,996,995,994]) := takeSub (y:=398) h6 (by decide +kernel)
  have h8 : Walk (Edge 3) 997 (Vis 0 [997,996,995,994]) 400 397 (Vis 400 [997,996,995,994]) := takeChild (w:=2) (a:=3) (last:=98) (by decide) (by decide) h7 case_2_0
  have h9 : Walk (Edge 3) 997 (Vis 0 [997,996,995,994]) 401 497 (Vis 400 [497,997,996,995,994]) := takeSub (y:=497) h8 (by decide +kernel)
  have h10 : Walk (Edge 3) 997 (Vis 0 [997,996,995,994]) 500 498 (Vis 500 [997,996,995,994]) := takeChild (w:=2) (a:=4) (last:=97) (by decide) (by decide) h9 case_2_1
  have h11 : Walk (Edge 3) 997 (Vis 0 [997,996,995,994]) 501 598 (Vis 500 [598,997,996,995,994]) := takeSub (y:=598) h10 (by decide +kernel)
  have h12 : Walk (Edge 3) 997 (Vis 0 [997,996,995,994]) 600 597 (Vis 600 [997,996,995,994]) := takeChild (w:=2) (a:=5) (last:=98) (by decide) (by decide) h11 case_2_0
  have h13 : Walk (Edge 3) 997 (Vis 0 [997,996,995,994]) 601 697 (Vis 600 [697,997,996,995,994]) := takeSub (y:=697) h12 (by decide +kernel)
  have h14 : Walk (Edge 3) 997 (Vis 0 [997,996,995,994]) 700 698 (Vis 700 [997,996,995,994]) := takeChild (w:=2) (a:=6) (last:=97) (by decide) (by decide) h13 case_2_1
  have h15 : Walk (Edge 3) 997 (Vis 0 [997,996,995,994]) 701 798 (Vis 700 [798,997,996,995,994]) := takeSub (y:=798) h14 (by decide +kernel)
  have h16 : Walk (Edge 3) 997 (Vis 0 [997,996,995,994]) 800 797 (Vis 800 [997,996,995,994]) := takeChild (w:=2) (a:=7) (last:=98) (by decide) (by decide) h15 case_2_0
  have h17 : Walk (Edge 3) 997 (Vis 0 [997,996,995,994]) 801 897 (Vis 800 [897,997,996,995,994]) := takeSub (y:=897) h16 (by decide +kernel)
  have h18 : Walk (Edge 3) 997 (Vis 0 [997,996,995,994]) 900 898 (Vis 900 [997,996,995,994]) := takeChild (w:=2) (a:=8) (last:=97) (by decide) (by decide) h17 case_2_1
  have h19 : Walk (Edge 3) 997 (Vis 0 [997,996,995,994]) 901 998 (Vis 900 [998,997,996,995,994]) := takeSub (y:=998) h18 (by decide +kernel)
  have h20 : Walk (Edge 3) 997 (Vis 0 [997,996,995,994]) 996 993 (Vis 1000 []) := takeChild (w:=2) (a:=9) (last:=98) (by decide) (by decide) h19 case_2_14
  exact h20

theorem case_3_10 : Walk (Edge 3) 993 (Vis 0 [993]) 999 997 (Vis 1000 []) := by
  have h0 : Walk (Edge 3) 993 (Vis 0 [993]) 0 993 (Vis 0 [993]) := .nil
  have h1 : Walk (Edge 3) 993 (Vis 0 [993]) 1 93 (Vis 0 [93,993]) := takeSub (y:=93) h0 (by decide +kernel)
  have h2 : Walk (Edge 3) 993 (Vis 0 [993]) 100 98 (Vis 100 [993]) := takeChild (w:=2) (a:=0) (last:=93) (by decide) (by decide) h1 case_2_15
  have h3 : Walk (Edge 3) 993 (Vis 0 [993]) 101 198 (Vis 100 [198,993]) := takeSub (y:=198) h2 (by decide +kernel)
  have h4 : Walk (Edge 3) 993 (Vis 0 [993]) 200 197 (Vis 200 [993]) := takeChild (w:=2) (a:=1) (last:=98) (by decide) (by decide) h3 case_2_0
  have h5 : Walk (Edge 3) 993 (Vis 0 [993]) 201 297 (Vis 200 [297,993]) := takeSub (y:=297) h4 (by decide +kernel)
  have h6 : Walk (Edge 3) 993 (Vis 0 [993]) 300 298 (Vis 300 [993]) := takeChild (w:=2) (a:=2) (last:=97) (by decide) (by decide) h5 case_2_1
  have h7 : Walk (Edge 3) 993 (Vis 0 [993]) 301 398 (Vis 300 [398,993]) := takeSub (y:=398) h6 (by decide +kernel)
  have h8 : Walk (Edge 3) 993 (Vis 0 [993]) 400 397 (Vis 400 [993]) := takeChild (w:=2) (a:=3) (last:=98) (by decide) (by decide) h7 case_2_0
  have h9 : Walk (Edge 3) 993 (Vis 0 [993]) 401 497 (Vis 400 [497,993]) := takeSub (y:=497) h8 (by decide +kernel)
  have h10 : Walk (Edge 3) 993 (Vis 0 [993]) 500 498 (Vis 500 [993]) := takeChild (w:=2) (a:=4) (last:=97) (by decide) (by decide) h9 case_2_1
  have h11 : Walk (Edge 3) 993 (Vis 0 [993]) 501 598 (Vis 500 [598,993]) := takeSub (y:=598) h10 (by decide +kernel)
  have h12 : Walk (Edge 3) 993 (Vis 0 [993]) 600 597 (Vis 600 [993]) := takeChild (w:=2) (a:=5) (last:=98) (by decide) (by decide) h11 case_2_0
  have h13 : Walk (Edge 3) 993 (Vis 0 [993]) 601 697 (Vis 600 [697,993]) := takeSub (y:=697) h12 (by decide +kernel)
  have h14 : Walk (Edge 3) 993 (Vis 0 [993]) 700 698 (Vis 700 [993]) := takeChild (w:=2) (a:=6) (last:=97) (by decide) (by decide) h13 case_2_1
  have h15 : Walk (Edge 3) 993 (Vis 0 [993]) 701 798 (Vis 700 [798,993]) := takeSub (y:=798) h14 (by decide +kernel)
  have h16 : Walk (Edge 3) 993 (Vis 0 [993]) 800 797 (Vis 800 [993]) := takeChild (w:=2) (a:=7) (last:=98) (by decide) (by decide) h15 case_2_0
  have h17 : Walk (Edge 3) 993 (Vis 0 [993]) 801 897 (Vis 800 [897,993]) := takeSub (y:=897) h16 (by decide +kernel)
  have h18 : Walk (Edge 3) 993 (Vis 0 [993]) 900 898 (Vis 900 [993]) := takeChild (w:=2) (a:=8) (last:=97) (by decide) (by decide) h17 case_2_1
  have h19 : Walk (Edge 3) 993 (Vis 0 [993]) 901 998 (Vis 900 [998,993]) := takeSub (y:=998) h18 (by decide +kernel)
  have h20 : Walk (Edge 3) 993 (Vis 0 [993]) 999 997 (Vis 1000 []) := takeChild (w:=2) (a:=9) (last:=98) (by decide) (by decide) h19 case_2_16
  exact h20

theorem case_3_11 : Walk (Edge 3) 997 (Vis 0 [997,993]) 998 996 (Vis 1000 []) := by
  have h0 : Walk (Edge 3) 997 (Vis 0 [997,993]) 0 997 (Vis 0 [997,993]) := .nil
  have h1 : Walk (Edge 3) 997 (Vis 0 [997,993]) 1 97 (Vis 0 [97,997,993]) := takeSub (y:=97) h0 (by decide +kernel)
  have h2 : Walk (Edge 3) 997 (Vis 0 [997,993]) 100 98 (Vis 100 [997,993]) := takeChild (w:=2) (a:=0) (last:=97) (by decide) (by decide) h1 case_2_1
  have h3 : Walk (Edge 3) 997 (Vis 0 [997,993]) 101 198 (Vis 100 [198,997,993]) := takeSub (y:=198) h2 (by decide +kernel)
  have h4 : Walk (Edge 3) 997 (Vis 0 [997,993]) 200 197 (Vis 200 [997,993]) := takeChild (w:=2) (a:=1) (last:=98) (by decide) (by decide) h3 case_2_0
  have h5 : Walk (Edge 3) 997 (Vis 0 [997,993]) 201 297 (Vis 200 [297,997,993]) := takeSub (y:=297) h4 (by decide +kernel)
  have h6 : Walk (Edge 3) 997 (Vis 0 [997,993]) 300 298 (Vis 300 [997,993]) := takeChild (w:=2) (a:=2) (last:=97) (by decide) (by decide) h5 case_2_1
  have h7 : Walk (Edge 3) 997 (Vis 0 [997,993]) 301 398 (Vis 300 [398,997,993]) := takeSub (y:=398) h6 (by decide +kernel)
  have h8 : Walk (Edge 3) 997 (Vis 0 [997,993]) 400 397 (Vis 400 [997,993]) := takeChild (w:=2) (a:=3) (last:=98) (by decide) (by decide) h7 case_2_0
  have h9 : Walk (Edge 3) 997 (Vis 0 [997,993]) 401 497 (Vis 400 [497,997,993]) := takeSub (y:=497) h8 (by decide +kernel)
  have h10 : Walk (Edge 3) 997 (Vis 0 [997,993]) 500 498 (Vis 500 [997,993]) := takeChild (w:=2) (a:=4) (last:=97) (by decide) (by decide) h9 case_2_1
  have h11 : Walk (Edge 3) 997 (Vis 0 [997,993]) 501 598 (Vis 500 [598,997,993]) := takeSub (y:=598) h10 (by decide +kernel)
  have h12 : Walk (Edge 3) 997 (Vis 0 [997,993]) 600 597 (Vis 600 [997,993]) := takeChild (w:=2) (a:=5) (last:=98) (by decide) (by decide) h11 case_2_0
  have h13 : Walk (Edge 3) 997 (Vis 0 [997,993]) 601 697 (Vis 600 [697,997,993]) := takeSub (y:=697) h12 (by decide +kernel)
  have h14 : Walk (Edge 3) 997 (Vis 0 [997,993]) 700 698 (Vis 700 [997,993]) := takeChild (w:=2) (a:=6) (last:=97) (by decide) (by decide) h13 case_2_1
  have h15 : Walk (Edge 3) 997 (Vis 0 [997,993]) 701 798 (Vis 700 [798,997,993]) := takeSub (y:=798) h14 (by decide +kernel)
  have h16 : Walk (Edge 3) 997 (Vis 0 [997,993]) 800 797 (Vis 800 [997,993]) := takeChild (w:=2) (a:=7) (last:=98) (by decide) (by decide) h15 case_2_0
  have h17 : Walk (Edge 3) 997 (Vis 0 [997,993]) 801 897 (Vis 800 [897,997,993]) := takeSub (y:=897) h16 (by decide +kernel)
  have h18 : Walk (Edge 3) 997 (Vis 0 [997,993]) 900 898 (Vis 900 [997,993]) := takeChild (w:=2) (a:=8) (last:=97) (by decide) (by decide) h17 case_2_1
  have h19 : Walk (Edge 3) 997 (Vis 0 [997,993]) 901 998 (Vis 900 [998,997,993]) := takeSub (y:=998) h18 (by decide +kernel)
  have h20 : Walk (Edge 3) 997 (Vis 0 [997,993]) 998 996 (Vis 1000 []) := takeChild (w:=2) (a:=9) (last:=98) (by decide) (by decide) h19 case_2_17
  exact h20

theorem case_3_12 : Walk (Edge 3) 997 (Vis 0 [997,996,993]) 997 995 (Vis 1000 []) := by
  have h0 : Walk (Edge 3) 997 (Vis 0 [997,996,993]) 0 997 (Vis 0 [997,996,993]) := .nil
  have h1 : Walk (Edge 3) 997 (Vis 0 [997,996,993]) 1 97 (Vis 0 [97,997,996,993]) := takeSub (y:=97) h0 (by decide +kernel)
  have h2 : Walk (Edge 3) 997 (Vis 0 [997,996,993]) 100 98 (Vis 100 [997,996,993]) := takeChild (w:=2) (a:=0) (last:=97) (by decide) (by decide) h1 case_2_1
  have h3 : Walk (Edge 3) 997 (Vis 0 [997,996,993]) 101 198 (Vis 100 [198,997,996,993]) := takeSub (y:=198) h2 (by decide +kernel)
  have h4 : Walk (Edge 3) 997 (Vis 0 [997,996,993]) 200 197 (Vis 200 [997,996,993]) := takeChild (w:=2) (a:=1) (last:=98) (by decide) (by decide) h3 case_2_0
  have h5 : Walk (Edge 3) 997 (Vis 0 [997,996,993]) 201 297 (Vis 200 [297,997,996,993]) := takeSub (y:=297) h4 (by decide +kernel)
  have h6 : Walk (Edge 3) 997 (Vis 0 [997,996,993]) 300 298 (Vis 300 [997,996,993]) := takeChild (w:=2) (a:=2) (last:=97) (by decide) (by decide) h5 case_2_1
  have h7 : Walk (Edge 3) 997 (Vis 0 [997,996,993]) 301 398 (Vis 300 [398,997,996,993]) := takeSub (y:=398) h6 (by decide +kernel)
  have h8 : Walk (Edge 3) 997 (Vis 0 [997,996,993]) 400 397 (Vis 400 [997,996,993]) := takeChild (w:=2) (a:=3) (last:=98) (by decide) (by decide) h7 case_2_0
  have h9 : Walk (Edge 3) 997 (Vis 0 [997,996,993]) 401 497 (Vis 400 [497,997,996,993]) := takeSub (y:=497) h8 (by decide +kernel)
  have h10 : Walk (Edge 3) 997 (Vis 0 [997,996,993]) 500 498 (Vis 500 [997,996,993]) := takeChild (w:=2) (a:=4) (last:=97) (by decide) (by decide) h9 case_2_1
  have h11 : Walk (Edge 3) 997 (Vis 0 [997,996,993]) 501 598 (Vis 500 [598,997,996,993]) := takeSub (y:=598) h10 (by decide +kernel)
  have h12 : Walk (Edge 3) 997 (Vis 0 [997,996,993]) 600 597 (Vis 600 [997,996,993]) := takeChild (w:=2) (a:=5) (last:=98) (by decide) (by decide) h11 case_2_0
  have h13 : Walk (Edge 3) 997 (Vis 0 [997,996,993]) 601 697 (Vis 600 [697,997,996,993]) := takeSub (y:=697) h12 (by decide +kernel)
  have h14 : Walk (Edge 3) 997 (Vis 0 [997,996,993]) 700 698 (Vis 700 [997,996,993]) := takeChild (w:=2) (a:=6) (last:=97) (by decide) (by decide) h13 case_2_1
  have h15 : Walk (Edge 3) 997 (Vis 0 [997,996,993]) 701 798 (Vis 700 [798,997,996,993]) := takeSub (y:=798) h14 (by decide +kernel)
  have h16 : Walk (Edge 3) 997 (Vis 0 [997,996,993]) 800 797 (Vis 800 [997,996,993]) := takeChild (w:=2) (a:=7) (last:=98) (by decide) (by decide) h15 case_2_0
  have h17 : Walk (Edge 3) 997 (Vis 0 [997,996,993]) 801 897 (Vis 800 [897,997,996,993]) := takeSub (y:=897) h16 (by decide +kernel)
  have h18 : Walk (Edge 3) 997 (Vis 0 [997,996,993]) 900 898 (Vis 900 [997,996,993]) := takeChild (w:=2) (a:=8) (last:=97) (by decide) (by decide) h17 case_2_1
  have h19 : Walk (Edge 3) 997 (Vis 0 [997,996,993]) 901 998 (Vis 900 [998,997,996,993]) := takeSub (y:=998) h18 (by decide +kernel)
  have h20 : Walk (Edge 3) 997 (Vis 0 [997,996,993]) 997 995 (Vis 1000 []) := takeChild (w:=2) (a:=9) (last:=98) (by decide) (by decide) h19 case_2_18
  exact h20

theorem case_3_13 : Walk (Edge 3) 997 (Vis 0 [997,996,995,993]) 996 994 (Vis 1000 []) := by
  have h0 : Walk (Edge 3) 997 (Vis 0 [997,996,995,993]) 0 997 (Vis 0 [997,996,995,993]) := .nil
  have h1 : Walk (Edge 3) 997 (Vis 0 [997,996,995,993]) 1 97 (Vis 0 [97,997,996,995,993]) := takeSub (y:=97) h0 (by decide +kernel)
  have h2 : Walk (Edge 3) 997 (Vis 0 [997,996,995,993]) 100 98 (Vis 100 [997,996,995,993]) := takeChild (w:=2) (a:=0) (last:=97) (by decide) (by decide) h1 case_2_1
  have h3 : Walk (Edge 3) 997 (Vis 0 [997,996,995,993]) 101 198 (Vis 100 [198,997,996,995,993]) := takeSub (y:=198) h2 (by decide +kernel)
  have h4 : Walk (Edge 3) 997 (Vis 0 [997,996,995,993]) 200 197 (Vis 200 [997,996,995,993]) := takeChild (w:=2) (a:=1) (last:=98) (by decide) (by decide) h3 case_2_0
  have h5 : Walk (Edge 3) 997 (Vis 0 [997,996,995,993]) 201 297 (Vis 200 [297,997,996,995,993]) := takeSub (y:=297) h4 (by decide +kernel)
  have h6 : Walk (Edge 3) 997 (Vis 0 [997,996,995,993]) 300 298 (Vis 300 [997,996,995,993]) := takeChild (w:=2) (a:=2) (last:=97) (by decide) (by decide) h5 case_2_1
  have h7 : Walk (Edge 3) 997 (Vis 0 [997,996,995,993]) 301 398 (Vis 300 [398,997,996,995,993]) := takeSub (y:=398) h6 (by decide +kernel)
  have h8 : Walk (Edge 3) 997 (Vis 0 [997,996,995,993]) 400 397 (Vis 400 [997,996,995,993]) := takeChild (w:=2) (a:=3) (last:=98) (by decide) (by decide) h7 case_2_0
  have h9 : Walk (Edge 3) 997 (Vis 0 [997,996,995,993]) 401 497 (Vis 400 [497,997,996,995,993]) := takeSub (y:=497) h8 (by decide +kernel)
  have h10 : Walk (Edge 3) 997 (Vis 0 [997,996,995,993]) 500 498 (Vis 500 [997,996,995,993]) := takeChild (w:=2) (a:=4) (last:=97) (by decide) (by decide) h9 case_2_1
  have h11 : Walk (Edge 3) 997 (Vis 0 [997,996,995,993]) 501 598 (Vis 500 [598,997,996,995,993]) := takeSub (y:=598) h10 (by decide +kernel)
  have h12 : Walk (Edge 3) 997 (Vis 0 [997,996,995,993]) 600 597 (Vis 600 [997,996,995,993]) := takeChild (w:=2) (a:=5) (last:=98) (by decide) (by decide) h11 case_2_0
  have h13 : Walk (Edge 3) 997 (Vis 0 [997,996,995,993]) 601 697 (Vis 600 [697,997,996,995,993]) := takeSub (y:=697) h12 (by decide +kernel)
  have h14 : Walk (Edge 3) 997 (Vis 0 [997,996,995,993]) 700 698 (Vis 700 [997,996,995,993]) := takeChild (w:=2) (a:=6) (last:=97) (by decide) (by decide) h13 case_2_1
  have h15 : Walk (Edge 3) 997 (Vis 0 [997,996,995,993]) 701 798 (Vis 700 [798,997,996,995,993]) := takeSub (y:=798) h14 (by decide +kernel)
  have h16 : Walk (Edge 3) 997 (Vis 0 [997,996,995,993]) 800 797 (Vis 800 [997,996,995,993]) := takeChild (w:=2) (a:=7) (last:=98) (by decide) (by decide) h15 case_2_0
  have h17 : Walk (Edge 3) 997 (Vis 0 [997,996,995,993]) 801 897 (Vis 800 [897,997,996,995,993]) := takeSub (y:=897) h16 (by decide +kernel)
  have h18 : Walk (Edge 3) 997 (Vis 0 [997,996,995,993]) 900 898 (Vis 900 [997,996,995,993]) := takeChild (w:=2) (a:=8) (last:=97) (by decide) (by decide) h17 case_2_1
  have h19 : Walk (Edge 3) 997 (Vis 0 [997,996,995,993]) 901 998 (Vis 900 [998,997,996,995,993]) := takeSub (y:=998) h18 (by decide +kernel)
  have h20 : Walk (Edge 3) 997 (Vis 0 [997,996,995,993]) 996 994 (Vis 1000 []) := takeChild (w:=2) (a:=9) (last:=98) (by decide) (by decide) h19 case_2_19
  exact h20

theorem case_3_14 : Walk (Edge 3) 997 (Vis 0 [997,996,995,994,993]) 995 992 (Vis 1000 []) := by
  have h0 : Walk (Edge 3) 997 (Vis 0 [997,996,995,994,993]) 0 997 (Vis 0 [997,996,995,994,993]) := .nil
  have h1 : Walk (Edge 3) 997 (Vis 0 [997,996,995,994,993]) 1 97 (Vis 0 [97,997,996,995,994,993]) := takeSub (y:=97) h0 (by decide +kernel)
  have h2 : Walk (Edge 3) 997 (Vis 0 [997,996,995,994,993]) 100 98 (Vis 100 [997,996,995,994,993]) := takeChild (w:=2) (a:=0) (last:=97) (by decide) (by decide) h1 case_2_1
  have h3 : Walk (Edge 3) 997 (Vis 0 [997,996,995,994,993]) 101 198 (Vis 100 [198,997,996,995,994,993]) := takeSub (y:=198) h2 (by decide +kernel)
  have h4 : Walk (Edge 3) 997 (Vis 0 [997,996,995,994,993]) 200 197 (Vis 200 [997,996,995,994,993]) := takeChild (w:=2) (a:=1) (last:=98) (by decide) (by decide) h3 case_2_0
  have h5 : Walk (Edge 3) 997 (Vis 0 [997,996,995,994,993]) 201 297 (Vis 200 [297,997,996,995,994,993]) := takeSub (y:=297) h4 (by decide +kernel)
  have h6 : Walk (Edge 3) 997 (Vis 0 [997,996,995,994,993]) 300 298 (Vis 300 [997,996,995,994,993]) := takeChild (w:=2) (a:=2) (last:=97) (by decide) (by decide) h5 case_2_1
  have h7 : Walk (Edge 3) 997 (Vis 0 [997,996,995,994,993]) 301 398 (Vis 300 [398,997,996,995,994,993]) := takeSub (y:=398) h6 (by decide +kernel)
  have h8 : Walk (Edge 3) 997 (Vis 0 [997,996,995,994,993]) 400 397 (Vis 400 [997,996,995,994,993]) := takeChild (w:=2) (a:=3) (last:=98) (by decide) (by decide) h7 case_2_0
  have h9 : Walk (Edge 3) 997 (Vis 0 [997,996,995,994,993]) 401 497 (Vis 400 [497,997,996,995,994,993]) := takeSub (y:=497) h8 (by decide +kernel)
  have h10 : Walk (Edge 3) 997 (Vis 0 [997,996,995,994,993]) 500 498 (Vis 500 [997,996,995,994,993]) := takeChild (w:=2) (a:=4) (last:=97) (by decide) (by decide) h9 case_2_1
  have h11 : Walk (Edge 3) 997 (Vis 0 [997,996,995,994,993]) 501 598 (Vis 500 [598,997,996,995,994,993]) := takeSub (y:=598) h10 (by decide +kernel)
  have h12 : Walk (Edge 3) 997 (Vis 0 [997,996,995,994,993]) 600 597 (Vis 600 [997,996,995,994,993]) := takeChild (w:=2) (a:=5) (last:=98) (by decide) (by decide) h11 case_2_0
  have h13 : Walk (Edge 3) 997 (Vis 0 [997,996,995,994,993]) 601 697 (Vis 600 [697,997,996,995,994,993]) := takeSub (y:=697) h12 (by decide +kernel)
  have h14 : Walk (Edge 3) 997 (Vis 0 [997,996,995,994,993]) 700 698 (Vis 700 [997,996,995,994,993]) := takeChild (w:=2) (a:=6) (last:=97) (by decide) (by decide) h13 case_2_1
  have h15 : Walk (Edge 3) 997 (Vis 0 [997,996,995,994,993]) 701 798 (Vis 700 [798,997,996,995,994,993]) := takeSub (y:=798) h14 (by decide +kernel)
  have h16 : Walk (Edge 3) 997 (Vis 0 [997,996,995,994,993]) 800 797 (Vis 800 [997,996,995,994,993]) := takeChild (w:=2) (a:=7) (last:=98) (by decide) (by decide) h15 case_2_0
  have h17 : Walk (Edge 3) 997 (Vis 0 [997,996,995,994,993]) 801 897 (Vis 800 [897,997,996,995,994,993]) := takeSub (y:=897) h16 (by decide +kernel)
  have h18 : Walk (Edge 3) 997 (Vis 0 [997,996,995,994,993]) 900 898 (Vis 900 [997,996,995,994,993]) := takeChild (w:=2) (a:=8) (last:=97) (by decide) (by decide) h17 case_2_1
  have h19 : Walk (Edge 3) 997 (Vis 0 [997,996,995,994,993]) 901 998 (Vis 900 [998,997,996,995,994,993]) := takeSub (y:=998) h18 (by decide +kernel)
  have h20 : Walk (Edge 3) 997 (Vis 0 [997,996,995,994,993]) 995 992 (Vis 1000 []) := takeChild (w:=2) (a:=9) (last:=98) (by decide) (by decide) h19 case_2_20
  exact h20

theorem case_3_15 : Walk (Edge 3) 992 (Vis 0 [992]) 999 997 (Vis 1000 []) := by
  have h0 : Walk (Edge 3) 992 (Vis 0 [992]) 0 992 (Vis 0 [992]) := .nil
  have h1 : Walk (Edge 3) 992 (Vis 0 [992]) 1 92 (Vis 0 [92,992]) := takeSub (y:=92) h0 (by decide +kernel)
  have h2 : Walk (Edge 3) 992 (Vis 0 [992]) 100 98 (Vis 100 [992]) := takeChild (w:=2) (a:=0) (last:=92) (by decide) (by decide) h1 case_2_21
  have h3 : Walk (Edge 3) 992 (Vis 0 [992]) 101 198 (Vis 100 [198,992]) := takeSub (y:=198) h2 (by decide +kernel)
  have h4 : Walk (Edge 3) 992 (Vis 0 [992]) 200 197 (Vis 200 [992]) := takeChild (w:=2) (a:=1) (last:=98) (by decide) (by decide) h3 case_2_0
  have h5 : Walk (Edge 3) 992 (Vis 0 [992]) 201 297 (Vis 200 [297,992]) := takeSub (y:=297) h4 (by decide +kernel)
  have h6 : Walk (Edge 3) 992 (Vis 0 [992]) 300 298 (Vis 300 [992]) := takeChild (w:=2) (a:=2) (last:=97) (by decide) (by decide) h5 case_2_1
  have h7 : Walk (Edge 3) 992 (Vis 0 [992]) 301 398 (Vis 300 [398,992]) := takeSub (y:=398) h6 (by decide +kernel)
  have h8 : Walk (Edge 3) 992 (Vis 0 [992]) 400 397 (Vis 400 [992]) := takeChild (w:=2) (a:=3) (last:=98) (by decide) (by decide) h7 case_2_0
  have h9 : Walk (Edge 3) 992 (Vis 0 [992]) 401 497 (Vis 400 [497,992]) := takeSub (y:=497) h8 (by decide +kernel)
  have h10 : Walk (Edge 3) 992 (Vis 0 [992]) 500 498 (Vis 500 [992]) := takeChild (w:=2) (a:=4) (last:=97) (by decide) (by decide) h9 case_2_1
  have h11 : Walk (Edge 3) 992 (Vis 0 [992]) 501 598 (Vis 500 [598,992]) := takeSub (y:=598) h10 (by decide +kernel)
  have h12 : Walk (Edge 3) 992 (Vis 0 [992]) 600 597 (Vis 600 [992]) := takeChild (w:=2) (a:=5) (last:=98) (by decide) (by decide) h11 case_2_0
  have h13 : Walk (Edge 3) 992 (Vis 0 [992]) 601 697 (Vis 600 [697,992]) := takeSub (y:=697) h12 (by decide +kernel)
  have h14 : Walk (Edge 3) 992 (Vis 0 [992]) 700 698 (Vis 700 [992]) := takeChild (w:=2) (a:=6) (last:=97) (by decide) (by decide) h13 case_2_1
  have h15 : Walk (Edge 3) 992 (Vis 0 [992]) 701 798 (Vis 700 [798,992]) := takeSub (y:=798) h14 (by decide +kernel)
  have h16 : Walk (Edge 3) 992 (Vis 0 [992]) 800 797 (Vis 800 [992]) := takeChild (w:=2) (a:=7) (last:=98) (by decide) (by decide) h15 case_2_0
  have h17 : Walk (Edge 3) 992 (Vis 0 [992]) 801 897 (Vis 800 [897,992]) := takeSub (y:=897) h16 (by decide +kernel)
  have h18 : Walk (Edge 3) 992 (Vis 0 [992]) 900 898 (Vis 900 [992]) := takeChild (w:=2) (a:=8) (last:=97) (by decide) (by decide) h17 case_2_1
  have h19 : Walk (Edge 3) 992 (Vis 0 [992]) 901 998 (Vis 900 [998,992]) := takeSub (y:=998) h18 (by decide +kernel)
  have h20 : Walk (Edge 3) 992 (Vis 0 [992]) 999 997 (Vis 1000 []) := takeChild (w:=2) (a:=9) (last:=98) (by decide) (by decide) h19 case_2_22
  exact h20

theorem case_3_16 : Walk (Edge 3) 997 (Vis 0 [997,992]) 998 996 (Vis 1000 []) := by
  have h0 : Walk (Edge 3) 997 (Vis 0 [997,992]) 0 997 (Vis 0 [997,992]) := .nil
  have h1 : Walk (Edge 3) 997 (Vis 0 [997,992]) 1 97 (Vis 0 [97,997,992]) := takeSub (y:=97) h0 (by decide +kernel)
  have h2 : Walk (Edge 3) 997 (Vis 0 [997,992]) 100 98 (Vis 100 [997,992]) := takeChild (w:=2) (a:=0) (last:=97) (by decide) (by decide) h1 case_2_1
  have h3 : Walk (Edge 3) 997 (Vis 0 [997,992]) 101 198 (Vis 100 [198,997,992]) := takeSub (y:=198) h2 (by decide +kernel)
  have h4 : Walk (Edge 3) 997 (Vis 0 [997,992]) 200 197 (Vis 200 [997,992]) := takeChild (w:=2) (a:=1) (last:=98) (by decide) (by decide) h3 case_2_0
  have h5 : Walk (Edge 3) 997 (Vis 0 [997,992]) 201 297 (Vis 200 [297,997,992]) := takeSub (y:=297) h4 (by decide +kernel)
  have h6 : Walk (Edge 3) 997 (Vis 0 [997,992]) 300 298 (Vis 300 [997,992]) := takeChild (w:=2) (a:=2) (last:=97) (by decide) (by decide) h5 case_2_1
  have h7 : Walk (Edge 3) 997 (Vis 0 [997,992]) 301 398 (Vis 300 [398,997,992]) := takeSub (y:=398) h6 (by decide +kernel)
  have h8 : Walk (Edge 3) 997 (Vis 0 [997,992]) 400 397 (Vis 400 [997,992]) := takeChild (w:=2) (a:=3) (last:=98) (by decide) (by decide) h7 case_2_0
  have h9 : Walk (Edge 3) 997 (Vis 0 [997,992]) 401 497 (Vis 400 [497,997,992]) := takeSub (y:=497) h8 (by decide +kernel)
  have h10 : Walk (Edge 3) 997 (Vis 0 [997,992]) 500 498 (Vis 500 [997,992]) := takeChild (w:=2) (a:=4) (last:=97) (by decide) (by decide) h9 case_2_1
  have h11 : Walk (Edge 3) 997 (Vis 0 [997,992]) 501 598 (Vis 500 [598,997,992]) := takeSub (y:=598) h10 (by decide +kernel)
  have h12 : Walk (Edge 3) 997 (Vis 0 [997,992]) 600 597 (Vis 600 [997,992]) := takeChild (w:=2) (a:=5) (last:=98) (by decide) (by decide) h11 case_2_0
  have h13 : Walk (Edge 3) 997 (Vis 0 [997,992]) 601 697 (Vis 600 [697,997,992]) := takeSub (y:=697) h12 (by decide +kernel)
  have h14 : Walk (Edge 3) 997 (Vis 0 [997,992]) 700 698 (Vis 700 [997,992]) := takeChild (w:=2) (a:=6) (last:=97) (by decide) (by decide) h13 case_2_1
  have h15 : Walk (Edge 3) 997 (Vis 0 [997,992]) 701 798 (Vis 700 [798,997,992]) := takeSub (y:=798) h14 (by decide +kernel)
  have h16 : Walk (Edge 3) 997 (Vis 0 [997,992]) 800 797 (Vis 800 [997,992]) := takeChild (w:=2) (a:=7) (last:=98) (by decide) (by decide) h15 case_2_0
  have h17 : Walk (Edge 3) 997 (Vis 0 [997,992]) 801 897 (Vis 800 [897,997,992]) := takeSub (y:=897) h16 (by decide +kernel)
  have h18 : Walk (Edge 3) 997 (Vis 0 [997,992]) 900 898 (Vis 900 [997,992]) := takeChild (w:=2) (a:=8) (last:=97) (by decide) (by decide) h17 case_2_1
  have h19 : Walk (Edge 3) 997 (Vis 0 [997,992]) 901 998 (Vis 900 [998,997,992]) := takeSub (y:=998) h18 (by decide +kernel)
  have h20 : Walk (Edge 3) 997 (Vis 0 [997,992]) 998 996 (Vis 1000 []) := takeChild (w:=2) (a:=9) (last:=98) (by decide) (by decide) h19 case_2_23
  exact h20

theorem case_3_17 : Walk (Edge 3) 997 (Vis 0 [997,996,992]) 997 995 (Vis 1000 []) := by
  have h0 : Walk (Edge 3) 997 (Vis 0 [997,996,992]) 0 997 (Vis 0 [997,996,992]) := .nil
  have h1 : Walk (Edge 3) 997 (Vis 0 [997,996,992]) 1 97 (Vis 0 [97,997,996,992]) := takeSub (y:=97) h0 (by decide +kernel)
  have h2 : Walk (Edge 3) 997 (Vis 0 [997,996,992]) 100 98 (Vis 100 [997,996,992]) := takeChild (w:=2) (a:=0) (last:=97) (by decide) (by decide) h1 case_2_1
  have h3 : Walk (Edge 3) 997 (Vis 0 [997,996,992]) 101 198 (Vis 100 [198,997,996,992]) := takeSub (y:=198) h2 (by decide +kernel)
  have h4 : Walk (Edge 3) 997 (Vis 0 [997,996,992]) 200 197 (Vis 200 [997,996,992]) := takeChild (w:=2) (a:=1) (last:=98) (by decide) (by decide) h3 case_2_0
  have h5 : Walk (Edge 3) 997 (Vis 0 [997,996,992]) 201 297 (Vis 200 [297,997,996,992]) := takeSub (y:=297) h4 (by decide +kernel)
  have h6 : Walk (Edge 3) 997 (Vis 0 [997,996,992]) 300 298 (Vis 300 [997,996,992]) := takeChild (w:=2) (a:=2) (last:=97) (by decide) (by decide) h5 case_2_1
  have h7 : Walk (Edge 3) 997 (Vis 0 [997,996,992]) 301 398 (Vis 300 [398,997,996,992]) := takeSub (y:=398) h6 (by decide +kernel)
  have h8 : Walk (Edge 3) 997 (Vis 0 [997,996,992]) 400 397 (Vis 400 [997,996,992]) := takeChild (w:=2) (a:=3) (last:=98) (by decide) (by decide) h7 case_2_0
  have h9 : Walk (Edge 3) 997 (Vis 0 [997,996,992]) 401 497 (Vis 400 [497,997,996,992]) := takeSub (y:=497) h8 (by decide +kernel)
  have h10 : Walk (Edge 3) 997 (Vis 0 [997,996,992]) 500 498 (Vis 500 [997,996,992]) := takeChild (w:=2) (a:=4) (last:=97) (by decide) (by decide) h9 case_2_1
  have h11 : Walk (Edge 3) 997 (Vis 0 [997,996,992]) 501 598 (Vis 500 [598,997,996,992]) := takeSub (y:=598) h10 (by decide +kernel)
  have h12 : Walk (Edge 3) 997 (Vis 0 [997,996,992]) 600 597 (Vis 600 [997,996,992]) := takeChild (w:=2) (a:=5) (last:=98) (by decide) (by decide) h11 case_2_0
  have h13 : Walk (Edge 3) 997 (Vis 0 [997,996,992]) 601 697 (Vis 600 [697,997,996,992]) := takeSub (y:=697) h12 (by decide +kernel)
  have h14 : Walk (Edge 3) 997 (Vis 0 [997,996,992]) 700 698 (Vis 700 [997,996,992]) := takeChild (w:=2) (a:=6) (last:=97) (by decide) (by decide) h13 case_2_1
  have h15 : Walk (Edge 3) 997 (Vis 0 [997,996,992]) 701 798 (Vis 700 [798,997,996,992]) := takeSub (y:=798) h14 (by decide +kernel)
  have h16 : Walk (Edge 3) 997 (Vis 0 [997,996,992]) 800 797 (Vis 800 [997,996,992]) := takeChild (w:=2) (a:=7) (last:=98) (by decide) (by decide) h15 case_2_0
  have h17 : Walk (Edge 3) 997 (Vis 0 [997,996,992]) 801 897 (Vis 800 [897,997,996,992]) := takeSub (y:=897) h16 (by decide +kernel)
  have h18 : Walk (Edge 3) 997 (Vis 0 [997,996,992]) 900 898 (Vis 900 [997,996,992]) := takeChild (w:=2) (a:=8) (last:=97) (by decide) (by decide) h17 case_2_1
  have h19 : Walk (Edge 3) 997 (Vis 0 [997,996,992]) 901 998 (Vis 900 [998,997,996,992]) := takeSub (y:=998) h18 (by decide +kernel)
  have h20 : Walk (Edge 3) 997 (Vis 0 [997,996,992]) 997 995 (Vis 1000 []) := takeChild (w:=2) (a:=9) (last:=98) (by decide) (by decide) h19 case_2_24
  exact h20

theorem case_3_18 : Walk (Edge 3) 997 (Vis 0 [997,996,995,992]) 996 994 (Vis 1000 []) := by
  have h0 : Walk (Edge 3) 997 (Vis 0 [997,996,995,992]) 0 997 (Vis 0 [997,996,995,992]) := .nil
  have h1 : Walk (Edge 3) 997 (Vis 0 [997,996,995,992]) 1 97 (Vis 0 [97,997,996,995,992]) := takeSub (y:=97) h0 (by decide +kernel)
  have h2 : Walk (Edge 3) 997 (Vis 0 [997,996,995,992]) 100 98 (Vis 100 [997,996,995,992]) := takeChild (w:=2) (a:=0) (last:=97) (by decide) (by decide) h1 case_2_1
  have h3 : Walk (Edge 3) 997 (Vis 0 [997,996,995,992]) 101 198 (Vis 100 [198,997,996,995,992]) := takeSub (y:=198) h2 (by decide +kernel)
  have h4 : Walk (Edge 3) 997 (Vis 0 [997,996,995,992]) 200 197 (Vis 200 [997,996,995,992]) := takeChild (w:=2) (a:=1) (last:=98) (by decide) (by decide) h3 case_2_0
  have h5 : Walk (Edge 3) 997 (Vis 0 [997,996,995,992]) 201 297 (Vis 200 [297,997,996,995,992]) := takeSub (y:=297) h4 (by decide +kernel)
  have h6 : Walk (Edge 3) 997 (Vis 0 [997,996,995,992]) 300 298 (Vis 300 [997,996,995,992]) := takeChild (w:=2) (a:=2) (last:=97) (by decide) (by decide) h5 case_2_1
  have h7 : Walk (Edge 3) 997 (Vis 0 [997,996,995,992]) 301 398 (Vis 300 [398,997,996,995,992]) := takeSub (y:=398) h6 (by decide +kernel)
  have h8 : Walk (Edge 3) 997 (Vis 0 [997,996,995,992]) 400 397 (Vis 400 [997,996,995,992]) := takeChild (w:=2) (a:=3) (last:=98) (by decide) (by decide) h7 case_2_0
  have h9 : Walk (Edge 3) 997 (Vis 0 [997,996,995,992]) 401 497 (Vis 400 [497,997,996,995,992]) := takeSub (y:=497) h8 (by decide +kernel)
  have h10 : Walk (Edge 3) 997 (Vis 0 [997,996,995,992]) 500 498 (Vis 500 [997,996,995,992]) := takeChild (w:=2) (a:=4) (last:=97) (by decide) (by decide) h9 case_2_1
  have h11 : Walk (Edge 3) 997 (Vis 0 [997,996,995,992]) 501 598 (Vis 500 [598,997,996,995,992]) := takeSub (y:=598) h10 (by decide +kernel)
  have h12 : Walk (Edge 3) 997 (Vis 0 [997,996,995,992]) 600 597 (Vis 600 [997,996,995,992]) := takeChild (w:=2) (a:=5) (last:=98) (by decide) (by decide) h11 case_2_0
  have h13 : Walk (Edge 3) 997 (Vis 0 [997,996,995,992]) 601 697 (Vis 600 [697,997,996,995,992]) := takeSub (y:=697) h12 (by decide +kernel)
  have h14 : Walk (Edge 3) 997 (Vis 0 [997,996,995,992]) 700 698 (Vis 700 [997,996,995,992]) := takeChild (w:=2) (a:=6) (last:=97) (by decide) (by decide) h13 case_2_1
  have h15 : Walk (Edge 3) 997 (Vis 0 [997,996,995,992]) 701 798 (Vis 700 [798,997,996,995,992]) := takeSub (y:=798) h14 (by decide +kernel)
  have h16 : Walk (Edge 3) 997 (Vis 0 [997,996,995,992]) 800 797 (Vis 800 [997,996,995,992]) := takeChild (w:=2) (a:=7) (last:=98) (by decide) (by decide) h15 case_2_0
  have h17 : Walk (Edge 3) 997 (Vis 0 [997,996,995,992]) 801 897 (Vis 800 [897,997,996,995,992]) := takeSub (y:=897) h16 (by decide +kernel)
  have h18 : Walk (Edge 3) 997 (Vis 0 [997,996,995,992]) 900 898 (Vis 900 [997,996,995,992]) := takeChild (w:=2) (a:=8) (last:=97) (by decide) (by decide) h17 case_2_1
  have h19 : Walk (Edge 3) 997 (Vis 0 [997,996,995,992]) 901 998 (Vis 900 [998,997,996,995,992]) := takeSub (y:=998) h18 (by decide +kernel)
  have h20 : Walk (Edge 3) 997 (Vis 0 [997,996,995,992]) 996 994 (Vis 1000 []) := takeChild (w:=2) (a:=9) (last:=98) (by decide) (by decide) h19 case_2_25
  exact h20

theorem case_3_19 : Walk (Edge 3) 997 (Vis 0 [997,996,995,994,992]) 995 993 (Vis 1000 []) := by
  have h0 : Walk (Edge 3) 997 (Vis 0 [997,996,995,994,992]) 0 997 (Vis 0 [997,996,995,994,992]) := .nil
  have h1 : Walk (Edge 3) 997 (Vis 0 [997,996,995,994,992]) 1 97 (Vis 0 [97,997,996,995,994,992]) := takeSub (y:=97) h0 (by decide +kernel)
  have h2 : Walk (Edge 3) 997 (Vis 0 [997,996,995,994,992]) 100 98 (Vis 100 [997,996,995,994,992]) := takeChild (w:=2) (a:=0) (last:=97) (by decide) (by decide) h1 case_2_1
  have h3 : Walk (Edge 3) 997 (Vis 0 [997,996,995,994,992]) 101 198 (Vis 100 [198,997,996,995,994,992]) := takeSub (y:=198) h2 (by decide +kernel)
  have h4 : Walk (Edge 3) 997 (Vis 0 [997,996,995,994,992]) 200 197 (Vis 200 [997,996,995,994,992]) := takeChild (w:=2) (a:=1) (last:=98) (by decide) (by decide) h3 case_2_0
  have h5 : Walk (Edge 3) 997 (Vis 0 [997,996,995,994,992]) 201 297 (Vis 200 [297,997,996,995,994,992]) := takeSub (y:=297) h4 (by decide +kernel)
  have h6 : Walk (Edge 3) 997 (Vis 0 [997,996,995,994,992]) 300 298 (Vis 300 [997,996,995,994,992]) := takeChild (w:=2) (a:=2) (last:=97) (by decide) (by decide) h5 case_2_1
  have h7 : Walk (Edge 3) 997 (Vis 0 [997,996,995,994,992]) 301 398 (Vis 300 [398,997,996,995,994,992]) := takeSub (y:=398) h6 (by decide +kernel)
  have h8 : Walk (Edge 3) 997 (Vis 0 [997,996,995,994,992]) 400 397 (Vis 400 [997,996,995,994,992]) := takeChild (w:=2) (a:=3) (last:=98) (by decide) (by decide) h7 case_2_0
  have h9 : Walk (Edge 3) 997 (Vis 0 [997,996,995,994,992]) 401 497 (Vis 400 [497,997,996,995,994,992]) := takeSub (y:=497) h8 (by decide +kernel)
  have h10 : Walk (Edge 3) 997 (Vis 0 [997,996,995,994,992]) 500 498 (Vis 500 [997,996,995,994,992]) := takeChild (w:=2) (a:=4) (last:=97) (by decide) (by decide) h9 case_2_1
  have h11 : Walk (Edge 3) 997 (Vis 0 [997,996,995,994,992]) 501 598 (Vis 500 [598,997,996,995,994,992]) := takeSub (y:=598) h10 (by decide +kernel)
  have h12 : Walk (Edge 3) 997 (Vis 0 [997,996,995,994,992]) 600 597 (Vis 600 [997,996,995,994,992]) := takeChild (w:=2) (a:=5) (last:=98) (by decide) (by decide) h11 case_2_0
  have h13 : Walk (Edge 3) 997 (Vis 0 [997,996,995,994,992]) 601 697 (Vis 600 [697,997,996,995,994,992]) := takeSub (y:=697) h12 (by decide +kernel)
  have h14 : Walk (Edge 3) 997 (Vis 0 [997,996,995,994,992]) 700 698 (Vis 700 [997,996,995,994,992]) := takeChild (w:=2) (a:=6) (last:=97) (by decide) (by decide) h13 case_2_1
  have h15 : Walk (Edge 3) 997 (Vis 0 [997,996,995,994,992]) 701 798 (Vis 700 [798,997,996,995,994,992]) := takeSub (y:=798) h14 (by decide +kernel)
  have h16 : Walk (Edge 3) 997 (Vis 0 [997,996,995,994,992]) 800 797 (Vis 800 [997,996,995,994,992]) := takeChild (w:=2) (a:=7) (last:=98) (by decide) (by decide) h15 case_2_0
  have h17 : Walk (Edge 3) 997 (Vis 0 [997,996,995,994,992]) 801 897 (Vis 800 [897,997,996,995,994,992]) := takeSub (y:=897) h16 (by decide +kernel)
  have h18 : Walk (Edge 3) 997 (Vis 0 [997,996,995,994,992]) 900 898 (Vis 900 [997,996,995,994,992]) := takeChild (w:=2) (a:=8) (last:=97) (by decide) (by decide) h17 case_2_1
  have h19 : Walk (Edge 3) 997 (Vis 0 [997,996,995,994,992]) 901 998 (Vis 900 [998,997,996,995,994,992]) := takeSub (y:=998) h18 (by decide +kernel)
  have h20 : Walk (Edge 3) 997 (Vis 0 [997,996,995,994,992]) 995 993 (Vis 1000 []) := takeChild (w:=2) (a:=9) (last:=98) (by decide) (by decide) h19 case_2_26
  exact h20

end FixedPoint

-- Certified suffix walks of width 4

namespace FixedPoint
theorem case_4_0 : Walk (Edge 4) 9996 (Vis 0 [9996]) 9999 9995 (Vis 10000 []) := by
  have h0 : Walk (Edge 4) 9996 (Vis 0 [9996]) 0 9996 (Vis 0 [9996]) := .nil
  have h1 : Walk (Edge 4) 9996 (Vis 0 [9996]) 1 996 (Vis 0 [996,9996]) := takeSub (y:=996) h0 (by decide +kernel)
  have h2 : Walk (Edge 4) 9996 (Vis 0 [9996]) 1000 997 (Vis 1000 [9996]) := takeChild (w:=3) (a:=0) (last:=996) (by decide) (by decide) h1 case_3_1
  have h3 : Walk (Edge 4) 9996 (Vis 0 [9996]) 1001 1997 (Vis 1000 [1997,9996]) := takeSub (y:=1997) h2 (by decide +kernel)
  have h4 : Walk (Edge 4) 9996 (Vis 0 [9996]) 2000 1996 (Vis 2000 [9996]) := takeChild (w:=3) (a:=1) (last:=997) (by decide) (by decide) h3 case_3_0
  have h5 : Walk (Edge 4) 9996 (Vis 0 [9996]) 2001 2996 (Vis 2000 [2996,9996]) := takeSub (y:=2996) h4 (by decide +kernel)
  have h6 : Walk (Edge 4) 9996 (Vis 0 [9996]) 3000 2997 (Vis 3000 [9996]) := takeChild (w:=3) (a:=2) (last:=996) (by decide) (by decide) h5 case_3_1
  have h7 : Walk (Edge 4) 9996 (Vis 0 [9996]) 3001 3997 (Vis 3000 [3997,9996]) := takeSub (y:=3997) h6 (by decide +kernel)
  have h8 : Walk (Edge 4) 9996 (Vis 0 [9996]) 4000 3996 (Vis 4000 [9996]) := takeChild (w:=3) (a:=3) (last:=997) (by decide) (by decide) h7 case_3_0
  have h9 : Walk (Edge 4) 9996 (Vis 0 [9996]) 4001 4996 (Vis 4000 [4996,9996]) := takeSub (y:=4996) h8 (by decide +kernel)
  have h10 : Walk (Edge 4) 9996 (Vis 0 [9996]) 5000 4997 (Vis 5000 [9996]) := takeChild (w:=3) (a:=4) (last:=996) (by decide) (by decide) h9 case_3_1
  have h11 : Walk (Edge 4) 9996 (Vis 0 [9996]) 5001 5997 (Vis 5000 [5997,9996]) := takeSub (y:=5997) h10 (by decide +kernel)
  have h12 : Walk (Edge 4) 9996 (Vis 0 [9996]) 6000 5996 (Vis 6000 [9996]) := takeChild (w:=3) (a:=5) (last:=997) (by decide) (by decide) h11 case_3_0
  have h13 : Walk (Edge 4) 9996 (Vis 0 [9996]) 6001 6996 (Vis 6000 [6996,9996]) := takeSub (y:=6996) h12 (by decide +kernel)
  have h14 : Walk (Edge 4) 9996 (Vis 0 [9996]) 7000 6997 (Vis 7000 [9996]) := takeChild (w:=3) (a:=6) (last:=996) (by decide) (by decide) h13 case_3_1
  have h15 : Walk (Edge 4) 9996 (Vis 0 [9996]) 7001 7997 (Vis 7000 [7997,9996]) := takeSub (y:=7997) h14 (by decide +kernel)
  have h16 : Walk (Edge 4) 9996 (Vis 0 [9996]) 8000 7996 (Vis 8000 [9996]) := takeChild (w:=3) (a:=7) (last:=997) (by decide) (by decide) h15 case_3_0
  have h17 : Walk (Edge 4) 9996 (Vis 0 [9996]) 8001 8996 (Vis 8000 [8996,9996]) := takeSub (y:=8996) h16 (by decide +kernel)
  have h18 : Walk (Edge 4) 9996 (Vis 0 [9996]) 9000 8997 (Vis 9000 [9996]) := takeChild (w:=3) (a:=8) (last:=996) (by decide) (by decide) h17 case_3_1
  have h19 : Walk (Edge 4) 9996 (Vis 0 [9996]) 9001 9997 (Vis 9000 [9997,9996]) := takeSub (y:=9997) h18 (by decide +kernel)
  have h20 : Walk (Edge 4) 9996 (Vis 0 [9996]) 9999 9995 (Vis 10000 []) := takeChild (w:=3) (a:=9) (last:=997) (by decide) (by decide) h19 case_3_2
  exact h20

theorem case_4_1 : Walk (Edge 4) 9995 (Vis 0 [9995]) 9999 9996 (Vis 10000 []) := by
  have h0 : Walk (Edge 4) 9995 (Vis 0 [9995]) 0 9995 (Vis 0 [9995]) := .nil
  have h1 : Walk (Edge 4) 9995 (Vis 0 [9995]) 1 995 (Vis 0 [995,9995]) := takeSub (y:=995) h0 (by decide +kernel)
  have h2 : Walk (Edge 4) 9995 (Vis 0 [9995]) 1000 997 (Vis 1000 [9995]) := takeChild (w:=3) (a:=0) (last:=995) (by decide) (by decide) h1 case_3_3
  have h3 : Walk (Edge 4) 9995 (Vis 0 [9995]) 1001 1997 (Vis 1000 [1997,9995]) := takeSub (y:=1997) h2 (by decide +kernel)
  have h4 : Walk (Edge 4) 9995 (Vis 0 [9995]) 2000 1996 (Vis 2000 [9995]) := takeChild (w:=3) (a:=1) (last:=997) (by decide) (by decide) h3 case_3_0
  have h5 : Walk (Edge 4) 9995 (Vis 0 [9995]) 2001 2996 (Vis 2000 [2996,9995]) := takeSub (y:=2996) h4 (by decide +kernel)
  have h6 : Walk (Edge 4) 9995 (Vis 0 [9995]) 3000 2997 (Vis 3000 [9995]) := takeChild (w:=3) (a:=2) (last:=996) (by decide) (by decide) h5 case_3_1
  have h7 : Walk (Edge 4) 9995 (Vis 0 [9995]) 3001 3997 (Vis 3000 [3997,9995]) := takeSub (y:=3997) h6 (by decide +kernel)
  have h8 : Walk (Edge 4) 9995 (Vis 0 [9995]) 4000 3996 (Vis 4000 [9995]) := takeChild (w:=3) (a:=3) (last:=997) (by decide) (by decide) h7 case_3_0
  have h9 : Walk (Edge 4) 9995 (Vis 0 [9995]) 4001 4996 (Vis 4000 [4996,9995]) := takeSub (y:=4996) h8 (by decide +kernel)
  have h10 : Walk (Edge 4) 9995 (Vis 0 [9995]) 5000 4997 (Vis 5000 [9995]) := takeChild (w:=3) (a:=4) (last:=996) (by decide) (by decide) h9 case_3_1
  have h11 : Walk (Edge 4) 9995 (Vis 0 [9995]) 5001 5997 (Vis 5000 [5997,9995]) := takeSub (y:=5997) h10 (by decide +kernel)
  have h12 : Walk (Edge 4) 9995 (Vis 0 [9995]) 6000 5996 (Vis 6000 [9995]) := takeChild (w:=3) (a:=5) (last:=997) (by decide) (by decide) h11 case_3_0
  have h13 : Walk (Edge 4) 9995 (Vis 0 [9995]) 6001 6996 (Vis 6000 [6996,9995]) := takeSub (y:=6996) h12 (by decide +kernel)
  have h14 : Walk (Edge 4) 9995 (Vis 0 [9995]) 7000 6997 (Vis 7000 [9995]) := takeChild (w:=3) (a:=6) (last:=996) (by decide) (by decide) h13 case_3_1
  have h15 : Walk (Edge 4) 9995 (Vis 0 [9995]) 7001 7997 (Vis 7000 [7997,9995]) := takeSub (y:=7997) h14 (by decide +kernel)
  have h16 : Walk (Edge 4) 9995 (Vis 0 [9995]) 8000 7996 (Vis 8000 [9995]) := takeChild (w:=3) (a:=7) (last:=997) (by decide) (by decide) h15 case_3_0
  have h17 : Walk (Edge 4) 9995 (Vis 0 [9995]) 8001 8996 (Vis 8000 [8996,9995]) := takeSub (y:=8996) h16 (by decide +kernel)
  have h18 : Walk (Edge 4) 9995 (Vis 0 [9995]) 9000 8997 (Vis 9000 [9995]) := takeChild (w:=3) (a:=8) (last:=996) (by decide) (by decide) h17 case_3_1
  have h19 : Walk (Edge 4) 9995 (Vis 0 [9995]) 9001 9997 (Vis 9000 [9997,9995]) := takeSub (y:=9997) h18 (by decide +kernel)
  have h20 : Walk (Edge 4) 9995 (Vis 0 [9995]) 9999 9996 (Vis 10000 []) := takeChild (w:=3) (a:=9) (last:=997) (by decide) (by decide) h19 case_3_4
  exact h20

theorem case_4_2 : Walk (Edge 4) 9996 (Vis 0 [9996,9995]) 9998 9994 (Vis 10000 []) := by
  have h0 : Walk (Edge 4) 9996 (Vis 0 [9996,9995]) 0 9996 (Vis 0 [9996,9995]) := .nil
  have h1 : Walk (Edge 4) 9996 (Vis 0 [9996,9995]) 1 996 (Vis 0 [996,9996,9995]) := takeSub (y:=996) h0 (by decide +kernel)
  have h2 : Walk (Edge 4) 9996 (Vis 0 [9996,9995]) 1000 997 (Vis 1000 [9996,9995]) := takeChild (w:=3) (a:=0) (last:=996) (by decide) (by decide) h1 case_3_1
  have h3 : Walk (Edge 4) 9996 (Vis 0 [9996,9995]) 1001 1997 (Vis 1000 [1997,9996,9995]) := takeSub (y:=1997) h2 (by decide +kernel)
  have h4 : Walk (Edge 4) 9996 (Vis 0 [9996,9995]) 2000 1996 (Vis 2000 [9996,9995]) := takeChild (w:=3) (a:=1) (last:=997) (by decide) (by decide) h3 case_3_0
  have h5 : Walk (Edge 4) 9996 (Vis 0 [9996,9995]) 2001 2996 (Vis 2000 [2996,9996,9995]) := takeSub (y:=2996) h4 (by decide +kernel)
  have h6 : Walk (Edge 4) 9996 (Vis 0 [9996,9995]) 3000 2997 (Vis 3000 [9996,9995]) := takeChild (w:=3) (a:=2) (last:=996) (by decide) (by decide) h5 case_3_1
  have h7 : Walk (Edge 4) 9996 (Vis 0 [9996,9995]) 3001 3997 (Vis 3000 [3997,9996,9995]) := takeSub (y:=3997) h6 (by decide +kernel)
  have h8 : Walk (Edge 4) 9996 (Vis 0 [9996,9995]) 4000 3996 (Vis 4000 [9996,9995]) := takeChild (w:=3) (a:=3) (last:=997) (by decide) (by decide) h7 case_3_0
  have h9 : Walk (Edge 4) 9996 (Vis 0 [9996,9995]) 4001 4996 (Vis 4000 [4996,9996,9995]) := takeSub (y:=4996) h8 (by decide +kernel)
  have h10 : Walk (Edge 4) 9996 (Vis 0 [9996,9995]) 5000 4997 (Vis 5000 [9996,9995]) := takeChild (w:=3) (a:=4) (last:=996) (by decide) (by decide) h9 case_3_1
  have h11 : Walk (Edge 4) 9996 (Vis 0 [9996,9995]) 5001 5997 (Vis 5000 [5997,9996,9995]) := takeSub (y:=5997) h10 (by decide +kernel)
  have h12 : Walk (Edge 4) 9996 (Vis 0 [9996,9995]) 6000 5996 (Vis 6000 [9996,9995]) := takeChild (w:=3) (a:=5) (last:=997) (by decide) (by decide) h11 case_3_0
  have h13 : Walk (Edge 4) 9996 (Vis 0 [9996,9995]) 6001 6996 (Vis 6000 [6996,9996,9995]) := takeSub (y:=6996) h12 (by decide +kernel)
  have h14 : Walk (Edge 4) 9996 (Vis 0 [9996,9995]) 7000 6997 (Vis 7000 [9996,9995]) := takeChild (w:=3) (a:=6) (last:=996) (by decide) (by decide) h13 case_3_1
  have h15 : Walk (Edge 4) 9996 (Vis 0 [9996,9995]) 7001 7997 (Vis 7000 [7997,9996,9995]) := takeSub (y:=7997) h14 (by decide +kernel)
  have h16 : Walk (Edge 4) 9996 (Vis 0 [9996,9995]) 8000 7996 (Vis 8000 [9996,9995]) := takeChild (w:=3) (a:=7) (last:=997) (by decide) (by decide) h15 case_3_0
  have h17 : Walk (Edge 4) 9996 (Vis 0 [9996,9995]) 8001 8996 (Vis 8000 [8996,9996,9995]) := takeSub (y:=8996) h16 (by decide +kernel)
  have h18 : Walk (Edge 4) 9996 (Vis 0 [9996,9995]) 9000 8997 (Vis 9000 [9996,9995]) := takeChild (w:=3) (a:=8) (last:=996) (by decide) (by decide) h17 case_3_1
  have h19 : Walk (Edge 4) 9996 (Vis 0 [9996,9995]) 9001 9997 (Vis 9000 [9997,9996,9995]) := takeSub (y:=9997) h18 (by decide +kernel)
  have h20 : Walk (Edge 4) 9996 (Vis 0 [9996,9995]) 9998 9994 (Vis 10000 []) := takeChild (w:=3) (a:=9) (last:=997) (by decide) (by decide) h19 case_3_5
  exact h20

theorem case_4_3 : Walk (Edge 4) 9994 (Vis 0 [9994]) 9999 9996 (Vis 10000 []) := by
  have h0 : Walk (Edge 4) 9994 (Vis 0 [9994]) 0 9994 (Vis 0 [9994]) := .nil
  have h1 : Walk (Edge 4) 9994 (Vis 0 [9994]) 1 994 (Vis 0 [994,9994]) := takeSub (y:=994) h0 (by decide +kernel)
  have h2 : Walk (Edge 4) 9994 (Vis 0 [9994]) 1000 997 (Vis 1000 [9994]) := takeChild (w:=3) (a:=0) (last:=994) (by decide) (by decide) h1 case_3_6
  have h3 : Walk (Edge 4) 9994 (Vis 0 [9994]) 1001 1997 (Vis 1000 [1997,9994]) := takeSub (y:=1997) h2 (by decide +kernel)
  have h4 : Walk (Edge 4) 9994 (Vis 0 [9994]) 2000 1996 (Vis 2000 [9994]) := takeChild (w:=3) (a:=1) (last:=997) (by decide) (by decide) h3 case_3_0
  have h5 : Walk (Edge 4) 9994 (Vis 0 [9994]) 2001 2996 (Vis 2000 [2996,9994]) := takeSub (y:=2996) h4 (by decide +kernel)
  have h6 : Walk (Edge 4) 9994 (Vis 0 [9994]) 3000 2997 (Vis 3000 [9994]) := takeChild (w:=3) (a:=2) (last:=996) (by decide) (by decide) h5 case_3_1
  have h7 : Walk (Edge 4) 9994 (Vis 0 [9994]) 3001 3997 (Vis 3000 [3997,9994]) := takeSub (y:=3997) h6 (by decide +kernel)
  have h8 : Walk (Edge 4) 9994 (Vis 0 [9994]) 4000 3996 (Vis 4000 [9994]) := takeChild (w:=3) (a:=3) (last:=997) (by decide) (by decide) h7 case_3_0
  have h9 : Walk (Edge 4) 9994 (Vis 0 [9994]) 4001 4996 (Vis 4000 [4996,9994]) := takeSub (y:=4996) h8 (by decide +kernel)
  have h10 : Walk (Edge 4) 9994 (Vis 0 [9994]) 5000 4997 (Vis 5000 [9994]) := takeChild (w:=3) (a:=4) (last:=996) (by decide) (by decide) h9 case_3_1
  have h11 : Walk (Edge 4) 9994 (Vis 0 [9994]) 5001 5997 (Vis 5000 [5997,9994]) := takeSub (y:=5997) h10 (by decide +kernel)
  have h12 : Walk (Edge 4) 9994 (Vis 0 [9994]) 6000 5996 (Vis 6000 [9994]) := takeChild (w:=3) (a:=5) (last:=997) (by decide) (by decide) h11 case_3_0
  have h13 : Walk (Edge 4) 9994 (Vis 0 [9994]) 6001 6996 (Vis 6000 [6996,9994]) := takeSub (y:=6996) h12 (by decide +kernel)
  have h14 : Walk (Edge 4) 9994 (Vis 0 [9994]) 7000 6997 (Vis 7000 [9994]) := takeChild (w:=3) (a:=6) (last:=996) (by decide) (by decide) h13 case_3_1
  have h15 : Walk (Edge 4) 9994 (Vis 0 [9994]) 7001 7997 (Vis 7000 [7997,9994]) := takeSub (y:=7997) h14 (by decide +kernel)
  have h16 : Walk (Edge 4) 9994 (Vis 0 [9994]) 8000 7996 (Vis 8000 [9994]) := takeChild (w:=3) (a:=7) (last:=997) (by decide) (by decide) h15 case_3_0
  have h17 : Walk (Edge 4) 9994 (Vis 0 [9994]) 8001 8996 (Vis 8000 [8996,9994]) := takeSub (y:=8996) h16 (by decide +kernel)
  have h18 : Walk (Edge 4) 9994 (Vis 0 [9994]) 9000 8997 (Vis 9000 [9994]) := takeChild (w:=3) (a:=8) (last:=996) (by decide) (by decide) h17 case_3_1
  have h19 : Walk (Edge 4) 9994 (Vis 0 [9994]) 9001 9997 (Vis 9000 [9997,9994]) := takeSub (y:=9997) h18 (by decide +kernel)
  have h20 : Walk (Edge 4) 9994 (Vis 0 [9994]) 9999 9996 (Vis 10000 []) := takeChild (w:=3) (a:=9) (last:=997) (by decide) (by decide) h19 case_3_7
  exact h20

theorem case_4_4 : Walk (Edge 4) 9996 (Vis 0 [9996,9994]) 9998 9995 (Vis 10000 []) := by
  have h0 : Walk (Edge 4) 9996 (Vis 0 [9996,9994]) 0 9996 (Vis 0 [9996,9994]) := .nil
  have h1 : Walk (Edge 4) 9996 (Vis 0 [9996,9994]) 1 996 (Vis 0 [996,9996,9994]) := takeSub (y:=996) h0 (by decide +kernel)
  have h2 : Walk (Edge 4) 9996 (Vis 0 [9996,9994]) 1000 997 (Vis 1000 [9996,9994]) := takeChild (w:=3) (a:=0) (last:=996) (by decide) (by decide) h1 case_3_1
  have h3 : Walk (Edge 4) 9996 (Vis 0 [9996,9994]) 1001 1997 (Vis 1000 [1997,9996,9994]) := takeSub (y:=1997) h2 (by decide +kernel)
  have h4 : Walk (Edge 4) 9996 (Vis 0 [9996,9994]) 2000 1996 (Vis 2000 [9996,9994]) := takeChild (w:=3) (a:=1) (last:=997) (by decide) (by decide) h3 case_3_0
  have h5 : Walk (Edge 4) 9996 (Vis 0 [9996,9994]) 2001 2996 (Vis 2000 [2996,9996,9994]) := takeSub (y:=2996) h4 (by decide +kernel)
  have h6 : Walk (Edge 4) 9996 (Vis 0 [9996,9994]) 3000 2997 (Vis 3000 [9996,9994]) := takeChild (w:=3) (a:=2) (last:=996) (by decide) (by decide) h5 case_3_1
  have h7 : Walk (Edge 4) 9996 (Vis 0 [9996,9994]) 3001 3997 (Vis 3000 [3997,9996,9994]) := takeSub (y:=3997) h6 (by decide +kernel)
  have h8 : Walk (Edge 4) 9996 (Vis 0 [9996,9994]) 4000 3996 (Vis 4000 [9996,9994]) := takeChild (w:=3) (a:=3) (last:=997) (by decide) (by decide) h7 case_3_0
  have h9 : Walk (Edge 4) 9996 (Vis 0 [9996,9994]) 4001 4996 (Vis 4000 [4996,9996,9994]) := takeSub (y:=4996) h8 (by decide +kernel)
  have h10 : Walk (Edge 4) 9996 (Vis 0 [9996,9994]) 5000 4997 (Vis 5000 [9996,9994]) := takeChild (w:=3) (a:=4) (last:=996) (by decide) (by decide) h9 case_3_1
  have h11 : Walk (Edge 4) 9996 (Vis 0 [9996,9994]) 5001 5997 (Vis 5000 [5997,9996,9994]) := takeSub (y:=5997) h10 (by decide +kernel)
  have h12 : Walk (Edge 4) 9996 (Vis 0 [9996,9994]) 6000 5996 (Vis 6000 [9996,9994]) := takeChild (w:=3) (a:=5) (last:=997) (by decide) (by decide) h11 case_3_0
  have h13 : Walk (Edge 4) 9996 (Vis 0 [9996,9994]) 6001 6996 (Vis 6000 [6996,9996,9994]) := takeSub (y:=6996) h12 (by decide +kernel)
  have h14 : Walk (Edge 4) 9996 (Vis 0 [9996,9994]) 7000 6997 (Vis 7000 [9996,9994]) := takeChild (w:=3) (a:=6) (last:=996) (by decide) (by decide) h13 case_3_1
  have h15 : Walk (Edge 4) 9996 (Vis 0 [9996,9994]) 7001 7997 (Vis 7000 [7997,9996,9994]) := takeSub (y:=7997) h14 (by decide +kernel)
  have h16 : Walk (Edge 4) 9996 (Vis 0 [9996,9994]) 8000 7996 (Vis 8000 [9996,9994]) := takeChild (w:=3) (a:=7) (last:=997) (by decide) (by decide) h15 case_3_0
  have h17 : Walk (Edge 4) 9996 (Vis 0 [9996,9994]) 8001 8996 (Vis 8000 [8996,9996,9994]) := takeSub (y:=8996) h16 (by decide +kernel)
  have h18 : Walk (Edge 4) 9996 (Vis 0 [9996,9994]) 9000 8997 (Vis 9000 [9996,9994]) := takeChild (w:=3) (a:=8) (last:=996) (by decide) (by decide) h17 case_3_1
  have h19 : Walk (Edge 4) 9996 (Vis 0 [9996,9994]) 9001 9997 (Vis 9000 [9997,9996,9994]) := takeSub (y:=9997) h18 (by decide +kernel)
  have h20 : Walk (Edge 4) 9996 (Vis 0 [9996,9994]) 9998 9995 (Vis 10000 []) := takeChild (w:=3) (a:=9) (last:=997) (by decide) (by decide) h19 case_3_8
  exact h20

theorem case_4_5 : Walk (Edge 4) 9996 (Vis 0 [9996,9995,9994]) 9997 9993 (Vis 10000 []) := by
  have h0 : Walk (Edge 4) 9996 (Vis 0 [9996,9995,9994]) 0 9996 (Vis 0 [9996,9995,9994]) := .nil
  have h1 : Walk (Edge 4) 9996 (Vis 0 [9996,9995,9994]) 1 996 (Vis 0 [996,9996,9995,9994]) := takeSub (y:=996) h0 (by decide +kernel)
  have h2 : Walk (Edge 4) 9996 (Vis 0 [9996,9995,9994]) 1000 997 (Vis 1000 [9996,9995,9994]) := takeChild (w:=3) (a:=0) (last:=996) (by decide) (by decide) h1 case_3_1
  have h3 : Walk (Edge 4) 9996 (Vis 0 [9996,9995,9994]) 1001 1997 (Vis 1000 [1997,9996,9995,9994]) := takeSub (y:=1997) h2 (by decide +kernel)
  have h4 : Walk (Edge 4) 9996 (Vis 0 [9996,9995,9994]) 2000 1996 (Vis 2000 [9996,9995,9994]) := takeChild (w:=3) (a:=1) (last:=997) (by decide) (by decide) h3 case_3_0
  have h5 : Walk (Edge 4) 9996 (Vis 0 [9996,9995,9994]) 2001 2996 (Vis 2000 [2996,9996,9995,9994]) := takeSub (y:=2996) h4 (by decide +kernel)
  have h6 : Walk (Edge 4) 9996 (Vis 0 [9996,9995,9994]) 3000 2997 (Vis 3000 [9996,9995,9994]) := takeChild (w:=3) (a:=2) (last:=996) (by decide) (by decide) h5 case_3_1
  have h7 : Walk (Edge 4) 9996 (Vis 0 [9996,9995,9994]) 3001 3997 (Vis 3000 [3997,9996,9995,9994]) := takeSub (y:=3997) h6 (by decide +kernel)
  have h8 : Walk (Edge 4) 9996 (Vis 0 [9996,9995,9994]) 4000 3996 (Vis 4000 [9996,9995,9994]) := takeChild (w:=3) (a:=3) (last:=997) (by decide) (by decide) h7 case_3_0
  have h9 : Walk (Edge 4) 9996 (Vis 0 [9996,9995,9994]) 4001 4996 (Vis 4000 [4996,9996,9995,9994]) := takeSub (y:=4996) h8 (by decide +kernel)
  have h10 : Walk (Edge 4) 9996 (Vis 0 [9996,9995,9994]) 5000 4997 (Vis 5000 [9996,9995,9994]) := takeChild (w:=3) (a:=4) (last:=996) (by decide) (by decide) h9 case_3_1
  have h11 : Walk (Edge 4) 9996 (Vis 0 [9996,9995,9994]) 5001 5997 (Vis 5000 [5997,9996,9995,9994]) := takeSub (y:=5997) h10 (by decide +kernel)
  have h12 : Walk (Edge 4) 9996 (Vis 0 [9996,9995,9994]) 6000 5996 (Vis 6000 [9996,9995,9994]) := takeChild (w:=3) (a:=5) (last:=997) (by decide) (by decide) h11 case_3_0
  have h13 : Walk (Edge 4) 9996 (Vis 0 [9996,9995,9994]) 6001 6996 (Vis 6000 [6996,9996,9995,9994]) := takeSub (y:=6996) h12 (by decide +kernel)
  have h14 : Walk (Edge 4) 9996 (Vis 0 [9996,9995,9994]) 7000 6997 (Vis 7000 [9996,9995,9994]) := takeChild (w:=3) (a:=6) (last:=996) (by decide) (by decide) h13 case_3_1
  have h15 : Walk (Edge 4) 9996 (Vis 0 [9996,9995,9994]) 7001 7997 (Vis 7000 [7997,9996,9995,9994]) := takeSub (y:=7997) h14 (by decide +kernel)
  have h16 : Walk (Edge 4) 9996 (Vis 0 [9996,9995,9994]) 8000 7996 (Vis 8000 [9996,9995,9994]) := takeChild (w:=3) (a:=7) (last:=997) (by decide) (by decide) h15 case_3_0
  have h17 : Walk (Edge 4) 9996 (Vis 0 [9996,9995,9994]) 8001 8996 (Vis 8000 [8996,9996,9995,9994]) := takeSub (y:=8996) h16 (by decide +kernel)
  have h18 : Walk (Edge 4) 9996 (Vis 0 [9996,9995,9994]) 9000 8997 (Vis 9000 [9996,9995,9994]) := takeChild (w:=3) (a:=8) (last:=996) (by decide) (by decide) h17 case_3_1
  have h19 : Walk (Edge 4) 9996 (Vis 0 [9996,9995,9994]) 9001 9997 (Vis 9000 [9997,9996,9995,9994]) := takeSub (y:=9997) h18 (by decide +kernel)
  have h20 : Walk (Edge 4) 9996 (Vis 0 [9996,9995,9994]) 9997 9993 (Vis 10000 []) := takeChild (w:=3) (a:=9) (last:=997) (by decide) (by decide) h19 case_3_9
  exact h20

theorem case_4_6 : Walk (Edge 4) 9993 (Vis 0 [9993]) 9999 9996 (Vis 10000 []) := by
  have h0 : Walk (Edge 4) 9993 (Vis 0 [9993]) 0 9993 (Vis 0 [9993]) := .nil
  have h1 : Walk (Edge 4) 9993 (Vis 0 [9993]) 1 993 (Vis 0 [993,9993]) := takeSub (y:=993) h0 (by decide +kernel)
  have h2 : Walk (Edge 4) 9993 (Vis 0 [9993]) 1000 997 (Vis 1000 [9993]) := takeChild (w:=3) (a:=0) (last:=993) (by decide) (by decide) h1 case_3_10
  have h3 : Walk (Edge 4) 9993 (Vis 0 [9993]) 1001 1997 (Vis 1000 [1997,9993]) := takeSub (y:=1997) h2 (by decide +kernel)
  have h4 : Walk (Edge 4) 9993 (Vis 0 [9993]) 2000 1996 (Vis 2000 [9993]) := takeChild (w:=3) (a:=1) (last:=997) (by decide) (by decide) h3 case_3_0
  have h5 : Walk (Edge 4) 9993 (Vis 0 [9993]) 2001 2996 (Vis 2000 [2996,9993]) := takeSub (y:=2996) h4 (by decide +kernel)
  have h6 : Walk (Edge 4) 9993 (Vis 0 [9993]) 3000 2997 (Vis 3000 [9993]) := takeChild (w:=3) (a:=2) (last:=996) (by decide) (by decide) h5 case_3_1
  have h7 : Walk (Edge 4) 9993 (Vis 0 [9993]) 3001 3997 (Vis 3000 [3997,9993]) := takeSub (y:=3997) h6 (by decide +kernel)
  have h8 : Walk (Edge 4) 9993 (Vis 0 [9993]) 4000 3996 (Vis 4000 [9993]) := takeChild (w:=3) (a:=3) (last:=997) (by decide) (by decide) h7 case_3_0
  have h9 : Walk (Edge 4) 9993 (Vis 0 [9993]) 4001 4996 (Vis 4000 [4996,9993]) := takeSub (y:=4996) h8 (by decide +kernel)
  have h10 : Walk (Edge 4) 9993 (Vis 0 [9993]) 5000 4997 (Vis 5000 [9993]) := takeChild (w:=3) (a:=4) (last:=996) (by decide) (by decide) h9 case_3_1
  have h11 : Walk (Edge 4) 9993 (Vis 0 [9993]) 5001 5997 (Vis 5000 [5997,9993]) := takeSub (y:=5997) h10 (by decide +kernel)
  have h12 : Walk (Edge 4) 9993 (Vis 0 [9993]) 6000 5996 (Vis 6000 [9993]) := takeChild (w:=3) (a:=5) (last:=997) (by decide) (by decide) h11 case_3_0
  have h13 : Walk (Edge 4) 9993 (Vis 0 [9993]) 6001 6996 (Vis 6000 [6996,9993]) := takeSub (y:=6996) h12 (by decide +kernel)
  have h14 : Walk (Edge 4) 9993 (Vis 0 [9993]) 7000 6997 (Vis 7000 [9993]) := takeChild (w:=3) (a:=6) (last:=996) (by decide) (by decide) h13 case_3_1
  have h15 : Walk (Edge 4) 9993 (Vis 0 [9993]) 7001 7997 (Vis 7000 [7997,9993]) := takeSub (y:=7997) h14 (by decide +kernel)
  have h16 : Walk (Edge 4) 9993 (Vis 0 [9993]) 8000 7996 (Vis 8000 [9993]) := takeChild (w:=3) (a:=7) (last:=997) (by decide) (by decide) h15 case_3_0
  have h17 : Walk (Edge 4) 9993 (Vis 0 [9993]) 8001 8996 (Vis 8000 [8996,9993]) := takeSub (y:=8996) h16 (by decide +kernel)
  have h18 : Walk (Edge 4) 9993 (Vis 0 [9993]) 9000 8997 (Vis 9000 [9993]) := takeChild (w:=3) (a:=8) (last:=996) (by decide) (by decide) h17 case_3_1
  have h19 : Walk (Edge 4) 9993 (Vis 0 [9993]) 9001 9997 (Vis 9000 [9997,9993]) := takeSub (y:=9997) h18 (by decide +kernel)
  have h20 : Walk (Edge 4) 9993 (Vis 0 [9993]) 9999 9996 (Vis 10000 []) := takeChild (w:=3) (a:=9) (last:=997) (by decide) (by decide) h19 case_3_11
  exact h20

theorem case_4_7 : Walk (Edge 4) 9996 (Vis 0 [9996,9993]) 9998 9995 (Vis 10000 []) := by
  have h0 : Walk (Edge 4) 9996 (Vis 0 [9996,9993]) 0 9996 (Vis 0 [9996,9993]) := .nil
  have h1 : Walk (Edge 4) 9996 (Vis 0 [9996,9993]) 1 996 (Vis 0 [996,9996,9993]) := takeSub (y:=996) h0 (by decide +kernel)
  have h2 : Walk (Edge 4) 9996 (Vis 0 [9996,9993]) 1000 997 (Vis 1000 [9996,9993]) := takeChild (w:=3) (a:=0) (last:=996) (by decide) (by decide) h1 case_3_1
  have h3 : Walk (Edge 4) 9996 (Vis 0 [9996,9993]) 1001 1997 (Vis 1000 [1997,9996,9993]) := takeSub (y:=1997) h2 (by decide +kernel)
  have h4 : Walk (Edge 4) 9996 (Vis 0 [9996,9993]) 2000 1996 (Vis 2000 [9996,9993]) := takeChild (w:=3) (a:=1) (last:=997) (by decide) (by decide) h3 case_3_0
  have h5 : Walk (Edge 4) 9996 (Vis 0 [9996,9993]) 2001 2996 (Vis 2000 [2996,9996,9993]) := takeSub (y:=2996) h4 (by decide +kernel)
  have h6 : Walk (Edge 4) 9996 (Vis 0 [9996,9993]) 3000 2997 (Vis 3000 [9996,9993]) := takeChild (w:=3) (a:=2) (last:=996) (by decide) (by decide) h5 case_3_1
  have h7 : Walk (Edge 4) 9996 (Vis 0 [9996,9993]) 3001 3997 (Vis 3000 [3997,9996,9993]) := takeSub (y:=3997) h6 (by decide +kernel)
  have h8 : Walk (Edge 4) 9996 (Vis 0 [9996,9993]) 4000 3996 (Vis 4000 [9996,9993]) := takeChild (w:=3) (a:=3) (last:=997) (by decide) (by decide) h7 case_3_0
  have h9 : Walk (Edge 4) 9996 (Vis 0 [9996,9993]) 4001 4996 (Vis 4000 [4996,9996,9993]) := takeSub (y:=4996) h8 (by decide +kernel)
  have h10 : Walk (Edge 4) 9996 (Vis 0 [9996,9993]) 5000 4997 (Vis 5000 [9996,9993]) := takeChild (w:=3) (a:=4) (last:=996) (by decide) (by decide) h9 case_3_1
  have h11 : Walk (Edge 4) 9996 (Vis 0 [9996,9993]) 5001 5997 (Vis 5000 [5997,9996,9993]) := takeSub (y:=5997) h10 (by decide +kernel)
  have h12 : Walk (Edge 4) 9996 (Vis 0 [9996,9993]) 6000 5996 (Vis 6000 [9996,9993]) := takeChild (w:=3) (a:=5) (last:=997) (by decide) (by decide) h11 case_3_0
  have h13 : Walk (Edge 4) 9996 (Vis 0 [9996,9993]) 6001 6996 (Vis 6000 [6996,9996,9993]) := takeSub (y:=6996) h12 (by decide +kernel)
  have h14 : Walk (Edge 4) 9996 (Vis 0 [9996,9993]) 7000 6997 (Vis 7000 [9996,9993]) := takeChild (w:=3) (a:=6) (last:=996) (by decide) (by decide) h13 case_3_1
  have h15 : Walk (Edge 4) 9996 (Vis 0 [9996,9993]) 7001 7997 (Vis 7000 [7997,9996,9993]) := takeSub (y:=7997) h14 (by decide +kernel)
  have h16 : Walk (Edge 4) 9996 (Vis 0 [9996,9993]) 8000 7996 (Vis 8000 [9996,9993]) := takeChild (w:=3) (a:=7) (last:=997) (by decide) (by decide) h15 case_3_0
  have h17 : Walk (Edge 4) 9996 (Vis 0 [9996,9993]) 8001 8996 (Vis 8000 [8996,9996,9993]) := takeSub (y:=8996) h16 (by decide +kernel)
  have h18 : Walk (Edge 4) 9996 (Vis 0 [9996,9993]) 9000 8997 (Vis 9000 [9996,9993]) := takeChild (w:=3) (a:=8) (last:=996) (by decide) (by decide) h17 case_3_1
  have h19 : Walk (Edge 4) 9996 (Vis 0 [9996,9993]) 9001 9997 (Vis 9000 [9997,9996,9993]) := takeSub (y:=9997) h18 (by decide +kernel)
  have h20 : Walk (Edge 4) 9996 (Vis 0 [9996,9993]) 9998 9995 (Vis 10000 []) := takeChild (w:=3) (a:=9) (last:=997) (by decide) (by decide) h19 case_3_12
  exact h20

theorem case_4_8 : Walk (Edge 4) 9996 (Vis 0 [9996,9995,9993]) 9997 9994 (Vis 10000 []) := by
  have h0 : Walk (Edge 4) 9996 (Vis 0 [9996,9995,9993]) 0 9996 (Vis 0 [9996,9995,9993]) := .nil
  have h1 : Walk (Edge 4) 9996 (Vis 0 [9996,9995,9993]) 1 996 (Vis 0 [996,9996,9995,9993]) := takeSub (y:=996) h0 (by decide +kernel)
  have h2 : Walk (Edge 4) 9996 (Vis 0 [9996,9995,9993]) 1000 997 (Vis 1000 [9996,9995,9993]) := takeChild (w:=3) (a:=0) (last:=996) (by decide) (by decide) h1 case_3_1
  have h3 : Walk (Edge 4) 9996 (Vis 0 [9996,9995,9993]) 1001 1997 (Vis 1000 [1997,9996,9995,9993]) := takeSub (y:=1997) h2 (by decide +kernel)
  have h4 : Walk (Edge 4) 9996 (Vis 0 [9996,9995,9993]) 2000 1996 (Vis 2000 [9996,9995,9993]) := takeChild (w:=3) (a:=1) (last:=997) (by decide) (by decide) h3 case_3_0
  have h5 : Walk (Edge 4) 9996 (Vis 0 [9996,9995,9993]) 2001 2996 (Vis 2000 [2996,9996,9995,9993]) := takeSub (y:=2996) h4 (by decide +kernel)
  have h6 : Walk (Edge 4) 9996 (Vis 0 [9996,9995,9993]) 3000 2997 (Vis 3000 [9996,9995,9993]) := takeChild (w:=3) (a:=2) (last:=996) (by decide) (by decide) h5 case_3_1
  have h7 : Walk (Edge 4) 9996 (Vis 0 [9996,9995,9993]) 3001 3997 (Vis 3000 [3997,9996,9995,9993]) := takeSub (y:=3997) h6 (by decide +kernel)
  have h8 : Walk (Edge 4) 9996 (Vis 0 [9996,9995,9993]) 4000 3996 (Vis 4000 [9996,9995,9993]) := takeChild (w:=3) (a:=3) (last:=997) (by decide) (by decide) h7 case_3_0
  have h9 : Walk (Edge 4) 9996 (Vis 0 [9996,9995,9993]) 4001 4996 (Vis 4000 [4996,9996,9995,9993]) := takeSub (y:=4996) h8 (by decide +kernel)
  have h10 : Walk (Edge 4) 9996 (Vis 0 [9996,9995,9993]) 5000 4997 (Vis 5000 [9996,9995,9993]) := takeChild (w:=3) (a:=4) (last:=996) (by decide) (by decide) h9 case_3_1
  have h11 : Walk (Edge 4) 9996 (Vis 0 [9996,9995,9993]) 5001 5997 (Vis 5000 [5997,9996,9995,9993]) := takeSub (y:=5997) h10 (by decide +kernel)
  have h12 : Walk (Edge 4) 9996 (Vis 0 [9996,9995,9993]) 6000 5996 (Vis 6000 [9996,9995,9993]) := takeChild (w:=3) (a:=5) (last:=997) (by decide) (by decide) h11 case_3_0
  have h13 : Walk (Edge 4) 9996 (Vis 0 [9996,9995,9993]) 6001 6996 (Vis 6000 [6996,9996,9995,9993]) := takeSub (y:=6996) h12 (by decide +kernel)
  have h14 : Walk (Edge 4) 9996 (Vis 0 [9996,9995,9993]) 7000 6997 (Vis 7000 [9996,9995,9993]) := takeChild (w:=3) (a:=6) (last:=996) (by decide) (by decide) h13 case_3_1
  have h15 : Walk (Edge 4) 9996 (Vis 0 [9996,9995,9993]) 7001 7997 (Vis 7000 [7997,9996,9995,9993]) := takeSub (y:=7997) h14 (by decide +kernel)
  have h16 : Walk (Edge 4) 9996 (Vis 0 [9996,9995,9993]) 8000 7996 (Vis 8000 [9996,9995,9993]) := takeChild (w:=3) (a:=7) (last:=997) (by decide) (by decide) h15 case_3_0
  have h17 : Walk (Edge 4) 9996 (Vis 0 [9996,9995,9993]) 8001 8996 (Vis 8000 [8996,9996,9995,9993]) := takeSub (y:=8996) h16 (by decide +kernel)
  have h18 : Walk (Edge 4) 9996 (Vis 0 [9996,9995,9993]) 9000 8997 (Vis 9000 [9996,9995,9993]) := takeChild (w:=3) (a:=8) (last:=996) (by decide) (by decide) h17 case_3_1
  have h19 : Walk (Edge 4) 9996 (Vis 0 [9996,9995,9993]) 9001 9997 (Vis 9000 [9997,9996,9995,9993]) := takeSub (y:=9997) h18 (by decide +kernel)
  have h20 : Walk (Edge 4) 9996 (Vis 0 [9996,9995,9993]) 9997 9994 (Vis 10000 []) := takeChild (w:=3) (a:=9) (last:=997) (by decide) (by decide) h19 case_3_13
  exact h20

theorem case_4_9 : Walk (Edge 4) 9996 (Vis 0 [9996,9995,9994,9993]) 9996 9992 (Vis 10000 []) := by
  have h0 : Walk (Edge 4) 9996 (Vis 0 [9996,9995,9994,9993]) 0 9996 (Vis 0 [9996,9995,9994,9993]) := .nil
  have h1 : Walk (Edge 4) 9996 (Vis 0 [9996,9995,9994,9993]) 1 996 (Vis 0 [996,9996,9995,9994,9993]) := takeSub (y:=996) h0 (by decide +kernel)
  have h2 : Walk (Edge 4) 9996 (Vis 0 [9996,9995,9994,9993]) 1000 997 (Vis 1000 [9996,9995,9994,9993]) := takeChild (w:=3) (a:=0) (last:=996) (by decide) (by decide) h1 case_3_1
  have h3 : Walk (Edge 4) 9996 (Vis 0 [9996,9995,9994,9993]) 1001 1997 (Vis 1000 [1997,9996,9995,9994,9993]) := takeSub (y:=1997) h2 (by decide +kernel)
  have h4 : Walk (Edge 4) 9996 (Vis 0 [9996,9995,9994,9993]) 2000 1996 (Vis 2000 [9996,9995,9994,9993]) := takeChild (w:=3) (a:=1) (last:=997) (by decide) (by decide) h3 case_3_0
  have h5 : Walk (Edge 4) 9996 (Vis 0 [9996,9995,9994,9993]) 2001 2996 (Vis 2000 [2996,9996,9995,9994,9993]) := takeSub (y:=2996) h4 (by decide +kernel)
  have h6 : Walk (Edge 4) 9996 (Vis 0 [9996,9995,9994,9993]) 3000 2997 (Vis 3000 [9996,9995,9994,9993]) := takeChild (w:=3) (a:=2) (last:=996) (by decide) (by decide) h5 case_3_1
  have h7 : Walk (Edge 4) 9996 (Vis 0 [9996,9995,9994,9993]) 3001 3997 (Vis 3000 [3997,9996,9995,9994,9993]) := takeSub (y:=3997) h6 (by decide +kernel)
  have h8 : Walk (Edge 4) 9996 (Vis 0 [9996,9995,9994,9993]) 4000 3996 (Vis 4000 [9996,9995,9994,9993]) := takeChild (w:=3) (a:=3) (last:=997) (by decide) (by decide) h7 case_3_0
  have h9 : Walk (Edge 4) 9996 (Vis 0 [9996,9995,9994,9993]) 4001 4996 (Vis 4000 [4996,9996,9995,9994,9993]) := takeSub (y:=4996) h8 (by decide +kernel)
  have h10 : Walk (Edge 4) 9996 (Vis 0 [9996,9995,9994,9993]) 5000 4997 (Vis 5000 [9996,9995,9994,9993]) := takeChild (w:=3) (a:=4) (last:=996) (by decide) (by decide) h9 case_3_1
  have h11 : Walk (Edge 4) 9996 (Vis 0 [9996,9995,9994,9993]) 5001 5997 (Vis 5000 [5997,9996,9995,9994,9993]) := takeSub (y:=5997) h10 (by decide +kernel)
  have h12 : Walk (Edge 4) 9996 (Vis 0 [9996,9995,9994,9993]) 6000 5996 (Vis 6000 [9996,9995,9994,9993]) := takeChild (w:=3) (a:=5) (last:=997) (by decide) (by decide) h11 case_3_0
  have h13 : Walk (Edge 4) 9996 (Vis 0 [9996,9995,9994,9993]) 6001 6996 (Vis 6000 [6996,9996,9995,9994,9993]) := takeSub (y:=6996) h12 (by decide +kernel)
  have h14 : Walk (Edge 4) 9996 (Vis 0 [9996,9995,9994,9993]) 7000 6997 (Vis 7000 [9996,9995,9994,9993]) := takeChild (w:=3) (a:=6) (last:=996) (by decide) (by decide) h13 case_3_1
  have h15 : Walk (Edge 4) 9996 (Vis 0 [9996,9995,9994,9993]) 7001 7997 (Vis 7000 [7997,9996,9995,9994,9993]) := takeSub (y:=7997) h14 (by decide +kernel)
  have h16 : Walk (Edge 4) 9996 (Vis 0 [9996,9995,9994,9993]) 8000 7996 (Vis 8000 [9996,9995,9994,9993]) := takeChild (w:=3) (a:=7) (last:=997) (by decide) (by decide) h15 case_3_0
  have h17 : Walk (Edge 4) 9996 (Vis 0 [9996,9995,9994,9993]) 8001 8996 (Vis 8000 [8996,9996,9995,9994,9993]) := takeSub (y:=8996) h16 (by decide +kernel)
  have h18 : Walk (Edge 4) 9996 (Vis 0 [9996,9995,9994,9993]) 9000 8997 (Vis 9000 [9996,9995,9994,9993]) := takeChild (w:=3) (a:=8) (last:=996) (by decide) (by decide) h17 case_3_1
  have h19 : Walk (Edge 4) 9996 (Vis 0 [9996,9995,9994,9993]) 9001 9997 (Vis 9000 [9997,9996,9995,9994,9993]) := takeSub (y:=9997) h18 (by decide +kernel)
  have h20 : Walk (Edge 4) 9996 (Vis 0 [9996,9995,9994,9993]) 9996 9992 (Vis 10000 []) := takeChild (w:=3) (a:=9) (last:=997) (by decide) (by decide) h19 case_3_14
  exact h20

theorem case_4_10 : Walk (Edge 4) 9992 (Vis 0 [9992]) 9999 9996 (Vis 10000 []) := by
  have h0 : Walk (Edge 4) 9992 (Vis 0 [9992]) 0 9992 (Vis 0 [9992]) := .nil
  have h1 : Walk (Edge 4) 9992 (Vis 0 [9992]) 1 992 (Vis 0 [992,9992]) := takeSub (y:=992) h0 (by decide +kernel)
  have h2 : Walk (Edge 4) 9992 (Vis 0 [9992]) 1000 997 (Vis 1000 [9992]) := takeChild (w:=3) (a:=0) (last:=992) (by decide) (by decide) h1 case_3_15
  have h3 : Walk (Edge 4) 9992 (Vis 0 [9992]) 1001 1997 (Vis 1000 [1997,9992]) := takeSub (y:=1997) h2 (by decide +kernel)
  have h4 : Walk (Edge 4) 9992 (Vis 0 [9992]) 2000 1996 (Vis 2000 [9992]) := takeChild (w:=3) (a:=1) (last:=997) (by decide) (by decide) h3 case_3_0
  have h5 : Walk (Edge 4) 9992 (Vis 0 [9992]) 2001 2996 (Vis 2000 [2996,9992]) := takeSub (y:=2996) h4 (by decide +kernel)
  have h6 : Walk (Edge 4) 9992 (Vis 0 [9992]) 3000 2997 (Vis 3000 [9992]) := takeChild (w:=3) (a:=2) (last:=996) (by decide) (by decide) h5 case_3_1
  have h7 : Walk (Edge 4) 9992 (Vis 0 [9992]) 3001 3997 (Vis 3000 [3997,9992]) := takeSub (y:=3997) h6 (by decide +kernel)
  have h8 : Walk (Edge 4) 9992 (Vis 0 [9992]) 4000 3996 (Vis 4000 [9992]) := takeChild (w:=3) (a:=3) (last:=997) (by decide) (by decide) h7 case_3_0
  have h9 : Walk (Edge 4) 9992 (Vis 0 [9992]) 4001 4996 (Vis 4000 [4996,9992]) := takeSub (y:=4996) h8 (by decide +kernel)
  have h10 : Walk (Edge 4) 9992 (Vis 0 [9992]) 5000 4997 (Vis 5000 [9992]) := takeChild (w:=3) (a:=4) (last:=996) (by decide) (by decide) h9 case_3_1
  have h11 : Walk (Edge 4) 9992 (Vis 0 [9992]) 5001 5997 (Vis 5000 [5997,9992]) := takeSub (y:=5997) h10 (by decide +kernel)
  have h12 : Walk (Edge 4) 9992 (Vis 0 [9992]) 6000 5996 (Vis 6000 [9992]) := takeChild (w:=3) (a:=5) (last:=997) (by decide) (by decide) h11 case_3_0
  have h13 : Walk (Edge 4) 9992 (Vis 0 [9992]) 6001 6996 (Vis 6000 [6996,9992]) := takeSub (y:=6996) h12 (by decide +kernel)
  have h14 : Walk (Edge 4) 9992 (Vis 0 [9992]) 7000 6997 (Vis 7000 [9992]) := takeChild (w:=3) (a:=6) (last:=996) (by decide) (by decide) h13 case_3_1
  have h15 : Walk (Edge 4) 9992 (Vis 0 [9992]) 7001 7997 (Vis 7000 [7997,9992]) := takeSub (y:=7997) h14 (by decide +kernel)
  have h16 : Walk (Edge 4) 9992 (Vis 0 [9992]) 8000 7996 (Vis 8000 [9992]) := takeChild (w:=3) (a:=7) (last:=997) (by decide) (by decide) h15 case_3_0
  have h17 : Walk (Edge 4) 9992 (Vis 0 [9992]) 8001 8996 (Vis 8000 [8996,9992]) := takeSub (y:=8996) h16 (by decide +kernel)
  have h18 : Walk (Edge 4) 9992 (Vis 0 [9992]) 9000 8997 (Vis 9000 [9992]) := takeChild (w:=3) (a:=8) (last:=996) (by decide) (by decide) h17 case_3_1
  have h19 : Walk (Edge 4) 9992 (Vis 0 [9992]) 9001 9997 (Vis 9000 [9997,9992]) := takeSub (y:=9997) h18 (by decide +kernel)
  have h20 : Walk (Edge 4) 9992 (Vis 0 [9992]) 9999 9996 (Vis 10000 []) := takeChild (w:=3) (a:=9) (last:=997) (by decide) (by decide) h19 case_3_16
  exact h20

theorem case_4_11 : Walk (Edge 4) 9996 (Vis 0 [9996,9992]) 9998 9995 (Vis 10000 []) := by
  have h0 : Walk (Edge 4) 9996 (Vis 0 [9996,9992]) 0 9996 (Vis 0 [9996,9992]) := .nil
  have h1 : Walk (Edge 4) 9996 (Vis 0 [9996,9992]) 1 996 (Vis 0 [996,9996,9992]) := takeSub (y:=996) h0 (by decide +kernel)
  have h2 : Walk (Edge 4) 9996 (Vis 0 [9996,9992]) 1000 997 (Vis 1000 [9996,9992]) := takeChild (w:=3) (a:=0) (last:=996) (by decide) (by decide) h1 case_3_1
  have h3 : Walk (Edge 4) 9996 (Vis 0 [9996,9992]) 1001 1997 (Vis 1000 [1997,9996,9992]) := takeSub (y:=1997) h2 (by decide +kernel)
  have h4 : Walk (Edge 4) 9996 (Vis 0 [9996,9992]) 2000 1996 (Vis 2000 [9996,9992]) := takeChild (w:=3) (a:=1) (last:=997) (by decide) (by decide) h3 case_3_0
  have h5 : Walk (Edge 4) 9996 (Vis 0 [9996,9992]) 2001 2996 (Vis 2000 [2996,9996,9992]) := takeSub (y:=2996) h4 (by decide +kernel)
  have h6 : Walk (Edge 4) 9996 (Vis 0 [9996,9992]) 3000 2997 (Vis 3000 [9996,9992]) := takeChild (w:=3) (a:=2) (last:=996) (by decide) (by decide) h5 case_3_1
  have h7 : Walk (Edge 4) 9996 (Vis 0 [9996,9992]) 3001 3997 (Vis 3000 [3997,9996,9992]) := takeSub (y:=3997) h6 (by decide +kernel)
  have h8 : Walk (Edge 4) 9996 (Vis 0 [9996,9992]) 4000 3996 (Vis 4000 [9996,9992]) := takeChild (w:=3) (a:=3) (last:=997) (by decide) (by decide) h7 case_3_0
  have h9 : Walk (Edge 4) 9996 (Vis 0 [9996,9992]) 4001 4996 (Vis 4000 [4996,9996,9992]) := takeSub (y:=4996) h8 (by decide +kernel)
  have h10 : Walk (Edge 4) 9996 (Vis 0 [9996,9992]) 5000 4997 (Vis 5000 [9996,9992]) := takeChild (w:=3) (a:=4) (last:=996) (by decide) (by decide) h9 case_3_1
  have h11 : Walk (Edge 4) 9996 (Vis 0 [9996,9992]) 5001 5997 (Vis 5000 [5997,9996,9992]) := takeSub (y:=5997) h10 (by decide +kernel)
  have h12 : Walk (Edge 4) 9996 (Vis 0 [9996,9992]) 6000 5996 (Vis 6000 [9996,9992]) := takeChild (w:=3) (a:=5) (last:=997) (by decide) (by decide) h11 case_3_0
  have h13 : Walk (Edge 4) 9996 (Vis 0 [9996,9992]) 6001 6996 (Vis 6000 [6996,9996,9992]) := takeSub (y:=6996) h12 (by decide +kernel)
  have h14 : Walk (Edge 4) 9996 (Vis 0 [9996,9992]) 7000 6997 (Vis 7000 [9996,9992]) := takeChild (w:=3) (a:=6) (last:=996) (by decide) (by decide) h13 case_3_1
  have h15 : Walk (Edge 4) 9996 (Vis 0 [9996,9992]) 7001 7997 (Vis 7000 [7997,9996,9992]) := takeSub (y:=7997) h14 (by decide +kernel)
  have h16 : Walk (Edge 4) 9996 (Vis 0 [9996,9992]) 8000 7996 (Vis 8000 [9996,9992]) := takeChild (w:=3) (a:=7) (last:=997) (by decide) (by decide) h15 case_3_0
  have h17 : Walk (Edge 4) 9996 (Vis 0 [9996,9992]) 8001 8996 (Vis 8000 [8996,9996,9992]) := takeSub (y:=8996) h16 (by decide +kernel)
  have h18 : Walk (Edge 4) 9996 (Vis 0 [9996,9992]) 9000 8997 (Vis 9000 [9996,9992]) := takeChild (w:=3) (a:=8) (last:=996) (by decide) (by decide) h17 case_3_1
  have h19 : Walk (Edge 4) 9996 (Vis 0 [9996,9992]) 9001 9997 (Vis 9000 [9997,9996,9992]) := takeSub (y:=9997) h18 (by decide +kernel)
  have h20 : Walk (Edge 4) 9996 (Vis 0 [9996,9992]) 9998 9995 (Vis 10000 []) := takeChild (w:=3) (a:=9) (last:=997) (by decide) (by decide) h19 case_3_17
  exact h20

theorem case_4_12 : Walk (Edge 4) 9996 (Vis 0 [9996,9995,9992]) 9997 9994 (Vis 10000 []) := by
  have h0 : Walk (Edge 4) 9996 (Vis 0 [9996,9995,9992]) 0 9996 (Vis 0 [9996,9995,9992]) := .nil
  have h1 : Walk (Edge 4) 9996 (Vis 0 [9996,9995,9992]) 1 996 (Vis 0 [996,9996,9995,9992]) := takeSub (y:=996) h0 (by decide +kernel)
  have h2 : Walk (Edge 4) 9996 (Vis 0 [9996,9995,9992]) 1000 997 (Vis 1000 [9996,9995,9992]) := takeChild (w:=3) (a:=0) (last:=996) (by decide) (by decide) h1 case_3_1
  have h3 : Walk (Edge 4) 9996 (Vis 0 [9996,9995,9992]) 1001 1997 (Vis 1000 [1997,9996,9995,9992]) := takeSub (y:=1997) h2 (by decide +kernel)
  have h4 : Walk (Edge 4) 9996 (Vis 0 [9996,9995,9992]) 2000 1996 (Vis 2000 [9996,9995,9992]) := takeChild (w:=3) (a:=1) (last:=997) (by decide) (by decide) h3 case_3_0
  have h5 : Walk (Edge 4) 9996 (Vis 0 [9996,9995,9992]) 2001 2996 (Vis 2000 [2996,9996,9995,9992]) := takeSub (y:=2996) h4 (by decide +kernel)
  have h6 : Walk (Edge 4) 9996 (Vis 0 [9996,9995,9992]) 3000 2997 (Vis 3000 [9996,9995,9992]) := takeChild (w:=3) (a:=2) (last:=996) (by decide) (by decide) h5 case_3_1
  have h7 : Walk (Edge 4) 9996 (Vis 0 [9996,9995,9992]) 3001 3997 (Vis 3000 [3997,9996,9995,9992]) := takeSub (y:=3997) h6 (by decide +kernel)
  have h8 : Walk (Edge 4) 9996 (Vis 0 [9996,9995,9992]) 4000 3996 (Vis 4000 [9996,9995,9992]) := takeChild (w:=3) (a:=3) (last:=997) (by decide) (by decide) h7 case_3_0
  have h9 : Walk (Edge 4) 9996 (Vis 0 [9996,9995,9992]) 4001 4996 (Vis 4000 [4996,9996,9995,9992]) := takeSub (y:=4996) h8 (by decide +kernel)
  have h10 : Walk (Edge 4) 9996 (Vis 0 [9996,9995,9992]) 5000 4997 (Vis 5000 [9996,9995,9992]) := takeChild (w:=3) (a:=4) (last:=996) (by decide) (by decide) h9 case_3_1
  have h11 : Walk (Edge 4) 9996 (Vis 0 [9996,9995,9992]) 5001 5997 (Vis 5000 [5997,9996,9995,9992]) := takeSub (y:=5997) h10 (by decide +kernel)
  have h12 : Walk (Edge 4) 9996 (Vis 0 [9996,9995,9992]) 6000 5996 (Vis 6000 [9996,9995,9992]) := takeChild (w:=3) (a:=5) (last:=997) (by decide) (by decide) h11 case_3_0
  have h13 : Walk (Edge 4) 9996 (Vis 0 [9996,9995,9992]) 6001 6996 (Vis 6000 [6996,9996,9995,9992]) := takeSub (y:=6996) h12 (by decide +kernel)
  have h14 : Walk (Edge 4) 9996 (Vis 0 [9996,9995,9992]) 7000 6997 (Vis 7000 [9996,9995,9992]) := takeChild (w:=3) (a:=6) (last:=996) (by decide) (by decide) h13 case_3_1
  have h15 : Walk (Edge 4) 9996 (Vis 0 [9996,9995,9992]) 7001 7997 (Vis 7000 [7997,9996,9995,9992]) := takeSub (y:=7997) h14 (by decide +kernel)
  have h16 : Walk (Edge 4) 9996 (Vis 0 [9996,9995,9992]) 8000 7996 (Vis 8000 [9996,9995,9992]) := takeChild (w:=3) (a:=7) (last:=997) (by decide) (by decide) h15 case_3_0
  have h17 : Walk (Edge 4) 9996 (Vis 0 [9996,9995,9992]) 8001 8996 (Vis 8000 [8996,9996,9995,9992]) := takeSub (y:=8996) h16 (by decide +kernel)
  have h18 : Walk (Edge 4) 9996 (Vis 0 [9996,9995,9992]) 9000 8997 (Vis 9000 [9996,9995,9992]) := takeChild (w:=3) (a:=8) (last:=996) (by decide) (by decide) h17 case_3_1
  have h19 : Walk (Edge 4) 9996 (Vis 0 [9996,9995,9992]) 9001 9997 (Vis 9000 [9997,9996,9995,9992]) := takeSub (y:=9997) h18 (by decide +kernel)
  have h20 : Walk (Edge 4) 9996 (Vis 0 [9996,9995,9992]) 9997 9994 (Vis 10000 []) := takeChild (w:=3) (a:=9) (last:=997) (by decide) (by decide) h19 case_3_18
  exact h20

theorem case_4_13 : Walk (Edge 4) 9996 (Vis 0 [9996,9995,9994,9992]) 9996 9993 (Vis 10000 []) := by
  have h0 : Walk (Edge 4) 9996 (Vis 0 [9996,9995,9994,9992]) 0 9996 (Vis 0 [9996,9995,9994,9992]) := .nil
  have h1 : Walk (Edge 4) 9996 (Vis 0 [9996,9995,9994,9992]) 1 996 (Vis 0 [996,9996,9995,9994,9992]) := takeSub (y:=996) h0 (by decide +kernel)
  have h2 : Walk (Edge 4) 9996 (Vis 0 [9996,9995,9994,9992]) 1000 997 (Vis 1000 [9996,9995,9994,9992]) := takeChild (w:=3) (a:=0) (last:=996) (by decide) (by decide) h1 case_3_1
  have h3 : Walk (Edge 4) 9996 (Vis 0 [9996,9995,9994,9992]) 1001 1997 (Vis 1000 [1997,9996,9995,9994,9992]) := takeSub (y:=1997) h2 (by decide +kernel)
  have h4 : Walk (Edge 4) 9996 (Vis 0 [9996,9995,9994,9992]) 2000 1996 (Vis 2000 [9996,9995,9994,9992]) := takeChild (w:=3) (a:=1) (last:=997) (by decide) (by decide) h3 case_3_0
  have h5 : Walk (Edge 4) 9996 (Vis 0 [9996,9995,9994,9992]) 2001 2996 (Vis 2000 [2996,9996,9995,9994,9992]) := takeSub (y:=2996) h4 (by decide +kernel)
  have h6 : Walk (Edge 4) 9996 (Vis 0 [9996,9995,9994,9992]) 3000 2997 (Vis 3000 [9996,9995,9994,9992]) := takeChild (w:=3) (a:=2) (last:=996) (by decide) (by decide) h5 case_3_1
  have h7 : Walk (Edge 4) 9996 (Vis 0 [9996,9995,9994,9992]) 3001 3997 (Vis 3000 [3997,9996,9995,9994,9992]) := takeSub (y:=3997) h6 (by decide +kernel)
  have h8 : Walk (Edge 4) 9996 (Vis 0 [9996,9995,9994,9992]) 4000 3996 (Vis 4000 [9996,9995,9994,9992]) := takeChild (w:=3) (a:=3) (last:=997) (by decide) (by decide) h7 case_3_0
  have h9 : Walk (Edge 4) 9996 (Vis 0 [9996,9995,9994,9992]) 4001 4996 (Vis 4000 [4996,9996,9995,9994,9992]) := takeSub (y:=4996) h8 (by decide +kernel)
  have h10 : Walk (Edge 4) 9996 (Vis 0 [9996,9995,9994,9992]) 5000 4997 (Vis 5000 [9996,9995,9994,9992]) := takeChild (w:=3) (a:=4) (last:=996) (by decide) (by decide) h9 case_3_1
  have h11 : Walk (Edge 4) 9996 (Vis 0 [9996,9995,9994,9992]) 5001 5997 (Vis 5000 [5997,9996,9995,9994,9992]) := takeSub (y:=5997) h10 (by decide +kernel)
  have h12 : Walk (Edge 4) 9996 (Vis 0 [9996,9995,9994,9992]) 6000 5996 (Vis 6000 [9996,9995,9994,9992]) := takeChild (w:=3) (a:=5) (last:=997) (by decide) (by decide) h11 case_3_0
  have h13 : Walk (Edge 4) 9996 (Vis 0 [9996,9995,9994,9992]) 6001 6996 (Vis 6000 [6996,9996,9995,9994,9992]) := takeSub (y:=6996) h12 (by decide +kernel)
  have h14 : Walk (Edge 4) 9996 (Vis 0 [9996,9995,9994,9992]) 7000 6997 (Vis 7000 [9996,9995,9994,9992]) := takeChild (w:=3) (a:=6) (last:=996) (by decide) (by decide) h13 case_3_1
  have h15 : Walk (Edge 4) 9996 (Vis 0 [9996,9995,9994,9992]) 7001 7997 (Vis 7000 [7997,9996,9995,9994,9992]) := takeSub (y:=7997) h14 (by decide +kernel)
  have h16 : Walk (Edge 4) 9996 (Vis 0 [9996,9995,9994,9992]) 8000 7996 (Vis 8000 [9996,9995,9994,9992]) := takeChild (w:=3) (a:=7) (last:=997) (by decide) (by decide) h15 case_3_0
  have h17 : Walk (Edge 4) 9996 (Vis 0 [9996,9995,9994,9992]) 8001 8996 (Vis 8000 [8996,9996,9995,9994,9992]) := takeSub (y:=8996) h16 (by decide +kernel)
  have h18 : Walk (Edge 4) 9996 (Vis 0 [9996,9995,9994,9992]) 9000 8997 (Vis 9000 [9996,9995,9994,9992]) := takeChild (w:=3) (a:=8) (last:=996) (by decide) (by decide) h17 case_3_1
  have h19 : Walk (Edge 4) 9996 (Vis 0 [9996,9995,9994,9992]) 9001 9997 (Vis 9000 [9997,9996,9995,9994,9992]) := takeSub (y:=9997) h18 (by decide +kernel)
  have h20 : Walk (Edge 4) 9996 (Vis 0 [9996,9995,9994,9992]) 9996 9993 (Vis 10000 []) := takeChild (w:=3) (a:=9) (last:=997) (by decide) (by decide) h19 case_3_19
  exact h20

end FixedPoint

-- Certified suffix walks of width 5

namespace FixedPoint
theorem case_5_0 : Walk (Edge 5) 99995 (Vis 0 [99995]) 99999 99994 (Vis 100000 []) := by
  have h0 : Walk (Edge 5) 99995 (Vis 0 [99995]) 0 99995 (Vis 0 [99995]) := .nil
  have h1 : Walk (Edge 5) 99995 (Vis 0 [99995]) 1 9995 (Vis 0 [9995,99995]) := takeSub (y:=9995) h0 (by decide +kernel)
  have h2 : Walk (Edge 5) 99995 (Vis 0 [99995]) 10000 9996 (Vis 10000 [99995]) := takeChild (w:=4) (a:=0) (last:=9995) (by decide) (by decide) h1 case_4_1
  have h3 : Walk (Edge 5) 99995 (Vis 0 [99995]) 10001 19996 (Vis 10000 [19996,99995]) := takeSub (y:=19996) h2 (by decide +kernel)
  have h4 : Walk (Edge 5) 99995 (Vis 0 [99995]) 20000 19995 (Vis 20000 [99995]) := takeChild (w:=4) (a:=1) (last:=9996) (by decide) (by decide) h3 case_4_0
  have h5 : Walk (Edge 5) 99995 (Vis 0 [99995]) 20001 29995 (Vis 20000 [29995,99995]) := takeSub (y:=29995) h4 (by decide +kernel)
  have h6 : Walk (Edge 5) 99995 (Vis 0 [99995]) 30000 29996 (Vis 30000 [99995]) := takeChild (w:=4) (a:=2) (last:=9995) (by decide) (by decide) h5 case_4_1
  have h7 : Walk (Edge 5) 99995 (Vis 0 [99995]) 30001 39996 (Vis 30000 [39996,99995]) := takeSub (y:=39996) h6 (by decide +kernel)
  have h8 : Walk (Edge 5) 99995 (Vis 0 [99995]) 40000 39995 (Vis 40000 [99995]) := takeChild (w:=4) (a:=3) (last:=9996) (by decide) (by decide) h7 case_4_0
  have h9 : Walk (Edge 5) 99995 (Vis 0 [99995]) 40001 49995 (Vis 40000 [49995,99995]) := takeSub (y:=49995) h8 (by decide +kernel)
  have h10 : Walk (Edge 5) 99995 (Vis 0 [99995]) 50000 49996 (Vis 50000 [99995]) := takeChild (w:=4) (a:=4) (last:=9995) (by decide) (by decide) h9 case_4_1
  have h11 : Walk (Edge 5) 99995 (Vis 0 [99995]) 50001 59996 (Vis 50000 [59996,99995]) := takeSub (y:=59996) h10 (by decide +kernel)
  have h12 : Walk (Edge 5) 99995 (Vis 0 [99995]) 60000 59995 (Vis 60000 [99995]) := takeChild (w:=4) (a:=5) (last:=9996) (by decide) (by decide) h11 case_4_0
  have h13 : Walk (Edge 5) 99995 (Vis 0 [99995]) 60001 69995 (Vis 60000 [69995,99995]) := takeSub (y:=69995) h12 (by decide +kernel)
  have h14 : Walk (Edge 5) 99995 (Vis 0 [99995]) 70000 69996 (Vis 70000 [99995]) := takeChild (w:=4) (a:=6) (last:=9995) (by decide) (by decide) h13 case_4_1
  have h15 : Walk (Edge 5) 99995 (Vis 0 [99995]) 70001 79996 (Vis 70000 [79996,99995]) := takeSub (y:=79996) h14 (by decide +kernel)
  have h16 : Walk (Edge 5) 99995 (Vis 0 [99995]) 80000 79995 (Vis 80000 [99995]) := takeChild (w:=4) (a:=7) (last:=9996) (by decide) (by decide) h15 case_4_0
  have h17 : Walk (Edge 5) 99995 (Vis 0 [99995]) 80001 89995 (Vis 80000 [89995,99995]) := takeSub (y:=89995) h16 (by decide +kernel)
  have h18 : Walk (Edge 5) 99995 (Vis 0 [99995]) 90000 89996 (Vis 90000 [99995]) := takeChild (w:=4) (a:=8) (last:=9995) (by decide) (by decide) h17 case_4_1
  have h19 : Walk (Edge 5) 99995 (Vis 0 [99995]) 90001 99996 (Vis 90000 [99996,99995]) := takeSub (y:=99996) h18 (by decide +kernel)
  have h20 : Walk (Edge 5) 99995 (Vis 0 [99995]) 99999 99994 (Vis 100000 []) := takeChild (w:=4) (a:=9) (last:=9996) (by decide) (by decide) h19 case_4_2
  exact h20

theorem case_5_1 : Walk (Edge 5) 99994 (Vis 0 [99994]) 99999 99995 (Vis 100000 []) := by
  have h0 : Walk (Edge 5) 99994 (Vis 0 [99994]) 0 99994 (Vis 0 [99994]) := .nil
  have h1 : Walk (Edge 5) 99994 (Vis 0 [99994]) 1 9994 (Vis 0 [9994,99994]) := takeSub (y:=9994) h0 (by decide +kernel)
  have h2 : Walk (Edge 5) 99994 (Vis 0 [99994]) 10000 9996 (Vis 10000 [99994]) := takeChild (w:=4) (a:=0) (last:=9994) (by decide) (by decide) h1 case_4_3
  have h3 : Walk (Edge 5) 99994 (Vis 0 [99994]) 10001 19996 (Vis 10000 [19996,99994]) := takeSub (y:=19996) h2 (by decide +kernel)
  have h4 : Walk (Edge 5) 99994 (Vis 0 [99994]) 20000 19995 (Vis 20000 [99994]) := takeChild (w:=4) (a:=1) (last:=9996) (by decide) (by decide) h3 case_4_0
  have h5 : Walk (Edge 5) 99994 (Vis 0 [99994]) 20001 29995 (Vis 20000 [29995,99994]) := takeSub (y:=29995) h4 (by decide +kernel)
  have h6 : Walk (Edge 5) 99994 (Vis 0 [99994]) 30000 29996 (Vis 30000 [99994]) := takeChild (w:=4) (a:=2) (last:=9995) (by decide) (by decide) h5 case_4_1
  have h7 : Walk (Edge 5) 99994 (Vis 0 [99994]) 30001 39996 (Vis 30000 [39996,99994]) := takeSub (y:=39996) h6 (by decide +kernel)
  have h8 : Walk (Edge 5) 99994 (Vis 0 [99994]) 40000 39995 (Vis 40000 [99994]) := takeChild (w:=4) (a:=3) (last:=9996) (by decide) (by decide) h7 case_4_0
  have h9 : Walk (Edge 5) 99994 (Vis 0 [99994]) 40001 49995 (Vis 40000 [49995,99994]) := takeSub (y:=49995) h8 (by decide +kernel)
  have h10 : Walk (Edge 5) 99994 (Vis 0 [99994]) 50000 49996 (Vis 50000 [99994]) := takeChild (w:=4) (a:=4) (last:=9995) (by decide) (by decide) h9 case_4_1
  have h11 : Walk (Edge 5) 99994 (Vis 0 [99994]) 50001 59996 (Vis 50000 [59996,99994]) := takeSub (y:=59996) h10 (by decide +kernel)
  have h12 : Walk (Edge 5) 99994 (Vis 0 [99994]) 60000 59995 (Vis 60000 [99994]) := takeChild (w:=4) (a:=5) (last:=9996) (by decide) (by decide) h11 case_4_0
  have h13 : Walk (Edge 5) 99994 (Vis 0 [99994]) 60001 69995 (Vis 60000 [69995,99994]) := takeSub (y:=69995) h12 (by decide +kernel)
  have h14 : Walk (Edge 5) 99994 (Vis 0 [99994]) 70000 69996 (Vis 70000 [99994]) := takeChild (w:=4) (a:=6) (last:=9995) (by decide) (by decide) h13 case_4_1
  have h15 : Walk (Edge 5) 99994 (Vis 0 [99994]) 70001 79996 (Vis 70000 [79996,99994]) := takeSub (y:=79996) h14 (by decide +kernel)
  have h16 : Walk (Edge 5) 99994 (Vis 0 [99994]) 80000 79995 (Vis 80000 [99994]) := takeChild (w:=4) (a:=7) (last:=9996) (by decide) (by decide) h15 case_4_0
  have h17 : Walk (Edge 5) 99994 (Vis 0 [99994]) 80001 89995 (Vis 80000 [89995,99994]) := takeSub (y:=89995) h16 (by decide +kernel)
  have h18 : Walk (Edge 5) 99994 (Vis 0 [99994]) 90000 89996 (Vis 90000 [99994]) := takeChild (w:=4) (a:=8) (last:=9995) (by decide) (by decide) h17 case_4_1
  have h19 : Walk (Edge 5) 99994 (Vis 0 [99994]) 90001 99996 (Vis 90000 [99996,99994]) := takeSub (y:=99996) h18 (by decide +kernel)
  have h20 : Walk (Edge 5) 99994 (Vis 0 [99994]) 99999 99995 (Vis 100000 []) := takeChild (w:=4) (a:=9) (last:=9996) (by decide) (by decide) h19 case_4_4
  exact h20

theorem case_5_2 : Walk (Edge 5) 99995 (Vis 0 [99995,99994]) 99998 99993 (Vis 100000 []) := by
  have h0 : Walk (Edge 5) 99995 (Vis 0 [99995,99994]) 0 99995 (Vis 0 [99995,99994]) := .nil
  have h1 : Walk (Edge 5) 99995 (Vis 0 [99995,99994]) 1 9995 (Vis 0 [9995,99995,99994]) := takeSub (y:=9995) h0 (by decide +kernel)
  have h2 : Walk (Edge 5) 99995 (Vis 0 [99995,99994]) 10000 9996 (Vis 10000 [99995,99994]) := takeChild (w:=4) (a:=0) (last:=9995) (by decide) (by decide) h1 case_4_1
  have h3 : Walk (Edge 5) 99995 (Vis 0 [99995,99994]) 10001 19996 (Vis 10000 [19996,99995,99994]) := takeSub (y:=19996) h2 (by decide +kernel)
  have h4 : Walk (Edge 5) 99995 (Vis 0 [99995,99994]) 20000 19995 (Vis 20000 [99995,99994]) := takeChild (w:=4) (a:=1) (last:=9996) (by decide) (by decide) h3 case_4_0
  have h5 : Walk (Edge 5) 99995 (Vis 0 [99995,99994]) 20001 29995 (Vis 20000 [29995,99995,99994]) := takeSub (y:=29995) h4 (by decide +kernel)
  have h6 : Walk (Edge 5) 99995 (Vis 0 [99995,99994]) 30000 29996 (Vis 30000 [99995,99994]) := takeChild (w:=4) (a:=2) (last:=9995) (by decide) (by decide) h5 case_4_1
  have h7 : Walk (Edge 5) 99995 (Vis 0 [99995,99994]) 30001 39996 (Vis 30000 [39996,99995,99994]) := takeSub (y:=39996) h6 (by decide +kernel)
  have h8 : Walk (Edge 5) 99995 (Vis 0 [99995,99994]) 40000 39995 (Vis 40000 [99995,99994]) := takeChild (w:=4) (a:=3) (last:=9996) (by decide) (by decide) h7 case_4_0
  have h9 : Walk (Edge 5) 99995 (Vis 0 [99995,99994]) 40001 49995 (Vis 40000 [49995,99995,99994]) := takeSub (y:=49995) h8 (by decide +kernel)
  have h10 : Walk (Edge 5) 99995 (Vis 0 [99995,99994]) 50000 49996 (Vis 50000 [99995,99994]) := takeChild (w:=4) (a:=4) (last:=9995) (by decide) (by decide) h9 case_4_1
  have h11 : Walk (Edge 5) 99995 (Vis 0 [99995,99994]) 50001 59996 (Vis 50000 [59996,99995,99994]) := takeSub (y:=59996) h10 (by decide +kernel)
  have h12 : Walk (Edge 5) 99995 (Vis 0 [99995,99994]) 60000 59995 (Vis 60000 [99995,99994]) := takeChild (w:=4) (a:=5) (last:=9996) (by decide) (by decide) h11 case_4_0
  have h13 : Walk (Edge 5) 99995 (Vis 0 [99995,99994]) 60001 69995 (Vis 60000 [69995,99995,99994]) := takeSub (y:=69995) h12 (by decide +kernel)
  have h14 : Walk (Edge 5) 99995 (Vis 0 [99995,99994]) 70000 69996 (Vis 70000 [99995,99994]) := takeChild (w:=4) (a:=6) (last:=9995) (by decide) (by decide) h13 case_4_1
  have h15 : Walk (Edge 5) 99995 (Vis 0 [99995,99994]) 70001 79996 (Vis 70000 [79996,99995,99994]) := takeSub (y:=79996) h14 (by decide +kernel)
  have h16 : Walk (Edge 5) 99995 (Vis 0 [99995,99994]) 80000 79995 (Vis 80000 [99995,99994]) := takeChild (w:=4) (a:=7) (last:=9996) (by decide) (by decide) h15 case_4_0
  have h17 : Walk (Edge 5) 99995 (Vis 0 [99995,99994]) 80001 89995 (Vis 80000 [89995,99995,99994]) := takeSub (y:=89995) h16 (by decide +kernel)
  have h18 : Walk (Edge 5) 99995 (Vis 0 [99995,99994]) 90000 89996 (Vis 90000 [99995,99994]) := takeChild (w:=4) (a:=8) (last:=9995) (by decide) (by decide) h17 case_4_1
  have h19 : Walk (Edge 5) 99995 (Vis 0 [99995,99994]) 90001 99996 (Vis 90000 [99996,99995,99994]) := takeSub (y:=99996) h18 (by decide +kernel)
  have h20 : Walk (Edge 5) 99995 (Vis 0 [99995,99994]) 99998 99993 (Vis 100000 []) := takeChild (w:=4) (a:=9) (last:=9996) (by decide) (by decide) h19 case_4_5
  exact h20

theorem case_5_3 : Walk (Edge 5) 99993 (Vis 0 [99993]) 99999 99995 (Vis 100000 []) := by
  have h0 : Walk (Edge 5) 99993 (Vis 0 [99993]) 0 99993 (Vis 0 [99993]) := .nil
  have h1 : Walk (Edge 5) 99993 (Vis 0 [99993]) 1 9993 (Vis 0 [9993,99993]) := takeSub (y:=9993) h0 (by decide +kernel)
  have h2 : Walk (Edge 5) 99993 (Vis 0 [99993]) 10000 9996 (Vis 10000 [99993]) := takeChild (w:=4) (a:=0) (last:=9993) (by decide) (by decide) h1 case_4_6
  have h3 : Walk (Edge 5) 99993 (Vis 0 [99993]) 10001 19996 (Vis 10000 [19996,99993]) := takeSub (y:=19996) h2 (by decide +kernel)
  have h4 : Walk (Edge 5) 99993 (Vis 0 [99993]) 20000 19995 (Vis 20000 [99993]) := takeChild (w:=4) (a:=1) (last:=9996) (by decide) (by decide) h3 case_4_0
  have h5 : Walk (Edge 5) 99993 (Vis 0 [99993]) 20001 29995 (Vis 20000 [29995,99993]) := takeSub (y:=29995) h4 (by decide +kernel)
  have h6 : Walk (Edge 5) 99993 (Vis 0 [99993]) 30000 29996 (Vis 30000 [99993]) := takeChild (w:=4) (a:=2) (last:=9995) (by decide) (by decide) h5 case_4_1
  have h7 : Walk (Edge 5) 99993 (Vis 0 [99993]) 30001 39996 (Vis 30000 [39996,99993]) := takeSub (y:=39996) h6 (by decide +kernel)
  have h8 : Walk (Edge 5) 99993 (Vis 0 [99993]) 40000 39995 (Vis 40000 [99993]) := takeChild (w:=4) (a:=3) (last:=9996) (by decide) (by decide) h7 case_4_0
  have h9 : Walk (Edge 5) 99993 (Vis 0 [99993]) 40001 49995 (Vis 40000 [49995,99993]) := takeSub (y:=49995) h8 (by decide +kernel)
  have h10 : Walk (Edge 5) 99993 (Vis 0 [99993]) 50000 49996 (Vis 50000 [99993]) := takeChild (w:=4) (a:=4) (last:=9995) (by decide) (by decide) h9 case_4_1
  have h11 : Walk (Edge 5) 99993 (Vis 0 [99993]) 50001 59996 (Vis 50000 [59996,99993]) := takeSub (y:=59996) h10 (by decide +kernel)
  have h12 : Walk (Edge 5) 99993 (Vis 0 [99993]) 60000 59995 (Vis 60000 [99993]) := takeChild (w:=4) (a:=5) (last:=9996) (by decide) (by decide) h11 case_4_0
  have h13 : Walk (Edge 5) 99993 (Vis 0 [99993]) 60001 69995 (Vis 60000 [69995,99993]) := takeSub (y:=69995) h12 (by decide +kernel)
  have h14 : Walk (Edge 5) 99993 (Vis 0 [99993]) 70000 69996 (Vis 70000 [99993]) := takeChild (w:=4) (a:=6) (last:=9995) (by decide) (by decide) h13 case_4_1
  have h15 : Walk (Edge 5) 99993 (Vis 0 [99993]) 70001 79996 (Vis 70000 [79996,99993]) := takeSub (y:=79996) h14 (by decide +kernel)
  have h16 : Walk (Edge 5) 99993 (Vis 0 [99993]) 80000 79995 (Vis 80000 [99993]) := takeChild (w:=4) (a:=7) (last:=9996) (by decide) (by decide) h15 case_4_0
  have h17 : Walk (Edge 5) 99993 (Vis 0 [99993]) 80001 89995 (Vis 80000 [89995,99993]) := takeSub (y:=89995) h16 (by decide +kernel)
  have h18 : Walk (Edge 5) 99993 (Vis 0 [99993]) 90000 89996 (Vis 90000 [99993]) := takeChild (w:=4) (a:=8) (last:=9995) (by decide) (by decide) h17 case_4_1
  have h19 : Walk (Edge 5) 99993 (Vis 0 [99993]) 90001 99996 (Vis 90000 [99996,99993]) := takeSub (y:=99996) h18 (by decide +kernel)
  have h20 : Walk (Edge 5) 99993 (Vis 0 [99993]) 99999 99995 (Vis 100000 []) := takeChild (w:=4) (a:=9) (last:=9996) (by decide) (by decide) h19 case_4_7
  exact h20

theorem case_5_4 : Walk (Edge 5) 99995 (Vis 0 [99995,99993]) 99998 99994 (Vis 100000 []) := by
  have h0 : Walk (Edge 5) 99995 (Vis 0 [99995,99993]) 0 99995 (Vis 0 [99995,99993]) := .nil
  have h1 : Walk (Edge 5) 99995 (Vis 0 [99995,99993]) 1 9995 (Vis 0 [9995,99995,99993]) := takeSub (y:=9995) h0 (by decide +kernel)
  have h2 : Walk (Edge 5) 99995 (Vis 0 [99995,99993]) 10000 9996 (Vis 10000 [99995,99993]) := takeChild (w:=4) (a:=0) (last:=9995) (by decide) (by decide) h1 case_4_1
  have h3 : Walk (Edge 5) 99995 (Vis 0 [99995,99993]) 10001 19996 (Vis 10000 [19996,99995,99993]) := takeSub (y:=19996) h2 (by decide +kernel)
  have h4 : Walk (Edge 5) 99995 (Vis 0 [99995,99993]) 20000 19995 (Vis 20000 [99995,99993]) := takeChild (w:=4) (a:=1) (last:=9996) (by decide) (by decide) h3 case_4_0
  have h5 : Walk (Edge 5) 99995 (Vis 0 [99995,99993]) 20001 29995 (Vis 20000 [29995,99995,99993]) := takeSub (y:=29995) h4 (by decide +kernel)
  have h6 : Walk (Edge 5) 99995 (Vis 0 [99995,99993]) 30000 29996 (Vis 30000 [99995,99993]) := takeChild (w:=4) (a:=2) (last:=9995) (by decide) (by decide) h5 case_4_1
  have h7 : Walk (Edge 5) 99995 (Vis 0 [99995,99993]) 30001 39996 (Vis 30000 [39996,99995,99993]) := takeSub (y:=39996) h6 (by decide +kernel)
  have h8 : Walk (Edge 5) 99995 (Vis 0 [99995,99993]) 40000 39995 (Vis 40000 [99995,99993]) := takeChild (w:=4) (a:=3) (last:=9996) (by decide) (by decide) h7 case_4_0
  have h9 : Walk (Edge 5) 99995 (Vis 0 [99995,99993]) 40001 49995 (Vis 40000 [49995,99995,99993]) := takeSub (y:=49995) h8 (by decide +kernel)
  have h10 : Walk (Edge 5) 99995 (Vis 0 [99995,99993]) 50000 49996 (Vis 50000 [99995,99993]) := takeChild (w:=4) (a:=4) (last:=9995) (by decide) (by decide) h9 case_4_1
  have h11 : Walk (Edge 5) 99995 (Vis 0 [99995,99993]) 50001 59996 (Vis 50000 [59996,99995,99993]) := takeSub (y:=59996) h10 (by decide +kernel)
  have h12 : Walk (Edge 5) 99995 (Vis 0 [99995,99993]) 60000 59995 (Vis 60000 [99995,99993]) := takeChild (w:=4) (a:=5) (last:=9996) (by decide) (by decide) h11 case_4_0
  have h13 : Walk (Edge 5) 99995 (Vis 0 [99995,99993]) 60001 69995 (Vis 60000 [69995,99995,99993]) := takeSub (y:=69995) h12 (by decide +kernel)
  have h14 : Walk (Edge 5) 99995 (Vis 0 [99995,99993]) 70000 69996 (Vis 70000 [99995,99993]) := takeChild (w:=4) (a:=6) (last:=9995) (by decide) (by decide) h13 case_4_1
  have h15 : Walk (Edge 5) 99995 (Vis 0 [99995,99993]) 70001 79996 (Vis 70000 [79996,99995,99993]) := takeSub (y:=79996) h14 (by decide +kernel)
  have h16 : Walk (Edge 5) 99995 (Vis 0 [99995,99993]) 80000 79995 (Vis 80000 [99995,99993]) := takeChild (w:=4) (a:=7) (last:=9996) (by decide) (by decide) h15 case_4_0
  have h17 : Walk (Edge 5) 99995 (Vis 0 [99995,99993]) 80001 89995 (Vis 80000 [89995,99995,99993]) := takeSub (y:=89995) h16 (by decide +kernel)
  have h18 : Walk (Edge 5) 99995 (Vis 0 [99995,99993]) 90000 89996 (Vis 90000 [99995,99993]) := takeChild (w:=4) (a:=8) (last:=9995) (by decide) (by decide) h17 case_4_1
  have h19 : Walk (Edge 5) 99995 (Vis 0 [99995,99993]) 90001 99996 (Vis 90000 [99996,99995,99993]) := takeSub (y:=99996) h18 (by decide +kernel)
  have h20 : Walk (Edge 5) 99995 (Vis 0 [99995,99993]) 99998 99994 (Vis 100000 []) := takeChild (w:=4) (a:=9) (last:=9996) (by decide) (by decide) h19 case_4_8
  exact h20

theorem case_5_5 : Walk (Edge 5) 99995 (Vis 0 [99995,99994,99993]) 99997 99992 (Vis 100000 []) := by
  have h0 : Walk (Edge 5) 99995 (Vis 0 [99995,99994,99993]) 0 99995 (Vis 0 [99995,99994,99993]) := .nil
  have h1 : Walk (Edge 5) 99995 (Vis 0 [99995,99994,99993]) 1 9995 (Vis 0 [9995,99995,99994,99993]) := takeSub (y:=9995) h0 (by decide +kernel)
  have h2 : Walk (Edge 5) 99995 (Vis 0 [99995,99994,99993]) 10000 9996 (Vis 10000 [99995,99994,99993]) := takeChild (w:=4) (a:=0) (last:=9995) (by decide) (by decide) h1 case_4_1
  have h3 : Walk (Edge 5) 99995 (Vis 0 [99995,99994,99993]) 10001 19996 (Vis 10000 [19996,99995,99994,99993]) := takeSub (y:=19996) h2 (by decide +kernel)
  have h4 : Walk (Edge 5) 99995 (Vis 0 [99995,99994,99993]) 20000 19995 (Vis 20000 [99995,99994,99993]) := takeChild (w:=4) (a:=1) (last:=9996) (by decide) (by decide) h3 case_4_0
  have h5 : Walk (Edge 5) 99995 (Vis 0 [99995,99994,99993]) 20001 29995 (Vis 20000 [29995,99995,99994,99993]) := takeSub (y:=29995) h4 (by decide +kernel)
  have h6 : Walk (Edge 5) 99995 (Vis 0 [99995,99994,99993]) 30000 29996 (Vis 30000 [99995,99994,99993]) := takeChild (w:=4) (a:=2) (last:=9995) (by decide) (by decide) h5 case_4_1
  have h7 : Walk (Edge 5) 99995 (Vis 0 [99995,99994,99993]) 30001 39996 (Vis 30000 [39996,99995,99994,99993]) := takeSub (y:=39996) h6 (by decide +kernel)
  have h8 : Walk (Edge 5) 99995 (Vis 0 [99995,99994,99993]) 40000 39995 (Vis 40000 [99995,99994,99993]) := takeChild (w:=4) (a:=3) (last:=9996) (by decide) (by decide) h7 case_4_0
  have h9 : Walk (Edge 5) 99995 (Vis 0 [99995,99994,99993]) 40001 49995 (Vis 40000 [49995,99995,99994,99993]) := takeSub (y:=49995) h8 (by decide +kernel)
  have h10 : Walk (Edge 5) 99995 (Vis 0 [99995,99994,99993]) 50000 49996 (Vis 50000 [99995,99994,99993]) := takeChild (w:=4) (a:=4) (last:=9995) (by decide) (by decide) h9 case_4_1
  have h11 : Walk (Edge 5) 99995 (Vis 0 [99995,99994,99993]) 50001 59996 (Vis 50000 [59996,99995,99994,99993]) := takeSub (y:=59996) h10 (by decide +kernel)
  have h12 : Walk (Edge 5) 99995 (Vis 0 [99995,99994,99993]) 60000 59995 (Vis 60000 [99995,99994,99993]) := takeChild (w:=4) (a:=5) (last:=9996) (by decide) (by decide) h11 case_4_0
  have h13 : Walk (Edge 5) 99995 (Vis 0 [99995,99994,99993]) 60001 69995 (Vis 60000 [69995,99995,99994,99993]) := takeSub (y:=69995) h12 (by decide +kernel)
  have h14 : Walk (Edge 5) 99995 (Vis 0 [99995,99994,99993]) 70000 69996 (Vis 70000 [99995,99994,99993]) := takeChild (w:=4) (a:=6) (last:=9995) (by decide) (by decide) h13 case_4_1
  have h15 : Walk (Edge 5) 99995 (Vis 0 [99995,99994,99993]) 70001 79996 (Vis 70000 [79996,99995,99994,99993]) := takeSub (y:=79996) h14 (by decide +kernel)
  have h16 : Walk (Edge 5) 99995 (Vis 0 [99995,99994,99993]) 80000 79995 (Vis 80000 [99995,99994,99993]) := takeChild (w:=4) (a:=7) (last:=9996) (by decide) (by decide) h15 case_4_0
  have h17 : Walk (Edge 5) 99995 (Vis 0 [99995,99994,99993]) 80001 89995 (Vis 80000 [89995,99995,99994,99993]) := takeSub (y:=89995) h16 (by decide +kernel)
  have h18 : Walk (Edge 5) 99995 (Vis 0 [99995,99994,99993]) 90000 89996 (Vis 90000 [99995,99994,99993]) := takeChild (w:=4) (a:=8) (last:=9995) (by decide) (by decide) h17 case_4_1
  have h19 : Walk (Edge 5) 99995 (Vis 0 [99995,99994,99993]) 90001 99996 (Vis 90000 [99996,99995,99994,99993]) := takeSub (y:=99996) h18 (by decide +kernel)
  have h20 : Walk (Edge 5) 99995 (Vis 0 [99995,99994,99993]) 99997 99992 (Vis 100000 []) := takeChild (w:=4) (a:=9) (last:=9996) (by decide) (by decide) h19 case_4_9
  exact h20

theorem case_5_6 : Walk (Edge 5) 99992 (Vis 0 [99992]) 99999 99995 (Vis 100000 []) := by
  have h0 : Walk (Edge 5) 99992 (Vis 0 [99992]) 0 99992 (Vis 0 [99992]) := .nil
  have h1 : Walk (Edge 5) 99992 (Vis 0 [99992]) 1 9992 (Vis 0 [9992,99992]) := takeSub (y:=9992) h0 (by decide +kernel)
  have h2 : Walk (Edge 5) 99992 (Vis 0 [99992]) 10000 9996 (Vis 10000 [99992]) := takeChild (w:=4) (a:=0) (last:=9992) (by decide) (by decide) h1 case_4_10
  have h3 : Walk (Edge 5) 99992 (Vis 0 [99992]) 10001 19996 (Vis 10000 [19996,99992]) := takeSub (y:=19996) h2 (by decide +kernel)
  have h4 : Walk (Edge 5) 99992 (Vis 0 [99992]) 20000 19995 (Vis 20000 [99992]) := takeChild (w:=4) (a:=1) (last:=9996) (by decide) (by decide) h3 case_4_0
  have h5 : Walk (Edge 5) 99992 (Vis 0 [99992]) 20001 29995 (Vis 20000 [29995,99992]) := takeSub (y:=29995) h4 (by decide +kernel)
  have h6 : Walk (Edge 5) 99992 (Vis 0 [99992]) 30000 29996 (Vis 30000 [99992]) := takeChild (w:=4) (a:=2) (last:=9995) (by decide) (by decide) h5 case_4_1
  have h7 : Walk (Edge 5) 99992 (Vis 0 [99992]) 30001 39996 (Vis 30000 [39996,99992]) := takeSub (y:=39996) h6 (by decide +kernel)
  have h8 : Walk (Edge 5) 99992 (Vis 0 [99992]) 40000 39995 (Vis 40000 [99992]) := takeChild (w:=4) (a:=3) (last:=9996) (by decide) (by decide) h7 case_4_0
  have h9 : Walk (Edge 5) 99992 (Vis 0 [99992]) 40001 49995 (Vis 40000 [49995,99992]) := takeSub (y:=49995) h8 (by decide +kernel)
  have h10 : Walk (Edge 5) 99992 (Vis 0 [99992]) 50000 49996 (Vis 50000 [99992]) := takeChild (w:=4) (a:=4) (last:=9995) (by decide) (by decide) h9 case_4_1
  have h11 : Walk (Edge 5) 99992 (Vis 0 [99992]) 50001 59996 (Vis 50000 [59996,99992]) := takeSub (y:=59996) h10 (by decide +kernel)
  have h12 : Walk (Edge 5) 99992 (Vis 0 [99992]) 60000 59995 (Vis 60000 [99992]) := takeChild (w:=4) (a:=5) (last:=9996) (by decide) (by decide) h11 case_4_0
  have h13 : Walk (Edge 5) 99992 (Vis 0 [99992]) 60001 69995 (Vis 60000 [69995,99992]) := takeSub (y:=69995) h12 (by decide +kernel)
  have h14 : Walk (Edge 5) 99992 (Vis 0 [99992]) 70000 69996 (Vis 70000 [99992]) := takeChild (w:=4) (a:=6) (last:=9995) (by decide) (by decide) h13 case_4_1
  have h15 : Walk (Edge 5) 99992 (Vis 0 [99992]) 70001 79996 (Vis 70000 [79996,99992]) := takeSub (y:=79996) h14 (by decide +kernel)
  have h16 : Walk (Edge 5) 99992 (Vis 0 [99992]) 80000 79995 (Vis 80000 [99992]) := takeChild (w:=4) (a:=7) (last:=9996) (by decide) (by decide) h15 case_4_0
  have h17 : Walk (Edge 5) 99992 (Vis 0 [99992]) 80001 89995 (Vis 80000 [89995,99992]) := takeSub (y:=89995) h16 (by decide +kernel)
  have h18 : Walk (Edge 5) 99992 (Vis 0 [99992]) 90000 89996 (Vis 90000 [99992]) := takeChild (w:=4) (a:=8) (last:=9995) (by decide) (by decide) h17 case_4_1
  have h19 : Walk (Edge 5) 99992 (Vis 0 [99992]) 90001 99996 (Vis 90000 [99996,99992]) := takeSub (y:=99996) h18 (by decide +kernel)
  have h20 : Walk (Edge 5) 99992 (Vis 0 [99992]) 99999 99995 (Vis 100000 []) := takeChild (w:=4) (a:=9) (last:=9996) (by decide) (by decide) h19 case_4_11
  exact h20

theorem case_5_7 : Walk (Edge 5) 99995 (Vis 0 [99995,99992]) 99998 99994 (Vis 100000 []) := by
  have h0 : Walk (Edge 5) 99995 (Vis 0 [99995,99992]) 0 99995 (Vis 0 [99995,99992]) := .nil
  have h1 : Walk (Edge 5) 99995 (Vis 0 [99995,99992]) 1 9995 (Vis 0 [9995,99995,99992]) := takeSub (y:=9995) h0 (by decide +kernel)
  have h2 : Walk (Edge 5) 99995 (Vis 0 [99995,99992]) 10000 9996 (Vis 10000 [99995,99992]) := takeChild (w:=4) (a:=0) (last:=9995) (by decide) (by decide) h1 case_4_1
  have h3 : Walk (Edge 5) 99995 (Vis 0 [99995,99992]) 10001 19996 (Vis 10000 [19996,99995,99992]) := takeSub (y:=19996) h2 (by decide +kernel)
  have h4 : Walk (Edge 5) 99995 (Vis 0 [99995,99992]) 20000 19995 (Vis 20000 [99995,99992]) := takeChild (w:=4) (a:=1) (last:=9996) (by decide) (by decide) h3 case_4_0
  have h5 : Walk (Edge 5) 99995 (Vis 0 [99995,99992]) 20001 29995 (Vis 20000 [29995,99995,99992]) := takeSub (y:=29995) h4 (by decide +kernel)
  have h6 : Walk (Edge 5) 99995 (Vis 0 [99995,99992]) 30000 29996 (Vis 30000 [99995,99992]) := takeChild (w:=4) (a:=2) (last:=9995) (by decide) (by decide) h5 case_4_1
  have h7 : Walk (Edge 5) 99995 (Vis 0 [99995,99992]) 30001 39996 (Vis 30000 [39996,99995,99992]) := takeSub (y:=39996) h6 (by decide +kernel)
  have h8 : Walk (Edge 5) 99995 (Vis 0 [99995,99992]) 40000 39995 (Vis 40000 [99995,99992]) := takeChild (w:=4) (a:=3) (last:=9996) (by decide) (by decide) h7 case_4_0
  have h9 : Walk (Edge 5) 99995 (Vis 0 [99995,99992]) 40001 49995 (Vis 40000 [49995,99995,99992]) := takeSub (y:=49995) h8 (by decide +kernel)
  have h10 : Walk (Edge 5) 99995 (Vis 0 [99995,99992]) 50000 49996 (Vis 50000 [99995,99992]) := takeChild (w:=4) (a:=4) (last:=9995) (by decide) (by decide) h9 case_4_1
  have h11 : Walk (Edge 5) 99995 (Vis 0 [99995,99992]) 50001 59996 (Vis 50000 [59996,99995,99992]) := takeSub (y:=59996) h10 (by decide +kernel)
  have h12 : Walk (Edge 5) 99995 (Vis 0 [99995,99992]) 60000 59995 (Vis 60000 [99995,99992]) := takeChild (w:=4) (a:=5) (last:=9996) (by decide) (by decide) h11 case_4_0
  have h13 : Walk (Edge 5) 99995 (Vis 0 [99995,99992]) 60001 69995 (Vis 60000 [69995,99995,99992]) := takeSub (y:=69995) h12 (by decide +kernel)
  have h14 : Walk (Edge 5) 99995 (Vis 0 [99995,99992]) 70000 69996 (Vis 70000 [99995,99992]) := takeChild (w:=4) (a:=6) (last:=9995) (by decide) (by decide) h13 case_4_1
  have h15 : Walk (Edge 5) 99995 (Vis 0 [99995,99992]) 70001 79996 (Vis 70000 [79996,99995,99992]) := takeSub (y:=79996) h14 (by decide +kernel)
  have h16 : Walk (Edge 5) 99995 (Vis 0 [99995,99992]) 80000 79995 (Vis 80000 [99995,99992]) := takeChild (w:=4) (a:=7) (last:=9996) (by decide) (by decide) h15 case_4_0
  have h17 : Walk (Edge 5) 99995 (Vis 0 [99995,99992]) 80001 89995 (Vis 80000 [89995,99995,99992]) := takeSub (y:=89995) h16 (by decide +kernel)
  have h18 : Walk (Edge 5) 99995 (Vis 0 [99995,99992]) 90000 89996 (Vis 90000 [99995,99992]) := takeChild (w:=4) (a:=8) (last:=9995) (by decide) (by decide) h17 case_4_1
  have h19 : Walk (Edge 5) 99995 (Vis 0 [99995,99992]) 90001 99996 (Vis 90000 [99996,99995,99992]) := takeSub (y:=99996) h18 (by decide +kernel)
  have h20 : Walk (Edge 5) 99995 (Vis 0 [99995,99992]) 99998 99994 (Vis 100000 []) := takeChild (w:=4) (a:=9) (last:=9996) (by decide) (by decide) h19 case_4_12
  exact h20

theorem case_5_8 : Walk (Edge 5) 99995 (Vis 0 [99995,99994,99992]) 99997 99993 (Vis 100000 []) := by
  have h0 : Walk (Edge 5) 99995 (Vis 0 [99995,99994,99992]) 0 99995 (Vis 0 [99995,99994,99992]) := .nil
  have h1 : Walk (Edge 5) 99995 (Vis 0 [99995,99994,99992]) 1 9995 (Vis 0 [9995,99995,99994,99992]) := takeSub (y:=9995) h0 (by decide +kernel)
  have h2 : Walk (Edge 5) 99995 (Vis 0 [99995,99994,99992]) 10000 9996 (Vis 10000 [99995,99994,99992]) := takeChild (w:=4) (a:=0) (last:=9995) (by decide) (by decide) h1 case_4_1
  have h3 : Walk (Edge 5) 99995 (Vis 0 [99995,99994,99992]) 10001 19996 (Vis 10000 [19996,99995,99994,99992]) := takeSub (y:=19996) h2 (by decide +kernel)
  have h4 : Walk (Edge 5) 99995 (Vis 0 [99995,99994,99992]) 20000 19995 (Vis 20000 [99995,99994,99992]) := takeChild (w:=4) (a:=1) (last:=9996) (by decide) (by decide) h3 case_4_0
  have h5 : Walk (Edge 5) 99995 (Vis 0 [99995,99994,99992]) 20001 29995 (Vis 20000 [29995,99995,99994,99992]) := takeSub (y:=29995) h4 (by decide +kernel)
  have h6 : Walk (Edge 5) 99995 (Vis 0 [99995,99994,99992]) 30000 29996 (Vis 30000 [99995,99994,99992]) := takeChild (w:=4) (a:=2) (last:=9995) (by decide) (by decide) h5 case_4_1
  have h7 : Walk (Edge 5) 99995 (Vis 0 [99995,99994,99992]) 30001 39996 (Vis 30000 [39996,99995,99994,99992]) := takeSub (y:=39996) h6 (by decide +kernel)
  have h8 : Walk (Edge 5) 99995 (Vis 0 [99995,99994,99992]) 40000 39995 (Vis 40000 [99995,99994,99992]) := takeChild (w:=4) (a:=3) (last:=9996) (by decide) (by decide) h7 case_4_0
  have h9 : Walk (Edge 5) 99995 (Vis 0 [99995,99994,99992]) 40001 49995 (Vis 40000 [49995,99995,99994,99992]) := takeSub (y:=49995) h8 (by decide +kernel)
  have h10 : Walk (Edge 5) 99995 (Vis 0 [99995,99994,99992]) 50000 49996 (Vis 50000 [99995,99994,99992]) := takeChild (w:=4) (a:=4) (last:=9995) (by decide) (by decide) h9 case_4_1
  have h11 : Walk (Edge 5) 99995 (Vis 0 [99995,99994,99992]) 50001 59996 (Vis 50000 [59996,99995,99994,99992]) := takeSub (y:=59996) h10 (by decide +kernel)
  have h12 : Walk (Edge 5) 99995 (Vis 0 [99995,99994,99992]) 60000 59995 (Vis 60000 [99995,99994,99992]) := takeChild (w:=4) (a:=5) (last:=9996) (by decide) (by decide) h11 case_4_0
  have h13 : Walk (Edge 5) 99995 (Vis 0 [99995,99994,99992]) 60001 69995 (Vis 60000 [69995,99995,99994,99992]) := takeSub (y:=69995) h12 (by decide +kernel)
  have h14 : Walk (Edge 5) 99995 (Vis 0 [99995,99994,99992]) 70000 69996 (Vis 70000 [99995,99994,99992]) := takeChild (w:=4) (a:=6) (last:=9995) (by decide) (by decide) h13 case_4_1
  have h15 : Walk (Edge 5) 99995 (Vis 0 [99995,99994,99992]) 70001 79996 (Vis 70000 [79996,99995,99994,99992]) := takeSub (y:=79996) h14 (by decide +kernel)
  have h16 : Walk (Edge 5) 99995 (Vis 0 [99995,99994,99992]) 80000 79995 (Vis 80000 [99995,99994,99992]) := takeChild (w:=4) (a:=7) (last:=9996) (by decide) (by decide) h15 case_4_0
  have h17 : Walk (Edge 5) 99995 (Vis 0 [99995,99994,99992]) 80001 89995 (Vis 80000 [89995,99995,99994,99992]) := takeSub (y:=89995) h16 (by decide +kernel)
  have h18 : Walk (Edge 5) 99995 (Vis 0 [99995,99994,99992]) 90000 89996 (Vis 90000 [99995,99994,99992]) := takeChild (w:=4) (a:=8) (last:=9995) (by decide) (by decide) h17 case_4_1
  have h19 : Walk (Edge 5) 99995 (Vis 0 [99995,99994,99992]) 90001 99996 (Vis 90000 [99996,99995,99994,99992]) := takeSub (y:=99996) h18 (by decide +kernel)
  have h20 : Walk (Edge 5) 99995 (Vis 0 [99995,99994,99992]) 99997 99993 (Vis 100000 []) := takeChild (w:=4) (a:=9) (last:=9996) (by decide) (by decide) h19 case_4_13
  exact h20

end FixedPoint

-- Certified suffix walks of width 6

namespace FixedPoint
theorem case_6_0 : Walk (Edge 6) 999994 (Vis 0 [999994]) 999999 999993 (Vis 1000000 []) := by
  have h0 : Walk (Edge 6) 999994 (Vis 0 [999994]) 0 999994 (Vis 0 [999994]) := .nil
  have h1 : Walk (Edge 6) 999994 (Vis 0 [999994]) 1 99994 (Vis 0 [99994,999994]) := takeSub (y:=99994) h0 (by decide +kernel)
  have h2 : Walk (Edge 6) 999994 (Vis 0 [999994]) 100000 99995 (Vis 100000 [999994]) := takeChild (w:=5) (a:=0) (last:=99994) (by decide) (by decide) h1 case_5_1
  have h3 : Walk (Edge 6) 999994 (Vis 0 [999994]) 100001 199995 (Vis 100000 [199995,999994]) := takeSub (y:=199995) h2 (by decide +kernel)
  have h4 : Walk (Edge 6) 999994 (Vis 0 [999994]) 200000 199994 (Vis 200000 [999994]) := takeChild (w:=5) (a:=1) (last:=99995) (by decide) (by decide) h3 case_5_0
  have h5 : Walk (Edge 6) 999994 (Vis 0 [999994]) 200001 299994 (Vis 200000 [299994,999994]) := takeSub (y:=299994) h4 (by decide +kernel)
  have h6 : Walk (Edge 6) 999994 (Vis 0 [999994]) 300000 299995 (Vis 300000 [999994]) := takeChild (w:=5) (a:=2) (last:=99994) (by decide) (by decide) h5 case_5_1
  have h7 : Walk (Edge 6) 999994 (Vis 0 [999994]) 300001 399995 (Vis 300000 [399995,999994]) := takeSub (y:=399995) h6 (by decide +kernel)
  have h8 : Walk (Edge 6) 999994 (Vis 0 [999994]) 400000 399994 (Vis 400000 [999994]) := takeChild (w:=5) (a:=3) (last:=99995) (by decide) (by decide) h7 case_5_0
  have h9 : Walk (Edge 6) 999994 (Vis 0 [999994]) 400001 499994 (Vis 400000 [499994,999994]) := takeSub (y:=499994) h8 (by decide +kernel)
  have h10 : Walk (Edge 6) 999994 (Vis 0 [999994]) 500000 499995 (Vis 500000 [999994]) := takeChild (w:=5) (a:=4) (last:=99994) (by decide) (by decide) h9 case_5_1
  have h11 : Walk (Edge 6) 999994 (Vis 0 [999994]) 500001 599995 (Vis 500000 [599995,999994]) := takeSub (y:=599995) h10 (by decide +kernel)
  have h12 : Walk (Edge 6) 999994 (Vis 0 [999994]) 600000 599994 (Vis 600000 [999994]) := takeChild (w:=5) (a:=5) (last:=99995) (by decide) (by decide) h11 case_5_0
  have h13 : Walk (Edge 6) 999994 (Vis 0 [999994]) 600001 699994 (Vis 600000 [699994,999994]) := takeSub (y:=699994) h12 (by decide +kernel)
  have h14 : Walk (Edge 6) 999994 (Vis 0 [999994]) 700000 699995 (Vis 700000 [999994]) := takeChild (w:=5) (a:=6) (last:=99994) (by decide) (by decide) h13 case_5_1
  have h15 : Walk (Edge 6) 999994 (Vis 0 [999994]) 700001 799995 (Vis 700000 [799995,999994]) := takeSub (y:=799995) h14 (by decide +kernel)
  have h16 : Walk (Edge 6) 999994 (Vis 0 [999994]) 800000 799994 (Vis 800000 [999994]) := takeChild (w:=5) (a:=7) (last:=99995) (by decide) (by decide) h15 case_5_0
  have h17 : Walk (Edge 6) 999994 (Vis 0 [999994]) 800001 899994 (Vis 800000 [899994,999994]) := takeSub (y:=899994) h16 (by decide +kernel)
  have h18 : Walk (Edge 6) 999994 (Vis 0 [999994]) 900000 899995 (Vis 900000 [999994]) := takeChild (w:=5) (a:=8) (last:=99994) (by decide) (by decide) h17 case_5_1
  have h19 : Walk (Edge 6) 999994 (Vis 0 [999994]) 900001 999995 (Vis 900000 [999995,999994]) := takeSub (y:=999995) h18 (by decide +kernel)
  have h20 : Walk (Edge 6) 999994 (Vis 0 [999994]) 999999 999993 (Vis 1000000 []) := takeChild (w:=5) (a:=9) (last:=99995) (by decide) (by decide) h19 case_5_2
  exact h20

theorem case_6_1 : Walk (Edge 6) 999993 (Vis 0 [999993]) 999999 999994 (Vis 1000000 []) := by
  have h0 : Walk (Edge 6) 999993 (Vis 0 [999993]) 0 999993 (Vis 0 [999993]) := .nil
  have h1 : Walk (Edge 6) 999993 (Vis 0 [999993]) 1 99993 (Vis 0 [99993,999993]) := takeSub (y:=99993) h0 (by decide +kernel)
  have h2 : Walk (Edge 6) 999993 (Vis 0 [999993]) 100000 99995 (Vis 100000 [999993]) := takeChild (w:=5) (a:=0) (last:=99993) (by decide) (by decide) h1 case_5_3
  have h3 : Walk (Edge 6) 999993 (Vis 0 [999993]) 100001 199995 (Vis 100000 [199995,999993]) := takeSub (y:=199995) h2 (by decide +kernel)
  have h4 : Walk (Edge 6) 999993 (Vis 0 [999993]) 200000 199994 (Vis 200000 [999993]) := takeChild (w:=5) (a:=1) (last:=99995) (by decide) (by decide) h3 case_5_0
  have h5 : Walk (Edge 6) 999993 (Vis 0 [999993]) 200001 299994 (Vis 200000 [299994,999993]) := takeSub (y:=299994) h4 (by decide +kernel)
  have h6 : Walk (Edge 6) 999993 (Vis 0 [999993]) 300000 299995 (Vis 300000 [999993]) := takeChild (w:=5) (a:=2) (last:=99994) (by decide) (by decide) h5 case_5_1
  have h7 : Walk (Edge 6) 999993 (Vis 0 [999993]) 300001 399995 (Vis 300000 [399995,999993]) := takeSub (y:=399995) h6 (by decide +kernel)
  have h8 : Walk (Edge 6) 999993 (Vis 0 [999993]) 400000 399994 (Vis 400000 [999993]) := takeChild (w:=5) (a:=3) (last:=99995) (by decide) (by decide) h7 case_5_0
  have h9 : Walk (Edge 6) 999993 (Vis 0 [999993]) 400001 499994 (Vis 400000 [499994,999993]) := takeSub (y:=499994) h8 (by decide +kernel)
  have h10 : Walk (Edge 6) 999993 (Vis 0 [999993]) 500000 499995 (Vis 500000 [999993]) := takeChild (w:=5) (a:=4) (last:=99994) (by decide) (by decide) h9 case_5_1
  have h11 : Walk (Edge 6) 999993 (Vis 0 [999993]) 500001 599995 (Vis 500000 [599995,999993]) := takeSub (y:=599995) h10 (by decide +kernel)
  have h12 : Walk (Edge 6) 999993 (Vis 0 [999993]) 600000 599994 (Vis 600000 [999993]) := takeChild (w:=5) (a:=5) (last:=99995) (by decide) (by decide) h11 case_5_0
  have h13 : Walk (Edge 6) 999993 (Vis 0 [999993]) 600001 699994 (Vis 600000 [699994,999993]) := takeSub (y:=699994) h12 (by decide +kernel)
  have h14 : Walk (Edge 6) 999993 (Vis 0 [999993]) 700000 699995 (Vis 700000 [999993]) := takeChild (w:=5) (a:=6) (last:=99994) (by decide) (by decide) h13 case_5_1
  have h15 : Walk (Edge 6) 999993 (Vis 0 [999993]) 700001 799995 (Vis 700000 [799995,999993]) := takeSub (y:=799995) h14 (by decide +kernel)
  have h16 : Walk (Edge 6) 999993 (Vis 0 [999993]) 800000 799994 (Vis 800000 [999993]) := takeChild (w:=5) (a:=7) (last:=99995) (by decide) (by decide) h15 case_5_0
  have h17 : Walk (Edge 6) 999993 (Vis 0 [999993]) 800001 899994 (Vis 800000 [899994,999993]) := takeSub (y:=899994) h16 (by decide +kernel)
  have h18 : Walk (Edge 6) 999993 (Vis 0 [999993]) 900000 899995 (Vis 900000 [999993]) := takeChild (w:=5) (a:=8) (last:=99994) (by decide) (by decide) h17 case_5_1
  have h19 : Walk (Edge 6) 999993 (Vis 0 [999993]) 900001 999995 (Vis 900000 [999995,999993]) := takeSub (y:=999995) h18 (by decide +kernel)
  have h20 : Walk (Edge 6) 999993 (Vis 0 [999993]) 999999 999994 (Vis 1000000 []) := takeChild (w:=5) (a:=9) (last:=99995) (by decide) (by decide) h19 case_5_4
  exact h20

theorem case_6_2 : Walk (Edge 6) 999994 (Vis 0 [999994,999993]) 999998 999992 (Vis 1000000 []) := by
  have h0 : Walk (Edge 6) 999994 (Vis 0 [999994,999993]) 0 999994 (Vis 0 [999994,999993]) := .nil
  have h1 : Walk (Edge 6) 999994 (Vis 0 [999994,999993]) 1 99994 (Vis 0 [99994,999994,999993]) := takeSub (y:=99994) h0 (by decide +kernel)
  have h2 : Walk (Edge 6) 999994 (Vis 0 [999994,999993]) 100000 99995 (Vis 100000 [999994,999993]) := takeChild (w:=5) (a:=0) (last:=99994) (by decide) (by decide) h1 case_5_1
  have h3 : Walk (Edge 6) 999994 (Vis 0 [999994,999993]) 100001 199995 (Vis 100000 [199995,999994,999993]) := takeSub (y:=199995) h2 (by decide +kernel)
  have h4 : Walk (Edge 6) 999994 (Vis 0 [999994,999993]) 200000 199994 (Vis 200000 [999994,999993]) := takeChild (w:=5) (a:=1) (last:=99995) (by decide) (by decide) h3 case_5_0
  have h5 : Walk (Edge 6) 999994 (Vis 0 [999994,999993]) 200001 299994 (Vis 200000 [299994,999994,999993]) := takeSub (y:=299994) h4 (by decide +kernel)
  have h6 : Walk (Edge 6) 999994 (Vis 0 [999994,999993]) 300000 299995 (Vis 300000 [999994,999993]) := takeChild (w:=5) (a:=2) (last:=99994) (by decide) (by decide) h5 case_5_1
  have h7 : Walk (Edge 6) 999994 (Vis 0 [999994,999993]) 300001 399995 (Vis 300000 [399995,999994,999993]) := takeSub (y:=399995) h6 (by decide +kernel)
  have h8 : Walk (Edge 6) 999994 (Vis 0 [999994,999993]) 400000 399994 (Vis 400000 [999994,999993]) := takeChild (w:=5) (a:=3) (last:=99995) (by decide) (by decide) h7 case_5_0
  have h9 : Walk (Edge 6) 999994 (Vis 0 [999994,999993]) 400001 499994 (Vis 400000 [499994,999994,999993]) := takeSub (y:=499994) h8 (by decide +kernel)
  have h10 : Walk (Edge 6) 999994 (Vis 0 [999994,999993]) 500000 499995 (Vis 500000 [999994,999993]) := takeChild (w:=5) (a:=4) (last:=99994) (by decide) (by decide) h9 case_5_1
  have h11 : Walk (Edge 6) 999994 (Vis 0 [999994,999993]) 500001 599995 (Vis 500000 [599995,999994,999993]) := takeSub (y:=599995) h10 (by decide +kernel)
  have h12 : Walk (Edge 6) 999994 (Vis 0 [999994,999993]) 600000 599994 (Vis 600000 [999994,999993]) := takeChild (w:=5) (a:=5) (last:=99995) (by decide) (by decide) h11 case_5_0
  have h13 : Walk (Edge 6) 999994 (Vis 0 [999994,999993]) 600001 699994 (Vis 600000 [699994,999994,999993]) := takeSub (y:=699994) h12 (by decide +kernel)
  have h14 : Walk (Edge 6) 999994 (Vis 0 [999994,999993]) 700000 699995 (Vis 700000 [999994,999993]) := takeChild (w:=5) (a:=6) (last:=99994) (by decide) (by decide) h13 case_5_1
  have h15 : Walk (Edge 6) 999994 (Vis 0 [999994,999993]) 700001 799995 (Vis 700000 [799995,999994,999993]) := takeSub (y:=799995) h14 (by decide +kernel)
  have h16 : Walk (Edge 6) 999994 (Vis 0 [999994,999993]) 800000 799994 (Vis 800000 [999994,999993]) := takeChild (w:=5) (a:=7) (last:=99995) (by decide) (by decide) h15 case_5_0
  have h17 : Walk (Edge 6) 999994 (Vis 0 [999994,999993]) 800001 899994 (Vis 800000 [899994,999994,999993]) := takeSub (y:=899994) h16 (by decide +kernel)
  have h18 : Walk (Edge 6) 999994 (Vis 0 [999994,999993]) 900000 899995 (Vis 900000 [999994,999993]) := takeChild (w:=5) (a:=8) (last:=99994) (by decide) (by decide) h17 case_5_1
  have h19 : Walk (Edge 6) 999994 (Vis 0 [999994,999993]) 900001 999995 (Vis 900000 [999995,999994,999993]) := takeSub (y:=999995) h18 (by decide +kernel)
  have h20 : Walk (Edge 6) 999994 (Vis 0 [999994,999993]) 999998 999992 (Vis 1000000 []) := takeChild (w:=5) (a:=9) (last:=99995) (by decide) (by decide) h19 case_5_5
  exact h20

theorem case_6_3 : Walk (Edge 6) 999992 (Vis 0 [999992]) 999999 999994 (Vis 1000000 []) := by
  have h0 : Walk (Edge 6) 999992 (Vis 0 [999992]) 0 999992 (Vis 0 [999992]) := .nil
  have h1 : Walk (Edge 6) 999992 (Vis 0 [999992]) 1 99992 (Vis 0 [99992,999992]) := takeSub (y:=99992) h0 (by decide +kernel)
  have h2 : Walk (Edge 6) 999992 (Vis 0 [999992]) 100000 99995 (Vis 100000 [999992]) := takeChild (w:=5) (a:=0) (last:=99992) (by decide) (by decide) h1 case_5_6
  have h3 : Walk (Edge 6) 999992 (Vis 0 [999992]) 100001 199995 (Vis 100000 [199995,999992]) := takeSub (y:=199995) h2 (by decide +kernel)
  have h4 : Walk (Edge 6) 999992 (Vis 0 [999992]) 200000 199994 (Vis 200000 [999992]) := takeChild (w:=5) (a:=1) (last:=99995) (by decide) (by decide) h3 case_5_0
  have h5 : Walk (Edge 6) 999992 (Vis 0 [999992]) 200001 299994 (Vis 200000 [299994,999992]) := takeSub (y:=299994) h4 (by decide +kernel)
  have h6 : Walk (Edge 6) 999992 (Vis 0 [999992]) 300000 299995 (Vis 300000 [999992]) := takeChild (w:=5) (a:=2) (last:=99994) (by decide) (by decide) h5 case_5_1
  have h7 : Walk (Edge 6) 999992 (Vis 0 [999992]) 300001 399995 (Vis 300000 [399995,999992]) := takeSub (y:=399995) h6 (by decide +kernel)
  have h8 : Walk (Edge 6) 999992 (Vis 0 [999992]) 400000 399994 (Vis 400000 [999992]) := takeChild (w:=5) (a:=3) (last:=99995) (by decide) (by decide) h7 case_5_0
  have h9 : Walk (Edge 6) 999992 (Vis 0 [999992]) 400001 499994 (Vis 400000 [499994,999992]) := takeSub (y:=499994) h8 (by decide +kernel)
  have h10 : Walk (Edge 6) 999992 (Vis 0 [999992]) 500000 499995 (Vis 500000 [999992]) := takeChild (w:=5) (a:=4) (last:=99994) (by decide) (by decide) h9 case_5_1
  have h11 : Walk (Edge 6) 999992 (Vis 0 [999992]) 500001 599995 (Vis 500000 [599995,999992]) := takeSub (y:=599995) h10 (by decide +kernel)
  have h12 : Walk (Edge 6) 999992 (Vis 0 [999992]) 600000 599994 (Vis 600000 [999992]) := takeChild (w:=5) (a:=5) (last:=99995) (by decide) (by decide) h11 case_5_0
  have h13 : Walk (Edge 6) 999992 (Vis 0 [999992]) 600001 699994 (Vis 600000 [699994,999992]) := takeSub (y:=699994) h12 (by decide +kernel)
  have h14 : Walk (Edge 6) 999992 (Vis 0 [999992]) 700000 699995 (Vis 700000 [999992]) := takeChild (w:=5) (a:=6) (last:=99994) (by decide) (by decide) h13 case_5_1
  have h15 : Walk (Edge 6) 999992 (Vis 0 [999992]) 700001 799995 (Vis 700000 [799995,999992]) := takeSub (y:=799995) h14 (by decide +kernel)
  have h16 : Walk (Edge 6) 999992 (Vis 0 [999992]) 800000 799994 (Vis 800000 [999992]) := takeChild (w:=5) (a:=7) (last:=99995) (by decide) (by decide) h15 case_5_0
  have h17 : Walk (Edge 6) 999992 (Vis 0 [999992]) 800001 899994 (Vis 800000 [899994,999992]) := takeSub (y:=899994) h16 (by decide +kernel)
  have h18 : Walk (Edge 6) 999992 (Vis 0 [999992]) 900000 899995 (Vis 900000 [999992]) := takeChild (w:=5) (a:=8) (last:=99994) (by decide) (by decide) h17 case_5_1
  have h19 : Walk (Edge 6) 999992 (Vis 0 [999992]) 900001 999995 (Vis 900000 [999995,999992]) := takeSub (y:=999995) h18 (by decide +kernel)
  have h20 : Walk (Edge 6) 999992 (Vis 0 [999992]) 999999 999994 (Vis 1000000 []) := takeChild (w:=5) (a:=9) (last:=99995) (by decide) (by decide) h19 case_5_7
  exact h20

theorem case_6_4 : Walk (Edge 6) 999994 (Vis 0 [999994,999992]) 999998 999993 (Vis 1000000 []) := by
  have h0 : Walk (Edge 6) 999994 (Vis 0 [999994,999992]) 0 999994 (Vis 0 [999994,999992]) := .nil
  have h1 : Walk (Edge 6) 999994 (Vis 0 [999994,999992]) 1 99994 (Vis 0 [99994,999994,999992]) := takeSub (y:=99994) h0 (by decide +kernel)
  have h2 : Walk (Edge 6) 999994 (Vis 0 [999994,999992]) 100000 99995 (Vis 100000 [999994,999992]) := takeChild (w:=5) (a:=0) (last:=99994) (by decide) (by decide) h1 case_5_1
  have h3 : Walk (Edge 6) 999994 (Vis 0 [999994,999992]) 100001 199995 (Vis 100000 [199995,999994,999992]) := takeSub (y:=199995) h2 (by decide +kernel)
  have h4 : Walk (Edge 6) 999994 (Vis 0 [999994,999992]) 200000 199994 (Vis 200000 [999994,999992]) := takeChild (w:=5) (a:=1) (last:=99995) (by decide) (by decide) h3 case_5_0
  have h5 : Walk (Edge 6) 999994 (Vis 0 [999994,999992]) 200001 299994 (Vis 200000 [299994,999994,999992]) := takeSub (y:=299994) h4 (by decide +kernel)
  have h6 : Walk (Edge 6) 999994 (Vis 0 [999994,999992]) 300000 299995 (Vis 300000 [999994,999992]) := takeChild (w:=5) (a:=2) (last:=99994) (by decide) (by decide) h5 case_5_1
  have h7 : Walk (Edge 6) 999994 (Vis 0 [999994,999992]) 300001 399995 (Vis 300000 [399995,999994,999992]) := takeSub (y:=399995) h6 (by decide +kernel)
  have h8 : Walk (Edge 6) 999994 (Vis 0 [999994,999992]) 400000 399994 (Vis 400000 [999994,999992]) := takeChild (w:=5) (a:=3) (last:=99995) (by decide) (by decide) h7 case_5_0
  have h9 : Walk (Edge 6) 999994 (Vis 0 [999994,999992]) 400001 499994 (Vis 400000 [499994,999994,999992]) := takeSub (y:=499994) h8 (by decide +kernel)
  have h10 : Walk (Edge 6) 999994 (Vis 0 [999994,999992]) 500000 499995 (Vis 500000 [999994,999992]) := takeChild (w:=5) (a:=4) (last:=99994) (by decide) (by decide) h9 case_5_1
  have h11 : Walk (Edge 6) 999994 (Vis 0 [999994,999992]) 500001 599995 (Vis 500000 [599995,999994,999992]) := takeSub (y:=599995) h10 (by decide +kernel)
  have h12 : Walk (Edge 6) 999994 (Vis 0 [999994,999992]) 600000 599994 (Vis 600000 [999994,999992]) := takeChild (w:=5) (a:=5) (last:=99995) (by decide) (by decide) h11 case_5_0
  have h13 : Walk (Edge 6) 999994 (Vis 0 [999994,999992]) 600001 699994 (Vis 600000 [699994,999994,999992]) := takeSub (y:=699994) h12 (by decide +kernel)
  have h14 : Walk (Edge 6) 999994 (Vis 0 [999994,999992]) 700000 699995 (Vis 700000 [999994,999992]) := takeChild (w:=5) (a:=6) (last:=99994) (by decide) (by decide) h13 case_5_1
  have h15 : Walk (Edge 6) 999994 (Vis 0 [999994,999992]) 700001 799995 (Vis 700000 [799995,999994,999992]) := takeSub (y:=799995) h14 (by decide +kernel)
  have h16 : Walk (Edge 6) 999994 (Vis 0 [999994,999992]) 800000 799994 (Vis 800000 [999994,999992]) := takeChild (w:=5) (a:=7) (last:=99995) (by decide) (by decide) h15 case_5_0
  have h17 : Walk (Edge 6) 999994 (Vis 0 [999994,999992]) 800001 899994 (Vis 800000 [899994,999994,999992]) := takeSub (y:=899994) h16 (by decide +kernel)
  have h18 : Walk (Edge 6) 999994 (Vis 0 [999994,999992]) 900000 899995 (Vis 900000 [999994,999992]) := takeChild (w:=5) (a:=8) (last:=99994) (by decide) (by decide) h17 case_5_1
  have h19 : Walk (Edge 6) 999994 (Vis 0 [999994,999992]) 900001 999995 (Vis 900000 [999995,999994,999992]) := takeSub (y:=999995) h18 (by decide +kernel)
  have h20 : Walk (Edge 6) 999994 (Vis 0 [999994,999992]) 999998 999993 (Vis 1000000 []) := takeChild (w:=5) (a:=9) (last:=99995) (by decide) (by decide) h19 case_5_8
  exact h20

end FixedPoint

-- Certified suffix walks of width 7

namespace FixedPoint
theorem case_7_0 : Walk (Edge 7) 9999993 (Vis 0 [9999993]) 9999999 9999992 (Vis 10000000 []) := by
  have h0 : Walk (Edge 7) 9999993 (Vis 0 [9999993]) 0 9999993 (Vis 0 [9999993]) := .nil
  have h1 : Walk (Edge 7) 9999993 (Vis 0 [9999993]) 1 999993 (Vis 0 [999993,9999993]) := takeSub (y:=999993) h0 (by decide +kernel)
  have h2 : Walk (Edge 7) 9999993 (Vis 0 [9999993]) 1000000 999994 (Vis 1000000 [9999993]) := takeChild (w:=6) (a:=0) (last:=999993) (by decide) (by decide) h1 case_6_1
  have h3 : Walk (Edge 7) 9999993 (Vis 0 [9999993]) 1000001 1999994 (Vis 1000000 [1999994,9999993]) := takeSub (y:=1999994) h2 (by decide +kernel)
  have h4 : Walk (Edge 7) 9999993 (Vis 0 [9999993]) 2000000 1999993 (Vis 2000000 [9999993]) := takeChild (w:=6) (a:=1) (last:=999994) (by decide) (by decide) h3 case_6_0
  have h5 : Walk (Edge 7) 9999993 (Vis 0 [9999993]) 2000001 2999993 (Vis 2000000 [2999993,9999993]) := takeSub (y:=2999993) h4 (by decide +kernel)
  have h6 : Walk (Edge 7) 9999993 (Vis 0 [9999993]) 3000000 2999994 (Vis 3000000 [9999993]) := takeChild (w:=6) (a:=2) (last:=999993) (by decide) (by decide) h5 case_6_1
  have h7 : Walk (Edge 7) 9999993 (Vis 0 [9999993]) 3000001 3999994 (Vis 3000000 [3999994,9999993]) := takeSub (y:=3999994) h6 (by decide +kernel)
  have h8 : Walk (Edge 7) 9999993 (Vis 0 [9999993]) 4000000 3999993 (Vis 4000000 [9999993]) := takeChild (w:=6) (a:=3) (last:=999994) (by decide) (by decide) h7 case_6_0
  have h9 : Walk (Edge 7) 9999993 (Vis 0 [9999993]) 4000001 4999993 (Vis 4000000 [4999993,9999993]) := takeSub (y:=4999993) h8 (by decide +kernel)
  have h10 : Walk (Edge 7) 9999993 (Vis 0 [9999993]) 5000000 4999994 (Vis 5000000 [9999993]) := takeChild (w:=6) (a:=4) (last:=999993) (by decide) (by decide) h9 case_6_1
  have h11 : Walk (Edge 7) 9999993 (Vis 0 [9999993]) 5000001 5999994 (Vis 5000000 [5999994,9999993]) := takeSub (y:=5999994) h10 (by decide +kernel)
  have h12 : Walk (Edge 7) 9999993 (Vis 0 [9999993]) 6000000 5999993 (Vis 6000000 [9999993]) := takeChild (w:=6) (a:=5) (last:=999994) (by decide) (by decide) h11 case_6_0
  have h13 : Walk (Edge 7) 9999993 (Vis 0 [9999993]) 6000001 6999993 (Vis 6000000 [6999993,9999993]) := takeSub (y:=6999993) h12 (by decide +kernel)
  have h14 : Walk (Edge 7) 9999993 (Vis 0 [9999993]) 7000000 6999994 (Vis 7000000 [9999993]) := takeChild (w:=6) (a:=6) (last:=999993) (by decide) (by decide) h13 case_6_1
  have h15 : Walk (Edge 7) 9999993 (Vis 0 [9999993]) 7000001 7999994 (Vis 7000000 [7999994,9999993]) := takeSub (y:=7999994) h14 (by decide +kernel)
  have h16 : Walk (Edge 7) 9999993 (Vis 0 [9999993]) 8000000 7999993 (Vis 8000000 [9999993]) := takeChild (w:=6) (a:=7) (last:=999994) (by decide) (by decide) h15 case_6_0
  have h17 : Walk (Edge 7) 9999993 (Vis 0 [9999993]) 8000001 8999993 (Vis 8000000 [8999993,9999993]) := takeSub (y:=8999993) h16 (by decide +kernel)
  have h18 : Walk (Edge 7) 9999993 (Vis 0 [9999993]) 9000000 8999994 (Vis 9000000 [9999993]) := takeChild (w:=6) (a:=8) (last:=999993) (by decide) (by decide) h17 case_6_1
  have h19 : Walk (Edge 7) 9999993 (Vis 0 [9999993]) 9000001 9999994 (Vis 9000000 [9999994,9999993]) := takeSub (y:=9999994) h18 (by decide +kernel)
  have h20 : Walk (Edge 7) 9999993 (Vis 0 [9999993]) 9999999 9999992 (Vis 10000000 []) := takeChild (w:=6) (a:=9) (last:=999994) (by decide) (by decide) h19 case_6_2
  exact h20

theorem case_7_1 : Walk (Edge 7) 9999992 (Vis 0 [9999992]) 9999999 9999993 (Vis 10000000 []) := by
  have h0 : Walk (Edge 7) 9999992 (Vis 0 [9999992]) 0 9999992 (Vis 0 [9999992]) := .nil
  have h1 : Walk (Edge 7) 9999992 (Vis 0 [9999992]) 1 999992 (Vis 0 [999992,9999992]) := takeSub (y:=999992) h0 (by decide +kernel)
  have h2 : Walk (Edge 7) 9999992 (Vis 0 [9999992]) 1000000 999994 (Vis 1000000 [9999992]) := takeChild (w:=6) (a:=0) (last:=999992) (by decide) (by decide) h1 case_6_3
  have h3 : Walk (Edge 7) 9999992 (Vis 0 [9999992]) 1000001 1999994 (Vis 1000000 [1999994,9999992]) := takeSub (y:=1999994) h2 (by decide +kernel)
  have h4 : Walk (Edge 7) 9999992 (Vis 0 [9999992]) 2000000 1999993 (Vis 2000000 [9999992]) := takeChild (w:=6) (a:=1) (last:=999994) (by decide) (by decide) h3 case_6_0
  have h5 : Walk (Edge 7) 9999992 (Vis 0 [9999992]) 2000001 2999993 (Vis 2000000 [2999993,9999992]) := takeSub (y:=2999993) h4 (by decide +kernel)
  have h6 : Walk (Edge 7) 9999992 (Vis 0 [9999992]) 3000000 2999994 (Vis 3000000 [9999992]) := takeChild (w:=6) (a:=2) (last:=999993) (by decide) (by decide) h5 case_6_1
  have h7 : Walk (Edge 7) 9999992 (Vis 0 [9999992]) 3000001 3999994 (Vis 3000000 [3999994,9999992]) := takeSub (y:=3999994) h6 (by decide +kernel)
  have h8 : Walk (Edge 7) 9999992 (Vis 0 [9999992]) 4000000 3999993 (Vis 4000000 [9999992]) := takeChild (w:=6) (a:=3) (last:=999994) (by decide) (by decide) h7 case_6_0
  have h9 : Walk (Edge 7) 9999992 (Vis 0 [9999992]) 4000001 4999993 (Vis 4000000 [4999993,9999992]) := takeSub (y:=4999993) h8 (by decide +kernel)
  have h10 : Walk (Edge 7) 9999992 (Vis 0 [9999992]) 5000000 4999994 (Vis 5000000 [9999992]) := takeChild (w:=6) (a:=4) (last:=999993) (by decide) (by decide) h9 case_6_1
  have h11 : Walk (Edge 7) 9999992 (Vis 0 [9999992]) 5000001 5999994 (Vis 5000000 [5999994,9999992]) := takeSub (y:=5999994) h10 (by decide +kernel)
  have h12 : Walk (Edge 7) 9999992 (Vis 0 [9999992]) 6000000 5999993 (Vis 6000000 [9999992]) := takeChild (w:=6) (a:=5) (last:=999994) (by decide) (by decide) h11 case_6_0
  have h13 : Walk (Edge 7) 9999992 (Vis 0 [9999992]) 6000001 6999993 (Vis 6000000 [6999993,9999992]) := takeSub (y:=6999993) h12 (by decide +kernel)
  have h14 : Walk (Edge 7) 9999992 (Vis 0 [9999992]) 7000000 6999994 (Vis 7000000 [9999992]) := takeChild (w:=6) (a:=6) (last:=999993) (by decide) (by decide) h13 case_6_1
  have h15 : Walk (Edge 7) 9999992 (Vis 0 [9999992]) 7000001 7999994 (Vis 7000000 [7999994,9999992]) := takeSub (y:=7999994) h14 (by decide +kernel)
  have h16 : Walk (Edge 7) 9999992 (Vis 0 [9999992]) 8000000 7999993 (Vis 8000000 [9999992]) := takeChild (w:=6) (a:=7) (last:=999994) (by decide) (by decide) h15 case_6_0
  have h17 : Walk (Edge 7) 9999992 (Vis 0 [9999992]) 8000001 8999993 (Vis 8000000 [8999993,9999992]) := takeSub (y:=8999993) h16 (by decide +kernel)
  have h18 : Walk (Edge 7) 9999992 (Vis 0 [9999992]) 9000000 8999994 (Vis 9000000 [9999992]) := takeChild (w:=6) (a:=8) (last:=999993) (by decide) (by decide) h17 case_6_1
  have h19 : Walk (Edge 7) 9999992 (Vis 0 [9999992]) 9000001 9999994 (Vis 9000000 [9999994,9999992]) := takeSub (y:=9999994) h18 (by decide +kernel)
  have h20 : Walk (Edge 7) 9999992 (Vis 0 [9999992]) 9999999 9999993 (Vis 10000000 []) := takeChild (w:=6) (a:=9) (last:=999994) (by decide) (by decide) h19 case_6_4
  exact h20

end FixedPoint

-- The last 208 edits beginning immediately after the eight-digit terms

open OMA.S_oeis_a118767
namespace FixedPoint
def tail : List ℕ := [
  199999992, 109999992, 100999992, 100099992, 100009992, 100000992, 100000092, 100000002,
  100000000, 100000001, 100000003, 100000004, 100000005, 100000006, 100000007, 100000008,
  100000009, 100000019, 100000010, 100000011, 100000012, 100000013, 100000014, 100000015,
  100000016, 100000017, 100000018, 100000028, 100000020, 100000021, 100000022, 100000023,
  100000024, 100000025, 100000026, 100000027, 100000029, 100000039, 100000030, 100000031,
  100000032, 100000033, 100000034, 100000035, 100000036, 100000037, 100000038, 100000048,
  100000040, 100000041, 100000042, 100000043, 100000044, 100000045, 100000046, 100000047,
  100000049, 100000059, 100000050, 100000051, 100000052, 100000053, 100000054, 100000055,
  100000056, 100000057, 100000058, 100000068, 100000060, 100000061, 100000062, 100000063,
  100000064, 100000065, 100000066, 100000067, 100000069, 100000079, 100000070, 100000071,
  100000072, 100000073, 100000074, 100000075, 100000076, 100000077, 100000078, 100000088,
  100000080, 100000081, 100000082, 100000083, 100000084, 100000085, 100000086, 100000087,
  100000089, 100000099, 100000090, 100000091, 100000093, 100000094, 100000095, 100000096,
  100000097, 100000098, 100000198, 100000108, 100000100, 100000101, 100000102, 100000103,
  100000104, 100000105, 100000106, 100000107, 100000109, 100000119, 100000110, 100000111,
  100000112, 100000113, 100000114, 100000115, 100000116, 100000117, 100000118, 100000128,
  100000120, 100000121, 100000122, 100000123, 100000124, 100000125, 100000126, 100000127,
  100000129, 100000139, 100000130, 100000131, 100000132, 100000133, 100000134, 100000135,
  100000136, 100000137, 100000138, 100000148, 100000140, 100000141, 100000142, 100000143,
  100000144, 100000145, 100000146, 100000147, 100000149, 100000159, 100000150, 100000151,
  100000152, 100000153, 100000154, 100000155, 100000156, 100000157, 100000158, 100000168,
  100000160, 100000161, 100000162, 100000163, 100000164, 100000165, 100000166, 100000167,
  100000169, 100000179, 100000170, 100000171, 100000172, 100000173, 100000174, 100000175,
  100000176, 100000177, 100000178, 100000188, 100000180, 100000181, 100000182, 100000183,
  100000184, 100000185, 100000186, 100000187, 100000189, 100000199, 100000190, 100000191,
  100000192, 100000193, 100000194, 100000195, 100000196, 100000197, 100000297, 100000207
]
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem from_boundary (h : Reach 99999999 99999992 (Vis 100000000 [])) :
    ∃ n : ℕ, 10 ^ 8 < n ∧ ∃ a : ℕ → ℕ, GreedyPrefix a n ∧ a n = n := by
  obtain ⟨V, a, ha, hx, _⟩ := tail_ok tail h (by decide +kernel)
  exact ⟨100000207, by decide, a, ha, hx⟩

end FixedPoint

-- All entries below one hundred million have been consumed

namespace FixedPoint
set_option maxHeartbeats 0 in
theorem boundary : Reach 99999999 99999992 (Vis 100000000 []) := by
  have h0 := zeroReach
  have h1 : Reach 1 1 (Vis 1 [1]) := step_ok h0 (by decide +kernel)
  have h2 : Reach 1 1 (Vis 2 []) := useBlock (w:=0) (a:=1) (last:=0) (by decide) (by decide) (by decide) h1 case_0_0
  have h3 : Reach 2 2 (Vis 2 [2]) := step_ok h2 (by decide +kernel)
  have h4 : Reach 2 2 (Vis 3 []) := useBlock (w:=0) (a:=2) (last:=0) (by decide) (by decide) (by decide) h3 case_0_0
  have h5 : Reach 3 3 (Vis 3 [3]) := step_ok h4 (by decide +kernel)
  have h6 : Reach 3 3 (Vis 4 []) := useBlock (w:=0) (a:=3) (last:=0) (by decide) (by decide) (by decide) h5 case_0_0
  have h7 : Reach 4 4 (Vis 4 [4]) := step_ok h6 (by decide +kernel)
  have h8 : Reach 4 4 (Vis 5 []) := useBlock (w:=0) (a:=4) (last:=0) (by decide) (by decide) (by decide) h7 case_0_0
  have h9 : Reach 5 5 (Vis 5 [5]) := step_ok h8 (by decide +kernel)
  have h10 : Reach 5 5 (Vis 6 []) := useBlock (w:=0) (a:=5) (last:=0) (by decide) (by decide) (by decide) h9 case_0_0
  have h11 : Reach 6 6 (Vis 6 [6]) := step_ok h10 (by decide +kernel)
  have h12 : Reach 6 6 (Vis 7 []) := useBlock (w:=0) (a:=6) (last:=0) (by decide) (by decide) (by decide) h11 case_0_0
  have h13 : Reach 7 7 (Vis 7 [7]) := step_ok h12 (by decide +kernel)
  have h14 : Reach 7 7 (Vis 8 []) := useBlock (w:=0) (a:=7) (last:=0) (by decide) (by decide) (by decide) h13 case_0_0
  have h15 : Reach 8 8 (Vis 8 [8]) := step_ok h14 (by decide +kernel)
  have h16 : Reach 8 8 (Vis 9 []) := useBlock (w:=0) (a:=8) (last:=0) (by decide) (by decide) (by decide) h15 case_0_0
  have h17 : Reach 9 9 (Vis 9 [9]) := step_ok h16 (by decide +kernel)
  have h18 : Reach 9 9 (Vis 10 []) := useBlock (w:=0) (a:=9) (last:=0) (by decide) (by decide) (by decide) h17 case_0_0
  have h19 : Reach 10 19 (Vis 10 [19]) := step_ok h18 (by decide +kernel)
  have h20 : Reach 19 18 (Vis 20 []) := useBlock (w:=1) (a:=1) (last:=9) (by decide) (by decide) (by decide) h19 case_1_0
  have h21 : Reach 20 28 (Vis 20 [28]) := step_ok h20 (by decide +kernel)
  have h22 : Reach 29 29 (Vis 30 []) := useBlock (w:=1) (a:=2) (last:=8) (by decide) (by decide) (by decide) h21 case_1_1
  have h23 : Reach 30 39 (Vis 30 [39]) := step_ok h22 (by decide +kernel)
  have h24 : Reach 39 38 (Vis 40 []) := useBlock (w:=1) (a:=3) (last:=9) (by decide) (by decide) (by decide) h23 case_1_0
  have h25 : Reach 40 48 (Vis 40 [48]) := step_ok h24 (by decide +kernel)
  have h26 : Reach 49 49 (Vis 50 []) := useBlock (w:=1) (a:=4) (last:=8) (by decide) (by decide) (by decide) h25 case_1_1
  have h27 : Reach 50 59 (Vis 50 [59]) := step_ok h26 (by decide +kernel)
  have h28 : Reach 59 58 (Vis 60 []) := useBlock (w:=1) (a:=5) (last:=9) (by decide) (by decide) (by decide) h27 case_1_0
  have h29 : Reach 60 68 (Vis 60 [68]) := step_ok h28 (by decide +kernel)
  have h30 : Reach 69 69 (Vis 70 []) := useBlock (w:=1) (a:=6) (last:=8) (by decide) (by decide) (by decide) h29 case_1_1
  have h31 : Reach 70 79 (Vis 70 [79]) := step_ok h30 (by decide +kernel)
  have h32 : Reach 79 78 (Vis 80 []) := useBlock (w:=1) (a:=7) (last:=9) (by decide) (by decide) (by decide) h31 case_1_0
  have h33 : Reach 80 88 (Vis 80 [88]) := step_ok h32 (by decide +kernel)
  have h34 : Reach 89 89 (Vis 90 []) := useBlock (w:=1) (a:=8) (last:=8) (by decide) (by decide) (by decide) h33 case_1_1
  have h35 : Reach 90 99 (Vis 90 [99]) := step_ok h34 (by decide +kernel)
  have h36 : Reach 99 98 (Vis 100 []) := useBlock (w:=1) (a:=9) (last:=9) (by decide) (by decide) (by decide) h35 case_1_0
  have h37 : Reach 100 198 (Vis 100 [198]) := step_ok h36 (by decide +kernel)
  have h38 : Reach 199 197 (Vis 200 []) := useBlock (w:=2) (a:=1) (last:=98) (by decide) (by decide) (by decide) h37 case_2_0
  have h39 : Reach 200 297 (Vis 200 [297]) := step_ok h38 (by decide +kernel)
  have h40 : Reach 299 298 (Vis 300 []) := useBlock (w:=2) (a:=2) (last:=97) (by decide) (by decide) (by decide) h39 case_2_1
  have h41 : Reach 300 398 (Vis 300 [398]) := step_ok h40 (by decide +kernel)
  have h42 : Reach 399 397 (Vis 400 []) := useBlock (w:=2) (a:=3) (last:=98) (by decide) (by decide) (by decide) h41 case_2_0
  have h43 : Reach 400 497 (Vis 400 [497]) := step_ok h42 (by decide +kernel)
  have h44 : Reach 499 498 (Vis 500 []) := useBlock (w:=2) (a:=4) (last:=97) (by decide) (by decide) (by decide) h43 case_2_1
  have h45 : Reach 500 598 (Vis 500 [598]) := step_ok h44 (by decide +kernel)
  have h46 : Reach 599 597 (Vis 600 []) := useBlock (w:=2) (a:=5) (last:=98) (by decide) (by decide) (by decide) h45 case_2_0
  have h47 : Reach 600 697 (Vis 600 [697]) := step_ok h46 (by decide +kernel)
  have h48 : Reach 699 698 (Vis 700 []) := useBlock (w:=2) (a:=6) (last:=97) (by decide) (by decide) (by decide) h47 case_2_1
  have h49 : Reach 700 798 (Vis 700 [798]) := step_ok h48 (by decide +kernel)
  have h50 : Reach 799 797 (Vis 800 []) := useBlock (w:=2) (a:=7) (last:=98) (by decide) (by decide) (by decide) h49 case_2_0
  have h51 : Reach 800 897 (Vis 800 [897]) := step_ok h50 (by decide +kernel)
  have h52 : Reach 899 898 (Vis 900 []) := useBlock (w:=2) (a:=8) (last:=97) (by decide) (by decide) (by decide) h51 case_2_1
  have h53 : Reach 900 998 (Vis 900 [998]) := step_ok h52 (by decide +kernel)
  have h54 : Reach 999 997 (Vis 1000 []) := useBlock (w:=2) (a:=9) (last:=98) (by decide) (by decide) (by decide) h53 case_2_0
  have h55 : Reach 1000 1997 (Vis 1000 [1997]) := step_ok h54 (by decide +kernel)
  have h56 : Reach 1999 1996 (Vis 2000 []) := useBlock (w:=3) (a:=1) (last:=997) (by decide) (by decide) (by decide) h55 case_3_0
  have h57 : Reach 2000 2996 (Vis 2000 [2996]) := step_ok h56 (by decide +kernel)
  have h58 : Reach 2999 2997 (Vis 3000 []) := useBlock (w:=3) (a:=2) (last:=996) (by decide) (by decide) (by decide) h57 case_3_1
  have h59 : Reach 3000 3997 (Vis 3000 [3997]) := step_ok h58 (by decide +kernel)
  have h60 : Reach 3999 3996 (Vis 4000 []) := useBlock (w:=3) (a:=3) (last:=997) (by decide) (by decide) (by decide) h59 case_3_0
  have h61 : Reach 4000 4996 (Vis 4000 [4996]) := step_ok h60 (by decide +kernel)
  have h62 : Reach 4999 4997 (Vis 5000 []) := useBlock (w:=3) (a:=4) (last:=996) (by decide) (by decide) (by decide) h61 case_3_1
  have h63 : Reach 5000 5997 (Vis 5000 [5997]) := step_ok h62 (by decide +kernel)
  have h64 : Reach 5999 5996 (Vis 6000 []) := useBlock (w:=3) (a:=5) (last:=997) (by decide) (by decide) (by decide) h63 case_3_0
  have h65 : Reach 6000 6996 (Vis 6000 [6996]) := step_ok h64 (by decide +kernel)
  have h66 : Reach 6999 6997 (Vis 7000 []) := useBlock (w:=3) (a:=6) (last:=996) (by decide) (by decide) (by decide) h65 case_3_1
  have h67 : Reach 7000 7997 (Vis 7000 [7997]) := step_ok h66 (by decide +kernel)
  have h68 : Reach 7999 7996 (Vis 8000 []) := useBlock (w:=3) (a:=7) (last:=997) (by decide) (by decide) (by decide) h67 case_3_0
  have h69 : Reach 8000 8996 (Vis 8000 [8996]) := step_ok h68 (by decide +kernel)
  have h70 : Reach 8999 8997 (Vis 9000 []) := useBlock (w:=3) (a:=8) (last:=996) (by decide) (by decide) (by decide) h69 case_3_1
  have h71 : Reach 9000 9997 (Vis 9000 [9997]) := step_ok h70 (by decide +kernel)
  have h72 : Reach 9999 9996 (Vis 10000 []) := useBlock (w:=3) (a:=9) (last:=997) (by decide) (by decide) (by decide) h71 case_3_0
  have h73 : Reach 10000 19996 (Vis 10000 [19996]) := step_ok h72 (by decide +kernel)
  have h74 : Reach 19999 19995 (Vis 20000 []) := useBlock (w:=4) (a:=1) (last:=9996) (by decide) (by decide) (by decide) h73 case_4_0
  have h75 : Reach 20000 29995 (Vis 20000 [29995]) := step_ok h74 (by decide +kernel)
  have h76 : Reach 29999 29996 (Vis 30000 []) := useBlock (w:=4) (a:=2) (last:=9995) (by decide) (by decide) (by decide) h75 case_4_1
  have h77 : Reach 30000 39996 (Vis 30000 [39996]) := step_ok h76 (by decide +kernel)
  have h78 : Reach 39999 39995 (Vis 40000 []) := useBlock (w:=4) (a:=3) (last:=9996) (by decide) (by decide) (by decide) h77 case_4_0
  have h79 : Reach 40000 49995 (Vis 40000 [49995]) := step_ok h78 (by decide +kernel)
  have h80 : Reach 49999 49996 (Vis 50000 []) := useBlock (w:=4) (a:=4) (last:=9995) (by decide) (by decide) (by decide) h79 case_4_1
  have h81 : Reach 50000 59996 (Vis 50000 [59996]) := step_ok h80 (by decide +kernel)
  have h82 : Reach 59999 59995 (Vis 60000 []) := useBlock (w:=4) (a:=5) (last:=9996) (by decide) (by decide) (by decide) h81 case_4_0
  have h83 : Reach 60000 69995 (Vis 60000 [69995]) := step_ok h82 (by decide +kernel)
  have h84 : Reach 69999 69996 (Vis 70000 []) := useBlock (w:=4) (a:=6) (last:=9995) (by decide) (by decide) (by decide) h83 case_4_1
  have h85 : Reach 70000 79996 (Vis 70000 [79996]) := step_ok h84 (by decide +kernel)
  have h86 : Reach 79999 79995 (Vis 80000 []) := useBlock (w:=4) (a:=7) (last:=9996) (by decide) (by decide) (by decide) h85 case_4_0
  have h87 : Reach 80000 89995 (Vis 80000 [89995]) := step_ok h86 (by decide +kernel)
  have h88 : Reach 89999 89996 (Vis 90000 []) := useBlock (w:=4) (a:=8) (last:=9995) (by decide) (by decide) (by decide) h87 case_4_1
  have h89 : Reach 90000 99996 (Vis 90000 [99996]) := step_ok h88 (by decide +kernel)
  have h90 : Reach 99999 99995 (Vis 100000 []) := useBlock (w:=4) (a:=9) (last:=9996) (by decide) (by decide) (by decide) h89 case_4_0
  have h91 : Reach 100000 199995 (Vis 100000 [199995]) := step_ok h90 (by decide +kernel)
  have h92 : Reach 199999 199994 (Vis 200000 []) := useBlock (w:=5) (a:=1) (last:=99995) (by decide) (by decide) (by decide) h91 case_5_0
  have h93 : Reach 200000 299994 (Vis 200000 [299994]) := step_ok h92 (by decide +kernel)
  have h94 : Reach 299999 299995 (Vis 300000 []) := useBlock (w:=5) (a:=2) (last:=99994) (by decide) (by decide) (by decide) h93 case_5_1
  have h95 : Reach 300000 399995 (Vis 300000 [399995]) := step_ok h94 (by decide +kernel)
  have h96 : Reach 399999 399994 (Vis 400000 []) := useBlock (w:=5) (a:=3) (last:=99995) (by decide) (by decide) (by decide) h95 case_5_0
  have h97 : Reach 400000 499994 (Vis 400000 [499994]) := step_ok h96 (by decide +kernel)
  have h98 : Reach 499999 499995 (Vis 500000 []) := useBlock (w:=5) (a:=4) (last:=99994) (by decide) (by decide) (by decide) h97 case_5_1
  have h99 : Reach 500000 599995 (Vis 500000 [599995]) := step_ok h98 (by decide +kernel)
  have h100 : Reach 599999 599994 (Vis 600000 []) := useBlock (w:=5) (a:=5) (last:=99995) (by decide) (by decide) (by decide) h99 case_5_0
  have h101 : Reach 600000 699994 (Vis 600000 [699994]) := step_ok h100 (by decide +kernel)
  have h102 : Reach 699999 699995 (Vis 700000 []) := useBlock (w:=5) (a:=6) (last:=99994) (by decide) (by decide) (by decide) h101 case_5_1
  have h103 : Reach 700000 799995 (Vis 700000 [799995]) := step_ok h102 (by decide +kernel)
  have h104 : Reach 799999 799994 (Vis 800000 []) := useBlock (w:=5) (a:=7) (last:=99995) (by decide) (by decide) (by decide) h103 case_5_0
  have h105 : Reach 800000 899994 (Vis 800000 [899994]) := step_ok h104 (by decide +kernel)
  have h106 : Reach 899999 899995 (Vis 900000 []) := useBlock (w:=5) (a:=8) (last:=99994) (by decide) (by decide) (by decide) h105 case_5_1
  have h107 : Reach 900000 999995 (Vis 900000 [999995]) := step_ok h106 (by decide +kernel)
  have h108 : Reach 999999 999994 (Vis 1000000 []) := useBlock (w:=5) (a:=9) (last:=99995) (by decide) (by decide) (by decide) h107 case_5_0
  have h109 : Reach 1000000 1999994 (Vis 1000000 [1999994]) := step_ok h108 (by decide +kernel)
  have h110 : Reach 1999999 1999993 (Vis 2000000 []) := useBlock (w:=6) (a:=1) (last:=999994) (by decide) (by decide) (by decide) h109 case_6_0
  have h111 : Reach 2000000 2999993 (Vis 2000000 [2999993]) := step_ok h110 (by decide +kernel)
  have h112 : Reach 2999999 2999994 (Vis 3000000 []) := useBlock (w:=6) (a:=2) (last:=999993) (by decide) (by decide) (by decide) h111 case_6_1
  have h113 : Reach 3000000 3999994 (Vis 3000000 [3999994]) := step_ok h112 (by decide +kernel)
  have h114 : Reach 3999999 3999993 (Vis 4000000 []) := useBlock (w:=6) (a:=3) (last:=999994) (by decide) (by decide) (by decide) h113 case_6_0
  have h115 : Reach 4000000 4999993 (Vis 4000000 [4999993]) := step_ok h114 (by decide +kernel)
  have h116 : Reach 4999999 4999994 (Vis 5000000 []) := useBlock (w:=6) (a:=4) (last:=999993) (by decide) (by decide) (by decide) h115 case_6_1
  have h117 : Reach 5000000 5999994 (Vis 5000000 [5999994]) := step_ok h116 (by decide +kernel)
  have h118 : Reach 5999999 5999993 (Vis 6000000 []) := useBlock (w:=6) (a:=5) (last:=999994) (by decide) (by decide) (by decide) h117 case_6_0
  have h119 : Reach 6000000 6999993 (Vis 6000000 [6999993]) := step_ok h118 (by decide +kernel)
  have h120 : Reach 6999999 6999994 (Vis 7000000 []) := useBlock (w:=6) (a:=6) (last:=999993) (by decide) (by decide) (by decide) h119 case_6_1
  have h121 : Reach 7000000 7999994 (Vis 7000000 [7999994]) := step_ok h120 (by decide +kernel)
  have h122 : Reach 7999999 7999993 (Vis 8000000 []) := useBlock (w:=6) (a:=7) (last:=999994) (by decide) (by decide) (by decide) h121 case_6_0
  have h123 : Reach 8000000 8999993 (Vis 8000000 [8999993]) := step_ok h122 (by decide +kernel)
  have h124 : Reach 8999999 8999994 (Vis 9000000 []) := useBlock (w:=6) (a:=8) (last:=999993) (by decide) (by decide) (by decide) h123 case_6_1
  have h125 : Reach 9000000 9999994 (Vis 9000000 [9999994]) := step_ok h124 (by decide +kernel)
  have h126 : Reach 9999999 9999993 (Vis 10000000 []) := useBlock (w:=6) (a:=9) (last:=999994) (by decide) (by decide) (by decide) h125 case_6_0
  have h127 : Reach 10000000 19999993 (Vis 10000000 [19999993]) := step_ok h126 (by decide +kernel)
  have h128 : Reach 19999999 19999992 (Vis 20000000 []) := useBlock (w:=7) (a:=1) (last:=9999993) (by decide) (by decide) (by decide) h127 case_7_0
  have h129 : Reach 20000000 29999992 (Vis 20000000 [29999992]) := step_ok h128 (by decide +kernel)
  have h130 : Reach 29999999 29999993 (Vis 30000000 []) := useBlock (w:=7) (a:=2) (last:=9999992) (by decide) (by decide) (by decide) h129 case_7_1
  have h131 : Reach 30000000 39999993 (Vis 30000000 [39999993]) := step_ok h130 (by decide +kernel)
  have h132 : Reach 39999999 39999992 (Vis 40000000 []) := useBlock (w:=7) (a:=3) (last:=9999993) (by decide) (by decide) (by decide) h131 case_7_0
  have h133 : Reach 40000000 49999992 (Vis 40000000 [49999992]) := step_ok h132 (by decide +kernel)
  have h134 : Reach 49999999 49999993 (Vis 50000000 []) := useBlock (w:=7) (a:=4) (last:=9999992) (by decide) (by decide) (by decide) h133 case_7_1
  have h135 : Reach 50000000 59999993 (Vis 50000000 [59999993]) := step_ok h134 (by decide +kernel)
  have h136 : Reach 59999999 59999992 (Vis 60000000 []) := useBlock (w:=7) (a:=5) (last:=9999993) (by decide) (by decide) (by decide) h135 case_7_0
  have h137 : Reach 60000000 69999992 (Vis 60000000 [69999992]) := step_ok h136 (by decide +kernel)
  have h138 : Reach 69999999 69999993 (Vis 70000000 []) := useBlock (w:=7) (a:=6) (last:=9999992) (by decide) (by decide) (by decide) h137 case_7_1
  have h139 : Reach 70000000 79999993 (Vis 70000000 [79999993]) := step_ok h138 (by decide +kernel)
  have h140 : Reach 79999999 79999992 (Vis 80000000 []) := useBlock (w:=7) (a:=7) (last:=9999993) (by decide) (by decide) (by decide) h139 case_7_0
  have h141 : Reach 80000000 89999992 (Vis 80000000 [89999992]) := step_ok h140 (by decide +kernel)
  have h142 : Reach 89999999 89999993 (Vis 90000000 []) := useBlock (w:=7) (a:=8) (last:=9999992) (by decide) (by decide) (by decide) h141 case_7_1
  have h143 : Reach 90000000 99999993 (Vis 90000000 [99999993]) := step_ok h142 (by decide +kernel)
  have h144 : Reach 99999999 99999992 (Vis 100000000 []) := useBlock (w:=7) (a:=9) (last:=9999993) (by decide) (by decide) (by decide) h143 case_7_0
  exact h144
end FixedPoint

theorem OMA.solution : type_of% @OMA.S_oeis_a118767.main :=
  FixedPoint.from_boundary FixedPoint.boundary
