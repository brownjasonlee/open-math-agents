import Mathlib
/-!
# Straight galleries in the regular hexagonal tiling
Take lattice coordinates with axes making sixty degrees and multiply lengths by
three. A room with integer index c has center 3c. Its six counterclockwise
vertices have offsets (1,1),(-1,2),(-2,1),(-1,-1),(1,-2),(2,-1).
An affine group element is specified by its destination center and its linear
action on the two basis vectors. We record ordinary transverse wall crossings
through relative interiors, the convention under which the original question
assigns a unique word. A segment may be shortened or prolonged slightly inside
its first and last rooms without changing the word.
-/
namespace OMA.S_mo_473013
abbrev Pt := ℝ × ℝ
abbrev ZPt := ℤ × ℤ
abbrev Dir := Fin 6
def vtx (i : Dir) : ZPt := ![(1,1),(-1,2),(-2,1),(-1,-1),(1,-2),(2,-1)] i
def step (i : Dir) : ZPt := ![(0,1),(-1,1),(-1,0),(0,-1),(1,-1),(1,0)] i
def corner (c : ZPt) (i : Dir) : ZPt := (3*c.1+(vtx i).1,3*c.2+(vtx i).2)
def toPt (a : ZPt) : Pt := (a.1,a.2)
structure Gate where
  room : ZPt
  side : Dir
  deriving DecidableEq
def start (e : Gate) := corner e.room e.side
def finish (e : Gate) := corner e.room (e.side+1)
def turns (a b d : Pt) := (b.1-a.1)*d.2-(b.2-a.2)*d.1
def pos (p d : Pt) (t : ℝ) : Pt := (p.1+t*d.1,p.2+t*d.2)
def mix (a b : Pt) (s : ℝ) : Pt := (a.1+s*(b.1-a.1),a.2+s*(b.2-a.2))
def visits (p d : Pt) (t : ℝ) (e : Gate) : Prop :=
  turns (toPt (start e)) (toPt (finish e)) d < 0 ∧
  ∃ s:ℝ, 0<s ∧ s<1 ∧ pos p d t=mix (toPt (start e)) (toPt (finish e)) s
def ordered (p d : Pt) : List Gate → ℝ → Prop
  | [],_ => True
  | e::es,t => ∃ u, t<u ∧ visits p d u e ∧ ordered p d es u

def gates : ZPt → List Dir → List Gate
  | _,[] => []
  | c,i::ds => ⟨c,i⟩::gates (c+step i) ds
def dest : ZPt → List Dir → ZPt
  | c,[] => c
  | c,i::ds => dest (c+step i) ds
/-- Linear part of reflection in the wall with the indicated outer normal. -/
def reflect (i : Dir) (v : ZPt) : ZPt :=
  let n := step i
  let t := (2*n.1+n.2)*v.1 + (n.1+2*n.2)*v.2
  (v.1-t*n.1,v.2-t*n.2)
def orient : ZPt × ZPt → List Dir → ZPt × ZPt
  | a,[] => a
  | a,i::ds => orient (reflect i a.1,reflect i a.2) ds
def identityBasis : ZPt × ZPt := ((1,0),(0,1))
def productMatches (c : ZPt) (a : ZPt × ZPt) (ds : List Dir) : Prop :=
  dest 0 ds=c ∧ orient identityBasis ds=a
/-- A genuine straight line meets the open walls in the stated travel direction
at strictly increasing times. Consecutive walls bound the same convex room. -/
def realized (c : ZPt) (a : ZPt × ZPt) := ∃ ds, productMatches c a ds ∧
  ∃ (p d : Pt) (t : ℝ), ordered p d (gates 0 ds) t

def score (f : ℚ × ℚ × ℚ) (z : ZPt) : ℚ := f.1*z.1+f.2.1*z.2+f.2.2
def separates (f : ℚ × ℚ × ℚ) (e : Gate) := score f (start e) < 0 ∧ 0 < score f (finish e)
/-- A finite list of steps, bounded using the three families of wall lines,
and a rational affine separator. The latter is a three-variable linear
feasibility problem over the rationals. -/
def limit (c : ZPt) : ℕ := 6*(18*(c.1.natAbs+c.2.natAbs)+31)
theorem main : ∀ c a, realized c a ↔ ∃ ds : List Dir,
    ds.length ≤ limit c ∧ productMatches c a ds ∧ ∃ f,∀ e∈gates 0 ds,separates f e := by sorry
end OMA.S_mo_473013
