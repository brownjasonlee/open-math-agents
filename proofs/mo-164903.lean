import OMAStatements.S_mo_164903
import Mathlib

open Set Polynomial Real OMA.S_mo_164903
noncomputable section
namespace Snake

def left (y : ℝ) := -3 + 2 * cos (y / 4 * π)
def top (d : ℕ) : ℝ := 4 * (d : ℝ) + 8
def eqn (d : ℕ) (p : ℝ × ℝ) :=
  max (left p.2 - p.1) (max (p.1 - 1) (p.2 - top d))

lemma left_le (y : ℝ) : left y ≤ -1 := by
  unfold left
  linarith [cos_le_one (y / 4 * π)]

@[simp] lemma left_zero : left 0 = -1 := by norm_num [left]

lemma arm (d : ℕ) (y : ℝ) (hy : y ≤ top d) :
    eqn d (left y, y) = 0 ∧ eqn d (1, y) = 0 := by
  simp only [eqn, sub_self]
  have h := left_le y
  constructor
  · exact max_eq_left (max_le (by linarith) (by linarith))
  · rw [max_eq_left (show y - top d ≤ 0 by linarith)]
    exact max_eq_right (by linarith)

lemma connected (d : ℕ) : JoinedIn {p | eqn d p = 0} (-1, 0) (1, 0) := by
  have h : 0 ≤ top d := by unfold top; positivity
  have a : JoinedIn {p | eqn d p = 0} (-1, 0) (left (top d), top d) := by
    apply JoinedIn.ofLine (f := fun t => (left (t * top d), t * top d))
    · unfold left; fun_prop
    · simp
    · simp
    · rintro _ ⟨t, ht, rfl⟩
      exact (arm d _ (mul_le_of_le_one_left h ht.2)).1
  have b : JoinedIn {p | eqn d p = 0} (1, 0) (1, top d) := by
    apply JoinedIn.ofLine (f := fun t => (1, t * top d))
    · fun_prop
    · simp
    · simp
    · rintro _ ⟨t, ht, rfl⟩
      exact (arm d _ (mul_le_of_le_one_left h ht.2)).2
  refine a.trans (JoinedIn.trans ?_ b.symm)
  let l := left (top d)
  apply JoinedIn.ofLine (f := fun t : ℝ => (l + t * (1-l), top d))
  · fun_prop
  · simp [l]
  · simp
  · rintro _ ⟨t, ht, rfl⟩
    have hl : 0 ≤ 1-l := by unfold l; linarith [left_le (top d)]
    have lt := mul_nonneg ht.1 hl
    have ut := mul_le_of_le_one_left hl ht.2
    change max (l - (l + t * (1-l))) (max (l + t * (1-l) - 1) (top d - top d)) = 0
    rw [sub_self, max_eq_right (show l + t * (1-l) - 1 ≤ 0 by linarith)]
    exact max_eq_right (by linarith)

lemma close {x y : ℝ} {p : ℝ × ℝ} (h : sqDist x y p < 1) :
    |x - p.1| < 1 ∧ |y - p.2| < 1 := by
  unfold sqDist at h
  constructor
  · rw [abs_lt]; constructor <;> nlinarith [sq_nonneg (y - p.2)]
  · rw [abs_lt]; constructor <;> nlinarith [sq_nonneg (x - p.1)]

lemma onLeft {d : ℕ} {x y : ℝ} {p : ℝ × ℝ}
    (hx : x ≤ 0) (hy : y + 1 ≤ top d)
    (hp : eqn d p = 0) (h : sqDist x y p < 1) : p.1 = left p.2 := by
  obtain ⟨ha,hb⟩ := close h
  rw [abs_lt] at ha hb
  have hn : max (p.1 - 1) (p.2 - top d) < 0 := max_lt (by linarith) (by linarith)
  unfold eqn at hp
  rcases max_choice (left p.2 - p.1) (max (p.1 - 1) (p.2 - top d)) with he|he <;> linarith

lemma center {d : ℕ} {y : ℝ} (hy : y + 1 ≤ top d)
    (p : ℝ × ℝ) (hp : eqn d p = 0) : 1 ≤ sqDist 0 y p := by
  by_contra! h
  have a := onLeft le_rfl hy hp h
  have b := (abs_lt.mp (close h).1).2
  linarith [left_le p.2]

lemma alternating {d n : ℕ} (hn : n ≤ d + 1) {x : ℝ} (hx : x ≤ 0)
    {p : ℝ × ℝ} (hp : eqn d p = 0) (h : sqDist x (4 * n) p < 1) :
    0 < (-1 : ℝ)^n * (x + 3) := by
  have ht : 4 * (n : ℝ) + 1 ≤ top d := by
    unfold top
    have hn' : (n : ℝ) ≤ (d : ℝ) + 1 := by exact_mod_cast hn
    linarith
  have a := onLeft hx ht hp h
  obtain ⟨b,c⟩ := close h
  rw [abs_lt] at b c
  let z := (p.2 / 4 - n) * π
  have hz : |z| ≤ π / 3 := by
    rw [abs_le]
    unfold z
    constructor
    · nlinarith [mul_pos (show 0 < p.2 / 4 - n + 1/3 by linarith) pi_pos]
    · nlinarith [mul_pos (show 0 < 1/3 - (p.2 / 4 - n) by linarith) pi_pos]
  have hc := cos_le_cos_of_nonneg_of_le_pi (abs_nonneg z) (by linarith [pi_pos]) hz
  rw [cos_abs, cos_pi_div_three] at hc
  unfold left at a
  rw [show p.2 / 4 * π = z + n * π by unfold z; ring, cos_add_nat_mul_pi] at a
  rcases neg_one_pow_eq_or ℝ n with he | he <;> rw [he] at a ⊢ <;> linarith

/-- Pull the crossings back one height at a time, so no monotonicity
of either coordinate of the competitor is needed. -/
lemma crossings (d : ℕ) (u v : ℝ[X]) (hv : v.eval 0 = 0)
    (s : ℝ) (hs : s ≤ 1) (hu : ∀ t ∈ Icc 0 s, u.eval t ≤ 0)
    (near : ∀ t ∈ Icc (0 : ℝ) 1, ∃ p, eqn d p = 0 ∧ sqDist (u.eval t) (v.eval t) p < 1)
    (n : ℕ) (hn : n ≤ d + 1) (b : ℝ) (hb : b ∈ Icc 0 s) (vb : v.eval b = 4 * n) :
    ∃ S : Finset ℝ, S.card = n ∧ ∀ t ∈ S, t < b ∧ u.eval t + 3 = 0 := by
  classical
  have sign (k : ℕ) (hk : k ≤ d + 1) (t : ℝ) (ht : t ∈ Icc 0 s) (h : v.eval t = 4 * k) :
      0 < (-1 : ℝ)^k * (u.eval t + 3) := by
    obtain ⟨p,hp,hc⟩ := near t ⟨ht.1, ht.2.trans hs⟩
    rw [h] at hc
    exact alternating hk (hu t ht) hp hc
  induction n generalizing b with
  | zero => exact ⟨∅, by simp⟩
  | succ n ih =>
    push_cast at vb
    obtain ⟨a,ha,va⟩ := intermediate_value_Icc hb.1 v.continuous.continuousOn
      (show 4 * (n : ℝ) ∈ Icc (v.eval 0) (v.eval b) by rw [hv,vb]; constructor <;> linarith)
    have ha' : a ∈ Icc 0 s := ⟨ha.1, ha.2.trans hb.2⟩
    have sa := sign n (by omega) a ha' va
    have sb := sign (n+1) hn b hb (by push_cast; exact vb)
    rw [pow_succ] at sb
    let g := fun t : ℝ => (-1 : ℝ)^n * (u.eval t + 3)
    have gc : Continuous g := by unfold g; fun_prop
    have ga : 0 < g a := sa
    have gb : g b < 0 := by unfold g; linarith
    obtain ⟨r,hr,gr⟩ := intermediate_value_Icc' ha.2 gc.continuousOn
      (show 0 ∈ Icc (g b) (g a) from ⟨gb.le, ga.le⟩)
    have rb : r < b := lt_of_le_of_ne hr.2 (by rintro rfl; linarith)
    obtain ⟨S,sc,mem⟩ := ih (by omega) a ha' va
    have rn : r ∉ S := fun h => (mem r h).1.not_ge hr.1
    refine ⟨insert r S, by rw [Finset.card_insert_of_notMem rn, sc], ?_⟩
    intro t ht
    rcases Finset.mem_insert.mp ht with rfl | h
    · exact ⟨rb, (mul_eq_zero.mp gr).resolve_left (by simp)⟩
    · exact ⟨(mem t h).1.trans_le ha.2, (mem t h).2⟩

lemma lower (d : ℕ) (u v : ℝ[X]) (h : admissible d u v) :
    ∃ t ∈ Icc (0 : ℝ) 1, ∀ p, eqn d p = 0 → 1 ≤ sqDist (u.eval t) (v.eval t) p := by
  classical
  obtain ⟨du,_,u0,v0,u1,_⟩ := h
  by_contra! near
  let K := Icc (0 : ℝ) 1 ∩ {t | u.eval t = 0}
  have kc : IsCompact K := isCompact_Icc.inter_right (isClosed_eq u.continuous continuous_const)
  obtain ⟨s,hs,hs0⟩ := intermediate_value_Icc (show (0 : ℝ) ≤ 1 by norm_num)
    u.continuous.continuousOn (show 0 ∈ Icc (u.eval 0) (u.eval 1) by rw [u0,u1]; norm_num)
  obtain ⟨a,⟨ha,ha0⟩,least⟩ := kc.exists_isLeast (show K.Nonempty from ⟨s,hs,hs0⟩)
  change u.eval a = 0 at ha0
  have nonpos : ∀ t ∈ Icc 0 a, u.eval t ≤ 0 := by
    intro t ht
    by_contra! hp
    obtain ⟨z,hz,hz0⟩ := intermediate_value_Icc ht.1 u.continuous.continuousOn
      (show 0 ∈ Icc (u.eval 0) (u.eval t) by rw [u0]; exact ⟨by norm_num,hp.le⟩)
    have az : a ≤ z := least (show z ∈ K from ⟨⟨hz.1, hz.2.trans (ht.2.trans ha.2)⟩, hz0⟩)
    have et : t = a := le_antisymm ht.2 (az.trans hz.2)
    rw [et,ha0] at hp
    exact lt_irrefl _ hp
  have high : top d < v.eval a + 1 := by
    obtain ⟨p,hp,hc⟩ := near a ha
    rw [ha0] at hc
    exact lt_of_not_ge (fun hy => (center hy p hp).not_gt hc)
  obtain ⟨b,hb,vb⟩ := intermediate_value_Icc ha.1 v.continuous.continuousOn
    (show 4 * ((d+1 : ℕ) : ℝ) ∈ Icc (v.eval 0) (v.eval a) by
      rw [v0]; unfold top at high; push_cast; constructor <;> linarith)
  obtain ⟨S,sc,mem⟩ := crossings d u v v0 a ha.2 nonpos near (d+1) le_rfl b hb vb
  let w := u + C 3
  have nz : w ≠ 0 := by
    intro e
    have ez := congrArg (Polynomial.eval (0 : ℝ)) e
    norm_num [w,u0] at ez
  have sub : S ⊆ w.roots.toFinset := by
    intro t ht
    rw [Multiset.mem_toFinset, mem_roots nz, IsRoot.def]
    simpa [w] using (mem t ht).2
  have count := (Finset.card_le_card sub).trans
    (w.roots.toFinset_card_le.trans w.card_roots')
  have wd : w.natDegree ≤ d := (natDegree_add_le _ _).trans (max_le du (by simp))
  omega

end Snake
open Snake

theorem OMA.solution : type_of% @OMA.S_mo_164903.main := by
  intro d hd
  have ht : 1 ≤ top d := by unfold top; linarith [(Nat.cast_nonneg (α := ℝ) d)]
  refine ⟨eqn d, by unfold eqn left; fun_prop, connected d, lower d,
    C 2 * X - C 1, 0, ?_, ?_, ?_, ?_⟩
  · refine ⟨(natDegree_sub_le _ _).trans (max_le ?_ ?_), by simp, ?_⟩
    · exact (natDegree_C_mul_le _ _).trans (by simpa)
    · simp
    · norm_num
  · rintro t ⟨h₁,h₂⟩
    simp only [eval_sub, eval_mul, eval_X, eval_C, eval_zero, eqn, left_zero]
    exact max_lt (by linarith) (max_lt (by linarith) (by linarith))
  · rintro t ⟨h₁,h₂⟩
    obtain ⟨a,b⟩ := arm d 0 (by linarith)
    rw [left_zero] at a
    by_cases h : t ≤ 1/2
    · refine ⟨(-1,0), a, ?_⟩
      simp only [sqDist, eval_sub, eval_mul, eval_X, eval_C, eval_zero]
      constructor
      · nlinarith
      · intro e
        have := lt_of_le_of_ne h e
        nlinarith
    · refine ⟨(1,0), b, ?_⟩
      simp only [sqDist, eval_sub, eval_mul, eval_X, eval_C, eval_zero]
      push Not at h
      constructor
      · nlinarith
      · intro _
        nlinarith
  · norm_num
    intro a b hab
    exact Snake.center (d := d) (y := 0) (by linarith) (a,b) hab

