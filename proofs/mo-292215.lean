import OMAStatements.S_mo_292215
import Mathlib

noncomputable section
open OMA.S_mo_292215
namespace OrbitGauge
variable {X : Type} [MetricSpace X] (f : X → X)

lemma term_le (x y : X) (n : ℕ) :
    min 1 (dist ((f^[n]) x) ((f^[n]) y)) ≤ orbitDist f x y :=
  le_ciSup (show BddAbove (Set.range (fun n : ℕ => min 1 (dist ((f^[n]) x) ((f^[n]) y)))) from
    ⟨1,by rintro _ ⟨j,rfl⟩; exact min_le_left _ _⟩) n

lemma uncapped {a ε : ℝ} (h : min 1 a < min 1 ε) : a < ε := by
  by_contra! hn
  exact (not_lt_of_ge (min_le_min_left 1 hn)) h

lemma from_orbit (H : admissible f (orbitDist f)) : forwardEquicontinuous f := by
  intro x ε he
  obtain ⟨δ,hδ,Hδ⟩ := H.2.2.2.2.2.1 x (min 1 ε) (lt_min one_pos he)
  exact ⟨δ,hδ,fun y h n => uncapped ((term_le f x y n).trans_lt (Hδ y h))⟩

lemma capped_triangle (x y z : X) :
    min 1 (dist x z) ≤ min 1 (dist x y) + min 1 (dist y z) := by
  have ha := dist_nonneg (x:=x) (y:=y)
  have hb := dist_nonneg (x:=y) (y:=z)
  have hc := dist_triangle x y z
  rcases le_total 1 (dist x y) with h|h
  · rw [min_eq_left h]; linarith [min_le_left (1:ℝ) (dist x z),le_min (by norm_num : (0:ℝ)≤1) hb]
  rw [min_eq_right h]
  rcases le_total 1 (dist y z) with h'|h'
  · rw [min_eq_left h']; linarith [min_le_left (1:ℝ) (dist x z)]
  rw [min_eq_right h']; exact (min_le_right _ _).trans hc

lemma to_orbit (H : forwardEquicontinuous f) : admissible f (orbitDist f) := by
  refine ⟨?_,?_,?_,?_,?_,?_,?_,?_⟩
  · intro x; simp [orbitDist]
  · intro x y; exact (le_min zero_le_one dist_nonneg).trans (term_le f x y 0)
  · intro x y h
    have h' := term_le f x y 0
    simp only [Function.iterate_zero, id_eq,h] at h'
    simpa only [dist_le_zero] using (le_of_not_gt (fun hp : 0 < dist x y => (not_lt_of_ge h') (lt_min one_pos hp)))
  · intro x y; simp only [orbitDist, dist_comm]
  · intro x y z
    apply ciSup_le
    intro n
    exact (capped_triangle ((f^[n]) x) ((f^[n]) y) ((f^[n]) z)).trans
      (add_le_add (term_le f x y n) (term_le f y z n))
  · intro x ε he
    obtain ⟨δ,hδ,h⟩ := H x (ε/2) (by linarith)
    refine ⟨δ,hδ,fun y hy => lt_of_le_of_lt (ciSup_le (fun n => (min_le_right _ _).trans (h y hy n).le)) (by linarith)⟩
  · intro x ε he
    exact ⟨min 1 ε,lt_min one_pos he,fun y h => uncapped ((term_le f x y 0).trans_lt h)⟩
  · intro x y
    apply ciSup_le
    intro n
    simpa only [Function.iterate_succ_apply] using term_le f x y (n+1)

end OrbitGauge
end

noncomputable section
open OMA.S_mo_292215 Set
namespace OrbitGauge
variable {X : Type} [MetricSpace X] {f : X → X} {D : X → X → ℝ}

lemma continuous_D (H : admissible f D) : Continuous (fun z : X × X => D z.1 z.2) := by
  obtain ⟨_,_,_,sym,tri,loc,_,_⟩ := H
  apply continuous_iff_continuousAt.mpr
  rintro ⟨a,b⟩
  apply Metric.continuousAt_iff.mpr
  intro ε hε
  obtain ⟨r,hr,ha⟩ := loc a (ε/2) (by linarith)
  obtain ⟨s,hs,hb⟩ := loc b (ε/2) (by linarith)
  refine ⟨min r s,lt_min hr hs,?_⟩
  rintro ⟨x,y⟩ hxy
  rw [Prod.dist_eq] at hxy
  have hx := ha x ((dist_comm a x) ▸ ((le_max_left _ _).trans_lt (hxy.trans_le (min_le_left _ _))))
  have hy := hb y ((dist_comm b y) ▸ ((le_max_right _ _).trans_lt (hxy.trans_le (min_le_right _ _))))
  change |D x y - D a b| < ε
  rw [abs_lt]
  have p := tri x a y
  have q := tri a b y
  have v := tri a x b
  have w := tri x y b
  rw [sym x a] at p
  rw [sym y b] at w
  constructor <;> linarith

lemma iterate_D (H : admissible f D) (n : ℕ) (x y : X) :
    D ((f^[n]) x) ((f^[n]) y) ≤ D x y := by
  induction n with
  | zero => exact le_rfl
  | succ n ih => simpa only [Function.iterate_succ_apply'] using
      (H.2.2.2.2.2.2.2 _ _).trans ih

lemma uniform_inverse [CompactSpace X] (H : admissible f D) (ε : ℝ) (he : 0 < ε) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ x y, D x y < δ → dist x y < ε := by
  let K : Set (X × X) := {p | ε ≤ dist p.1 p.2}
  by_cases hk : K.Nonempty
  · have closed : IsClosed K := isClosed_le continuous_const (continuous_fst.dist continuous_snd)
    obtain ⟨⟨a,b⟩,hab,hm⟩ := closed.isCompact.exists_isMinOn hk (continuous_D H).continuousOn
    have ne : a ≠ b := by
      intro eq
      have e : ε ≤ dist a b := hab
      rw [eq,dist_self] at e
      linarith
    refine ⟨D a b,lt_of_le_of_ne (H.2.1 a b) (fun h => ne (H.2.2.1 _ _ h.symm)),?_⟩
    intro x y h
    by_contra! far
    exact (not_le_of_gt h) ((isMinOn_iff.mp hm) (x,y) far)
  · exact ⟨1,one_pos,fun x y _ => lt_of_not_ge (fun h => hk ⟨(x,y),h⟩)⟩

lemma compact_from [CompactSpace X] (H : admissible f D) : forwardEquicontinuous f := by
  intro x ε he
  obtain ⟨s,hs,h⟩ := uniform_inverse H ε he
  obtain ⟨δ,hδ,hx⟩ := H.2.2.2.2.2.1 x s hs
  exact ⟨δ,hδ,fun y hy n => h _ _ ((iterate_D H n x y).trans_lt (hx y hy))⟩

lemma dilation_iter (n : ℕ) (x : ℝ) : ((fun t : ℝ => 2*t)^[n]) x = 2^n * x := by
  induction n with
  | zero => simp
  | succ n ih => rw [Function.iterate_succ_apply',ih,pow_succ]; ring

lemma dilation_obstruction : ¬ ∃ D, admissible (fun x : ℝ => 2*x) D := by
  rintro ⟨D,h⟩
  have H : 0 < D 0 1 := lt_of_le_of_ne (h.2.1 _ _) (fun he => (zero_ne_one : (0:ℝ)≠1) (h.2.2.1 _ _ he.symm))
  obtain ⟨r,hr,hδ⟩ := h.2.2.2.2.2.1 0 (D 0 1) H
  obtain ⟨n,hn⟩ := pow_unbounded_of_one_lt (1/r) (by norm_num : (1:ℝ) < 2)
  have hpow : 0 < (2:ℝ)^n := by positivity
  have small : 1/(2:ℝ)^n < r := (div_lt_iff₀ hpow).2 (by nlinarith [(div_lt_iff₀ hr).1 hn])
  have hd := hδ (1/2^n) (by simpa [Real.dist_eq,abs_of_pos (by positivity : 0 < 1/(2:ℝ)^n)] using small)
  have bound := iterate_D h n 0 (1/2^n)
  rw [dilation_iter,dilation_iter,mul_zero] at bound
  have hc : (2:ℝ)^n * (1/2^n) = 1 := by field_simp
  rw [hc] at bound
  exact (not_le_of_gt hd) bound

end OrbitGauge
end

theorem OMA.solution : type_of% @OMA.S_mo_292215.main := by
  refine ⟨fun X _ f => ⟨OrbitGauge.to_orbit f, OrbitGauge.from_orbit f⟩, ?_, OrbitGauge.dilation_obstruction⟩
  intro X _ _ f
  exact ⟨fun h => ⟨_, OrbitGauge.to_orbit f h⟩, fun ⟨_, H⟩ => OrbitGauge.compact_from H⟩
