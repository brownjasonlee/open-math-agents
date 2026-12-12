import Mathlib

/-!
# Eliminating a terminating ₂F₃ sum by a transfer of order four

Source: https://mathoverflow.net/questions/99947
Credit: @brownjasonlee

Take m = n − a. The common Bessel factor K_m(z) is carried as the
arbitrary scalar K since it does not depend on k or the inner index j.
The terminating upper parameter stops the summation at floor(k/2).
There is a domain issue in the question: the lower parameters may vanish
before termination. We prove the polynomial cancellation identity BEFORE
specialization, also in cross-multiplied form at singular parameters.
Only at undefined quotients do we use the resulting removable extension.

Two finite answers are given: a terminating trivariate generalized
hypergeometric value and a fixed-size transfer product for fast evaluation.
The infinite answer uses its limit (ordinary partial sums). The theorem
identifies every approximant and gives the exact convergence criterion in
terms of the transfer, without assigning values to divergent series.
-/

open Filter Topology Finset
noncomputable section
namespace OMA.S_mo_99947

def rise (w : ℂ) : ℕ → ℂ
  | 0 => 1
  | i+1 => rise w i * (w + i)

def num (m y z : ℂ) (k j : ℕ) : ℂ :=
  (2*y/z)^k * rise m k * rise (-(k:ℂ)/2) j * rise ((1-(k:ℂ))/2) j * (z^2)^j

def den (m : ℂ) (k j : ℕ) : ℂ :=
  (k.factorial:ℂ) * j.factorial * rise (-(k:ℂ)) j * rise m j * rise (1-m-k) j

def coeff (m x u : ℂ) (k j : ℕ) : ℂ :=
  if 2*j ≤ k then
    ((k-j).choose j : ℂ) * rise (m+j) (k-2*j) * x^(k-j) * u^j / k.factorial
  else 0

def term (m y z : ℂ) (k : ℕ) : ℂ :=
  ∑ j ∈ range (k/2+1), if den m k j = 0 then coeff m (2*y/z) (y*z/2) k j
    else num m y z k j / den m k j

/-- The extra terminating factor of the trivariate function.
Here i = n - r - 2j - l is the reverse index of the third variable l.
For k = r + 2j the summand equivalently reads
(−1)^n (−n)_{k+l} (n+1)_l / ((1)_{k+l} l!). -/
def factor (n d : ℕ) : ℂ :=
  ∑ i ∈ range (d+1), (-1 : ℂ)^i * n.choose i * (n+(d-i)).choose (d-i)

/-- A terminating Srivastava–Daoust type value at (x,v,1), including
the prefactor (−1)^n. The rising factorial encodes the quotient
(m)_{r+j}/(m)_j even at a removable singularity. -/
def hyper (m x v : ℂ) (n : ℕ) : ℂ :=
  ∑ j ∈ range (n/2+1), ∑ r ∈ range (n-2*j+1),
    (((r+j).choose j : ℂ) * rise (m+j) r * x^r * v^j / (r+2*j).factorial) *
      factor n (n-(r+2*j))

/-- The corresponding bivariate series, without the terminating factor. -/
def bi (m x v : ℂ) (p : ℕ × ℕ) : ℂ :=
  let j := p.1
  let r := p.2
  ((r+j).choose j : ℂ) * rise (m+j) r * x^r * v^j / (r+2*j).factorial

structure State where
  a : ℂ
  b : ℂ
  c : ℂ
  e : ℂ
  total : ℂ

def advance (m x u : ℂ) (k : ℕ) (s : State) : State :=
  let i : ℂ := k
  let t := i+1
  let p := (i+1)*(m+i)*s.a - (2*i+m+1)*s.b + s.c
  let q := (i+1)*(m+i)*s.b - (2*i+m+1)*s.c + s.e
  let r := u*(i*s.a-2*s.b)/t
  let w := u*(i*s.b-2*s.c)/t
  let b := (x*q+2*t*r)/(t*(t+2*m-2))
  let a := (x*p/t+2*b)/t
  let c := r-(m-1)*b
  if t+2*m-2 = 0 then
    let j := (k+1)/2
    let v := (x*u)^j / (k+1).factorial
    ⟨v,j*v,(j:ℂ)^2*v,(j:ℂ)^3*v,s.total+v⟩
  else ⟨a,b,c,w+r-(m-1)*c,s.total+a⟩

def transfer (m x u : ℂ) : ℕ → State
  | 0 => ⟨1,0,0,0,1⟩
  | k+1 => advance m x u k (transfer m x u k)

theorem main :
    (∀ (m y z : ℂ), z ≠ 0 → ∀ k j : ℕ, 2*j ≤ k →
      num m y z k j = den m k j * coeff m (2*y/z) (y*z/2) k j) ∧
    (∀ (n a : ℕ) (y : ℂ) (z : ℝ), 0 < z → ∀ K : ℂ,
      let m : ℂ := (n:ℂ)-a
      let S := fun N => K * (transfer m (2*y/z) (y*z/2) N).total
      (K * (∑ k ∈ range (n+1), term m y z k) = S n) ∧
      (S n = K * hyper m (2*y/z) (y^2) n) ∧
      (∀ B : ℂ, HasSum (bi m (2*y/z) (y^2)) B →
        Tendsto (fun N => K * (∑ k ∈ range (N+1), term m y z k)) atTop (𝓝 (K*B))) ∧
      (∀ L : ℂ, Tendsto (fun N => K * (∑ k ∈ range (N+1), term m y z k)) atTop (𝓝 L) ↔
        Tendsto S atTop (𝓝 L))) := by
  sorry

end OMA.S_mo_99947
