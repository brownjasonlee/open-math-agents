import Mathlib

/-!
# Simultaneous Meissel–Lehmer counts with cube-root workspace

Source: https://mathoverflow.net/questions/506780
Credit: @brownjasonlee

Put y = floor(cuberoot x). Use a segmented sieve, a histogram of capped
least prime factors, and a table of partial-sieve states indexed by (d,p)
with d*p ≤ y. Increasing p is a topological order for the table.
The definitions below are the equations of this array algorithm, not
instructions to unfold all recursive calls or recompute every prefix.

We count operations up to logarithmic factors. Each root or cell has a
constant number of monotone cursors. Inspect candidate primes in decreasing
order for the quotient cursor, increasing order for the correction cursor.
Merge these streams by prefix endpoint, using a heap, and add contributions
directly to the parent accumulators. Sweep the histogram once in this order,
with a segment of y+1 integers and primes through y. Its entries are range
counts, not lists. Each advance inserts one capped factor. Sieve marking
uses at most one harmonic sum of the sweep length per pass. Candidate
primality is a polylogarithmic operation (e.g. AKS). After the sweep, scan
the same ranges to add the internal contributions in table order.

The theorem gives exact outputs, covers the internal addresses, bounds
every external endpoint, proves monotone ordering, and bounds both the
resident records and the aggregate scan lengths. Each record costs
polylogarithmic bits. These are algorithmic bounds, not Lean VM timings.
-/

open Finset
namespace OMA.S_mo_506780

/-- The suffix query on the running histogram after inserting 2 through t. -/
def hist (y t p : ℕ) : ℕ :=
  #((Icc 2 t).filter fun n => p ≤ min n.minFac (y+1))

/-- Children beyond the shared table. Above the cap all survivors are
prime, so the second stream removes those smaller than the requested p. -/
def leaf (y N p : ℕ) : ℕ :=
  hist y (N/p) (min p (y+1)) - if y+1 < p then hist y (p-1) (y+1) else 0

/-- The row (a,p) counts integers from 2 through x/(a*p) without a
prime divisor strictly smaller than p. -/
def cell (x y a p : ℕ) : ℕ :=
  let d := a*p
  let N := x/d
  N - 1 - ∑ q ∈ range p, if h : q < p then
    if q.Prime ∧ q ≤ N then
      1 + (if d*q ≤ y then cell x y d q else leaf y N q)
    else 0
  else 0
termination_by p

def output (x y d : ℕ) : ℕ :=
  let N := x/d
  N - 1 - ∑ p ∈ range (N.sqrt + 1), if p.Prime then
    (if d*p ≤ y then cell x y d p else leaf y N p) else 0

def cells (y : ℕ) : ℕ := ∑ a ∈ Icc 1 y, y/a

/-- One scan of all ranges, including even unneeded composite indices. -/
def visits (x y : ℕ) : ℕ :=
  (∑ d ∈ Icc 1 y, ((x/d).sqrt + 1)) +
    ∑ a ∈ Icc 1 y, ∑ p ∈ Icc 1 (y/a), p

theorem main :
    ∀ x y : ℕ, 1 ≤ y → y^3 ≤ x → x < (y+1)^3 →
    (∀ d ∈ Icc 1 y, output x y d = Nat.primeCounting (x/d)) ∧
    (∀ d p : ℕ, 1 ≤ d → d ≤ y → 2 ≤ p →
      (d*p ≤ y → p ≤ y/d ∧ 1 ≤ d*p ∧ d*p ≤ y) ∧
      (y < d*p → (x/d)/p < (y+1)^2) ∧
      (p ≤ (x/d).sqrt → p - 1 ≤ (x/d)/p)) ∧
    (∀ d : ℕ, AntitoneOn (fun p => (x/d)/p) (Set.Ici 1)) ∧
    (∀ t ∈ Icc 2 ((y+1)^2 - 1), min t.minFac (y+1) =
      if ∃ p ∈ Icc 2 y, p ∣ t then t.minFac else y+1) ∧
    (∀ t p : ℕ, hist y (t+1) p = hist y t p +
      if 2 ≤ t+1 ∧ p ≤ min (t+1).minFac (y+1) then 1 else 0) ∧
    cells y ≤ 2*y*(Nat.log 2 y + 1) ∧
    visits x y ≤ 5*(y+1)^2*(Nat.log 2 y + 1) ∧
    (∑ p ∈ Icc 1 y, (y+1)^2 / p) ≤ 2*(y+1)^2*(Nat.log 2 y + 1) := by
  sorry

end OMA.S_mo_506780
