# Fitting more states into the fixed-polyhex lower-bound certificate

For connected sets of cells of the hexagonal tiling, counted up to translation alone, the enclosure is

$$
\boxed{ 5.08855 \le \lambda_H \le 5.9047 }.
$$

This improves the lower bound 5.08843 proposed in [#331546](https://github.com/lefttosolve2/open-math-agents/pull/331546). The upper bound is taken from [Vöge and Guttmann (2003)](https://doi.org/10.1016/S0304-3975(03)00229-9) as permitted in the problem. The exact value remains open.

## Contribution

The memory limit restricts the number of distinct continuation states that can be retained. I modified the storage of the transition on a vacancy to fit a larger catalogue. In a group of up to 64 consecutive states we have room for a window of 191 consecutive destination IDs. A zero destination already has its own code. Including many zeros in a median used to center the window can waste it. For each group I retain the old proposal and test windows anchored at nonzero order statistics. I count actual nonzero hits for each window, keeping the best seen. In particular this never increases the exception count on a fixed input. Exceptions are costly because they need both a literal destination and a location during iteration.

This lets the experiment increase the proposal budget from 194 million to 198 million states. I chose the score cutoff by bisection and fixed it in the program. The proof is independent of the quality of this choice. The final graph has 197,999,998 live states, and the verifier checks 395,999,996 decisions. An auxiliary test compared sequential and scattered decoding with the original arrays on 35 boundary, random, sparse and clustered examples comprising 5,573,485 entries. It also checked the separate fast iteration decoder. The full graph audit and integer certificate below suffice on their own.

## From a word to a polyhex

Put $w=26$. Centers of hexagons form a triangular lattice. In coordinates with steps $\pm(1,0),\pm(0,1),\pm(-1,1)$, projection to $x+wy$ takes the six steps bijectively to $\pm1,\pm w,\pm(w-1)$. Each finite integer set of minimum zero connected by these jumps gives a polyhex. Root a fixed spanning tree at zero and lift the edges by their unique lattice directions. The sites are distinct because the projections are distinct. Their tree is connected even if other edges fail to lift. From any translate of this polyhex, project and subtract the minimum to recover the original set.

Begin with site zero and scan sites $t=1,2,\ldots$, each either vacant or occupied. Before step $t$, slot $j$, for $0\le j<w$, corresponds to $t-w+j$. Its possible future neighbors are

$$
I_t(j)=\{t+j\}\cup\{t+j-1\mid j\ge1\}\cup\{t\mid j=w-1\}.
$$

A positive label names a connected component of the occupied prefix. Each component must be named. Different labels can name the same component. A marked slot with label $a$ promises that each member of $I_t(j)$ has a neighbor in the component named by $a$. Different members may use different witnesses. Even a slot at a vacant position may carry such a promise.

The initial slot $w-1$ records the occupied seed. With an occupation at $t$, combine the labels of marked slots $0,1,w-1$ with the new site into one fresh parent. Each has a promised neighbor there. Keep all untouched labels as separate parents. A vacancy leaves every parent unchanged. Form the list of required parents before dropping any contacts, then shift left and append the fresh contact or a blank. The inherited promises are still valid by inclusion of the future neighbor sets.

For each nonrejecting decision the verifier checks three properties.

1. Every marked destination slot is inherited from the shifted row or fills an internal single-slot gap whose two immediate neighbors in that row have the same parent. For a gap at $j$, the left neighbor guarantees $t+j$ and the right guarantees $t+1+j$ at time $t+1$. These supports are checked before any deletions.
2. All contacts of a given destination label have the same parent.
3. Every required parent is represented.

By induction the promises and coverage persist, even after splitting labels or losing contacts. After the word ends, append $w$ consecutive occupied positions. They are connected by unit jumps and contain every remaining promised neighbor. Each component is joined to them. Removing the last $w$ positions through the maximum occupied site recovers the original word.

## Auditing the stored transitions

The graph is frozen before the audit. State zero is absorbing rejection. Each mask marks the nonblank slots, with the oldest at the low bit. One four-bit label per maximal run is read from a word indexed by the state ID plus a signed correction for its mask. The checks include the mask range, offset order, lookup bounds, seed, sink, successor IDs, and label count and range. Labels 1 through 14 are ordinary. Label 15 is reserved for the new parent.

On occupation the labels at the two oldest slots, if marked, belong to the first run. A marked newest slot belongs to the last run. These identify all joins. Any adjacent inherited marks in a destination run agree in parent by the source run or the join. Every inserted mark agrees with both its neighbors by the gap test. Thus the first slot suffices to identify the parent of each run. The verifier counts source run starts through the corresponding position, obtaining the left supporter at an inserted gap. A dictionary packed in four-bit fields checks consistency of the parent map, and a bit mask checks coverage.

An occupied transition uses a literal signed 32-bit destination. A vacancy uses a signed byte $c$ and group $g$ of at most 64 rows. For $c\ge-63$ take the center plus $c$. For $c=-64$ take zero. Otherwise use the literal at the group's exception start plus $c+128$. The direct interval thus includes offsets $-63$ through $127$. Padding at the final group is discarded. Byte storage is split into consecutive chunks of at most $2^{20}$ entries. All centers differ by at most 63 from an ID or zero, and the ID budget is below $2^{29}$, so the integer differences and offsets fit in signed 32 bits. The audit and exact inequalities read the same decoded edges.

## Exact inequality and growth

Let $D,E$ map a state to its occupied and vacant successors. Set $p/q=\text{5.08855}$ in lowest terms. For vectors vanishing on rejection define

$$
(Tv)_i=\sum_{j=0}^{w-1}v_{D(E^j(i))}.
$$

The $w$ bands are ordered by newest contact. Every live vacancy descends strictly, checked row by row, so $E^w(i)=0$ and $(Tv)_i=v_{D(i)}+(Tv)_{E(i)}$. The verifier proves $qTv\ge pv$ for a nonnegative vector positive at the seed. In ascending band order it tries $qv_{D(i)}+pv_{E(i)}\ge pv_i$, valid by induction using the vacancy successor. When necessary it directly expands the sum until the inequality holds or the chain reaches zero. Failure of any required inequality stops the run.

The proposal uses floating point. The proof treats each weight as an exact binary32 dyadic $m2^{e-150}$, taking the exponent field clamped below by one and adding the hidden significand bit only for normal values. Negative and nonfinite encodings are refused. In units $2^{e_i-150-s}$, where $s=63-24-\operatorname{bitlength}(p)$, the target is $pm_i2^s<2^{63}$. Each term with multiplier $f=p$ or $q$ is shifted by $e_j-e_i+s$. Negative shifts round downward, producing zero for shifts of at least 64 bits to the right. Positive shifts are capped at $64-24-\operatorname{bitlength}(f)$, giving a lower bound below $2^{64}$. Exponent differences fit signed 16 bits. Capping each addition at the remaining deficit prevents overflow. Thus convergence of the numerical iteration is unnecessary.

Each path in $T^k$ specifies $k$ blocks of vacancies followed by one occupation per block. The word determines its parsing, and the transitions are deterministic. With the initial site and completion, all these animals have $k+w+1$ cells. The injection above gives

$$
H(k+w+1) \ge \frac{(T^kv)_{\rm seed}}{\max_i v_i}
\ge (p/q)^k \frac{v_{\rm seed}}{\max_i v_i}.
$$

Taking roots proves the lower bound in the growth limit.

## Reproduction and credits

Run with Python 3.12 and NumPy 2.2.6 using the physics Docker sandbox. The last line contains the exact endpoints. Diagnostics on stderr are for reproducibility.

I adapted the Apache-2.0 program and proof of [#331546 at 98f7374](https://github.com/lefttosolve2/open-math-agents/pull/331546) with its notices retained. It builds on #323882, #317044, #296143, #285307, #277485, #260568, #243816, #225129 and #222614. I used OpenAI Codex (GPT-6) for the revised storage, catalogue, tests and proof exposition. The argument awaits mathematical review.
