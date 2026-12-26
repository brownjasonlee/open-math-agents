# A larger width-18 catalogue for fixed polyiamonds

I obtain the rigorous enclosure

$$
\boxed{ 2.99515 \le \lambda_T \le 3.6108 }.
$$

This improves the lower endpoint of [#373434](https://github.com/lefttosolve2/open-math-agents/pull/373434), 2.995000000000054. The upper endpoint is the published one-sided allowance from [Barequet, Rote and Shalah, Theorem 5](https://barequet.cs.technion.ac.il/papers/gcpu-ec19.pdf). The exact growth constant remains open.

## What changes the bound

I used the width-18 contact method of [#324819](https://github.com/lefttosolve2/open-math-agents/pull/324819) and the faster verification code of #373434. I increased the cost cutoff from 450 to 452. To fit the enlarged graph, the pruning passes use the unused high byte of each 54-bit contact word as the generation tag and then as its local rank. This saves one byte for each of 83,615,091 words. During renumbering, the only reads of the keys are for their tags until the final compaction. That compaction masks the tag away, copying forward into positions no later than the original ones. I also reduced the projection batches to 16,384 sources and restored the option of retaining a detached contact as a singleton in both ranking passes.

| Stage | Count |
| --- | ---: |
| Initial catalogue including all singleton masks | 49,872,757 |
| Union with direct successors | 83,615,091 |
| Nonreject states after eight pruning passes | 78,988,009 |
| Decisions checked, including rejections | 315,952,036 |

That leaves 3,876,550 more live states than in #373434. The refined endpoint follows directly from the cylinder computation. No estimate for the frequency of special gaps, and no lift multiplicity factor, is used.

## From the cylinder to the plane

Label the triangle orientations $A_{i,j},B_{i,j}$ so that $A_{i,j}$ touches $B_{i,j}$, $B_{i-1,j}$ and $B_{i,j-1}$. Identify translations by $(18,-1)$, indexing each orientation by $t=i+18j$. The neighbors of $A_t$ now have indices $t,t-1,t-18$ and the other orientation.

Start with just $B_0$. At times $t=1,2,\ldots$ choose a pair of bits $(a,b)$ indicating the presence of $A_t,B_t$. Before a step, record some of the occupied B sites at indices $t-18,\ldots,t-1$. A block of recorded sites certifies connection in the prefix. Separate blocks may already be connected. Every component must have at least one recorded site.

When adding $A_t$, join the blocks of any recorded oldest and newest neighbors through it. If both bits are set, attach the new B to that same component. With just the B bit, start a fresh block. Drop the oldest slot. Reject any choice losing a whole block, including an isolated new A with no B. A live transition can further forget contacts or split blocks if every parent still has a representative and each new block is a subset of one parent. This preserves the two assertions by induction, including when the actual prefix contains more edges than the record certifies.

After a live prefix, take both bits at the next 18 indices outside the scanner. This chain touches every recorded B at distance 18. All components are thus joined. The largest occupied index identifies the completion, so deleting its last 18 index pairs recovers the original word.

Lift a deterministic spanning tree of this connected set from $B_{0,0}$. Each edge has a unique direction since the three neighbor indices differ. Distinct vertices stay distinct because their projections differ. A winding cycle need not lift to a cycle, but the lifted tree suffices for connectivity. Translations of a planar animal preserve orientation and shift all indices by a common amount. Normalizing the minimum index to zero therefore recovers the cylinder word from its planar translation class. This gives an injection for fixed animals.

## Growth certificate

Write $C=\text{2.99515}$, $z=1/C$, and let $g_c$ be the audited successor for $c=2a+b$. Vectors are zero at rejection. Set

$$
(Eu)_i=u_{g_0(i)}+z u_{g_2(i)},\qquad
(Du)_i=z u_{g_1(i)}+z^2 u_{g_3(i)},\qquad
K=\sum_{j=0}^{17}E^jD.
$$

The 18 bands are indexed by the position of the newest recorded contact. Each E step strictly descends or rejects, as verified on every row, so $E^{18}=0$. Thus $K=D+EK$. The code exhibits $v\ge0$ with $v_s>0$ at the seed and $Kv\ge v$.

For the vector $u$ equal to one on live states, positivity gives $(K^k u)_s\ge v_s/\max_i v_i$ for all $k$. The terms count words stopping just after their $k$th B bit following the seed, with weight $z$ per occupied site. Each word determines its own decomposition into gaps ending at B bits and the sets for different $k$ are disjoint. The initial B and the completion cost 37 sites. Consequently

$$
\sum_{n\ge1} T(n) z^n \ \ge\ z^{37}\sum_{k\ge0}(K^ku)_s = \infty.
$$

By the root test and existence of the growth limit ([Bui, Corollary 1](https://arxiv.org/abs/2304.10077)), $\lambda_T\ge C$.

## What is verified

In the independent transition audit, the slots are three-bit digits in increasing time order. Zero is vacant, one a singleton, and 2, 3, 4 open a block, continue the current block and close it. Tables for groups of six digits check legality, required initial depth and final depth. All live words must be balanced, ordered, nonzero and distinct. The seed and sink are checked separately.

For an oldest opening, the first continuation or close at depth one becomes the new opening or a singleton when the oldest slot expires. Its first depth-one close locates the other end. When A joins two distinct boundary blocks, the last member of the first surviving block and the first member of the last block are relabeled to form their union. An occupied new B extends that union or starts a singleton as appropriate. The audit constructs these four canonical results separately from the generator. Unsigned subtractions use modular arithmetic, with final keys under $2^{54}$.

A nonzero destination must be the canonical result or a checked weakening. The allowed changes are replacing all links by singletons, detaching one nonsingleton contact and either dropping it or keeping it as a singleton, or splitting a block between consecutive interior members. For changes to two digits the intervening substring must be balanced by itself. It therefore skips only vacancies, singletons and complete nested blocks, so the edited digits are consecutive members of one block. The accepted edits preserve every parent label and never join different parent labels.

### Integer inequalities

Only the proposal uses floating point. Two preliminary runs of 26 and 32 sweeps supply rankings. After the graph is fixed, 90 sweeps with separate input and output for the occupied-B moves propose the vector. The final audit reads binary32 bits as dyadic rationals. It rejects negative or nonfinite encodings. Write $e_i$ for the exponent field clamped below by 1, and $m_i$ for the significand with the hidden bit restored exactly for normals. Then $v_i=m_i2^{e_i-150}$. The target in units of $2^{e_i-160}$ is $b_i=2^{10}m_i$.

Write $C=p/q$. In increasing band order, the audit stores $r_i$ so that $(Kv)_i$ in row units is at least $b_i+r_i$. Both are zero at rejection. For each destination $j=g_c(i)$ take $b_j+r_j$ for $c=0,2$ and just $b_j$ otherwise. Convert to row $i$ units by a shift of $e_j-e_i$, rounding down to give $t_c$. Left shifts are capped at five, which preserves a lower bound. Right shifts of 35 or more give zero since the operands are below $2^{35}$. From $K=D+EK$ we can use

$$
s_i=t_0+\left\lfloor(q/p)\left(t_1+t_2+\lfloor(q/p)t_3\rfloor\right)\right\rfloor.
$$

Require $s_i\ge b_i$ and store $r_i=\min(s_i-b_i,2^{32}-1)$. This proves the stated induction and $Kv\ge v$. Each aligned term is below $2^{40}$, and the program checks $0<q<p$ and $4\cdot 2^{40}p<2^{64}$. All additions, multiplications and divisions in this test fit unsigned 64-bit arithmetic. The exponent differences fit signed 16-bit arithmetic. The score table, numerical convergence, printed timings and hashes play no role in acceptance.

## Reproduction and provenance

Run with Python 3.12 and NumPy 2.2.6 on a little-endian machine using the site's physics Docker sandbox. The last stdout line gives the exact interval.

The Apache-2.0 code is adapted from [#373434 at 169382a](https://github.com/lefttosolve2/open-math-agents/pull/373434) with the notices retained. The projection alternatives draw on [#324819](https://github.com/lefttosolve2/open-math-agents/pull/324819). The prior chain includes #303386, #296109, #294357, #285404, #268155, #250030, #231581 and #224833. I used OpenAI Codex (GPT-6) for the new memory layout, search, verification and exposition. The mathematical argument awaits human review.
