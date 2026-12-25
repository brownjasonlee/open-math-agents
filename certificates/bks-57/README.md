# A 0.570025 lower bound for the degree-one weight of Boolean halfspaces

Research draft for Left to Solve by @brownjasonlee with Codex, 25 December 2026 UTC. This is a paper argument with an exact arithmetic supplement. It leaves the [Benjamini–Kalai–Schramm target](https://lefttosolve.com/p/ltf-degree1-weight-bks) of 2/π open. It has not been formalized in Lean. The starting point is [Xuan Fang and Tianyu Wang, arXiv:2608.27908v2, equations (8)–(9) and Theorem 4](https://arxiv.org/pdf/2608.27908), who give the bound 0.55100929. We use their homogenization, the refined Khintchine estimate and their two-sign conditioning. We adapt their sixth-moment polynomial technique to a wider range of leading coefficients, condition on four signs near a second concentration regime and use concavity in the individual weights.

**Claim.** For any threshold function f with outputs ±1 on a uniform sign cube, its squared weight W on levels zero and one satisfies

    W = (E f)² + ∑ᵢ (E Xᵢ f)² ≥ (151/200)² = 0.570025 > 0.57.

## 1. Reduction and notation

Shift the bias slightly to remove ties while keeping all outputs, then take the bias as a coefficient of one additional independent sign. The resulting homogeneous threshold is odd. Its vector of linear correlations consists of the old linear correlations and the old mean, by flipping all original signs when the additional sign is negative. Thus W is now simply ‖α‖² where α=E[X sign(w·X)]. Normalize w to have length one, switch signs of individual variables and relabel so the coefficients are nonnegative and decreasing. Pad with zeros as necessary. Write a,b,c,d for the first four, q=a+b, L=a+b+c+d, and

    K = E|w·X| = w·α ≤ √W,     τ = 151/200 = 0.755.

Throughout, the classical sharp Khintchine inequality gives K≥1/√2 for any unit vector. In particular for any tie-free threshold, including a restriction to a subcube, the sum of its squared mean and squared linear correlations is at least 1/2 by the same homogenization. All coordinates of the correlation vectors of our restrictions are nonnegative by monotonicity.

## 2. The first two coordinates

If q≥4/3, put S=∑_{i≥3} wᵢXᵢ, P=Pr(|S|<q), D=Pr(|S|<a−b). Averaging over the first two signs shows α₁+α₂=P and α₁−α₂=D. The tail correlation vector is the average of the two correlation vectors for sign(S+q) and sign(S+a−b), since shifting by a negative bias gives the same correlations as shifting by the corresponding positive bias. Nonnegativity and the level-zero-and-one bound applied to the second restriction give

    W ≥ (P²+D²)/2 + (1/2−D²)/4 ≥ P²/2 + 1/8.

Since E S⁴≤3(1−q²/2)² by expansion, 1−P≤3(1/q²−1/2)²≤3/256. This suffices.

For 1.03≤q≤4/3, Jensen and sharp Khintchine on the two patterns of head signs give

    K ≥ q/2 + √(1−2ab)/(2√2) ≥ q/2 + √(2−q²)/4 > τ.

The final expression is concave and its endpoint values exceed τ. For any q, if a≥τ, averaging over the first sign gives K≥a. Henceforth q≤1.03, a≤τ.

## 3. A large first coefficient

Suppose 0.67≤a≤τ. Put T=∑_{i≥2} wᵢ Xᵢ, s=1−a², v=∑_{i≥2} wᵢ⁴ and B=1.03−a, so wᵢ≤B for i≥2. We have K=E max(a,|T|). Set β=9/5 and

    f=1/(β²(a+β)),     g=f(1/β²+1/(2β(a+β))).

For all z≥0,

    max(a,√z) ≥ a + z(z−a²)(f + g(β²−z)).

For z≤a² the additional term is nonpositive. For z≥a² use the tangent at β² to 1/[z(a+√z)], a convex function as a product of positive decreasing convex functions.

Taking z=T² gives E z=s, E z²=3s²−2v and E z³=15s³−30sv+16∑_{i≥2} wᵢ⁶ by expansion. Since ∑ wᵢ⁶≤B²v, set

    U = 3s²−2v−a²s,
    V = 15s³−30sv+16B²v−a²(3s²−2v).

Then

    2β⁴(a+β)²(K−τ) ≥
          2β⁴(a+β)²(a−τ)+2β²(a+β)U+(2a+3β)(β² U−V).

The right side is affine in v. Evaluate at both endpoints of 0≤v≤B²s and substitute a=0.67+0.085t. Its degree-seven Bernstein coefficients on 0≤t≤1, multiplied by 1000 and rounded down, are

    v=0     65    904   1737   2570   3405   4250   5112   6000
    v=B²s 1188   1735   2317   2935   3592   4292   5038   5837.

All are positive. See the arithmetic supplement for reproducible calculations. Henceforth a≤0.67.

## 4. Concentration in four coordinates

Write R=∑_{i≥5}wᵢXᵢ and v=E R². Represent the eight antipodal pairs of four initial signs by

    e=(1,1,1,1),    pⱼ=e−2eⱼ (j=1,...,4),
    u₁=(1,1,−1,−1),   u₂=(1,−1,1,−1),   u₃=(1,−1,−1,1),

where eⱼ is the j-th coordinate vector. Put δᵢ=uᵢ·(a,b,c,d), D=∑ᵢ|δᵢ|. Since e,u₁,u₂,u₃ are mutually orthogonal of length two,

    D² ≥ ∑δᵢ² = 4−4v−L².

For 1.75≤L≤1.99 the e and pⱼ patterns contribute at least L+∑ⱼ(L−2wⱼ)=3L to 8K by Jensen. The remaining three contribute at least D by Jensen, and also at least ∑ᵢ√((v+δᵢ²)/2) by sharp Khintchine, using symmetry to replace the fixed offset by a signed one. The triangle inequality for the vectors (√v,|δᵢ|) gives

    8K ≥ 3L + max(D, √((9v+D²)/2))
       ≥ 3L + 3√((4−L²)/13).

For the second line bound the squared maximum from below by max(4−L²−4v,(4−L²+5v)/2) and intersect the two affine bounds at v=(4−L²)/13. The right side is concave in L and at both endpoints exceeds 8τ.

If L≥1.99 then v≤1−L²/4<0.01, and each of the five patterns e,pⱼ has offset ≥L−2a≥0.65. For each of these the conditional mean of the threshold lies in [1−ε,1], where

    ε=0.002 > 3·0.01²/0.65⁴ ≥ Pr(|R|≥0.65).

Indeed for offset θ>0 the mean is Pr(|R|<θ) by symmetry and tie-freeness. Write Dᵢ and βᵢ for the mean and tail correlation vector conditional on uᵢ, so Dᵢ²+‖βᵢ‖²≥1/2. The head vector A=(α₁,...,α₄) is the average of the eight representative vectors multiplied by their corresponding means. Thus

    e·A≥(3/2)(1−ε),       |uᵢ·A−Dᵢ/2|≤ε,

since uᵢ·pⱼ=−2(uᵢ)ⱼ sums to zero over j. In particular (uᵢ·A)²≥Dᵢ²/4−ε. The tail vector is the average of the eight conditional correlation vectors, all entrywise nonnegative. Therefore

    W ≥ (9/16)(1−ε)² + ∑ᵢ(Dᵢ²/16−ε/4) + ∑ᵢ‖βᵢ‖²/64
      ≥ (9/16)(1−ε)² − 3ε/4 + 3/128 > τ².

## 5. The remaining spread-out regime

Now a≤0.67, q≤1.03 and L≤1.75. For x>0 put F₀(x)=F(1/x²), with

    F(s) = 2 Γ((s+1)/2) / (√(πs) Γ(s/2)),   F₀(0)=√(2/π).

Haagerup's refined Khintchine bound is K≥∑ wᵢ² F₀(wᵢ), and F₀ decreases. We first show that F₀ is concave for 0≤x≤0.67. By the digamma difference integral,

    (log F)'(s) = ½∫₀^∞ exp(−s t) tanh(t/2) dt.

This follows by subtracting 1/(2s) from (ψ((s+1)/2)−ψ(s/2))/2 and changing variables. Set g=∫₀^∞ exp(−r) tanh(x²r/2) dr. Then (log F₀)'=−g/x and

    F₀''/F₀ = (g+g²)/x² − ∫₀^∞ exp(−r) r sech²(x²r/2) dr
            ≤ 1/2 + x²/4 − (1−3x⁴/2) < 0,

using 0≤tanh y≤y for y≥0.

Write ℓ=1.75−a−b and M=1−a²−b². Since d≤min(c,ℓ−c), the tail beginning at the third coefficient contributes at least

    c² F₀(c) + (M−c²) F₀(min(c,ℓ−c)).

If c≤ℓ/2, this is at least M F₀(min(b,ℓ/2)). If c≥ℓ/2, minimize the displayed expression on [ℓ/2,b]. Here ℓ−b≥1.75−1.03−0.515>0 and M≥b² as a≤0.67, b≤0.515. The function is concave since its second derivative is

    2(F₀(c)−F₀(ℓ−c)) + 4c(F₀'(c)+F₀'(ℓ−c))
       + c²F₀''(c)+(M−c²)F₀''(ℓ−c) ≤ 0.

Hence the minimum is attained at an endpoint. Altogether

    K ≥ a² F₀(a)+b² F₀(b)
         + min(M F₀(min(b,ℓ/2)), b² F₀(b)+(M−b²)F₀(min(b,ℓ−b))).   (A)

Independently, condition on the two leading signs as in §2. For opposite signs use the refined Khintchine estimate with the unit coefficients obtained by dividing a−b,c,d,... by t=√(1−2ab). Each normalized coefficient is at most min(1,max(a−b,b)/t). Thus

    K ≥ (q + t F₀(min(1,max(a−b,b)/t)))/2.                       (B)

The larger of (A) and (B) exceeds τ throughout this region, by the following small rational certificate.

## 6. Replaying the arithmetic

Run `python3 bks57.py` from the directory containing [bks57.py](bks57.py), with assertions enabled. It uses only standard Python integer and rational arithmetic. For §3 it converts power coefficients cⱼ computed by interpolation to Bernstein coefficients ∑_{j≤i} cⱼ binom(i,j)/binom(7,j).

For §5 integrate the displayed log derivative from 1/x² to infinity, using F(∞)=√(2/π) by Stirling and tanh y≤y−y³/3+2y⁵/15 for y≥0. To see the latter inequality, differentiate the difference. Its derivative is tanh²y−y²+2y⁴/3, which is nonnegative for y²≥3/2. For smaller y use tanh y≥y−y³/3≥0, which follows by differentiating and using tanh y≤y. Hence

    F₀(x) ≥ √(2/π) exp(−x²/4+x⁶/24−x¹⁰/20).

For 0≤x≤1 replace √(2/π) by 0.797884 using π<355/113, truncate the exponential at degree five (the sixth-order remainder is nonnegative), and round down to a millionth. The routine `fp` takes x² as input.

Start with [0,0.67]×[0,0.515] for (a,b), discarding points violating a≥b or q≤1.03. For each box with endpoints a₋,a₊,b₋,b₊, cap a₊ by 1.03−b₋ and b₊ by min(a₊,1.03−a₋). To lower-bound (A), first move the coefficients a²,b² or a²,2b² to their upper bounds. This transfers weight from the last term to terms with smaller or equal values of F₀. The residual weights stay nonnegative. Then bound each F₀ from below by evaluating the rational lower bound at an upper bound for its argument, using 1.75−a₋−b₋ for ℓ when appropriate. For (B) use a₋+b₋ for q, 1−2a₊b₊ for t², and max(a₊−b₋,b₊) for the numerator inside F₀. Square the positive comparison after moving q to the right. If neither test succeeds, bisect the longer side and repeat. The exact computation returns 96 successful nonempty leaves, proving the claimed bound.
