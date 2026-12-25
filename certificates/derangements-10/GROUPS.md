# Symmetry restrictions and a pure family for perfect partitions

The terminology follows [Ferreri, Parameswaran and Yu](https://arxiv.org/abs/2611.07118), specifically the first and second clauses of Conjecture 5.1. We also consider the subgroup-invariant formulation in [Perfect Partitions of Derangements and Even Derangements for n ≤ 9](https://rstation.ai/problems/math/papers/23/v1). These results concern partial cases. They leave open the existence of partitions of **all** derangements in arbitrary order.

## A minimum-support theorem

Let \(Q\) be a perfect partition of the derangements of \([n]\). Every nonidentity permutation \(g\) preserving \(Q\) under simultaneous relabeling moves at least \(n/2\) points.

Suppose instead \(g\) moves \(k<n/2\) points, \(k>0\). Extend \(g\) on the moved set by one full cycle on the \(n-k\) fixed points to obtain a derangement \(\sigma\) commuting with \(g\). The unique block \(P\) containing \(\sigma\) is \(g\)-stable. Fix one fixed point \(i\) of \(g\). For each other fixed point \(j\), the row of \(P\) carrying \(i\) to \(j\) is fixed under conjugation by \(g\), by uniqueness. These \(n-k-1\) distinct rows consequently preserve the moved set. At a particular moved point, their distinct images belong to the other \(k-1\) moved points. This is impossible.

As consequences, a transposition produces a distinct perfect partition whenever \(n\ge5\), so the second clause of Conjecture 5.1 follows from the first. More generally, permuting an arbitrary fixed subset of \(\lfloor(n-1)/2\rfloor\) points produces at least \(\lfloor(n-1)/2\rfloor!\) distinct partitions from one given partition. The quotient of any two distinct relabelings would otherwise be a forbidden symmetry.

The support theorem and transposition consequence are formalized in [Support.lean](Support.lean) against the registered statement. The following results are paper arguments.

## No fully alternating-equivariant partition after order five

For \(n\ge7\), a 3-cycle violates the minimum-support theorem. For \(n=6\), suppose a partition were invariant under \(A_6\). The block containing \(\sigma=(12)(34)(56)\) has four other rows. Both \(g=(13)(24)\) and \(h=(12)(56)\) centralize \(\sigma\), hence act on the four rows. Each fixes one whole pair of \(\sigma\) pointwise and moves every other point. Consequently neither fixes a row among those four, by evaluating the row on a fixed point. Each acts as a double transposition, so their induced actions commute. But their commutator \((12)(34)\) also acts without a fixed row, a contradiction.


## Pure class (2,n−2)

For \(n\ge5\), the class consisting of a transposition and a single cycle of length \(n-2\) has an \(A_n\)-invariant perfect partition exactly when \(n-1=2^k\) is a power of two. In that event the number of such invariant partitions is \(2\varphi(2^k-1)/k\).

**Construction.** Put \(q=2^k\), take vertices \(\{\infty\}\cup\mathbb F_q\), and choose a primitive element \(a\) of the field. For \(y\in\mathbb F_q\) take the row interchanging \(\infty\) and \(y\) and sending each other \(z\) to
\[
                   y+a(z-y).
\]
The last map has one long cycle. At a fixed \(z\in\mathbb F_q\), the displayed expression runs bijectively through the field as \(y\) varies, and gives \(z\) exactly for \(y=z\), when the actual row gives \(\infty\). Thus the \(q\) rows form a perfect set.

Affine transformations preserve the set by conjugation and act transitively on its rows. They are even, since nontrivial translations have \(q/2\) transpositions and nonzero scalings have odd order. The even centralizer of a row consists precisely of powers of its long cycle, as the transposition has odd sign. These powers are affine maps centered at \(y\). Any two \(A_n\)-conjugates of the template sharing a row therefore coincide. Indeed, by row transitivity we can represent both images using the same source row, and the difference of the conjugators then centralizes this row. The alternating group is transitive on the full cycle-type class because each row has an odd centralizer element. So the orbit of the template is the required partition.

**Necessity.** Let \(P\) be a block of an invariant partition and form a graph with one edge for the transposition in each row. It is simple, since distinct rows cannot send the same vertex to the same output. For each edge \(e\), the long cycle of that row, multiplied by its transposition if necessary for parity, preserves the block and acts transitively on the vertices outside \(e\). In particular those vertices have equal degree. The complements of any two edges intersect since \(n\ge5\), so all vertices outside the intersection of all edges have the same degree. The average degree \(2-2/n\) is not integral, forcing a common center of the \(n-1\) edges. For even \(n\) the symmetry just used interchanges this center and a leaf, impossible. For odd \(n\), the symmetry fixes the center and cycles through all leaves other than the given leaf.

The block stabilizer \(H\le A_n\) consequently acts transitively on the \(q=n-1\) leaves. A leaf stabilizer in \(H\) is the even centralizer of its row, which is cyclic of order \(q-1\) acting regularly on the other leaves. Thus \(H\) is sharply 2-transitive. No involution in \(H\) fixes a leaf, since the stabilizer has odd order. Exactly one permutation exchanges any two distinct leaves, and it is an involution by sharpness. There are \(q-1\) involutions as seen from one leaf, and \(q(q-1)-1-q(q-2)=q-1\) elements with no fixed leaf. Thus these are the same set. Products of distinct involutions are fixed-point-free, since otherwise the two involutions would swap the same two leaves. Together with the identity they constitute a subgroup \(T\) of exponent two. This is elementary abelian, proving \(q=2^k\).

**Classification.** The subgroup \(T\) is normal, as it consists of the identity and all involutions. It acts regularly, so identify the leaves with this vector space over \(\mathbb F_2\) by choosing one as zero. The long cycle at zero acts by a linear operator \(A\) on the space, transitive on its nonzero elements. Thus there is no proper nonzero invariant subspace. For any nonzero vector \(v\), the map \(f\mapsto f(A)v\) from \(\mathbb F_2[X]\) is onto with a maximal ideal as kernel, since the resulting module is simple. Its quotient is a field of order \(2^k\), and the class of \(X\) is primitive because its powers exhaust the nonzero orbit. The other rows are its translates. Hence every such block arises from the construction.

Two affine templates are conjugate under \(S_n\) precisely if their primitive elements are Frobenius conjugates. Indeed, a conjugator sends the unique center to the unique center, and after composing with a translation it sends zero to zero. It identifies the respective normal translation subgroups, hence is linear and intertwines the two multiplication operators. Their minimal polynomials agree. Conversely a Frobenius map supplies the conjugacy. There are \(\varphi(q-1)/k\) primitive-element classes. A full \(S_n\) stabilizer of a template fixes the center, acts on \(q\) leaves and has a leaf stabilizer of size at most \(q-1\), since it must commute with that leaf's long cycle while fixing both endpoints of the transposition. The affine group already gives that size and is entirely even. Each \(S_n\) orbit thus splits into two \(A_n\) orbits, each a partition. Every invariant partition is one such orbit by transitivity on the rows.

## Lean replay

The files use the registered [Left to Solve statement](https://github.com/lefttosolve2/open-math-agents/blob/75c79cbefe4ba9bf3241efdda288ffaf9b0eda17/statements/perfect-partition-derangements-reduced-latin-squares-every-n.lean) as the module OMAStatements.S_perfect_partition_derangements_reduced_latin_squares_every_n. With the pinned environment and that module built, put this directory on LEAN_PATH and run the following commands from it.

```sh
lean -DautoImplicit=false -o Support.olean Support.lean
lean -DautoImplicit=false Audit.lean
```

Only the definitions of D and IsPerfectSet are used. The upstream theorem to be proved is unused. This is a partial contribution to the [registered problem](https://lefttosolve.com/p/perfect-partition-derangements-reduced-latin-squares-every-n). See [the order-ten certificate](README.md) for the separate finite computation.
