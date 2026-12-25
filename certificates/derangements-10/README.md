# A perfect partition of all derangements on ten letters

This certificate supplies the **n = 10 case** of [the Left to Solve question](https://lefttosolve.com/p/perfect-partition-derangements-reduced-latin-squares-every-n). The conjecture for all orders remains open. The certificate is a finite construction for independent review.

All 1,334,961 fixed-point-free permutations of ten letters split into 148,329 sets of nine. Within each set, every ordered pair of distinct letters occurs exactly once as an input and its image. Adding the identity to each set gives a Latin square.

## Check the construction

Download [ten10.txt](ten10.txt) and [verify10.py](verify10.py) into one directory. Run with standard Python 3 and assertions enabled.

```sh
python3 verify10.py
```

An independent C++ check enumerates all 10! permutations in lexicographic order and compares their membership with the fixed-point test. From the directory with [expand.cpp](expand.cpp) and the same data file, run

```sh
c++ -std=c++20 -O2 expand.cpp -o expand
./expand
```

The Python verifier counts distinct derangements using inclusion-exclusion for the target size. The C++ verifier compares exact sets. Both check the Latin condition. Neither needs the search program or any downloaded libraries. Keep assertions enabled in both. These are ordinary finite computations, outside the site's Lean checker.

The SHA-256 digest of the original ten10.txt is `07d61adafa8c92f19e676c1b06a399bee06af909acd15a96b0af534a01f82fcd`. Trailing spaces are immaterial to the construction.

## How to read the certificate

Each of 451 lines lists nine ten-digit strings. Digit i (starting at 0) is the image of i. Interpret the letters 0 through 8 as a + bi in the field of nine elements, with label a + 3b and i² = −1, and letter 9 as infinity. Generate the permutation group by translations by 1 and i, multiplication by −i, and inversion exchanging zero and infinity. This action of PSL(2,9) has 360 elements.

For each line, conjugate all nine permutations simultaneously by each group element. Regard the nine rows as unordered, keeping each distinct block once within that orbit. The checker rejects repeats of any row across the resulting blocks. Conjugation preserves the off-diagonal coverage condition. The total follows from the orbit sizes.

| Blocks in one orbit | Number of representatives |
| ---: | ---: |
| 36 | 1 |
| 45 | 1 |
| 72 | 4 |
| 90 | 12 |
| 180 | 50 |
| 360 | 383 |

## Finding the partition

The approach uses the subgroup-orbit idea from [Perfect Partitions of Derangements and Even Derangements for n ≤ 9](https://rstation.ai/problems/math/papers/23/v1), Lemma 3.1. The choice of group, search and order-ten data here were developed for this case. The question comes from [Ferreri, Parameswaran and Yu](https://arxiv.org/abs/2611.07118), Conjecture 5.1. Their Example 5.2 considers this same order.

There are 3,760 orbits of individual derangements, including 3,676 with trivial stabilizer. If a row is used, its entire stabilizer must preserve the block that contains it. Build a block through a chosen row by adding whole orbits under that stabilizer, rejecting repeated cells and any second use of a global row orbit. Conjugates of such a block cover the selected row orbits exactly once provided each row's stabilizer is contained in the block stabilizer.

First handle large stabilizers, then use blocks of nine free row orbits. Reserve 200 free row orbits for the 50 rows with stabilizer of order two, one representative per orbit. Each such last block takes four pairs interchanged by its involution. After assigning part of this remainder, test the residual incidence matrix over the field of two elements. The first search left the all-ones vector outside its column span. Changing the block through the order-eight stabilizer changed the parity of the leftover orbits and enabled an exact cover. The published construction can be checked without relying on any search choices.

## Consequence for multiplicity

For any n ≥ 5, **if a partition exists, relabeling by a transposition produces a different one**. More generally a nonidentity symmetry of a partition must move at least half the letters. Suppose it moves k < n/2. Extend its action on the moved letters by a single cycle on all the fixed letters. This gives a commuting derangement, hence the unique block containing it must be invariant under the symmetry. Fix a letter x outside the support. Exactly n−k−1 rows send x to another fixed letter. Each of these rows is fixed under conjugation by uniqueness at that ordered pair. Each therefore preserves the moved set. At a moved letter there are only k−1 possible off-diagonal images in that set, contradicting n−k−1 > k−1.

This proves the multiplicity implication for labeled partitions, with no claim about enumeration up to isomorphism.

[Symmetry proofs and Lean replay](GROUPS.md) give the general support bound and its consequence for multiplicity, plus a separate paper argument for a single cycle type.
