# Formal verification of the exact weight

Start with [Exact.lean](Exact.lean) and [Arity.lean](Arity.lean). The main propositions are Equality.exact_weight, Equality.every_size and Equality.sqrt_tradeoff. The build uses Lean 4.36.0 and prebuilt Mathlib at fc4f59e577feb1a4956671bc04ac18aaaf8cd842. Put that Lean binary on PATH. From the root of the archive run

    sh formal/replay.sh /absolute/path/to/built/mathlib

The script builds all 14 local source modules with warnings treated as errors in a fresh directory. It takes no previously compiled project modules from this archive. It relies on the installed Lean and Mathlib builds. See [verified.log](verified.log) for all 20 axiom reports. The final statements depend only on propext, Classical.choice and Quot.sound. No proof placeholder is used.

For a fresh setup with elan and Git, enter the formal directory and run the following. The last command uses the freshly fetched Mathlib dependency.

```sh
lake update
lake exe cache get
sh replay.sh .lake/packages/mathlib
```

To ask leanchecker to replay each compiled module, add `RECHECK=1` before `sh replay.sh`. The [replay transcript](kernel.log) includes these checks. The compiler and Mathlib commit are pinned in [lean-toolchain](lean-toolchain) and [lakefile.toml](lakefile.toml).

## Reading the statement

* In [Grid.lean](Grid.lean), a variable is a block and a position in that block, or a position in the separate last block. Distinct blocks are separate coordinates even when they use the same position label. A support is a tuple of finite subsets, one per block, together with the subset for the last block. Every multilinear monomial occurs once in this encoding. Its cost is its degree. An assignment is the tuple of subsets set to one. The monomial is one exactly when each of its subsets lies inside the assignment.
* In [Exact.lean](Exact.lean), attainable quantifies over all finite sets of supports P and all integer coefficient maps c. The degree is at most d, and W bounds the absolute value of each coefficient other than the constant. The equivalence is required on every assignment. IsLeast asserts existence at the indicated weight and minimality against every competing weight.
* The paper parameter L is written L+1 in Lean, with Lean L a natural number starting at zero. Thus there are L+1 earlier blocks in Lean and one final block. Theorem exact_weight only assumes lower bounds on the block sizes. [Arity.lean](Arity.lean) fixes the positions to initial intervals of natural numbers and adds the spare positions to the last block. For n ≥ 64 it constructs one test with exact minimum 2^(⌊√n/2⌋−2) simultaneously for 1 ≤ d ≤ ⌊√n⌋.
* [Linear.lean](Linear.lean) constructs the explicit constant and singleton terms. It also proves evaluation at the empty assignment is the constant. [Chain.lean](Chain.lean) defines the target predicate onSlice and proves that a competing polynomial with nonzero constant vanishing on the slice has a nonempty last-block support with nonzero coefficient divisible by the indicated power. It constructs the admissible integer simplex directly and evaluates it at an explicit rational vector.

[Applications.lean](Applications.lean) chooses the largest exponent available from whole blocks, proves that every such test is nonconstant, and specializes the result to 202,001 bits and degree 1,000. The exact minimum is 1,267,650,600,228,229,401,496,703,205,376.

## Lower-bound dependencies

[Main](Main.lean) combines the general affine substitution with [Reduce](Reduce.lean), which first restricts the polynomial to each subset of the last block and then groups pure terms by size. [Grid](Grid.lean), [Blocks](Blocks.lean) and [Average](Average.lean) derive the block average by counting. [Space](Space.lean) and [Simplex](Simplex.lean) prove closure under affine products and interpolation in the falling-factorial basis. [Axis](Axis.lean) clears denominators exactly. [Coefficient](Coefficient.lean) proves the divisibility and successive finite-difference isolation. All interpolation in this check takes place over the rationals.

The development covers the integer multilinear theorem and its exact arity corollary. It makes no assertion about the literature, polynomial time for the separate matrix family, real vanishing ideals, or the higher defining degree results.
