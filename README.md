# Exponential weights for polynomial representations of linear equalities

[Seven-page paper](output/pdf/equality.pdf) · [Exact theorem in Lean](formal/Exact.lean) · [Every input size](formal/Arity.lean) · [Worked example](formal/Applications.lean) · [Kernel replay](formal/kernel.log)

**The question.** A Boolean function accepts exactly when a linear form equals one. How much smaller can its integer coefficients become if the form is replaced by a polynomial of much higher degree? [Babai, Hansen, Podolskii and Sun, §4, p. 1057](https://www.mathnet.ru/links/eaf033832aab737944f7b57594dbefff/im9113_eng.pdf#page=19) ask for a Beigel-type lower bound for this model. They use multilinear polynomials. Only the zero set is prescribed. A false input can have either sign.

**Result.** For any positive integers D and L, group the bits into L+1 blocks, with 2D+1 in the first and 2D in each of the others. Write s_i for the count of ones in block i. Test whether

    s_0 − 2s_1 + 4s_2 − 8s_3 + … + (−2)^L s_L = 1.

The smallest possible largest absolute nonconstant coefficient is exactly 2^L at every degree bound from 1 through D. Take D=1000 and L=100. This test uses 202,001 bits and still needs a coefficient at least 2^100 in magnitude at degree 1000. The defining linear test attains that weight. In fact at least one nonconstant coefficient supported entirely on the last block is a nonzero multiple of 2^L. Pages 1–2 contain the proof. Section 5 gives a single example at each n ≥ 64 that works up to the integer square root of n.

The central step averages over each restriction of the last block. Interpolation forces a common rational root. Its denominator divides a sum of top coefficients for each restriction. Taking finite differences isolates the coefficient of one specified monomial, even for completely asymmetric competitors.

## Scope

* The [Lean guide](formal/README.md) gives the precise model, trusted dependencies and replay command. It covers both sides of Theorem 1.1, the stronger divisibility conclusion and the all-size consequence in §5.
* Sections 2–4 have written proofs. Section 2 determines the entire low-degree vanishing space over the reals. Section 3 uses the published [Alon–Vũ theorem](https://web.math.princeton.edu/~nalon/PDFS/av1.pdf#page=4) to give one polynomial-time family with log₂ weight at least c ε n/d simultaneously through degree n^(1−ε), for every fixed ε between zero and one. Section 4 treats higher defining degrees. These claims fall outside the formal verification.
* The predicate here tests equality to zero. Scaling by arbitrary real numbers or allowing many different powers on the same support changes the definition of weight. See §5 for the latter convention.
* The arguments, code, checks and text were developed with AI assistance. This preprint has not undergone external peer review. Priority is unconfirmed.

## Reproduce

Use Python 3.10 or newer with assertions enabled and a TeX installation with pdfLaTeX. Run from the repository root. The direct rank calculations can take several minutes.

    shasum -a 256 -c SHA256SUMS
    sh verify.sh
    sh build.sh
    sh formal/replay.sh /absolute/path/to/built/mathlib

The article builds in a temporary directory with shell escape off. A warning or overfull box fails the build. Font and TeX versions can affect the bytes on another system.

[Direct checks](checks/direct.py) enumerate the full cube in seven instances, then compute a rank lower bound modulo 1009 for both the evaluation map and a set of explicit kernel vectors. Since the two ranks add to the column count, both bounds are exact over the rationals. See the [15 ranks](checks/direct.log), including 969 from 1,160 columns and 12,488 true inputs at degree three on 19 bits. The script also tests 489 monomial types by exact rational interpolation and 3,361 individual coefficient extractions. [Pair restrictions](checks/restricted.py) use fraction-free elimination on 25 restricted cases and test 24,155 translated simplex placements. See the [separate log](checks/restricted.log). The finite computations serve as checks on the proofs.
