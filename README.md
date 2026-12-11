# Gauss's first proof of quadratic reciprocity

A Lean 4 formalization of [*Gauss's first proof of Quadratic Reciprocity, remastered*](paper/gauss-reciprocity.pdf) by **David B. Leep and Paul Pollack**. It proves quadratic reciprocity by induction on primes, using three possible lifts of a modular square root to carry out the descent. It also proves both supplementary laws.

The paper is by David B. Leep and Paul Pollack; the Lean formalization was produced by OpenAI Codex, as described in Section 6 of the paper. The PDF linked above and its [LaTeX source](paper/gauss-reciprocity.tex) are the manuscript to which the source references below refer.

## Main results

For distinct odd primes $p$ and $q$, the law of quadratic reciprocity states

$$
\left(\frac{p}{q}\right)\left(\frac{q}{p}\right)
= (-1)^{\frac{p-1}{2}\frac{q-1}{2}}.
$$

Here $\left(\frac{a}{p}\right)$ is the Legendre symbol: it is $0$ when $p$ divides $a$, $1$ when $a$ is a nonzero square modulo $p$, and $-1$ otherwise. The supplementary laws determine the symbols at $-1$ and $2$:

$$
\left(\frac{-1}{p}\right)=(-1)^{(p-1)/2},
\qquad
\left(\frac{2}{p}\right)=(-1)^{(p^2-1)/8}.
$$

| Result | Lean declaration | Proof |
| --- | --- | --- |
| Theorem 1: quadratic reciprocity | `Gauss.quadratic_reciprocity` | [Solution.lean](Solution.lean) |
| Theorem 2: first supplementary law | `Gauss.supplementary_neg_one` | [Supplements.lean](Supplements.lean) |
| Theorem 2: second supplementary law | `Gauss.supplementary_two` | [Supplements.lean](Supplements.lean) |

[Challenge.lean](Challenge.lean) collects the three theorem statements. In Lean, `legendreSym p a` denotes the symbol with numerator `a` and prime denominator `p`.

## How the proof works

For an odd positive integer $d$, write $d^\ast$ for the choice of $d$ or $-d$ congruent to $1$ modulo $4$. Reciprocity is equivalent to

$$\left(\frac{q^\ast}{P}\right)=\left(\frac{P}{q}\right)$$

for odd primes $q<P$. The proof assumes reciprocity for pairs of smaller primes and establishes this identity at $P$.

The central comparison lemma starts with $D=rs$, where $r,s<P$ are odd primes (also allowing $s=1$). If $D^\ast$ is a square modulo $P$, choose its odd square root $x_0$ with $0<x_0<P$, then take the first member of

$$x_0,\qquad x_0-P,\qquad x_0-2P$$

that is coprime to $D$. Each prime factor of $D$ can exclude at most one candidate, so one of the three works. The choice of the *first* admissible candidate gives the estimates needed to write

$$x^2-D^\ast=Pk\quad\text{or}\quad 4Pk,\qquad 0<|k|<P.$$

The induction hypothesis applies to the odd prime factors of $k$. Together with the supplementary laws, it yields the comparison lemma: $(P/r)=(P/s)$. Symbols with denominator $1$ are interpreted as $1$.

To finish the induction, the proof constructs an odd auxiliary prime $s<P$ with $(P/s)=-1$:

- If $P\equiv5$ or $7\pmod8$, use a prime divisor of $P-2$ with $(2/s)=-1$.
- If $P\equiv3\pmod8$ and $P\ge5$, use a prime divisor of $P-8$ with $(2/s)=-1$, and the identity $(8/s)=(2/s)$.
- If $P\equiv1\pmod8$, a factorial argument gives the stronger bound $s<\sqrt P$. This is Tate's bound, proved using David B. Leep's proof of Proposition 4, lifting square roots to prime powers, and the Chinese remainder theorem.

The formalized scope is Theorems 1 and 2, Lemmas 3 and 5, Proposition 4, and the auxiliary-prime construction in Sections 2–4. The historical discussion in Section 5, including its additional characterization of the reduced denominator of $N/(m+1)!$, is not formalized.

The internal proofs use Jacobi symbols to handle products and denominator $1$ uniformly. Mathlib supplies Euler's criterion, multiplicativity, and standard arithmetic results; the pairing proof of Euler's criterion in Section 2 is not reproduced. The first supplementary law follows from Euler's criterion; the second is proved by multiplying alternating signed representatives of the even residues and cancelling the half-factorial. The descent and auxiliary-prime construction are proved in this repository.

## Reading the source

Start with [Challenge.lean](Challenge.lean) for the statements and [Solution.lean](Solution.lean) for the final induction. The supporting modules follow the mathematical argument:

| Part of the proof | Files |
| --- | --- |
| Section 2, Theorem 2: supplementary laws | [Supplements.lean](Supplements.lean) |
| Section 3, Lemma 3: three candidate lifts and coprimality | [Representatives.lean](Representatives.lean) |
| Lemma 3: bounds and the smaller nonzero quotient | [Bounds.lean](Bounds.lean), [Root.lean](Root.lean) |
| Lemma 3: comparison of characters and descent | [Descent.lean](Descent.lean), [Engine.lean](Engine.lean) |
| Section 4, Lemma 5: prime-power lifting; CRT | [Lifting.lean](Lifting.lean), [LocalRoots.lean](LocalRoots.lean) |
| Section 4, Proposition 4: factorial contradiction; auxiliary primes | [Factorial.lean](Factorial.lean), [Auxiliary.lean](Auxiliary.lean) |

## Build and verification

Install [Elan](https://lean-lang.org/install/), clone this repository, and run these commands from its root:

```sh
lake exe cache get
lake build
lake build Audit
```

The project pins Lean **4.35.0-rc3** in [lean-toolchain](lean-toolchain) and the mathlib revision in [lakefile.toml](lakefile.toml) and [lake-manifest.json](lake-manifest.json). The first command downloads compiled dependencies; the second builds the proofs; the third runs the dependency and axiom audit.

[Audit.lean](Audit.lean) traverses the main theorem's proof dependencies. It checks that the manuscript's main lemmas occur in the proof, rejects imported quadratic reciprocity results and the listed mathlib supplementary-law theorems, and permits only Lean's three standard axioms. Its output includes:

```text
'Gauss.quadratic_reciprocity' depends on axioms: [propext, Classical.choice, Quot.sound]
```

Both supplementary theorems have the same axiom list. The solution contains no `sorry` placeholders. The intentional `sorry` declarations in `Challenge.lean` specify the statements to be checked independently; they are not used by the solution.

On Linux with Bubblewrap installed, also run:

```sh
lake comparator
```

The pinned Lake toolchain includes [Comparator](https://github.com/leanprover/comparator). Using [comparator.json](comparator.json), it checks the solution against the three separately built challenge declarations and allows only `propext`, `Classical.choice`, and `Quot.sound`. Challenge and solution are built separately because they declare the same theorem names.

The [GitHub Actions workflow](.github/workflows) runs the Lean audit and Comparator on pushes and pull requests. [View all workflow runs](https://github.com/twonth/gauss-reciprocity/actions).

Machine-readable information about scope, sources, axioms, and theorem alignment is in [formalization.yaml](formalization.yaml).
