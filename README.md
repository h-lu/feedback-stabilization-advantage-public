# When does state feedback improve the rate of a linear switched system?

[![Lean verification](https://github.com/h-lu/feedback-stabilization-advantage-public/actions/workflows/lean.yml/badge.svg?branch=main)](https://github.com/h-lu/feedback-stabilization-advantage-public/actions/workflows/lean.yml)

**Formalization scope:** All 89 selected research and supporting targets in 16 groups passed official verification across the initial and compatibility-repair runs. [initial partial run](https://github.com/h-lu/feedback-stabilization-advantage-public/actions/runs/52417116541) · [official run 2](https://github.com/h-lu/feedback-stabilization-advantage-public/actions/runs/52431460008).

**Haibo Lu · Shanghai Institute of Technology**

[Read the paper (44 pages)](paper/main.pdf) · [Standalone LaTeX source](paper/source.zip)

## The question

A switching schedule fixed in advance must work for every initial state. A controller that observes the current state can choose different modes for different states. When does that information improve the best exponential rate, and can we decide from the matrices whether it helps?

This is Open Question 1 in Section 7 of [Jungers and Mason (2017), *SIAM Journal on Control and Optimization*](https://doi.org/10.1137/15M1027802). The paper gives a mathematical characterization of equality, proves that no general decision algorithm exists on exact rational inputs, and identifies structured families where the comparison is decidable.

## Model and rates

Consider a discrete-time linear system in which the controller chooses a mode at each step:

$$
x_{k+1}=A_{i_k}x_k,\qquad
\mathcal A=\{A_0,\ldots,A_{m-1}\}\subset\mathbb R^{d\times d}.
$$

For a word $w=i_0\cdots i_{n-1}$, write $A_w=A_{i_{n-1}}\cdots A_{i_0}$. The lower spectral radius

$$
L=\lim_{n\to\infty}\min_{\lvert w\rvert=n}\lVert A_w\rVert^{1/n}
$$

is the infimum of rates achievable by a common switching signal. The feedback rate $F$ is the worst, over nonzero initial states, of the infimum of rates $r>0$ for which some signal and constant $C>0$ satisfy

$$
\lVert x_n\rVert\le C r^n\lVert x_0\rVert
\quad\text{for all }n\ge0.
$$

The signal and constant may depend on the initial state. In particular $F\le L$; the paper also proves that stationary state feedback realizes every rate strictly above $F$ with a uniform constant. Smaller rates are better. This is a controlled choice of switching mode, not the problem of stability under arbitrary adversarial switching.

## Main results

### A. Equality and undecidability

For every finite real matrix family and any norm, $F=L$ if and only if there is a unit vector $x$ such that

$$
\lVert A_wx\rVert\ge L^{\lvert w\rvert}
\quad\text{for every nonempty word }w.
$$

On rational inputs equality is $\Pi^0_2$-complete, and strict improvement $F<L$ is $\Sigma^0_2$-complete, under computable many-one reductions. The classifications persist for integer matrices with $F=1$, in dimension five with a fixed number of modes and for two modes in a fixed dimension. In each restriction all entries except a single integer in one matrix can be fixed.

### B. Sharp size of the advantage

For $m,d\ge2$ and $L>0$, the possible advantages $L/F$ are exactly $[1,m)$. Every value is realized by an invertible real upper-triangular family with $L=1$, and rational families with $L=1$ give a dense subset. In dimension two with $\lvert\det A_i\rvert=1$, the supremum is $\sqrt m$. With one mode or one state dimension, the only advantage is one.

In sufficiently high dimension, on rational inputs with $L=1$, the best uniform absolute error achievable by a rational-valued approximation algorithm for $L/F$ is $(m-1)/2$. A constant estimate $(m+1)/2$ attains the bound.

### C. Relative scaling of planar modes

For planar families $A_i(t)=e^{tc_i}B_i$ with fixed real $c_i$ and $\lvert\det B_i\rvert=1$, let $\ell(t)=\log L(A(t))$ and $g(t)=\log(L(A(t))/F(A(t)))$. The strictly advantageous parameters $t\ge0$ form either the empty set or $[0,t_{\ast})$, with $t_{\ast}=\infty$ allowed. For $0\le s\le t$, $t>0$ and $g(t)>0$,

$$
\ell(s)=\frac{s}{t}\ell(t),
\qquad g(s)\ge\frac{1+s/t}{2}g(t).
$$

The coefficient is sharp for each $s/t$ and $m\ge2$, even for families rational at $t$.

### D. Structured decision boundaries

Equality is decidable for rational upper-triangular pairs of order three with positive diagonals, using the four-exponentials result. Among invertible rational upper-triangular families with fixed positive diagonals and $L=1$, strict improvement is computably enumerable complete in dimension six with a fixed number of modes, and for two modes in a fixed dimension. In both settings only two entries of one matrix need vary. For a suitable fixed pair, varying just one rational entry already gives undecidability.

## A concrete illustration

Example 7.2 shows why inspecting adjacent coordinate blocks is insufficient. For the rational upper-triangular matrices

$$
A_0=\begin{pmatrix}
2&0&0\\
0&1/4&1/2\\
0&0&1/2
\end{pmatrix},
\qquad
A_1=\begin{pmatrix}
1/2&-8&3/2\\
0&1/4&0\\
0&0&2
\end{pmatrix},
$$

all eigenvalues are positive. The common-signal rate is $L=1$, but $F<1$. Both adjacent two-dimensional blocks have equal rates. The feedback advantage arises through the intermediate coordinate, not through either adjacent block alone.

## Ideas of the proofs and scope

The equality criterion follows from finite word covers of the unit sphere at a rate below $L$. For undecidability, matrix products encode accepting computation histories; whether accepting histories have unbounded lengths determines the comparison of rates. Sharp ratio bounds use singular-value and volume estimates while upper-triangular affine direction dynamics realize the full interval. The structured decision results reduce the comparison to diagonal log rates and off-diagonal coupling.

The four-exponentials result is an external arithmetic dependency: Corollary 7.5 uses its real case for equality of ratios of logarithms, and Theorem 7.7 uses it to detect a possible three-way tie. The external result does not by itself verify the control argument. The paper also uses the Subspace Theorem in the three-dimensional analysis.

These are discrete-time finite-matrix-family results. They do not give a general decision algorithm for continuous-time or nonlinear switched systems, and exact input and promised-rate restrictions matter. The endpoint $m$ is excluded, and the planar determinant-modulus-one result is a supremum.

## Reading guide

- Sections 2–3: equality criterion and computational complexity.
- Section 4: singular-value and geometric bounds.
- Section 5: relative mode scaling.
- Section 6: common switching signal for multiple blocks.
- Sections 7–8: structured decision and undecidability boundaries.
- Section 9: sharp ratio construction and scaling comparison.
- Section 10: limits of algorithmic approximation.

## Reproduction and formal verification

The PDF and standalone LaTeX source are the frozen 44-page publication. Verify the files with `sha256sum -c SHA256SUMS`; the source archive contains its own manifest and reconstruction instructions.



The [Lean formalization](formalization/) covers 89 distinct frozen research and supporting claims in 16 groups. All 89 passed local statement correspondence and three kernel checks (LeanChecker, ConRon and NanoDa); their axiom sets use only `propext`, `Classical.choice` and `Quot.sound`. The [target map](formalization/verification/targets.tsv) and [group verification summary](formalization/verification/groups.tsv) record the verified scope and source/export hashes. The proof code incorporates licensed four-exponentials and OpenAI/Lean library sources; see [attribution](formalization/third-party/four-exponentials/NOTICE.md).

Lean 4.36.0 and the Mathlib revision are pinned. The GitHub Actions workflow rebuilds each Solution and audits the target axioms. The workflow status is shown above, separately from the completed local verification. All 16 groups (89 distinct target declarations) also passed the **official Palomar mechanical preflight**, including both Con-Ron and NanoDa. See the [initial 14 successful groups](https://github.com/h-lu/feedback-stabilization-advantage-public/actions/runs/52417116541), [the two successful compatibility-repair groups](https://github.com/h-lu/feedback-stabilization-advantage-public/actions/runs/52431460008), and the [per-group proof and receipt map](formalization/verification/official-preflight.tsv) for exact checked revisions and report hashes. Only the Arithmetic and Triangular groups depend on the repaired Lean proof; their exported proof objects are byte-identical to the locally verified originals. The repair is now synchronized with this branch, while the remaining fourteen groups' proof dependency closures are unchanged. This is mechanical verification, **not** a Palomar registry entry or editorial review. Challenge modules contain intentional statement placeholders and are not proofs.

## License and citation

Copyright © 2026 Haibo Lu. The manuscript (PDF/TeX) and this README are licensed under [CC BY 4.0](https://creativecommons.org/licenses/by/4.0/). Original Lean code is licensed under Apache-2.0; third-party sources retain their respective licenses. Cite Haibo Lu, *When does state feedback improve the rate of a linear switched system?*, December 2026.
