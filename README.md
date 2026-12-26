# When does state feedback improve the rate of a linear switched system?

**Haibo Lu — Shanghai Institute of Technology, Shanghai, China**

[Read the paper (44 pages)](paper/main.pdf) · [Download the standalone LaTeX source](paper/source.zip)

## The problem and why it matters

Consider a discrete-time switched linear system

\[
x_{k+1}=A_{i_k}x_k,\qquad A_i\in\mathbb R^{d\times d}.
\]

A switching signal chosen in advance must work for every initial state. A state-feedback controller can instead choose the mode using the current state. Let \(L\) denote the lower spectral radius (the best exponential rate under one common switching signal), and \(F\) the stabilizability radius (the worst, over nonzero initial states, of the best rate attainable when the switching signal may depend on that state). Then \(F\le L\).

Jungers and Mason explicitly asked when these rates coincide, and whether the equality can be decided algorithmically ([SIAM Journal on Control and Optimization, 2017, Section 7, Open Question 1](https://doi.org/10.1137/15M1027802)). This is not merely a question of whether a particular switching law works: it asks when state information provides a genuine advantage, how large that advantage can be, and whether the distinction is computable from the matrices.

## Main results

| Result | What the paper establishes |
| --- | --- |
| **Theorem A: equality and undecidability** | For any finite real matrix family and any norm, \(F=L\) exactly when a unit vector satisfies \(\|A_wx\|\ge L^{|w|}\) for every nonempty word. For rational input, equality is \(\Pi^0_2\)-complete and strict improvement is \(\Sigma^0_2\)-complete. Hardness persists in the stated integer restrictions with \(F=1\), even with just one varying integer entry. |
| **Theorem B: exact size of the advantage** | For \(m,d\ge2\) and \(L>0\), the possible ratios \(L/F\) are exactly \([1,m)\). Every value is realized by real invertible upper-triangular families with \(L=1\); rational examples are dense. In the determinant-modulus-one planar setting the supremum is \(\sqrt m\). In sufficiently high dimension the optimal uniform absolute error of a rational-valued algorithm estimating the ratio on rational input with \(L=1\) is \((m-1)/2\). |
| **Theorem C: relative mode scaling** | For planar families \(A_i(t)=e^{tc_i}B_i\) with \(|\det B_i|=1\), the parameter set \(t\ge0\) on which feedback strictly improves the rate is empty or \([0,t_*)\), including an unbounded interval. The paper gives a sharp quantitative comparison of the log-rate gap along this ray. |
| **Theorem D: structured algorithmic boundary** | Equality is decidable for rational three-dimensional upper-triangular pairs with positive diagonals, using the four-exponentials result. Strict improvement is c.e.-complete in the specified higher-dimensional fixed-positive-diagonal families with \(L=1\), and undecidability persists with a single varying rational entry in a suitable two-mode family. |

Thus the paper answers the original question by both a mathematical characterization and an impossibility result for a general decision algorithm. It also identifies an exact quantitative performance range and structured regimes where the distinction becomes decidable.

## Scope and reading guide

These are discrete-time, finite-family results; they do not claim a general algorithm for continuous-time systems or all nonlinear switching laws. The general advantage endpoint \(m\) is excluded, and the planar determinant-one result gives a supremum rather than claiming every family attains it. Exact rational-input and promised-rate restrictions are essential to the computational claims. See the precise theorem statements in the paper.

- Start with the introduction and Section 2 for the rate definitions and the equality criterion.
- Sections 3–4 develop undecidability and geometric estimates.
- Sections 5–8 treat relative scaling and structured triangular families.
- Sections 9–10 establish the sharp advantage range and limits of algorithmic approximation.

## Reproduction and formal verification

The PDF and 19-module standalone TeX source are the frozen 44-page version. Verify the files with `sha256sum -c SHA256SUMS`. The source ZIP contains its own file manifest and pdfLaTeX reconstruction instructions. The paper provides mathematical proofs; the Lean formalization is a separate work in progress and is **not yet claimed as verified**. It will be developed on the dedicated `lean-formalization` branch.

## License and citation

Copyright © 2026 Haibo Lu. The manuscript (PDF/TeX) and this README are licensed under [CC BY 4.0](https://creativecommons.org/licenses/by/4.0/). Future original Lean code will use Apache-2.0; third-party sources retain their respective licenses. Cite the paper using the title and author above, December 2026.
