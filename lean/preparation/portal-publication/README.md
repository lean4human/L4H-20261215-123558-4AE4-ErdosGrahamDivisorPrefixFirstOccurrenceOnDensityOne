# Lean4Human publication

**Status: preparing**

The portal freezes the statement below and registers the exact [Lean target](../../targets/proposition/Target.lean). The [Mathesis worksheet](../../PROPOSITION.md) describes source review and admission.

## Title

    Erdős and Graham’s divisor-prefix first-occurrence question on a set of density one

## Original statement

    For an integer $n\ge 2$, list its divisors as $1<d_1<\cdots<d_r=n$, leaving out the divisor $1$. Let $D_n$ consist of the nonempty prefix sums $\sum_{i=1}^{j}d_i$ for $1\le j\le r$. When $N$ belongs to some $D_n$, let $f(N)$ be the least such $n$. Otherwise $f(N)$ is undefined.
    
    Is there a fixed set $A\subseteq\mathbb{N}$ of natural density one such that $f(N)$ is defined for all sufficiently large $N\in A$ and $f(N)=o(N)$ as $N\to\infty$ through $A$? Equivalently, for every $\varepsilon>0$ there is an integer $N_0\ge 2$ such that each integer $N\ge N_0$ in $A$ has a witness $n\ge 2$ with $N\in D_n$ and $n\le\varepsilon N$.

## Source or original work

    Paul Erdős and Ronald L. Graham, Old and New Problems and Results in Combinatorial Number Theory, Monograph 28, 1980, printed page 93, PDF page 89.

## Definitions and assumptions

    Natural density one means $\lim_{X\to\infty}|A\cap[0,X)|/X=1$ through positive integers $X$. The set $A$ is shared by all $\varepsilon>0$.
