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

## Source attribution

Authors: Paul Erdős, Ronald L. Graham

Location: Section 9, printed page 93, PDF page 89, paragraph starting “For a given n”, the parenthetical question about almost all integers.

Terence Tao gave the original counting obstruction in 2025. Vjekoslav Kovač drew the density consequence and gave a strengthened written proof in 2026.

Previous manuscript commit: `426ac20771f6b2d059211e67034afc2df95ac7f2`

## 中文题名

埃尔德什与格雷厄姆的约数前缀和首次出现问题（自然密度为一）

## 中文题面

对每个整数 $n\ge 2$，将其大于 $1$ 的约数递增排列为 $1<d_1<\cdots<d_r=n$。令 $D_n$ 为所有非空约数前缀的和，即 $1\le j\le r$ 时的 $\sum_{i=1}^{j}d_i$。若 $N$ 属于某个 $D_n$，令 $f(N)$ 为最小的此类 $n$。若没有这样的 $n$，则 $f(N)$ 无定义。

是否存在一个固定的自然密度为一的集合 $A\subseteq\mathbb{N}$，使得 $f(N)$ 对所有充分大的 $N\in A$ 都有定义，并且当 $N$ 沿 $A$ 趋于无穷时满足 $f(N)=o(N)$？等价地，对每个 $\varepsilon>0$，存在整数 $N_0\ge 2$，使得每个满足 $N\ge N_0$ 且 $N\in A$ 的整数 $N$ 都有某个见证 $n\ge 2$，满足 $N\in D_n$ 且 $n\le\varepsilon N$。

## 中文假设

自然密度为一指 $\lim_{X\to\infty}|A\cap[0,X)|/X=1$，其中 $X$ 取正整数。同一个集合 $A$ 适用于所有 $\varepsilon>0$。

## 中文来源说明

保罗·埃尔德什与罗纳德·格雷厄姆，《组合数论中的新老问题和结果》，专著第 28 卷，1980 年，印刷第 93 页（PDF 第 89 页）。

## Mathematical value

Determines whether divisor-prefix representations with a sublinear defining modulus can cover a set of natural density one.

## 中文价值说明

判定所需整数为次线性规模的约数前缀和表示，是否能覆盖一个自然密度为一的集合。
