# Lean4Human publication

**Status: preparing**

The portal freezes the statement below and registers the exact [Lean target](../../targets/proposition/Target.lean). The [Mathesis worksheet](../../PROPOSITION.md) describes source review and admission.

## Title

    Owings’s sumset question on infinite monochromatic sumsets in two colours (Erdős Problem 1199)

## Original statement

    For every two-colouring $\chi\colon\mathbb N\to\{0,1\}$, does there exist an infinite set $A\subseteq\mathbb N$ for which the full sumset $A+A$ is monochromatic? In Owings’s original partition formulation, for every subset $B\subseteq\mathbb N$, the required infinite set has $A+A\subseteq B$ or $A+A\subseteq\mathbb N\setminus B$.

## Source or original work

    J. C. Owings, Jr., Problem E 2494, The American Mathematical Monthly 81(8), October 1974, p. 902. Paul Erdős restated the problem in A Survey of Problems in Combinatorial Number Theory, section 5, p. 104, in 1980.

## Definitions and assumptions

    The colour labels are $0$ and $1$, and the colouring is arbitrary. The full sumset is $A+A=\{a+b:a,b\in A\}$. Equal summands are allowed, so every $2a$ with $a\in A$ must have the same colour as every other sum. The Lean target uses $\mathbb N=\{0,1,2,\ldots\}$. The positive-integer convention gives an equivalent problem because removing $0$ from an infinite witness preserves infinitude and monochromaticity.

## Source attribution

Authors: J. C. Owings, Jr.

Location: The American Mathematical Monthly 81(8), October 1974, p. 902, Elementary Problems, E 2494.

J. C. Owings, Jr. posed the two-colour problem in 1974. Wen Huang, Zhengxing Lian, Song Shao, Rongzhong Xiao, Leiye Xu and Shuhao Zhang give an affirmative proof in Theorem 1.1 and Section 3 of their July 2026 preprint, version 3. Neil Hindman established the three-colour obstruction in 1979.

Previous manuscript commit: `a649f1c20af91c572363d07079ef55257ca3be3a`

## 中文题名

Owings 和集问题（二染色的同色无限和集，Erdős 第 1199 题）

## 中文题面

对自然数的任意二染色 $\chi\colon\mathbb N\to\{0,1\}$，是否总存在无限集 $A\subseteq\mathbb N$，使整个和集 $A+A$ 同色？ Owings 的原题采用划分表述。对任意 $B\subseteq\mathbb N$，所求无限集满足 $A+A\subseteq B$ 或 $A+A\subseteq\mathbb N\setminus B$。

## 中文假设

颜色编号为 $0$ 和 $1$，染色任意。和集定义为 $A+A=\{a+b:a,b\in A\}$。允许两个加数相等，因此每个 $a\in A$ 的 $2a$ 与其余所有和必须同色。Lean 目标采用 $\mathbb N=\{0,1,2,\ldots\}$。正整数版本与之等价，因为从无限见证集中删去 $0$ 仍得到无限集，同色性也仍成立。

## 中文来源说明

J. C. Owings, Jr. 于 1974 年 10 月在《The American Mathematical Monthly》第 81 卷第 8 期第 902 页提出 E 2494。Paul Erdős 于 1980 年在《A Survey of Problems in Combinatorial Number Theory》第 5 节第 104 页重述此题。

## Mathematical value

The target captures the two-colour case of the partition problem for infinite sumsets, including doubles. Together with Hindman’s three-colour obstruction it identifies the exact finite-colour threshold and gives Lean a precise statement to check against the written proof.

## 中文价值说明

形式化目标固定了无限和集在任意二染色下的同色性，并把每个元素的倍数纳入同一条件。结合 Hindman 的三色反例，这给出该性质成立的确切颜色数阈值，也为核验已有书面证明提供精确目标。
