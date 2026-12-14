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
