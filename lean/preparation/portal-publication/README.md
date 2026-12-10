# Lean4Human publication

**Status: preparing**

The portal freezes the statement below and registers the exact [Lean target](../../targets/proposition/Target.lean). The [Mathesis worksheet](../../PROPOSITION.md) describes source review and admission.

## Title

    Arndt’s OEIS A381190 conjecture on trapezohedral domination

## Original statement

    Let $a(n)$ be the number of vertex subsets of the $n$-trapezohedral graph that dominate the graph, are inclusion-minimal among all dominating subsets, and induce a connected graph. Count each labelled subset once. Prove the ordinary formal power series identity over $\mathbb{Q}$
    
    $$
    A(x)=\sum_{n\ge 3}a(n)x^n
    =\frac{-2x^3(4x^5+8x^4+4x^3-9x^2-8x-3)}{(x^3+x^2-1)^2}.
    $$

## Source or original work

    Joerg Arndt, OEIS A381190, FORMULA, 7 January 2026. The graph is defined in Emily Egolf and Veronika Furst, arXiv:2502.05031v1, Definition 3.6.

## Definitions and assumptions

    For each integer $n\ge 3$, the graph has distinct vertices $\alpha,\beta,a_0,\ldots,a_{n-1},b_0,\ldots,b_{n-1}$. For every $i$ modulo $n$, its edges are $\{a_i,b_i\}$, $\{b_i,a_{i+1}\}$, $\{\alpha,a_i\}$, and $\{\beta,b_i\}$. A set dominates if each vertex belongs to it or has a neighbor in it. Every proper subset of a minimal dominating set fails to dominate. The coefficients in degrees zero, one, and two are zero. The squared denominator has value $1$ at $x=0$, so it is invertible in $\mathbb{Q}[[x]]$.
