# Lean4Human publication

**Status: preparing**

The portal freezes the statement below and registers the exact [Lean target](../../targets/proposition/Target.lean). The [Mathesis worksheet](../../PROPOSITION.md) describes source review and admission.

## Title

    Hollom’s Question 4.1 on strict swap minima of colour imbalance

## Original statement

    For each $k\ge 1$, determine the largest value of $f_c(M)$ over all positive integers $n$, all edge colourings $c$ of $K_{2kn}$ with palette $[k]$, and all strict local minima $M$. Prove that this maximum is $0$ for $k\le 2$ and $2$ for $k\ge 3$. Under the additional requirement that $c$ be balanced, prove that the maximum is $0$ for $k\le 3$ and $2$ for $k\ge 4$. In both cases the upper bound holds for every $n\ge 1$ and equality must be attained at some $n\ge 1$ for each $k$.
    
    For every positive $n$, every colouring $c$, and every strict local minimum $M$, prove that there is a perfect matching $N$ that minimizes $f_c$ over all perfect matchings in the same colouring and satisfies
    $$
    0\le f_c(M)-f_c(N)\le 2.
    $$
    Show that the gap of $2$ is attained for each $k\ge 5$ by a balanced colouring at $n=1$ with $f_c(M)=2$ and $f_c(N)=0$.

## Source or original work

    Lawrence Hollom, A uniform bound on almost colour-balanced perfect matchings in colour-balanced cliques, arXiv:2410.07993v1 (2024). §4, Question 4.1, p. 11.

## Definitions and assumptions

    Let $k,n$ be positive integers and $c:E(K_{2kn})\to[k]$ an edge colouring. For each perfect matching $M$, let $m_i(M)$ count its edges of colour $i$ and set
    $$
    f_c(M)=\sum_{i=1}^k |m_i(M)-n|.
    $$
    A swap replaces distinct edges $uv,xy\in M$ by either $ux,vy$ or $uy,vx$. The matching $M$ is a strict local minimum if every swap strictly increases $f_c$. The host colouring is balanced if each colour occurs on exactly $n(2kn-1)$ edges.
