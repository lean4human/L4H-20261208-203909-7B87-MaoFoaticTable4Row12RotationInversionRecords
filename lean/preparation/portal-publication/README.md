# Lean4Human publication

**Status: preparing**

The portal freezes the statement below and registers the exact [Lean target](../../targets/proposition/Target.lean). The [Mathesis worksheet](../../PROPOSITION.md) describes source review and admission.

## Title

    Mao’s Foatic Homomesy, Table 4 row 12, rotation–inversion record identity

## Original statement

    Table 4, row 12 proposes the telescoping function $f=L$ with constant $c=0$. Does the following pointwise identity hold for every such $n$ and $\pi$?
    
    $$
    L(\pi)-M(\pi)=L(\pi)-L(\tau(\pi)).
    $$

## Source or original work

    Peter Mao, Foatic Homomesy, arXiv:2610.40882v1 (2026). Section 7, Table 4, row 12 and caption, printed and PDF p. 36. The list is introduced on p. 35. The caption reports exact checks at sizes 4 through 7.

## Definitions and assumptions

    Let $n\ge 0$ be an integer and let $\pi\in S_n$ be a permutation of $[n]=\{1,\ldots,n\}$.
    
    Write each cycle with its largest label first, including singleton cycles. Order the cycles by increasing largest label and erase the parentheses to obtain the Foata bijection $F$. Its inverse cuts a one-line word just before each left-to-right maximum. Let $Q^2$ reverse the one-line word and replace each value $a$ by $n+1-a$. Let $I$ take the inverse of a permutation. The ordered action is
    $$
    \tau=I\circ F^{-1}\circ Q^2\circ F.
    $$
    
    Let $L(\pi)$ count the positions $i$ such that $\pi(j)<\pi(i)$ for every $j<i$. Let $M(\pi)$ count the positions $i$ such that $\pi(i)<\pi(j)$ for every $j>i$. At $n=0$ both counts are zero.
