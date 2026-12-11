# Lean4Human publication

**Status: preparing**

The portal freezes the statement below and registers the exact [Lean target](../../targets/proposition/Target.lean). The [Mathesis worksheet](../../PROPOSITION.md) describes source review and admission.

## Title

    Gladkovskii’s continued fraction conjecture for deranged matching numbers

## Original statement

    Let $a(n)$ be the sequence of deranged matching numbers defined by
    $$a(0)=1,\qquad a(1)=0,\qquad a(n+2)=2(n+1)\bigl(a(n+1)+a(n)\bigr)\quad(n\geq 0).$$
    Its ordinary generating function is $A(x)=\sum_{n=0}^\infty a(n)x^n$.
    
    Sergei N. Gladkovskii conjectured the continued-fraction identity
    $$A(x)=\frac{T_0(x)}{1+x},\qquad T_k(x)=1-\frac{x(k+1)}{x(k+1)-\dfrac{1+x}{T_{k+1}(x)}}\quad(k\geq 0).$$
    
    Interpret the tails as formal power series with constant coefficient one. Equivalently, define $t_{k,n}=[x^n]T_k(x)$ for all nonnegative integers $k,n$. The tail equations determine these coefficients by
    $$t_{k,0}=1,\qquad t_{k,n+1}+t_{k,n}=\delta_{n,0}+(k+1)\sum_{i=0}^n t_{k,i}t_{k+1,n-i},$$
    where $\delta_{n,0}$ is one when $n=0$ and zero otherwise. The conjecture asserts that for these tails
    $$t_{0,0}=a(0),\qquad t_{0,n+1}=a(n+1)+a(n)\quad(n\geq 0).$$

## Source or original work

    Sergei N. Gladkovskii, OEIS entry A053871, Formula section, conjectured generating function, November 13, 2013. The entry title and Offset section specify the underlying sequence.

## Definitions and assumptions

    All sequence and tail indices range over the nonnegative integers. The variable $x$ is formal, and all series and their coefficient identities are taken over the rational numbers. Each tail has constant coefficient one, so the required divisions in the displayed identity are by units in the formal power series ring.
