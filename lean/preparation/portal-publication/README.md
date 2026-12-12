# Lean4Human publication

**Status: preparing**

The portal freezes the statement below and registers the exact [Lean target](../../targets/proposition/Target.lean). The [Mathesis worksheet](../../PROPOSITION.md) describes source review and admission.

## Title

    Homogeneous isomorphism in Mammez’s weak shuffle cases twelve and fourteen

## Original statement

    For every field $K$ of characteristic zero, are Mammez’s three-letter weak shuffle algebras $C_{12}=(A,\star_{12})$ and $C_{14}=(A,\star_{14})$ homogeneously isomorphic over $K$? That is, does there exist a $K$-linear bijection $\Phi\colon A\to A$ that fixes the empty word, satisfies $\Phi(p\star_{12}q)=\Phi(p)\star_{14}\Phi(q)$ for all $p,q\in A$, and maps the component of words of length $n$ onto the corresponding component for every $n\ge 0$?

## Source or original work

    Cécile Mammez, Weak stuffle algebras, arXiv preprint 2003.09142, version three, May 2021. Section Two, subsection Three, the case table on page sixteen and the final paragraph of the proof of Proposition Twenty on page seventeen.

## Definitions and assumptions

    Let $K$ be a field of characteristic zero and $X=\{a,b,c\}$. Let $A=K\langle X\rangle$ be the vector space with basis the finite words on $X$, graded by word length, with empty word $\varepsilon$.
    
    In the order $a,b,c$ for both rows and columns, the coefficient functions $g_{12},g_{14}\colon X\times X\to K$ have matrices
    
    $$
    g_{12}=\begin{pmatrix}1&1&0\\0&1&0\\0&0&1\end{pmatrix},
    \qquad
    g_{14}=\begin{pmatrix}1&1&0\\1&1&0\\0&0&1\end{pmatrix}.
    $$
    
    For $i\in\{12,14\}$, define the weak shuffle product $\star_i$ by bilinear extension of the following recursion for letters $x,y\in X$ and words $u,v\in X^*$
    
    $$
    \varepsilon\star_i u=u\star_i\varepsilon=u,\qquad
    (xu)\star_i(yv)
    =g_i(x,y)\,x(u\star_i yv)+g_i(y,x)\,y(xu\star_i v).
    $$
    
    Prefixing a word by a letter extends linearly to all word combinations.
