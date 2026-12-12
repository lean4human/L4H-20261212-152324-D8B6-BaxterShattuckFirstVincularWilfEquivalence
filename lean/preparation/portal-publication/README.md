# Lean4Human publication

**Status: preparing**

The portal freezes the statement below and registers the exact [Lean target](../../targets/proposition/Target.lean). The [Mathesis worksheet](../../PROPOSITION.md) describes source review and admission.

## Title

    Baxter and Shattuck’s first conjectured Wilf equivalence for vincular patterns

## Original statement

    For a vincular pattern $P$, let $A_n(P)$ be the number of permutations in $S_n$ avoiding $P$. Prove that $23\text{-}1\text{-}4$ and $1\text{-}23\text{-}4$ are Wilf-equivalent, that is,
    
    $$\forall n\in\mathbb{Z}_{\ge 0},\qquad A_n(23\text{-}1\text{-}4)=A_n(1\text{-}23\text{-}4).$$

## Source or original work

    Andrew M. Baxter and Mark Shattuck, Some Wilf-equivalences for vincular patterns, Journal of Combinatorics, 2015, Section Six, page forty-three, Conjecture Twenty-Two, part one.

## Definitions and assumptions

    $S_n$ is the set of permutations of $\{1,\ldots,n\}$, with the empty permutation for $n=0$. Let $\pi\in S_n$. An occurrence uses positions $1\le i_1<i_2<i_3<i_4\le n$. For $23\text{-}1\text{-}4$, the positions and values must satisfy
    
    $$i_2=i_1+1,\qquad \pi_{i_3}<\pi_{i_1}<\pi_{i_2}<\pi_{i_4}.$$
    
    For $1\text{-}23\text{-}4$, they must satisfy
    
    $$i_3=i_2+1,\qquad \pi_{i_1}<\pi_{i_2}<\pi_{i_3}<\pi_{i_4}.$$
    
    A permutation avoids a pattern if it has no occurrence. Positions separated by a dash may be adjacent or farther apart.
