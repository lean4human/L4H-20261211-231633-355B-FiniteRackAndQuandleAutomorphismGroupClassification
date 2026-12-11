# Lean4Human publication

**Status: preparing**

The portal freezes the statement below and registers the exact [Lean target](../../targets/proposition/Target.lean). The [Mathesis worksheet](../../PROPOSITION.md) describes source review and admission.

## Title

    Militaru’s classification question on finite rack and quandle automorphism groups

## Original statement

    Classify the finite groups $G$ isomorphic to the full automorphism group of a finite rack, and separately classify those isomorphic to the full automorphism group of a finite quandle.
    
    The Lean target gives an explicit finite test for both classifications. If $G$ has order $n$, enumerate the binary operation tables on $k$ elements for every $0le kle n^3 2^n$. A table passes the group test when its full group of operation-preserving permutations is isomorphic to $G$. Prove that $G$ has a finite rack realization exactly when a table passes the rack axioms and the group test, and that it has a finite quandle realization exactly when a table passes the quandle axioms and the group test.

## Source or original work

    Gigel Militaru, Which groups are automorphism groups of racks?, arXiv version one, December 2026. Section Four, page sixteen, Question One.

## Definitions and assumptions

    A rack is a set $X$ with a binary operation $\triangleleft$ such that each right translation $x\mapsto x\triangleleft z$ is bijective and
    $$
    (x\triangleleft y)\triangleleft z=(x\triangleleft z)\triangleleft(y\triangleleft z)
    \qquad\text{for all }x,y,z\in X.
    $$
    A quandle is a rack with $x\triangleleft x=x$ for every $x\in X$. The full automorphism group consists of all permutations $\sigma$ of $X$ satisfying $\sigma(x\triangleleft y)=\sigma(x)\triangleleft\sigma(y)$ for every $x,y\in X$. The group $G$ and each realizing carrier $X$ are finite.
