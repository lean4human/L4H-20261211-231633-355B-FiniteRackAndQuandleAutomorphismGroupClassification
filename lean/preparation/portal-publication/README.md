# Lean4Human publication

**Status: preparing**

The portal freezes the statement below and registers the exact [Lean target](../../targets/proposition/Target.lean). The [Mathesis worksheet](../../PROPOSITION.md) describes source review and admission.

## Title

    Militaru’s classification question on finite rack and quandle automorphism groups

## Original statement

    Classify the finite groups $G$ isomorphic to the full automorphism group of a finite rack, and separately classify those isomorphic to the full automorphism group of a finite quandle.
    
    The Lean target gives an explicit finite test for both classifications. If $G$ has order $n$, enumerate the binary operation tables on $k$ elements for every $0\le k\le n^3 2^n$. A table passes the group test when its full group of operation-preserving permutations is isomorphic to $G$. Prove that $G$ has a finite rack realization exactly when a table passes the rack axioms and the group test, and that it has a finite quandle realization exactly when a table passes the quandle axioms and the group test.

## Source or original work

    Gigel Militaru, Which groups are automorphism groups of racks?, arXiv version one, December 2026. Section Four, page sixteen, Question One.

## Definitions and assumptions

    A rack is a set $X$ with a binary operation $\triangleleft$ such that each right translation $x\mapsto x\triangleleft z$ is bijective and
    $$
    (x\triangleleft y)\triangleleft z=(x\triangleleft z)\triangleleft(y\triangleleft z)
    \qquad\text{for all }x,y,z\in X.
    $$
    A quandle is a rack with $x\triangleleft x=x$ for every $x\in X$. The full automorphism group consists of all permutations $\sigma$ of $X$ satisfying $\sigma(x\triangleleft y)=\sigma(x)\triangleleft\sigma(y)$ for every $x,y\in X$. The group $G$ and each realizing carrier $X$ are finite.

## Source attribution

Authors: Gigel Militaru

Location: Section Four, page sixteen, Question One

Gigel Militaru posed both classifications in Question One of his December 2026 preprint.

Previous manuscript commit: `99108e87c7d016e4824c4125aae07a28ce7fbcdb`

## 中文题面

分类所有与某个有限 rack 的全自同构群同构的有限群 $G$，并分别分类所有与某个有限 quandle 的全自同构群同构的有限群。

Lean 目标为两项分类给出明确的有限检验。设 $G$ 的阶为 $n$。对每个 $0\le k\le n^3 2^n$，枚举 $k$ 个元素上的二元运算表。若保持该表运算的所有置换构成的群与 $G$ 同构，则该表通过群同构检验。证明 $G$ 可由有限 rack 实现当且仅当有一张表满足 rack 公理且通过群同构检验，以及 $G$ 可由有限 quandle 实现当且仅当有一张表满足 quandle 公理且通过群同构检验。
