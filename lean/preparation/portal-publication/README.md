# Lean4Human publication

**Status: preparing**

The portal freezes the statement below and registers the exact [Lean target](../../targets/proposition/Target.lean). The [Mathesis worksheet](../../PROPOSITION.md) describes source review and admission.

## Title

    Gudder’s conjecture on sub-observable effect algebras of quantum instruments

## Original statement

    Let $\mathcal I$ be a quantum instrument on a complex Hilbert space $H$ with measurable outcome space $(\Omega,\mathcal F)$. For each effect $a\in\mathcal E(H)$ define the sub-observable $\mathcal I_a^*$ by $\mathcal I_a^*(\Delta)=\mathcal I^*(\Delta)(a)$ for every $\Delta\in\mathcal F$. Write
    $$U_{\mathcal I}=\{\mathcal I_a^*:a\in\mathcal E(H)\}.$$
    
    Prove Gudder’s conjecture that there exist a complex Hilbert space $H$, a measurable outcome space $(\Omega,\mathcal F)$, and a quantum instrument $\mathcal I$ on $H$ with this outcome space for which $U_{\mathcal I}$ fails to be a sub-observable effect algebra.
    
    A family $U$ of sub-observables with a common outcome space is a sub-observable effect algebra if it contains an observable $Z$, contains $Z-A$ for every $A\in U$ with this same $Z$, and contains $A+B$ whenever $A,B\in U$ and $A+B$ is a sub-observable. Addition and subtraction are pointwise on $\mathcal F$.

## Source or original work

    Stan Gudder, Dual Quantum Instruments and Sub-Observables, first arXiv version, February 23, 2023. Section Three, page eleven, first paragraph after Theorem Three dot One.

## Definitions and assumptions

    Write $I_H$ for the identity and $\mathcal E(H)=\{a\in\mathcal L(H):0\le a\le I_H\}$ for the effects, with operator order. A sub-observable is an effect-valued measure on $(\Omega,\mathcal F)$ that is countably additive in the strong operator topology. An observable is a sub-observable with total value $I_H$.
    
    An instrument is a normalized, countably additive operation-valued measure on $(\Omega,\mathcal F)$. Each $\mathcal I(\Delta)$ is a completely positive linear operation for which the trace of the output is at most the trace of the input state. The total operation $\mathcal I(\Omega)$ preserves trace. For every state $\rho$, effect $a$, and event $\Delta\in\mathcal F$, its dual obeys
    $$\operatorname{tr}\bigl(\rho\,\mathcal I^*(\Delta)(a)\bigr)=\operatorname{tr}\bigl(\mathcal I(\Delta)(\rho)\,a\bigr).$$
