# Lean4Human publication

**Status: preparing**

The portal freezes the statement below and registers the exact [Lean target](../../targets/proposition/Target.lean). The [Mathesis worksheet](../../PROPOSITION.md) describes source review and admission.

## Title

    Hägele’s refined Bessis–Moussa–Villani lower bound at (6,4) in all finite dimensions

## Original statement

    For each finite dimension $d$, let $H$ and $K$ be Hermitian complex $d×d$ matrices. Let $\\mathcal W_{6,4}$ be the set of ordered words with six first letters and four second letters. Evaluate each word by replacing its first letter type by $e^H$ and its second letter type by $e^K$ and multiplying in order. Does the following inequality hold for every such pair?
    
    $$
    \operatorname{Tr}\exp(6H+4K)\le \frac1{210}\sum_{w\in\mathcal W_{6,4}}\operatorname{Tr} w(e^H,e^K)
    $$

## Source or original work

    Daniel Hägele states the general lower inequality in §1 of arXiv:2611.00129v1 and describes it as open as far as known. At (6,4), Theorem 1 covers sizes at most two. Its dimension-three criterion requires total length at most seven. Section 7(iii) identifies earlier remaining cases. Lemma 2 derives the exponential lower bound from the stronger product comparison on positive semidefinite inputs.

## Definitions and assumptions

    The trace is the ordinary, unnormalized matrix trace. There are 210 words. The adjoint sends a word to its reversal, so the sum of traces is real. The exponential of the Hermitian matrix $6H+4K$ also has real trace. The empty matrix size, if included, gives equality.
