# The Ma–Yang ground-state scaling conjectures in Lean 4

This directory formalizes the two conjectures in
[Ma and Yang, arXiv:0909.0305](https://arxiv.org/abs/0909.0305) for the
one-dimensional harmonically trapped spin-1/2 Fermi gas with delta interactions.
See [中文导读](START_HERE.zh.md) and [the main theorem](MaYang/MainTheorem.lean).

The ground energy is the infimum of the original closed quadratic form on
complex fermionic wavefunctions in the full fixed total-spin sector. It is
not defined by a Bethe-string ansatz or a fixed spin projection alone.
The formalization proves the scaled limit for every admissible particle/spin
sequence and signed scaled coupling, the free and fully polarized values,
the strong-repulsion limit, and the strong-attraction quadratic asymptotic
with a uniform bounded remainder. It also proves the finite-system sharp
attractive lower bound. This is a variational formalization; it does not
formalize a separate self-adjoint spectral construction or certify every
result in the accompanying spectral preprint.

## Reproduce

With Git and elan installed, run from this directory:

```sh
lake build
lake env lean tools/FinalAxiomAudit.lean
lake env lean tools/IndependentAcceptance.lean
```

Lean 4.19.0 and the exact mathlib revision are pinned. The source-only
development was rebuilt with matching cached dependencies (3,189 build
jobs). [Axiom audit](verification/axiom-audit.txt): the master theorem and
the audited results depend only on `propext`, `Classical.choice`, and
`Quot.sound`. The project is not a substitute for manuscript peer review.
