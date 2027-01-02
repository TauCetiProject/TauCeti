/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RepresentationTheory.BaseChange.Reduction
public import TauCeti.RingTheory.Etale.Torsor.MonoidAlgebra

/-!
# Freeness of reduced Čech terms of finite étale torsors

Consider a finite étale `G`-torsor `B` over `A` and an `A`-module `N` flat over the
coefficient ring `R`. The term over the corresponding affine open of the Čech complex
upstairs is `B ⊗[A] N`. Deck transformations act on the first factor.

For a finite abelian `p`-group and a local ring `R` of residue characteristic `p`,
the reduction of this term modulo `𝔪 ^ n` is free over `(R ⧸ 𝔪 ^ n)[G]` for every `n`,
with no rank restriction. For positive `n`, the group algebra is local with nilpotent
maximal ideal. For a DVR with uniformizer `ϖ`, the ideal is `(ϖ ^ n)` by
`Irreducible.maximalIdeal_eq` and `Ideal.span_singleton_pow`.

We apply `flat_tensorProduct_monoidAlgebra` before reduction and change scalars on
the group algebra. Thus neither a normal basis for the original torsor nor a choice of
torsor trivialization after reduction enters the statement.

## References

* F. Calegari and D. Geraghty, *Modularity lifting beyond the Taylor–Wiles method*,
  Invent. Math. 211 (2018), §7.2, Lemmas 7.5–7.7.
-/

public section

open IsLocalRing

namespace TauCeti.Algebra.IsFiniteEtaleTorsor

variable (R G A B N : Type*) [CommRing R] [CommGroup G] [Finite G] [CommRing A] [CommRing B]
  [Algebra A B] [Algebra R A] [Algebra R B] [IsScalarTower R A B]
  [MulSemiringAction G B] [SMulCommClass G A B] [IsFiniteEtaleTorsor G A B]
  [AddCommMonoid N] [Module A N] [Module R N] [IsScalarTower R A N] [Module.Flat R N]

/-- **Integral Čech freeness.** The quotient of `B ⊗[A] N` by
the `n`-th power of the maximal ideal is free over the reduced group algebra. The action
on a class of a pure tensor sends `[b ⊗ x]` to `[(g • b) ⊗ x]`. Neither finite generation of `N`
nor completeness of `R` is required. -/
theorem free_quotient_tensorProduct_monoidAlgebra_of_isPGroup
    [IsLocalRing R] {p : ℕ} [Fact p.Prime] [CharP (ResidueField R) p]
    (hG : IsPGroup p G) (n : ℕ) :
    Module.Free (MonoidAlgebra (R ⧸ maximalIdeal R ^ n) G)
      ((((Representation.ofDistribMulAction A G B).tprod
        (Representation.trivial A G N)).restrictScalars R).reduceModIdeal
          (maximalIdeal R ^ n)).asModule := by
  have := flat_asModule_tprod_trivial R G A B N
  exact Representation.free_asModule_reduceModIdeal_pow_of_isPGroup
    (((Representation.ofDistribMulAction A G B).tprod
      (Representation.trivial A G N)).restrictScalars R) hG n

end TauCeti.Algebra.IsFiniteEtaleTorsor
