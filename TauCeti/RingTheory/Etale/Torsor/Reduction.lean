/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RepresentationTheory.BaseChange.Reduction
public import TauCeti.RingTheory.Etale.Torsor.MonoidAlgebra
import TauCeti.Algebra.CharP.LocalRing
import TauCeti.Algebra.MonoidAlgebra.LocalRing
import TauCeti.RingTheory.Length
import TauCeti.RingTheory.LocalRing.Quotient

/-!
# Freeness of reduced Čech terms of finite étale torsors

Consider a finite étale `G`-torsor `B` over `A` and an `A`-module `N` flat over the
coefficient ring `R`. The term over the corresponding affine open of the Čech complex
upstairs is `B ⊗[A] N`. Deck transformations act on the first factor.

For a finite abelian `p`-group and a Noetherian local `R` of residue characteristic `p`,
the reduction of this term modulo `𝔪 ^ n` is free over `(R ⧸ 𝔪 ^ n)[G]`, with no rank
restriction. For a DVR with uniformizer `ϖ`, the ideal is `(ϖ ^ n)` by
`Irreducible.maximalIdeal_eq` and `Ideal.span_singleton_pow`.

We apply `flat_tensorProduct_monoidAlgebra` before reduction and change scalars on
the group algebra. Thus neither a normal basis for the original torsor nor a choice of
torsor trivialization after reduction enters the statement.

## References

* F. Calegari and D. Geraghty, *Modularity lifting beyond the Taylor–Wiles method*,
  Invent. Math. 211 (2018), §7.2, Lemmas 7.5–7.7.
-/

public section

open TensorProduct IsLocalRing
open scoped MonoidAlgebra

namespace TauCeti.Algebra.IsFiniteEtaleTorsor

variable (R G A B N : Type*) [CommRing R] [CommGroup G] [Finite G] [CommRing A] [CommRing B]
  [Algebra A B] [Algebra R A] [Algebra R B] [IsScalarTower R A B]
  [MulSemiringAction G B] [SMulCommClass G A B] [IsFiniteEtaleTorsor G A B]
  [AddCommMonoid N] [Module A N] [Module R N] [IsScalarTower R A N] [Module.Flat R N]

/-- The deck representation on the pulled-back coefficient is flat over the group ring
when the coefficient is flat over the base ring. -/
theorem flat_asModule_tprod_trivial :
    Module.Flat R[G] (((Representation.ofDistribMulAction A G B).tprod
      (Representation.trivial A G N)).restrictScalars R).asModule := by
  let ρ := ((Representation.ofDistribMulAction A G B).tprod
    (Representation.trivial A G N)).restrictScalars R
  -- Read the group-ring action of the type synonym on the underlying tensor product
  -- to apply the flatness criterion for a specified action.
  let : Module R[G] (B ⊗[A] N) := inferInstanceAs (Module R[G] ρ.asModule)
  have : IsScalarTower R R[G] (B ⊗[A] N) := inferInstanceAs (IsScalarTower R R[G] ρ.asModule)
  refine flat_tensorProduct_monoidAlgebra (Λ := R) (G := G) (A := A) (B := B) (N := N) ?_
  intro g b x
  have h := ρ.asModuleEquiv_map_smul (MonoidAlgebra.single g 1) (ρ.asModuleEquiv.symm (b ⊗ₜ[A] x))
  rw [Representation.asAlgebraHom_single_one, LinearEquiv.apply_symm_apply] at h
  exact h.trans (by simp [ρ])

/-- **Integral Čech freeness.** For every `n`, the quotient of `B ⊗[A] N` by the `n`-th
power of the maximal ideal is free over the reduced group algebra. The action on a class
of a pure tensor sends `[b ⊗ x]` to `[(g • b) ⊗ x]`. Neither finite generation of `N`
nor completeness of `R` is required. -/
theorem free_quotient_tensorProduct_monoidAlgebra_of_isPGroup
    [IsLocalRing R] [IsNoetherianRing R] {p : ℕ} [Fact p.Prime] [CharP (ResidueField R) p]
    (hG : IsPGroup p G) (n : ℕ) :
    Module.Free (MonoidAlgebra (R ⧸ maximalIdeal R ^ n) G)
      ((((Representation.ofDistribMulAction A G B).tprod
        (Representation.trivial A G N)).restrictScalars R).reduceModIdeal
          (maximalIdeal R ^ n)).asModule := by
  cases n with
  | zero =>
    rw [pow_zero, Ideal.one_eq_top]
    have : Subsingleton (R ⧸ (⊤ : Ideal R)) := Ideal.Quotient.subsingleton_iff.mpr rfl
    exact Module.Free.of_subsingleton' _ _
  | succ n =>
    let I := maximalIdeal R ^ (n + 1)
    have : IsLocalHom (Ideal.Quotient.mk I) := .of_surjective _ Ideal.Quotient.mk_surjective
    have hp : ¬IsUnit (p : R ⧸ I) := by
      rw [← map_natCast (Ideal.Quotient.mk I), isUnit_map_iff]
      exact (mem_maximalIdeal _).mp ((charP_residueField_iff Fact.out).mp inferInstance)
    have := flat_asModule_tprod_trivial R G A B N
    have := Representation.flat_asModule_reduceModIdeal
      (((Representation.ofDistribMulAction A G B).tprod
        (Representation.trivial A G N)).restrictScalars R) I
    exact MonoidAlgebra.free_of_flat_of_isPGroup hp hG

end TauCeti.Algebra.IsFiniteEtaleTorsor
