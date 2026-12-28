/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.RingTheory.IsGaloisGroup.Basic
public import TauCeti.RingTheory.ClassGroup.RelNorm
import TauCeti.RingTheory.Ideal.Norm.Galois

/-!
# Relative norms of ideal classes in a Galois extension

Let `R → S` be a finite torsion-free extension of Dedekind domains with Galois group `G`, such as
the rings of integers of a Galois extension of number fields. Extending the relative norm of an
ideal class of `S` back to `S` gives the product of its Galois conjugates:

  `extendedHom R S (relNorm R c) = ∏ g : G, g • c`,

where `g` acts on `ClassGroup S` through the ring automorphism of `S` it induces. Together with
`ClassGroup.relNorm_extendedHom` (norming an extended class raises it to the power `[S : R]`), this
is the pair of identities between the norm and extension maps on class groups which Iwasawa theory
uses along a tower of number fields; there the product of the conjugates is the action of the
norm element of the group ring.

This is the class-group form of `Ideal.prod_smul_eq_map_relNorm`.

## Main results

* `ClassGroup.extendedHom_relNorm`: extending the relative norm of a class is the product of its
  Galois conjugates.

## References

* L. Washington, *Introduction to Cyclotomic Fields*, 2nd ed., GTM 83, §13.1.
-/

public section

open scoped nonZeroDivisors Pointwise

namespace ClassGroup

variable (R : Type*) {S : Type*} [CommRing R] [CommRing S] [IsDedekindDomain R]
  [IsDedekindDomain S] [Algebra R S] [Module.Finite R S] [Module.IsTorsionFree R S]

/-- **Extending the norm of an ideal class gives the product of its conjugates.** In a finite
torsion-free Galois extension `R → S` of Dedekind domains with Galois group `G`, extending
`ClassGroup.relNorm R c` back to `S` gives the product of the images of `c` under the ring
automorphisms of `S` induced by the elements of `G`. -/
theorem extendedHom_relNorm (G : Type*) [Group G] [Fintype G] [MulSemiringAction G S]
    [IsGaloisGroup G R S] (c : ClassGroup S) :
    extendedHom R S (relNorm R c) =
      ∏ g : G, mulEquiv (MulSemiringAction.toRingEquiv G S g) c := by
  obtain ⟨I, rfl⟩ := mk0_surjective c
  simp only [relNorm_mk0, extendedHom_mk0, mulEquiv_mk0, ← map_prod]
  congr 1
  ext1
  simp only [Submonoid.coe_finsetProd, Ideal.coe_relNorm0, ← Ideal.prod_smul_eq_map_relNorm R G,
    Ideal.pointwise_smul_def]
  -- `g` acts on ideals by `Ideal.map` along `MulSemiringAction.toRingHom`, which has the same
  -- underlying function as the ring equivalence `MulSemiringAction.toRingEquiv`.
  exact Finset.prod_congr rfl fun g _ ↦ congrArg (Ideal.map · (I : Ideal S)) <|
    RingHom.ext fun _ ↦ by simp

end ClassGroup
