/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RepresentationTheory.GroupAlgebra.Isotypic
public import TauCeti.RingTheory.Iwasawa.Char.Product

/-!
# Characteristic ideals of split character components

Let `H` be a finite abelian group and `O` a domain with enough roots of unity for the exponent
of `H`. Suppose the order of `H` is a unit in `O`. The character decomposition gives two
formulas for characteristic ideals.

* `IsUnit.charIdeal_eq_prod_monoidAlgebraIsotypicComponent` multiplies the component ideals in a
  single noetherian commutative ring `S` for a finitely generated torsion `S`-module with a
  commuting `A[H]`-module structure, where `A` is an `O`-algebra.
  For example, when `O` is noetherian, one can take `A = O` and `S = O⟦T⟧`.
* `IsUnit.map_charEvalPiAlgEquiv_charIdeal` identifies the ideal over `A[H]` with the
  componentwise ideal in the product ring via `TauCeti.MonoidAlgebra.charEvalPiAlgEquiv`.
  Here `A` is a noetherian commutative `O`-algebra and the module is finitely generated over
  `A` by restriction of scalars. This formula does not require torsion.

## References

* J. Rodrigues Jacinto and C. Williams, *An introduction to p-adic L-functions*,
  Lemma 13.4 and Definition 13.5, p. 190, for the split character decomposition and the
  componentwise convention.
-/

public section

open TauCeti.Iwasawa TauCeti.MonoidAlgebra

namespace IsUnit

variable {O H M : Type*} [CommRing O] [IsDomain O] [CommGroup H] [Fintype H]
  [HasEnoughRootsOfUnity O (Monoid.exponent H)] [AddCommGroup M]

/-- For a finitely generated torsion module over a noetherian commutative ring `S`, the
characteristic ideal is the product of the ideals of its character components whenever the
split group algebra `A[H]` acts by `S`-linear maps. -/
theorem charIdeal_eq_prod_monoidAlgebraIsotypicComponent (hH : IsUnit (Nat.card H : O))
    (A : Type*) {S : Type*} [Semiring A] [Algebra O A]
    [CommRing S] [IsNoetherianRing S] [Module S M] [Module.Finite S M]
    [Module (MonoidAlgebra A H) M] [SMulCommClass (MonoidAlgebra A H) S M]
    (hM : Module.IsTorsion S M) :
    charIdeal S M = ∏ χ : H →* Oˣ, charIdeal S (isotypicComponent A S M χ) := by
  rw [(completeOrthogonalIdempotents_mapAlgHom_charIdempotent A hH).charIdeal_eq_prod_smul_top hM]
  exact Finset.prod_congr rfl fun χ _ ↦ by rw [χ.monoidAlgebraIsotypicComponent_eq_smul_top]

/-- For a module over the split group algebra that is finitely generated over the noetherian
ring `A` by restriction of scalars, character evaluation sends the characteristic ideal to
the product-ring ideal with one factor for each character. -/
theorem map_charEvalPiAlgEquiv_charIdeal {A : Type*} [CommRing A] [Algebra O A]
    [IsNoetherianRing A] [Module A M] [Module.Finite A M] [Module (MonoidAlgebra A H) M]
    [IsScalarTower A (MonoidAlgebra A H) M] (hH : IsUnit (Nat.card H : O)) :
    (charIdeal (MonoidAlgebra A H) M).map (charEvalPiAlgEquiv (A := A) O hH) =
      charIdealProduct (fun _ ↦ A) (fun χ : H →* Oˣ ↦ ↥(isotypicComponent A A M χ)) := by
  let σ := (charEvalPiAlgEquiv (A := A) O hH).toRingEquiv
  have := RingHomInvPair.of_ringEquiv σ
  have := RingHomInvPair.of_ringEquiv_symm σ
  -- The additive equivalence is semilinear over σ by MonoidAlgebra.isotypicDecomposition_smul.
  let e : M ≃ₛₗ[(σ : MonoidAlgebra A H →+* ((H →* Oˣ) → A))]
      (∀ χ : H →* Oˣ, isotypicComponent A A M χ) :=
    { (isotypicDecomposition A A M hH).toAddEquiv with
      map_smul' := fun a x ↦ by simp [σ] }
  rw [← AlgEquiv.toRingEquiv_toRingHom, e.charIdeal_eq_comap,
    Ideal.map_comap_of_surjective _ σ.surjective, charIdeal_pi_eq_charIdealProduct]

end IsUnit
