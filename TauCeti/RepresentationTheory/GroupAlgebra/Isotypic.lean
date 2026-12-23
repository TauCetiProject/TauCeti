/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RepresentationTheory.GroupAlgebra.IdempotentEval
import TauCeti.Algebra.Algebra.Tower
import TauCeti.Algebra.Module.Torsion.Basic

/-!
# Isotypic components after extension of coefficients

Let `A` be an algebra over a commutative ring `O`, and let `H` be a finite group.
Let the multiplicative monoid of `A[H]` act by `S`-linear maps on a module `M` over a semiring `S`.
The image in `A[H]` of the idempotent of an `O`-valued character cuts out an `S`-submodule
`TauCeti.MonoidAlgebra.isotypicComponent`. It consists of the vectors fixed by the projector.

Now suppose `M` is an `A[H]`-module whose action commutes with that of `S`. When restriction
of scalars to `S` is available, `A[H]`-linear maps preserve the components and surjections
map them onto the corresponding components. If `M` has a compatible `A`-action and
`#H` is a unit in `O`, each component is the simultaneous eigenspace for its character.

If `H` is abelian and `O` is a domain with enough roots of unity and invertible group order,
`TauCeti.MonoidAlgebra.isotypicDecomposition` identifies `M` with the product of these
components over `S` via `CompleteOrthogonalIdempotents.smulTopPiEquiv`. A vector in one component
has zero coordinates elsewhere, and the inverse adds the coordinates. For instance, one may
take `A = O` and `S` a power series ring acting on the `O[H]`-module. If `A` is a commutative
ring and the actions of `S` and `A[H]` both restrict to the given `A`-action on `M`, the group
algebra acts on the product by coordinatewise scaling through
`TauCeti.MonoidAlgebra.charEvalPiAlgEquiv`.

## References

* J. Rodrigues Jacinto and C. Williams, *An introduction to p-adic L-functions*,
  Lemma 13.4 and Definition 13.5, p. 190.
-/

public section

open scoped Pointwise
open MonoidAlgebra

namespace TauCeti.MonoidAlgebra

variable {O H : Type*} [CommRing O]

section Semiring

variable (A : Type*) [Semiring A] [Algebra O A]
  (S : Type*) [Semiring S] (M : Type*) [AddCommMonoid M] [Module S M]

section Group

variable [Group H] [Fintype H]

section
variable [DistribMulAction (MonoidAlgebra A H) M] [comm : SMulCommClass (MonoidAlgebra A H) S M]

/-- The `S`-submodule cut out by the image of the character idempotent over `O`. -/
noncomputable def isotypicComponent (χ : H →* Oˣ) : Submodule S M :=
  mapAlgHom H (Algebra.ofId O A) (charIdempotent χ) • (⊤ : Submodule S M)

variable {A S M}

/-- The character component is the image of the entire module under the extended projector. -/
theorem _root_.MonoidHom.monoidAlgebraIsotypicComponent_eq_smul_top (χ : H →* Oˣ) :
    isotypicComponent A S M χ =
      mapAlgHom H (Algebra.ofId O A) (charIdempotent χ) • (⊤ : Submodule S M) := (rfl)

/-- Membership in a character component is the fixed-point condition for the projector. -/
@[simp]
theorem mem_isotypicComponent_iff_smul_eq {χ : H →* Oˣ} {m : M} :
    m ∈ isotypicComponent A S M χ ↔
      mapAlgHom H (Algebra.ofId O A) (charIdempotent χ) • m = m := by
  rw [χ.monoidAlgebraIsotypicComponent_eq_smul_top]
  exact ((isIdempotentElem_charIdempotent χ).map
    (mapAlgHom H (Algebra.ofId O A))).mem_smul_top_iff_smul_eq_self

/-- Torsion over `S` passes to every character component. -/
theorem _root_.Module.IsTorsion.monoidAlgebraIsotypicComponent (hM : Module.IsTorsion S M)
    (χ : H →* Oˣ) :
    Module.IsTorsion S (isotypicComponent A S M χ) :=
  hM.of_injective (isotypicComponent A S M χ).subtype_injective

end

variable {A S M} [Module (MonoidAlgebra A H) M]
  {N : Type*} [AddCommMonoid N] [Module S N] [Module (MonoidAlgebra A H) N]
  [SMulCommClass (MonoidAlgebra A H) S M] [LinearMap.CompatibleSMul M N S (MonoidAlgebra A H)]

/-- When restriction of scalars to `S` is available, an `A[H]`-linear map sends each character
component into the corresponding component of the target. -/
theorem _root_.LinearMap.le_comap_monoidAlgebraIsotypicComponent
    [SMulCommClass (MonoidAlgebra A H) S N]
    (f : M →ₗ[MonoidAlgebra A H] N) (χ : H →* Oˣ) :
    isotypicComponent A S M χ ≤ (isotypicComponent A S N χ).comap (f.restrictScalars S) := by
  simp only [MonoidHom.monoidAlgebraIsotypicComponent_eq_smul_top]
  exact smul_top_le_comap_smul_top S _ f

/-- Suppose every `A[H]`-linear map from `M` to `N` respects the `S`-actions. Then every
surjective `A[H]`-linear map carries each character component onto the corresponding component. -/
theorem _root_.LinearMap.map_monoidAlgebraIsotypicComponent_of_surjective
    (f : M →ₗ[MonoidAlgebra A H] N) (hf : Function.Surjective f) (χ : H →* Oˣ) :
    (isotypicComponent A S M χ).map (f.restrictScalars S) =
      isotypicComponent A S N χ (comm :=
        hf.smulCommClass (map_smul f) (map_smul (f.restrictScalars S))) := by
  simp only [MonoidHom.monoidAlgebraIsotypicComponent_eq_smul_top]
  exact map_smul_top_of_surjective S _ f hf

/-- Under compatibility of scalar restriction, an `A[H]`-linear equivalence transports
each character component to the corresponding component. -/
theorem _root_.LinearEquiv.map_monoidAlgebraIsotypicComponent
    (e : M ≃ₗ[MonoidAlgebra A H] N) (χ : H →* Oˣ) :
    (isotypicComponent A S M χ).map (e.restrictScalars S).toLinearMap =
      isotypicComponent A S N χ (comm :=
        e.surjective.smulCommClass (map_smul e) (map_smul (e.restrictScalars S))) := by
  rw [LinearEquiv.restrictScalars_toLinearMap]
  exact e.toLinearMap.map_monoidAlgebraIsotypicComponent_of_surjective e.surjective χ

end Group

variable [CommGroup H] [Fintype H] [IsDomain O] [HasEnoughRootsOfUnity O (Monoid.exponent H)]
  [Module (MonoidAlgebra A H) M] [SMulCommClass (MonoidAlgebra A H) S M]

/-- The product decomposition of a module over a split group algebra into its character
components, linear over any semiring `S` whose action commutes with that of `A[H]`. -/
noncomputable def isotypicDecomposition (hH : IsUnit (Nat.card H : O)) :
    M ≃ₗ[S] ∀ χ : H →* Oˣ, isotypicComponent A S M χ :=
  -- Each component is definitionally the image of the corresponding extended idempotent.
  (completeOrthogonalIdempotents_mapAlgHom_charIdempotent A hH).smulTopPiEquiv

variable {A S M}

/-- The coordinate at `χ` is projection by the image of `e_χ`. -/
@[simp]
theorem _root_.IsUnit.coe_isotypicDecomposition_apply (hH : IsUnit (Nat.card H : O))
    (m : M) (χ : H →* Oˣ) :
    (isotypicDecomposition A S M hH m χ : M) =
      mapAlgHom H (Algebra.ofId O A) (charIdempotent χ) • m :=
  (completeOrthogonalIdempotents_mapAlgHom_charIdempotent A hH).coe_smulTopPiEquiv_apply m χ

-- Simplify before the coercion of an inner coordinate expands to a projector action.
/-- The coordinate at `χ` fixes every vector already in the `χ`-component. -/
@[simp↓]
theorem _root_.IsUnit.isotypicDecomposition_apply_coe (hH : IsUnit (Nat.card H : O))
    {χ : H →* Oˣ} (x : isotypicComponent A S M χ) :
    isotypicDecomposition A S M hH (x : M) χ = x :=
  (completeOrthogonalIdempotents_mapAlgHom_charIdempotent A hH).smulTopPiEquiv_apply_coe x

/-- The coordinate at `ψ` vanishes on the component of any other character `χ`. -/
@[simp↓]
theorem _root_.IsUnit.isotypicDecomposition_apply_coe_of_ne (hH : IsUnit (Nat.card H : O))
    {χ ψ : H →* Oˣ} (h : χ ≠ ψ) (x : isotypicComponent A S M χ) :
    isotypicDecomposition A S M hH (x : M) ψ = 0 :=
  (completeOrthogonalIdempotents_mapAlgHom_charIdempotent A hH).smulTopPiEquiv_apply_coe_of_ne h x

/-- The inverse decomposition sends a tuple supported at `χ` to the vector in that component. -/
@[simp]
theorem _root_.IsUnit.isotypicDecomposition_symm_single [DecidableEq (H →* Oˣ)]
    (hH : IsUnit (Nat.card H : O)) {χ : H →* Oˣ} (x : isotypicComponent A S M χ) :
    (isotypicDecomposition A S M hH).symm (Pi.single χ x) = (x : M) :=
  (completeOrthogonalIdempotents_mapAlgHom_charIdempotent A hH).smulTopPiEquiv_symm_single x

-- Expanding the sum automatically would prevent `LinearEquiv.apply_symm_apply` from firing.
/-- The inverse decomposition adds the components. -/
theorem _root_.IsUnit.isotypicDecomposition_symm_apply (hH : IsUnit (Nat.card H : O))
    (x : ∀ χ : H →* Oˣ, isotypicComponent A S M χ) :
    (isotypicDecomposition A S M hH).symm x = ∑ χ, (x χ : M) :=
  (completeOrthogonalIdempotents_mapAlgHom_charIdempotent A hH).smulTopPiEquiv_symm_apply x

end Semiring

variable {A M : Type*} [AddCommMonoid M]

section

variable {S : Type*} [Semiring S] [Module S M]
  [Semiring A] [Algebra O A] [Module A M] [Group H] [Fintype H]
  [Module (MonoidAlgebra A H) M] [SMulCommClass (MonoidAlgebra A H) S M]

/-- When the group order is a unit in `O` and the actions agree on `A`, the component consists
of the vectors on which every group element acts by its character value in `A`. -/
theorem _root_.IsUnit.mem_monoidAlgebraIsotypicComponent_iff [IsScalarTower A (MonoidAlgebra A H) M]
    (hH : IsUnit (Nat.card H : O)) {χ : H →* Oˣ} {m : M} :
    m ∈ isotypicComponent A S M χ ↔
      ∀ h : H, single h (1 : A) • m = algebraMap O A (χ h) • m := by
  let φ := mapAlgHom H (Algebra.ofId O A)
  let := Module.compHom M (algebraMap O A)
  let := Module.compHom M φ.toRingHom
  have := IsScalarTower.of_compHom O A M
  have := IsScalarTower.to₁₃₄ O A (MonoidAlgebra A H) M
  have := φ.isScalarTower_compHom (M := M)
  have : SMulCommClass (MonoidAlgebra O H) S M := SMul.comp.smulCommClass φ
  rw [mem_isotypicComponent_iff_smul_eq]
  simpa only [(isIdempotentElem_charIdempotent χ).mem_smul_top_iff_smul_eq_self,
    MulAction.compHom_smul_def, RingHom.coe_toMonoidHom, AlgHom.toRingHom_eq_coe,
    AlgHom.coe_toRingHom, φ, mapAlgHom_single, map_one] using
    mem_charIdempotent_smul_top_iff (S := S) (m := m) hH χ

end

variable [CommRing A] [Algebra O A] [Module A M]
  {S : Type*} [Semiring S] [Module S M] [SMul A S] [IsScalarTower A S M]
  [CommGroup H] [Fintype H] [IsDomain O] [HasEnoughRootsOfUnity O (Monoid.exponent H)]
  [Module (MonoidAlgebra A H) M] [SMulCommClass (MonoidAlgebra A H) S M]

/-- When the actions agree on `A`, the group algebra acts on the isotypic decomposition
by its character evaluations coordinate by coordinate. -/
@[simp]
theorem _root_.MonoidAlgebra.isotypicDecomposition_smul [IsScalarTower A (MonoidAlgebra A H) M]
    (a : MonoidAlgebra A H) (hH : IsUnit (Nat.card H : O)) (m : M) :
    isotypicDecomposition A S M hH (a • m) =
      charEvalPiAlgEquiv O hH a • isotypicDecomposition A S M hH m := by
  funext χ
  apply Subtype.ext
  simp only [Pi.smul_apply', Submodule.coe_smul_of_tower, IsUnit.coe_isotypicDecomposition_apply,
    charEvalPiAlgEquiv_apply]
  rw [smul_smul, mul_comm, MonoidHom.mul_mapAlgHom_charIdempotent, smul_assoc]

/-- When the actions agree on `A`, the inverse decomposition turns coordinatewise scaling
into the action of the group algebra element with those character evaluations. -/
@[simp]
theorem _root_.IsUnit.isotypicDecomposition_symm_smul [IsScalarTower A (MonoidAlgebra A H) M]
    (hH : IsUnit (Nat.card H : O)) (f : (H →* Oˣ) → A)
    (x : ∀ χ : H →* Oˣ, isotypicComponent A S M χ) :
    (isotypicDecomposition A S M hH).symm (f • x) =
      (charEvalPiAlgEquiv O hH).symm f • (isotypicDecomposition A S M hH).symm x := by
  rw [LinearEquiv.symm_apply_eq]
  simp

end TauCeti.MonoidAlgebra
