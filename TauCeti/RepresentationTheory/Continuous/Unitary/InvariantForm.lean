/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.InnerProductSpace.PairingSpace
public import TauCeti.RepresentationTheory.Continuous.Unitary.Basic
public import TauCeti.RepresentationTheory.InvariantForm.Unitarizable
import TauCeti.RepresentationTheory.Continuous.Basic

/-!
# The inner product of a unitary representation as an invariant form

A continuous representation is unitary (`ContRepresentation.IsUnitary`) when every action operator
preserves the inner product. This file restates that in the language of invariant sesquilinear
forms (`Representation.IsInvariantSesqForm`), whose API then applies to the inner product.

Conversely, a positive definite invariant sesquilinear form `B` of an algebraic representation `ρ`
makes the underlying space an inner product space (`LinearMap.PairingSpace B`), on which `ρ` is
unitary.

## Main definitions

* `Representation.IsInvariantSesqForm.contRepresentation`: the representation `ρ` as a continuous
  representation on `LinearMap.PairingSpace B`.
* `Representation.IsInvariantSesqForm.equivContRepresentation`: the equivalence of `ρ` with the
  algebraic representation underlying `contRepresentation`.

## Main results

* `ContinuousLinearMap.isInvariantSesqForm_toLinearMap₁₂`: a bounded form preserved by bounded
  operators is an invariant sesquilinear form.
* `ContRepresentation.IsUnitary.isInvariantSesqForm_innerₛₗ`: the inner product of a unitary
  representation is an invariant sesquilinear form.
* `ContRepresentation.IsUnitary.isUnitarizable`: unitary representations are unitarizable
  (`Representation.IsUnitarizable`).
* `Representation.IsInvariantSesqForm.isUnitary_contRepresentation`: the representation on
  `LinearMap.PairingSpace B` is unitary.
-/

public section

namespace ContRepresentation

variable {𝕜 G V : Type*} [RCLike 𝕜] [Monoid G] [NormedAddCommGroup V] [InnerProductSpace 𝕜 V]

/-- A bounded sesquilinear form preserved by a representation `π` by bounded operators is an
invariant sesquilinear form of the underlying algebraic representation. -/
theorem _root_.ContinuousLinearMap.isInvariantSesqForm_toLinearMap₁₂ {X : Type*}
    [NormedAddCommGroup X] [NormedSpace 𝕜 X] {B : X →L⋆[𝕜] X →L[𝕜] 𝕜}
    {π : ContRepresentation 𝕜 G X} (hπ : ∀ g x y, B (π g x) (π g y) = B x y) :
    π.toRepresentation.IsInvariantSesqForm B.toLinearMap₁₂ :=
  Representation.isInvariantSesqForm_iff.2 fun g x y ↦ by
    simpa [toRepresentation_apply] using hπ g x y

/-- **The inner product of a unitary representation is an invariant sesquilinear form.** -/
theorem IsUnitary.isInvariantSesqForm_innerₛₗ {π : ContRepresentation 𝕜 G V} (hπ : IsUnitary π) :
    Representation.IsInvariantSesqForm π.toRepresentation (innerₛₗ 𝕜 (E := V)) :=
  Representation.isInvariantSesqForm_iff.mpr fun g x y ↦ hπ.inner_map_map g x y

/-- A unitary representation is unitarizable, by its inner product. -/
theorem IsUnitary.isUnitarizable {π : ContRepresentation 𝕜 G V} (hπ : IsUnitary π) :
    π.toRepresentation.IsUnitarizable :=
  Representation.isUnitarizable_iff.2 ⟨innerₛₗ 𝕜, inferInstance, hπ.isInvariantSesqForm_innerₛₗ⟩

end ContRepresentation

namespace Representation.IsInvariantSesqForm

open LinearMap (PairingSpace)

variable {𝕜 G V : Type*} [RCLike 𝕜] [Monoid G] [AddCommGroup V] [Module 𝕜 V]
  {ρ : Representation 𝕜 G V} {B : V →ₗ⋆[𝕜] V →ₗ[𝕜] 𝕜} [B.IsPosDef]

/-- **An invariant positive definite form makes a representation unitary.** If `B` is a positive
definite sesquilinear form invariant under `ρ`, then `ρ` acts by isometries on the space `V` with
the inner product `B`. -/
noncomputable def contRepresentation (hB : IsInvariantSesqForm ρ B) :
    ContRepresentation 𝕜 G (PairingSpace B) :=
  .ofMonoidHom
    { toFun g :=
        (PairingSpace.linearIsometry B (ρ g) (isInvariantSesqForm_iff.1 hB g)).toContinuousLinearMap
      map_one' := by
        ext x
        obtain ⟨v, rfl⟩ := (PairingSpace.equiv B).surjective x
        simp
      map_mul' g h := by
        ext x
        obtain ⟨v, rfl⟩ := (PairingSpace.equiv B).surjective x
        simp }

/-- On vectors of `V` the representation on `LinearMap.PairingSpace B` is `ρ`. -/
@[simp]
theorem contRepresentation_apply_equiv (hB : IsInvariantSesqForm ρ B) (g : G) (v : V) :
    hB.contRepresentation g (PairingSpace.equiv B v) = PairingSpace.equiv B (ρ g v) :=
  PairingSpace.linearIsometry_apply B (ρ g) (isInvariantSesqForm_iff.1 hB g) v

/-- The representation on `LinearMap.PairingSpace B` is unitary. -/
theorem isUnitary_contRepresentation (hB : IsInvariantSesqForm ρ B) :
    hB.contRepresentation.IsUnitary :=
  (ContRepresentation.isUnitary_iff_norm_map _).2 fun g x ↦ by
    obtain ⟨v, rfl⟩ := (PairingSpace.equiv B).surjective x
    rw [contRepresentation_apply_equiv,
      ← PairingSpace.linearIsometry_apply B (ρ g) (isInvariantSesqForm_iff.1 hB g),
      LinearIsometry.norm_map]

/-- The equivalence of `ρ` with the representation underlying `hB.contRepresentation`, given by the
identification `LinearMap.PairingSpace.equiv B` of `V` with `LinearMap.PairingSpace B`. -/
noncomputable def equivContRepresentation (hB : IsInvariantSesqForm ρ B) :
    ρ.Equiv hB.contRepresentation.toRepresentation :=
  .mk (PairingSpace.equiv B) fun g ↦ LinearMap.ext fun v ↦
    (hB.contRepresentation_apply_equiv g v).symm

/-- The equivalence of `ρ` with the representation on `LinearMap.PairingSpace B` is the identity of
`V`, read as a map to `LinearMap.PairingSpace B`. -/
@[simp]
theorem equivContRepresentation_apply (hB : IsInvariantSesqForm ρ B) (v : V) :
    hB.equivContRepresentation v = PairingSpace.equiv B v :=
  (rfl)

end Representation.IsInvariantSesqForm
