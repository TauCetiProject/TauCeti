/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RepresentationTheory.BaseChange.JointEigenspace
public import TauCeti.RepresentationTheory.Smooth.Admissible.IntertwiningMap

/-!
# Scalar extension of irreducible admissible representations

Let `G` be a topological group with a compact open subgroup, let `k` be a finite field, and let `ρ`
be an irreducible admissible representation of `G` over `k`. Its endomorphism ring `k'` is a finite
extension field of `k`
(`Representation.IsIrreducible.isField_intertwiningMap_self_of_isAdmissible`), and `ρ` stays
irreducible under every extension of `k'`, when it is regarded as a representation over `k'`
(`Representation.IsIrreducible.isIrreducible_baseChange_overEndCenter_of_isAdmissible`). This file
describes the scalar extensions of `ρ` from `k` in terms of `k'`.

* If `L` is an extension of `k` in which the minimal polynomials of the elements of `k'` split, for
  instance an algebraic closure of `k`, then `L ⊗[k] ρ` is the direct sum, over the embeddings
  `φ : k' → L`, of the subrepresentations on which `k'` acts through `φ`.
* For any extension `L` of `k` and any embedding `φ : k' → L`, the subrepresentation of `L ⊗[k] ρ`
  on which `k'` acts through `φ` stays irreducible under every field extension of `L`, is the scalar
  extension of `ρ` along `φ`, and is not isomorphic to the one for a different embedding. It is
  admissible, because `L ⊗[k] ρ` is (`Representation.isAdmissible_baseChange`).

As for `Representation.overEndCenter`, the field `k'` is written as the centre of the endomorphism
ring, which is the whole ring
(`Representation.IsIrreducible.center_intertwiningMap_eq_top_of_isAdmissible`). The
subrepresentations are the joint eigenspaces `Representation.baseChangeJointEigenspace` for the
inclusion of `k'`. No splitting is needed for an individual embedding, because `k'` is separable
over the finite field `k` (`AlgHom.isBaseChangeFactor_of_isSeparable`).

Irreducibility under every field extension is not the predicate
`Representation.IsAbsolutelyIrreducible`, which requires the space to be finite-dimensional.

## Main definitions

* `Representation.IsIrreducible.baseChangeJointEigenspaceEquivOfIsAdmissible`: the summand at `φ` is
  the scalar extension of `ρ` along `φ`.

## Main results

* `Representation.IsIrreducible.isInternal_baseChangeJointEigenspace_of_isAdmissible`: the
  decomposition of `L ⊗[k] ρ`.
* `Representation.IsIrreducible.isIrreducible_baseChange_baseChangeJointEigenspace_of_isAdmissible`:
  the summands stay irreducible under every field extension.
* `Representation.IsIrreducible.nonempty_equiv_baseChangeJointEigenspace_iff_of_isAdmissible`: the
  summands are pairwise not isomorphic.
* `Representation.IsIrreducible.isBaseChangeFactor_of_isAdmissible`: every embedding of the
  endomorphism field is a direct factor.

## References

* P. Colmez, G. Dospinescu and W. Nizioł, *Factorisation de la cohomologie étale p-adique de la
  tour de Drinfeld*, Forum of Mathematics, Pi 11 (2023), e16, Lemme 1.7, p. 12.
-/

public section

open scoped TensorProduct

namespace Representation.IsIrreducible

variable {k G V : Type*} [Field k] [Finite k] [Group G] [TopologicalSpace G]
  [SeparatelyContinuousMul G] [AddCommGroup V] [Module k V] {ρ : Representation k G V}
  [hρ : ρ.IsIrreducible] [IsAdmissible ρ] {L : Type*} [Field L] [Algebra k L]

private theorem val_center_surjective (hG : ∃ U : OpenSubgroup G, IsCompact (U : Set G)) :
    Function.Surjective (Subalgebra.center k (IntertwiningMap ρ ρ)).val := fun f ↦
  ⟨⟨f, center_intertwiningMap_eq_top_of_isAdmissible (ρ := ρ) hG ▸ Algebra.mem_top⟩, rfl⟩

/-- **The scalar extension of an irreducible admissible representation over a finite field.** Let
`G` have a compact open subgroup, let `k'` be the endomorphism field of `ρ`, and let `L` be an
extension of `k` in which the minimal polynomials of the elements of `k'` split, for instance an
algebraically closed one. Then `L ⊗[k] ρ` is the internal direct sum, over the embeddings
`φ : k' → L`, of the subrepresentations on which `k'` acts through `φ`. -/
theorem isInternal_baseChangeJointEigenspace_of_isAdmissible
    (hG : ∃ U : OpenSubgroup G, IsCompact (U : Set G))
    (hL : ∀ z : Subalgebra.center k (IntertwiningMap ρ ρ),
      ((minpoly k z).map (algebraMap k L)).Splits)
    [DecidableEq (Subalgebra.center k (IntertwiningMap ρ ρ) →ₐ[k] L)] :
    DirectSum.IsInternal fun φ : Subalgebra.center k (IntertwiningMap ρ ρ) →ₐ[k] L ↦
      (ρ.baseChangeJointEigenspace (Subalgebra.center k (IntertwiningMap ρ ρ)).val φ).toSubmodule :=
  let _ : Field (Subalgebra.center k (IntertwiningMap ρ ρ)) :=
    hρ.isField_center_intertwiningMap.toField
  have := finiteDimensional_intertwiningMap_of_isAdmissible (ρ := ρ) (σ := ρ) hG
  have := TauCeti.Algebra.IsFiniteSplit.isFiniteSplit_tensorProduct_of_splits k _ L hL
  ρ.isInternal_baseChangeJointEigenspace _

/-- **Every embedding of the endomorphism field is a direct factor.** Let `G` have a compact open
subgroup. The endomorphism field `k'` of `ρ` is finite and separable over `k`, so for every
embedding `φ : k' → L` the evaluation `L ⊗[k] k' → L` at `φ` is the projection onto a direct factor.
This is what `Representation.baseChangeJointEigenspaceProjection` and
`Representation.intertwiningMap_baseChangeJointEigenspace_eq_zero` need. -/
theorem isBaseChangeFactor_of_isAdmissible
    (hG : ∃ U : OpenSubgroup G, IsCompact (U : Set G))
    (φ : Subalgebra.center k (IntertwiningMap ρ ρ) →ₐ[k] L) : φ.IsBaseChangeFactor := by
  let _ : Field (Subalgebra.center k (IntertwiningMap ρ ρ)) :=
    hρ.isField_center_intertwiningMap.toField
  have := finiteDimensional_intertwiningMap_of_isAdmissible (ρ := ρ) (σ := ρ) hG
  exact φ.isBaseChangeFactor_of_isSeparable

/-- **The summands of the scalar extension stay irreducible under field extensions.** Let `G` have a
compact open subgroup, and let `φ` be an embedding of the endomorphism field `k'` of `ρ` into an
extension `L` of `k`. Then every field extension of the subrepresentation of `L ⊗[k] ρ` on which
`k'` acts through `φ` is irreducible; the case `L' = L` says that the subrepresentation itself is
irreducible. These are the summands of
`Representation.IsIrreducible.isInternal_baseChangeJointEigenspace_of_isAdmissible`, but `L` need
not split the minimal polynomials of the elements of `k'`. -/
theorem isIrreducible_baseChange_baseChangeJointEigenspace_of_isAdmissible
    (hG : ∃ U : OpenSubgroup G, IsCompact (U : Set G))
    (φ : Subalgebra.center k (IntertwiningMap ρ ρ) →ₐ[k] L) (L' : Type*) [Field L'] [Algebra L L'] :
    (baseChange L' (ρ.baseChangeJointEigenspace (Subalgebra.center k (IntertwiningMap ρ ρ)).val
      φ).toRepresentation).IsIrreducible :=
  let _ : Field (Subalgebra.center k (IntertwiningMap ρ ρ)) :=
    hρ.isField_center_intertwiningMap.toField
  hρ.isIrreducible_baseChange_baseChangeJointEigenspace (val_center_surjective hG) φ
    (hφ := isBaseChangeFactor_of_isAdmissible hG φ) L'

/-- **The summands of the scalar extension are pairwise not isomorphic.** Let `G` have a compact
open subgroup, and let `φ` and `ψ` be embeddings of the endomorphism field `k'` of `ρ` into an
extension `L` of `k`. The subrepresentations of `L ⊗[k] ρ` on which `k'` acts through `φ` and `ψ`
are isomorphic only if `φ = ψ`. As in
`Representation.IsIrreducible.isIrreducible_baseChange_baseChangeJointEigenspace_of_isAdmissible`,
`L` need not split the minimal polynomials of the elements of `k'`. -/
theorem nonempty_equiv_baseChangeJointEigenspace_iff_of_isAdmissible
    (hG : ∃ U : OpenSubgroup G, IsCompact (U : Set G))
    {φ ψ : Subalgebra.center k (IntertwiningMap ρ ρ) →ₐ[k] L} :
    Nonempty ((ρ.baseChangeJointEigenspace (Subalgebra.center k (IntertwiningMap ρ ρ)).val
      φ).toRepresentation.Equiv (ρ.baseChangeJointEigenspace
      (Subalgebra.center k (IntertwiningMap ρ ρ)).val ψ).toRepresentation) ↔ φ = ψ :=
  let _ : Field (Subalgebra.center k (IntertwiningMap ρ ρ)) :=
    hρ.isField_center_intertwiningMap.toField
  hρ.nonempty_equiv_baseChangeJointEigenspace_iff (hφ := isBaseChangeFactor_of_isAdmissible hG φ)
    (val_center_surjective hG)

/-- **The summand at `φ` is the scalar extension along `φ`.** Let `G` have a compact open subgroup,
and let `φ` be an embedding of the endomorphism field `k'` of `ρ` into an extension `L` of `k`. The
subrepresentation of `L ⊗[k] ρ` on which `k'` acts through `φ` is equivalent to `L ⊗[k'] ρ`, for `L`
an extension of `k'` through `φ`, by the canonical map `a ⊗ v ↦ a ⊗ v`. -/
noncomputable def baseChangeJointEigenspaceEquivOfIsAdmissible
    (hG : ∃ U : OpenSubgroup G, IsCompact (U : Set G))
    (φ : Subalgebra.center k (IntertwiningMap ρ ρ) →ₐ[k] L) :
    letI : Algebra (Subalgebra.center k (IntertwiningMap ρ ρ)) L := φ.toRingHom.toAlgebra
    (ρ.baseChangeJointEigenspace (Subalgebra.center k (IntertwiningMap ρ ρ)).val
      φ).toRepresentation.Equiv (baseChange L ρ.overEndCenter) :=
  letI : Algebra (Subalgebra.center k (IntertwiningMap ρ ρ)) L := φ.toRingHom.toAlgebra
  haveI : IsScalarTower k (Subalgebra.center k (IntertwiningMap ρ ρ)) L := .of_algHom φ
  haveI hφ : IsScalarTower.toAlgHom k (Subalgebra.center k (IntertwiningMap ρ ρ)) L = φ :=
    AlgHom.ext fun _ ↦ rfl
  haveI : (IsScalarTower.toAlgHom k (Subalgebra.center k (IntertwiningMap ρ ρ))
      L).IsBaseChangeFactor := hφ ▸ isBaseChangeFactor_of_isAdmissible hG φ
  -- By `hφ`, which holds definitionally, the eigenspace at the structure map is the one at `φ`.
  ρ.baseChangeJointEigenspaceEquivBaseChange (Subalgebra.center k (IntertwiningMap ρ ρ)).val
    ρ.overEndCenter (fun _ _ ↦ rfl) ρ.restrictScalars_overEndCenter

/-- The equivalence of the summand at `φ` with the scalar extension along `φ` is the restriction of
the canonical map `L ⊗[k] V → L ⊗[k'] V`. -/
@[simp]
theorem baseChangeJointEigenspaceEquivOfIsAdmissible_apply
    (hG : ∃ U : OpenSubgroup G, IsCompact (U : Set G))
    (φ : Subalgebra.center k (IntertwiningMap ρ ρ) →ₐ[k] L)
    (x : (ρ.baseChangeJointEigenspace (Subalgebra.center k (IntertwiningMap ρ ρ)).val
      φ).toSubmodule) :
    letI : Algebra (Subalgebra.center k (IntertwiningMap ρ ρ)) L := φ.toRingHom.toAlgebra
    haveI : IsScalarTower k (Subalgebra.center k (IntertwiningMap ρ ρ)) L := .of_algHom φ
    baseChangeJointEigenspaceEquivOfIsAdmissible hG φ x =
      TensorProduct.mapOfCompatibleSMul (Subalgebra.center k (IntertwiningMap ρ ρ)) k L L V x :=
  letI : Algebra (Subalgebra.center k (IntertwiningMap ρ ρ)) L := φ.toRingHom.toAlgebra
  haveI : IsScalarTower k (Subalgebra.center k (IntertwiningMap ρ ρ)) L := .of_algHom φ
  haveI hφ : IsScalarTower.toAlgHom k (Subalgebra.center k (IntertwiningMap ρ ρ)) L = φ :=
    AlgHom.ext fun _ ↦ rfl
  haveI : (IsScalarTower.toAlgHom k (Subalgebra.center k (IntertwiningMap ρ ρ))
      L).IsBaseChangeFactor := hφ ▸ isBaseChangeFactor_of_isAdmissible hG φ
  -- By `hφ`, which holds definitionally, the eigenspace at the structure map is the one at `φ`.
  ρ.baseChangeJointEigenspaceEquivBaseChange_apply (Subalgebra.center k (IntertwiningMap ρ ρ)).val
    ρ.overEndCenter (fun _ _ ↦ rfl) ρ.restrictScalars_overEndCenter x

/-- The inverse of the equivalence of the summand at `φ` with the scalar extension along `φ` sends
`a ⊗ v` to the projection of `a ⊗ v` onto the summand. -/
@[simp]
theorem baseChangeJointEigenspaceEquivOfIsAdmissible_symm_tmul
    (hG : ∃ U : OpenSubgroup G, IsCompact (U : Set G))
    (φ : Subalgebra.center k (IntertwiningMap ρ ρ) →ₐ[k] L) (a : L) (v : V) :
    letI : Algebra (Subalgebra.center k (IntertwiningMap ρ ρ)) L := φ.toRingHom.toAlgebra
    haveI := isBaseChangeFactor_of_isAdmissible hG φ
    (baseChangeJointEigenspaceEquivOfIsAdmissible hG φ).symm
        (a ⊗ₜ[Subalgebra.center k (IntertwiningMap ρ ρ)] v) =
      ρ.baseChangeJointEigenspaceProjection (Subalgebra.center k (IntertwiningMap ρ ρ)).val φ
        (a ⊗ₜ[k] v) :=
  letI : Algebra (Subalgebra.center k (IntertwiningMap ρ ρ)) L := φ.toRingHom.toAlgebra
  haveI : IsScalarTower k (Subalgebra.center k (IntertwiningMap ρ ρ)) L := .of_algHom φ
  haveI hφ : IsScalarTower.toAlgHom k (Subalgebra.center k (IntertwiningMap ρ ρ)) L = φ :=
    AlgHom.ext fun _ ↦ rfl
  haveI : (IsScalarTower.toAlgHom k (Subalgebra.center k (IntertwiningMap ρ ρ))
      L).IsBaseChangeFactor := hφ ▸ isBaseChangeFactor_of_isAdmissible hG φ
  -- By `hφ`, which holds definitionally, the eigenspace at the structure map is the one at `φ`.
  ρ.baseChangeJointEigenspaceEquivBaseChange_symm_tmul
    (Subalgebra.center k (IntertwiningMap ρ ρ)).val ρ.overEndCenter (fun _ _ ↦ rfl)
    ρ.restrictScalars_overEndCenter a v

end Representation.IsIrreducible
