/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.FieldTheory.Perfect
public import TauCeti.RepresentationTheory.BaseChange.JointEigenspace
public import TauCeti.RepresentationTheory.Smooth.Admissible.IntertwiningMap
public import TauCeti.RepresentationTheory.Smooth.BaseChange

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

The decomposition, the identification with a scalar extension and the summands being pairwise not
isomorphic hold more generally over a perfect field `k`, with `k'` the centre of the endomorphism
ring, which need not be the whole ring. Finiteness of `k` is used for the irreducibility of the
summands, where `k'` has to be the whole endomorphism ring. The identification with a scalar
extension and the summands being pairwise not isomorphic do not need `L` to be a field. If `L` is
only a commutative `k`-algebra, the subrepresentation at `φ` becomes irreducible under every map
from `L` to a field, for instance to a residue field.

Irreducibility under every field extension is not the predicate
`Representation.IsAbsolutelyIrreducible`, which requires the space to be finite-dimensional.

## Main definitions

* `Representation.IsIrreducible.baseChangeJointEigenspaceEquivOfIsAdmissible`: for `k`
  perfect, the subrepresentation at `φ` is the scalar extension of `ρ` along `φ`.

## Main results

* `Representation.IsIrreducible.isInternal_baseChangeJointEigenspace_of_isAdmissible`: the
  decomposition of `L ⊗[k] ρ`, for `k` perfect.
* `Representation.IsIrreducible.isIrreducible_baseChange_baseChangeJointEigenspace_of_isAdmissible`:
  for `k` finite, the scalar extensions of the summands to fields are irreducible.
* `Representation.IsIrreducible.isIrreducible_baseChangeJointEigenspace_of_isAdmissible`: for `k`
  finite and `L` a field, the summands are irreducible.
* `Representation.IsIrreducible.nonempty_equiv_baseChangeJointEigenspace_iff_of_isAdmissible`: the
  summands are pairwise not isomorphic, for `k` perfect.
* `Representation.IsIrreducible.isBaseChangeFactor_of_isAdmissible`: for `k` perfect, every map
  from the centre of the endomorphism ring to a commutative `k`-algebra is a direct factor.

## References

* P. Colmez, G. Dospinescu and W. Nizioł, *Factorisation de la cohomologie étale p-adique de la
  tour de Drinfeld*, Forum of Mathematics, Pi 11 (2023), e16, Lemme 1.7, p. 12.
-/

public section

open scoped TensorProduct

namespace Representation.IsIrreducible

variable {k G V : Type*} [Field k] [Group G] [TopologicalSpace G] [SeparatelyContinuousMul G]
  [AddCommGroup V] [Module k V] {ρ : Representation k G V} [hρ : ρ.IsIrreducible] [IsAdmissible ρ]

section Center

variable [PerfectField k] {L : Type*} [Field L] [Algebra k L]

/-- **The scalar extension of an irreducible admissible representation.** Let `k` be a perfect
field, for instance a finite one, let `G` have a compact open subgroup, let `k'` be the centre of
the endomorphism ring of `ρ`, and let `L` be an extension of `k` in which the minimal polynomials of
the elements of `k'` split, for instance an algebraically closed one. Then `L ⊗[k] ρ` is the
internal direct sum, over the embeddings `φ : k' → L`, of the subrepresentations on which `k'` acts
through `φ`. If `k` is finite, then `k'` is the whole endomorphism ring. -/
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

end Center

section Comparison

variable [PerfectField k] {L : Type*} [CommRing L] [Algebra k L]

/-- **Every embedding of the centre of the endomorphism ring is a direct factor.** Let `k` be a
perfect field, for instance a finite one, and let `G` have a compact open subgroup. The centre `k'`
of the endomorphism ring of `ρ` is a finite separable field extension of `k`, so for every
commutative `k`-algebra `L` and every `φ : k' → L` the evaluation `L ⊗[k] k' → L` at `φ` is the
projection onto a direct factor. This is what `Representation.baseChangeJointEigenspaceProjection`
and `Representation.intertwiningMap_baseChangeJointEigenspace_eq_zero` need. -/
theorem isBaseChangeFactor_of_isAdmissible
    (hG : ∃ U : OpenSubgroup G, IsCompact (U : Set G))
    (φ : Subalgebra.center k (IntertwiningMap ρ ρ) →ₐ[k] L) : φ.IsBaseChangeFactor := by
  let _ : Field (Subalgebra.center k (IntertwiningMap ρ ρ)) :=
    hρ.isField_center_intertwiningMap.toField
  have := finiteDimensional_intertwiningMap_of_isAdmissible (ρ := ρ) (σ := ρ) hG
  exact φ.isBaseChangeFactor_of_isSeparable

/-- **The subrepresentation at `φ` is the scalar extension along `φ`.** Let `k` be a perfect field,
for instance a finite one, let `G` have a compact open subgroup, and let `φ` be a map from the
centre `k'` of the endomorphism ring of `ρ` to a commutative `k`-algebra `L`. The subrepresentation
of `L ⊗[k] ρ` on which `k'` acts through `φ` is equivalent to `L ⊗[k'] ρ`, for `L` an algebra over
`k'` through `φ`, by the canonical map `a ⊗ v ↦ a ⊗ v`. -/
noncomputable def baseChangeJointEigenspaceEquivOfIsAdmissible
    (hG : ∃ U : OpenSubgroup G, IsCompact (U : Set G))
    (φ : Subalgebra.center k (IntertwiningMap ρ ρ) →ₐ[k] L) :
    letI : Algebra (Subalgebra.center k (IntertwiningMap ρ ρ)) L := φ.toRingHom.toAlgebra
    (ρ.baseChangeJointEigenspace (Subalgebra.center k (IntertwiningMap ρ ρ)).val
      φ).toRepresentation.Equiv (baseChange L ρ.overEndCenter) :=
  letI : Algebra (Subalgebra.center k (IntertwiningMap ρ ρ)) L := φ.toRingHom.toAlgebra
  haveI : IsScalarTower k (Subalgebra.center k (IntertwiningMap ρ ρ)) L := .of_algHom φ
  -- The structure map `k' → L` is `φ` by definition.
  haveI := isBaseChangeFactor_of_isAdmissible hG
    (IsScalarTower.toAlgHom k (Subalgebra.center k (IntertwiningMap ρ ρ)) L)
  ρ.baseChangeJointEigenspaceEquivBaseChange (Subalgebra.center k (IntertwiningMap ρ ρ)).val
    ρ.overEndCenter (fun _ _ ↦ rfl) ρ.restrictScalars_overEndCenter

/-- The equivalence of the subrepresentation at `φ` with the scalar extension along `φ` is the
restriction of the canonical map `L ⊗[k] V → L ⊗[k'] V`. -/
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
  -- The structure map `k' → L` is `φ` by definition.
  haveI := isBaseChangeFactor_of_isAdmissible hG
    (IsScalarTower.toAlgHom k (Subalgebra.center k (IntertwiningMap ρ ρ)) L)
  ρ.baseChangeJointEigenspaceEquivBaseChange_apply (Subalgebra.center k (IntertwiningMap ρ ρ)).val
    ρ.overEndCenter (fun _ _ ↦ rfl) ρ.restrictScalars_overEndCenter x

-- High priority, as for `Representation.baseChangeJointEigenspaceEquivBaseChange_projection`.
/-- The equivalence of the subrepresentation at `φ` with the scalar extension along `φ` sends the
projection of `x : L ⊗[k] V` onto the subrepresentation to the canonical image of `x`. -/
@[simp high]
theorem baseChangeJointEigenspaceEquivOfIsAdmissible_projection
    (hG : ∃ U : OpenSubgroup G, IsCompact (U : Set G))
    (φ : Subalgebra.center k (IntertwiningMap ρ ρ) →ₐ[k] L) (x : L ⊗[k] V) :
    letI : Algebra (Subalgebra.center k (IntertwiningMap ρ ρ)) L := φ.toRingHom.toAlgebra
    haveI : IsScalarTower k (Subalgebra.center k (IntertwiningMap ρ ρ)) L := .of_algHom φ
    haveI := isBaseChangeFactor_of_isAdmissible hG φ
    baseChangeJointEigenspaceEquivOfIsAdmissible hG φ
        (ρ.baseChangeJointEigenspaceProjection (Subalgebra.center k (IntertwiningMap ρ ρ)).val φ
          x) =
      TensorProduct.mapOfCompatibleSMul (Subalgebra.center k (IntertwiningMap ρ ρ)) k L L V x :=
  letI : Algebra (Subalgebra.center k (IntertwiningMap ρ ρ)) L := φ.toRingHom.toAlgebra
  haveI : IsScalarTower k (Subalgebra.center k (IntertwiningMap ρ ρ)) L := .of_algHom φ
  -- The structure map `k' → L` is `φ` by definition.
  haveI := isBaseChangeFactor_of_isAdmissible hG
    (IsScalarTower.toAlgHom k (Subalgebra.center k (IntertwiningMap ρ ρ)) L)
  ρ.baseChangeJointEigenspaceEquivBaseChange_projection
    (Subalgebra.center k (IntertwiningMap ρ ρ)).val ρ.overEndCenter (fun _ _ ↦ rfl)
    ρ.restrictScalars_overEndCenter x

/-- The inverse of the equivalence of the subrepresentation at `φ` with the scalar extension along
`φ` sends the canonical image of `x : L ⊗[k] V` to the projection of `x` onto the
subrepresentation. -/
@[simp]
theorem baseChangeJointEigenspaceEquivOfIsAdmissible_symm_mapOfCompatibleSMul
    (hG : ∃ U : OpenSubgroup G, IsCompact (U : Set G))
    (φ : Subalgebra.center k (IntertwiningMap ρ ρ) →ₐ[k] L) (x : L ⊗[k] V) :
    letI : Algebra (Subalgebra.center k (IntertwiningMap ρ ρ)) L := φ.toRingHom.toAlgebra
    haveI : IsScalarTower k (Subalgebra.center k (IntertwiningMap ρ ρ)) L := .of_algHom φ
    haveI := isBaseChangeFactor_of_isAdmissible hG φ
    (baseChangeJointEigenspaceEquivOfIsAdmissible hG φ).symm
        (TensorProduct.mapOfCompatibleSMul (Subalgebra.center k (IntertwiningMap ρ ρ)) k L L V x) =
      ρ.baseChangeJointEigenspaceProjection (Subalgebra.center k (IntertwiningMap ρ ρ)).val φ x :=
  letI : Algebra (Subalgebra.center k (IntertwiningMap ρ ρ)) L := φ.toRingHom.toAlgebra
  haveI : IsScalarTower k (Subalgebra.center k (IntertwiningMap ρ ρ)) L := .of_algHom φ
  -- The structure map `k' → L` is `φ` by definition.
  haveI := isBaseChangeFactor_of_isAdmissible hG
    (IsScalarTower.toAlgHom k (Subalgebra.center k (IntertwiningMap ρ ρ)) L)
  ρ.baseChangeJointEigenspaceEquivBaseChange_symm_mapOfCompatibleSMul
    (Subalgebra.center k (IntertwiningMap ρ ρ)).val ρ.overEndCenter (fun _ _ ↦ rfl)
    ρ.restrictScalars_overEndCenter x

/-- The inverse of the equivalence of the subrepresentation at `φ` with the scalar extension along
`φ` sends `a ⊗ v` to the projection of `a ⊗ v` onto the subrepresentation. -/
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
  haveI := isBaseChangeFactor_of_isAdmissible hG φ
  (congrArg (baseChangeJointEigenspaceEquivOfIsAdmissible hG φ).symm
    (TensorProduct.mapOfCompatibleSMul_tmul (Subalgebra.center k (IntertwiningMap ρ ρ)) k L L V
      a v).symm).trans
    (baseChangeJointEigenspaceEquivOfIsAdmissible_symm_mapOfCompatibleSMul hG φ (a ⊗ₜ[k] v))

/-- **The summands of the scalar extension are pairwise not isomorphic.** Let `k` be a perfect
field, for instance a finite one, let `G` have a compact open subgroup, and let `φ` and `ψ` be maps
from the centre `k'` of the endomorphism ring of `ρ` to a commutative `k`-algebra `L`. The
subrepresentations of `L ⊗[k] ρ` on which `k'` acts through `φ` and `ψ` are isomorphic only if
`φ = ψ`. As for `Representation.IsIrreducible.isBaseChangeFactor_of_isAdmissible`, `L` need not
split the minimal polynomials of the elements of `k'`. -/
theorem nonempty_equiv_baseChangeJointEigenspace_iff_of_isAdmissible
    (hG : ∃ U : OpenSubgroup G, IsCompact (U : Set G))
    {φ ψ : Subalgebra.center k (IntertwiningMap ρ ρ) →ₐ[k] L} :
    Nonempty ((ρ.baseChangeJointEigenspace (Subalgebra.center k (IntertwiningMap ρ ρ)).val
      φ).toRepresentation.Equiv (ρ.baseChangeJointEigenspace
      (Subalgebra.center k (IntertwiningMap ρ ρ)).val ψ).toRepresentation) ↔ φ = ψ :=
  let _ : Field (Subalgebra.center k (IntertwiningMap ρ ρ)) :=
    hρ.isField_center_intertwiningMap.toField
  have := hρ.nontrivial
  nonempty_equiv_baseChangeJointEigenspace_iff (hφ := isBaseChangeFactor_of_isAdmissible hG φ)
    fun f z ↦ Subalgebra.mem_center_iff.1 z.property f

end Comparison

section Finite

variable [Finite k] {L : Type*} [CommRing L] [Algebra k L]

private theorem val_center_surjective (hG : ∃ U : OpenSubgroup G, IsCompact (U : Set G)) :
    Function.Surjective (Subalgebra.center k (IntertwiningMap ρ ρ)).val := fun f ↦
  ⟨⟨f, center_intertwiningMap_eq_top_of_isAdmissible (ρ := ρ) hG ▸ Algebra.mem_top⟩, rfl⟩

/-- **The scalar extensions of the summands to fields are irreducible.** Let `k` be finite, let `G`
have a compact open subgroup, and let `φ` be a map from the endomorphism field `k'` of `ρ` to a
commutative `k`-algebra `L`. Then the subrepresentation of `L ⊗[k] ρ` on which `k'` acts through `φ`
becomes irreducible after extending scalars to any field `L'` that is an `L`-algebra, for instance a
residue field of `L`. If `L` is a field, the subrepresentation itself is irreducible
(`Representation.IsIrreducible.isIrreducible_baseChangeJointEigenspace_of_isAdmissible`). -/
theorem isIrreducible_baseChange_baseChangeJointEigenspace_of_isAdmissible
    (hG : ∃ U : OpenSubgroup G, IsCompact (U : Set G))
    (φ : Subalgebra.center k (IntertwiningMap ρ ρ) →ₐ[k] L) (L' : Type*) [Field L'] [Algebra L L'] :
    (baseChange L' (ρ.baseChangeJointEigenspace (Subalgebra.center k (IntertwiningMap ρ ρ)).val
      φ).toRepresentation).IsIrreducible :=
  let _ : Field (Subalgebra.center k (IntertwiningMap ρ ρ)) :=
    hρ.isField_center_intertwiningMap.toField
  hρ.isIrreducible_baseChange_baseChangeJointEigenspace (val_center_surjective hG) φ
    (hφ := isBaseChangeFactor_of_isAdmissible hG φ) L'

/-- **The summands of the scalar extension are irreducible.** Let `k` be finite, let `G` have a
compact open subgroup, and let `φ` be an embedding of the endomorphism field `k'` of `ρ` in an
extension field `L` of `k`. Then the subrepresentation of `L ⊗[k] ρ` on which `k'` acts through `φ`
is irreducible. These subrepresentations are the summands of
`Representation.IsIrreducible.isInternal_baseChangeJointEigenspace_of_isAdmissible`, but `L` need
not split the minimal polynomials of the elements of `k'`. They stay irreducible under every field
extension of `L`
(`Representation.IsIrreducible.isIrreducible_baseChange_baseChangeJointEigenspace_of_isAdmissible`).
-/
theorem isIrreducible_baseChangeJointEigenspace_of_isAdmissible {L : Type*} [Field L] [Algebra k L]
    (hG : ∃ U : OpenSubgroup G, IsCompact (U : Set G))
    (φ : Subalgebra.center k (IntertwiningMap ρ ρ) →ₐ[k] L) :
    IsIrreducible (V := (ρ.baseChangeJointEigenspace
        (Subalgebra.center k (IntertwiningMap ρ ρ)).val φ).toSubmodule)
      (ρ.baseChangeJointEigenspace (Subalgebra.center k (IntertwiningMap ρ ρ)).val
        φ).toRepresentation :=
  let _ : Field (Subalgebra.center k (IntertwiningMap ρ ρ)) :=
    hρ.isField_center_intertwiningMap.toField
  have := isBaseChangeFactor_of_isAdmissible hG φ
  hρ.isIrreducible_baseChangeJointEigenspace (val_center_surjective hG) φ

end Finite

end Representation.IsIrreducible
