/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RepresentationTheory.BaseChange.EmbeddingEigenspace
public import TauCeti.RepresentationTheory.Intertwining.Center
public import TauCeti.RepresentationTheory.Smooth.Admissible.IntertwiningMap
public import TauCeti.RepresentationTheory.Smooth.BaseChange
import TauCeti.RepresentationTheory.BaseChange.AbsoluteSimplicity

/-!
# Scalar extension of irreducible admissible representations

Let `G` be a topological group. Scalar extension along a flat map of coefficient rings preserves
admissibility (`Representation.isAdmissible_baseChange`), because it commutes with the invariants of
a compact open subgroup.

Now let `G` have a compact open subgroup, let `k` be a finite field, and let `ρ` be an irreducible
admissible representation of `G` over `k`. Its endomorphism ring `k'` is a finite extension field of
`k` (`Representation.IsIrreducible.isField_intertwiningMap_self_of_isAdmissible`). This file
describes the scalar extensions of `ρ` in terms of `k'`.

* Over `k'` the representation `ρ` is absolutely irreducible: `L ⊗[k'] ρ` is irreducible for every
  extension `L` of `k'`.
* If `L` is an extension of `k` in which the minimal polynomials of the elements of `k'` split, for
  instance an algebraic closure of `k`, then `L ⊗[k] ρ` is the direct sum, over the embeddings
  `φ : k' → L`, of the subrepresentations on which `k'` acts through `φ`. These summands
  are absolutely irreducible, admissible, and pairwise not isomorphic, and the summand at `φ` is
  the scalar extension of `ρ` along `φ`.

The summands are the embedding eigenspaces `Representation.embeddingEigenspace` for the identity
map of `k'`.

## Main results

* `Representation.isAdmissible_baseChange`: flat scalar extension preserves admissibility.
* `Representation.isAdmissible_embeddingEigenspace`: the embedding eigenspaces of a flat scalar
  extension are admissible.
* `Representation.IsIrreducible.isIrreducible_baseChange_overEnd_of_isAdmissible`: `ρ` is absolutely
  irreducible over its endomorphism field.
* `Representation.IsIrreducible.isInternal_embeddingEigenspace_of_isAdmissible`: the decomposition
  of `L ⊗[k] ρ`.
* `Representation.IsIrreducible.isIrreducible_baseChange_embeddingEigenspace_of_isAdmissible`: the
  summands are absolutely irreducible.
* `Representation.IsIrreducible.nonempty_equiv_embeddingEigenspace_iff_of_isAdmissible`: the
  summands are pairwise not isomorphic.
* `Representation.IsIrreducible.nonempty_embeddingEigenspace_equiv_baseChange_of_isAdmissible`: the
  summand at `φ` is the scalar extension of `ρ` along `φ`.

## References

* P. Colmez, G. Dospinescu and W. Nizioł, *Factorisation de la cohomologie étale p-adique de la
  tour de Drinfeld*, Forum of Mathematics, Pi 11 (2023), e16, Lemme 1.7, p. 12.
-/

public section

open scoped TensorProduct

namespace Representation

section Admissible

variable {A B G V : Type*} [CommRing A] [CommRing B] [Algebra A B] [Module.Flat A B] [Group G]
  [TopologicalSpace G] [SeparatelyContinuousMul G] [AddCommGroup V] [Module A V]
  {ρ : Representation A G V}

/-- **Flat scalar extension preserves admissibility.** -/
instance isAdmissible_baseChange [IsAdmissible ρ] : IsAdmissible (baseChange B ρ) where
  finite_invariants U hU := by
    rw [← baseChange_comp]
    have := IsAdmissible.finite_invariants (ρ := ρ) U hU
    exact Module.Finite.of_surjective _
      (invariantsBaseChangeMap_comp_subtype_surjective_of_isCompact (B := B) (ρ := ρ) hU)

/-- The embedding eigenspaces of a flat scalar extension of an admissible representation are
admissible, over a noetherian ring. -/
instance isAdmissible_embeddingEigenspace [IsNoetherianRing B] [IsAdmissible ρ] {E : Type*}
    [Semiring E] [Algebra A E] (α : E →ₐ[A] IntertwiningMap ρ ρ) (φ : E →ₐ[A] B) :
    IsAdmissible (V := (embeddingEigenspace α φ).toSubmodule)
      (embeddingEigenspace α φ).toRepresentation :=
  Subrepresentation.isAdmissible_toRepresentation _

end Admissible

namespace IsIrreducible

variable {k G V : Type*} [Field k] [Finite k] [Group G] [TopologicalSpace G]
  [SeparatelyContinuousMul G] [AddCommGroup V] [Module k V] {ρ : Representation k G V}
  [ρ.IsIrreducible] [IsAdmissible ρ]

/-- **An irreducible admissible representation over a finite field is absolutely irreducible over
its endomorphism field.** -/
theorem isIrreducible_baseChange_overEnd_of_isAdmissible
    (hG : ∃ U : OpenSubgroup G, IsCompact (U : Set G)) :
    letI : Field (IntertwiningMap ρ ρ) := (isField_intertwiningMap_self_of_isAdmissible hG).toField
    ∀ (L : Type*) [Field L] [Algebra (IntertwiningMap ρ ρ) L],
      (baseChange L ρ.overEnd).IsIrreducible := by
  let _ : Field (IntertwiningMap ρ ρ) := (isField_intertwiningMap_self_of_isAdmissible hG).toField
  intro L _ _
  refine isIrreducible_baseChange_of_restrictScalars (k := k) ?_ ?_ L
  · rw [restrictScalars_overEnd]; infer_instance
  · rw [restrictScalars_overEnd]; exact fun f ↦ ⟨f, fun _ ↦ rfl⟩

variable {L : Type*} [Field L] [Algebra k L]

/-- An extension of `k` in which the minimal polynomials of the endomorphisms of `ρ` split makes
the endomorphism field totally split. -/
private theorem isFiniteSplit_tensorProduct_intertwiningMap
    (hG : ∃ U : OpenSubgroup G, IsCompact (U : Set G))
    (hL : ∀ f : IntertwiningMap ρ ρ, ((minpoly k f).map (algebraMap k L)).Splits) :
    letI : Field (IntertwiningMap ρ ρ) := (isField_intertwiningMap_self_of_isAdmissible hG).toField
    Algebra.IsFiniteSplit L (L ⊗[k] IntertwiningMap ρ ρ) := by
  let _ : Field (IntertwiningMap ρ ρ) := (isField_intertwiningMap_self_of_isAdmissible hG).toField
  have := finiteDimensional_intertwiningMap_of_isAdmissible (ρ := ρ) (σ := ρ) hG
  exact TauCeti.Algebra.IsFiniteSplit.isFiniteSplit_tensorProduct_of_splits k _ L hL

/-- **The scalar extension of an irreducible admissible representation over a finite field.** Let
`k'` be the endomorphism field of `ρ`, and let `L` be an extension of `k` in which the minimal
polynomials of the elements of `k'` split, for instance an algebraically closed one. Then
`L ⊗[k] ρ` is the internal direct sum, over the embeddings `φ : k' → L`, of the subrepresentations
on which `k'` acts through `φ`. -/
theorem isInternal_embeddingEigenspace_of_isAdmissible
    (hG : ∃ U : OpenSubgroup G, IsCompact (U : Set G))
    (hL : ∀ f : IntertwiningMap ρ ρ, ((minpoly k f).map (algebraMap k L)).Splits)
    [DecidableEq (IntertwiningMap ρ ρ →ₐ[k] L)] :
    DirectSum.IsInternal fun φ : IntertwiningMap ρ ρ →ₐ[k] L ↦
      (embeddingEigenspace (AlgHom.id k (IntertwiningMap ρ ρ)) φ).toSubmodule :=
  let _ : Field (IntertwiningMap ρ ρ) := (isField_intertwiningMap_self_of_isAdmissible hG).toField
  have := isFiniteSplit_tensorProduct_intertwiningMap hG hL
  isInternal_embeddingEigenspace _

/-- **The summands of the scalar extension are absolutely irreducible.** In the decomposition
`Representation.IsIrreducible.isInternal_embeddingEigenspace_of_isAdmissible` of `L ⊗[k] ρ`, every
scalar extension of the summand at `φ` is irreducible; the case `L' = L` says that the summand
itself is irreducible. -/
theorem isIrreducible_baseChange_embeddingEigenspace_of_isAdmissible
    (hG : ∃ U : OpenSubgroup G, IsCompact (U : Set G))
    (hL : ∀ f : IntertwiningMap ρ ρ, ((minpoly k f).map (algebraMap k L)).Splits)
    (φ : IntertwiningMap ρ ρ →ₐ[k] L) (L' : Type*) [Field L'] [Algebra L L'] :
    (baseChange L' (embeddingEigenspace (AlgHom.id k (IntertwiningMap ρ ρ))
      φ).toRepresentation).IsIrreducible :=
  let _ : Field (IntertwiningMap ρ ρ) := (isField_intertwiningMap_self_of_isAdmissible hG).toField
  have := isFiniteSplit_tensorProduct_intertwiningMap hG hL
  isIrreducible_baseChange_embeddingEigenspace ‹_› Function.surjective_id φ L'

/-- **The summands of the scalar extension are pairwise not isomorphic.** -/
theorem nonempty_equiv_embeddingEigenspace_iff_of_isAdmissible
    (hG : ∃ U : OpenSubgroup G, IsCompact (U : Set G))
    (hL : ∀ f : IntertwiningMap ρ ρ, ((minpoly k f).map (algebraMap k L)).Splits)
    {φ ψ : IntertwiningMap ρ ρ →ₐ[k] L} :
    Nonempty ((embeddingEigenspace (AlgHom.id k (IntertwiningMap ρ ρ)) φ).toRepresentation.Equiv
      (embeddingEigenspace (AlgHom.id k (IntertwiningMap ρ ρ)) ψ).toRepresentation) ↔ φ = ψ :=
  let _ : Field (IntertwiningMap ρ ρ) := (isField_intertwiningMap_self_of_isAdmissible hG).toField
  have := isFiniteSplit_tensorProduct_intertwiningMap hG hL
  nonempty_equiv_embeddingEigenspace_iff ‹_› Function.surjective_id

/-- **The summand at `φ` is the scalar extension along `φ`.** The summand of `L ⊗[k] ρ` at
an embedding `φ : k' → L` of the endomorphism field `k'` is `L ⊗[k'] ρ`, for `L` an extension of
`k'` through `φ`. -/
theorem nonempty_embeddingEigenspace_equiv_baseChange_of_isAdmissible
    (hG : ∃ U : OpenSubgroup G, IsCompact (U : Set G))
    (hL : ∀ f : IntertwiningMap ρ ρ, ((minpoly k f).map (algebraMap k L)).Splits)
    (φ : IntertwiningMap ρ ρ →ₐ[k] L) :
    letI : Field (IntertwiningMap ρ ρ) := (isField_intertwiningMap_self_of_isAdmissible hG).toField
    letI : Algebra (IntertwiningMap ρ ρ) L := φ.toRingHom.toAlgebra
    Nonempty ((embeddingEigenspace (AlgHom.id k (IntertwiningMap ρ ρ)) φ).toRepresentation.Equiv
      (baseChange L ρ.overEnd)) :=
  let _ : Field (IntertwiningMap ρ ρ) := (isField_intertwiningMap_self_of_isAdmissible hG).toField
  let _ : Algebra (IntertwiningMap ρ ρ) L := φ.toRingHom.toAlgebra
  have := isFiniteSplit_tensorProduct_intertwiningMap hG hL
  have : IsScalarTower k (IntertwiningMap ρ ρ) L := IsScalarTower.of_algHom φ
  ⟨embeddingEigenspaceEquivBaseChange _ ρ.overEnd (fun _ _ ↦ rfl) restrictScalars_overEnd⟩

end IsIrreducible

end Representation
