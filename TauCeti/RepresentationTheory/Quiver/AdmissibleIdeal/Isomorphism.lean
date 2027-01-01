/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RepresentationTheory.Quiver.AdmissibleIdeal.Basic
import Mathlib.Algebra.Ring.Action.ConjAct
import TauCeti.RepresentationTheory.Quiver.AdmissibleIdeal.Radical.Basic
import TauCeti.RepresentationTheory.Quiver.AdmissibleIdeal.Vertex
import TauCeti.RingTheory.Idempotents.Conjugate
import TauCeti.RingTheory.Idempotents.Primitive.Decomposition
import TauCeti.RingTheory.Idempotents.Primitive.Lifting
import TauCeti.RingTheory.Jacobson.Quotient
import TauCeti.RingTheory.KrullSchmidt.Uniqueness

/-!
# Isomorphisms of bound quiver algebras and their vertices

Let `I` and `I'` be admissible ideals of the path algebras `kQ` and `k'R` over fields. A ring
isomorphism `kQ ⧸ I ≃ k'R ⧸ I'` need not send vertex idempotents to vertex idempotents, but it
does so after composition with an inner automorphism
(`TauCeti.IsAdmissibleIdeal.exists_equiv_ringEquiv_vertexIdempotent`). Indeed the Krull–Schmidt
theorem matches the two decompositions of the regular module into vertex projectives, and
complete families of orthogonal idempotents with isomorphic left ideals are conjugate.

There is an arrow `i ⟶ j` exactly when `eⱼ J eᵢ` is not contained in `J ^ 2`, where `J` is the
Jacobson radical. Hence the resulting bijection of the vertices preserves the existence of
arrows, even for an isomorphism of rings that is not linear over the base field.

## References

* I. Assem, D. Simson, A. Skowroński, *Elements of the Representation Theory of Associative
  Algebras I*, Chapter II, §3, for the independence of the ordinary quiver of the choice of
  idempotents.
-/

public section

namespace TauCeti.IsAdmissibleIdeal

open PathAlgebra

universe u u' v v' w w'

variable {k : Type w} [Field k] {Q : Type u} [Quiver.{v} Q] [Finite Q]
  {I : Ideal (pathAlgebra k Q)} [I.IsTwoSided]

/-- There is an arrow from `i` to `j` exactly when `eⱼ J eᵢ` is not contained in the square of the
Jacobson radical `J`. -/
theorem nonempty_hom_iff_exists_mul_mul_notMem (hI : IsAdmissibleIdeal I) (i j : Q) :
    Nonempty (i ⟶ j) ↔ ∃ x ∈ Ring.jacobson (pathAlgebra k Q ⧸ I),
      Ideal.Quotient.mk I (vertexIdempotent k j) * x * Ideal.Quotient.mk I (vertexIdempotent k i) ∉
        Ring.jacobson (pathAlgebra k Q ⧸ I) ^ 2 := by
  classical
  constructor
  · rintro ⟨a⟩
    refine ⟨Ideal.Quotient.mk I (ofArrow a),
      (hI.mk_mem_jacobson_iff _).mpr (ofArrow_mem_arrowIdeal a), ?_⟩
    rw [← map_mul, ← map_mul, vertexIdempotent_mul_ofArrow_self, ofArrow_mul_vertexIdempotent_self,
      hI.mk_mem_jacobson_sq_iff, ofArrow_eq_ofPath, ofPath_mem_arrowIdeal_pow_iff]
    simp
  · rintro ⟨y, hy, hyn⟩
    obtain ⟨x, rfl⟩ := Ideal.Quotient.mk_surjective y
    rw [hI.mk_mem_jacobson_iff, mem_arrowIdeal_iff] at hy
    by_contra h
    apply hyn
    rw [← map_mul, ← map_mul, hI.mk_mem_jacobson_sq_iff, mem_arrowIdeal_pow, mem_pathSpan_iff]
    rintro ⟨a, b, p⟩ hp
    rw [pathAlgebraBasis_repr_mul_vertexIdempotent,
      pathAlgebraBasis_repr_vertexIdempotent_mul] at hp
    simp only [ne_eq, ite_eq_right_iff, not_forall] at hp
    obtain ⟨rfl, rfl, hp⟩ := hp
    -- A path of length one from `i` to `j` would be an arrow.
    cases p with
    | nil => simpa using hy _ hp
    | cons p a =>
      cases p with
      | nil => exact (h ⟨a⟩).elim
      | cons p b => simp

variable {k' : Type w'} [Field k'] {R : Type u'} [Quiver.{v'} R] [Finite R]
  {I' : Ideal (pathAlgebra k' R)} [I'.IsTwoSided]

/-- A ring isomorphism of bound quiver algebras that matches the vertex idempotents along a map of
vertices preserves and reflects the existence of arrows. -/
theorem nonempty_hom_iff_of_ringEquiv (hI : IsAdmissibleIdeal I) (hI' : IsAdmissibleIdeal I')
    (ψ : (pathAlgebra k Q ⧸ I) ≃+* (pathAlgebra k' R ⧸ I')) {σ : Q → R}
    (hψ : ∀ i, ψ (Ideal.Quotient.mk I (vertexIdempotent k i)) =
      Ideal.Quotient.mk I' (vertexIdempotent k' (σ i))) (i j : Q) :
    Nonempty (i ⟶ j) ↔ Nonempty (σ i ⟶ σ j) := by
  rw [hI.nonempty_hom_iff_exists_mul_mul_notMem, hI'.nonempty_hom_iff_exists_mul_mul_notMem,
    ψ.surjective.exists]
  simp only [← hψ, ← map_mul, ψ.apply_mem_jacobson_pow_iff, ψ.apply_mem_jacobson_iff]

/-- **Isomorphic bound quiver algebras have matching vertices.** Given a ring isomorphism between
two bound quiver algebras, some bijection of the vertices is realized by a ring isomorphism that
sends each vertex idempotent to the vertex idempotent of the corresponding vertex. -/
theorem exists_equiv_ringEquiv_vertexIdempotent (hI : IsAdmissibleIdeal I)
    (hI' : IsAdmissibleIdeal I') (φ : (pathAlgebra k Q ⧸ I) ≃+* (pathAlgebra k' R ⧸ I')) :
    ∃ (σ : Q ≃ R) (ψ : (pathAlgebra k Q ⧸ I) ≃+* (pathAlgebra k' R ⧸ I')),
      ∀ i, ψ (Ideal.Quotient.mk I (vertexIdempotent k i)) =
        Ideal.Quotient.mk I' (vertexIdempotent k' (σ i)) := by
  classical
  let := Fintype.ofFinite Q
  let := Fintype.ofFinite R
  have he := (completeOrthogonalIdempotents_vertexIdempotent k Q).map (Ideal.Quotient.mk I)
  have hf := he.map φ.toRingHom
  have he' := (completeOrthogonalIdempotents_vertexIdempotent k' R).map (Ideal.Quotient.mk I')
  have hind (i : Q) : IsIndecomposableModule (pathAlgebra k' R ⧸ I')
      (Ideal.span {φ (Ideal.Quotient.mk I (vertexIdempotent k i))}) := by
    have : IsLocalRing (Module.End (pathAlgebra k Q ⧸ I) (Ideal.span
        {(Ideal.Quotient.mk I ∘ fun v ↦ vertexIdempotent k v) i})) :=
      hI.isLocalRing_end_span_vertexIdempotent i
    refine IsPrimitiveIdempotent.isIndecomposableModule
      ((isPrimitiveIdempotent_map_iff_of_ker_le_jacobson_of_surjOn (f := φ.toRingHom) ?_ ?_
        (he.idem i)).mpr ((isPrimitiveIdempotent_iff_isIndecomposableModule (he.idem i)).mpr
          isIndecomposableModule_of_isLocalRing_end))
    · rw [(RingHom.injective_iff_ker_eq_bot φ.toRingHom).mp φ.injective]
      exact bot_le
    · exact fun t ht ↦ ⟨φ.symm t, ht.map φ.symm, φ.apply_symm_apply t⟩
  obtain ⟨τ, hτ⟩ := exists_equiv_linearEquiv_of_isLocalRing_end
    he'.isInternal_span_singleton.submodule_iSupIndep
    he'.isInternal_span_singleton.submodule_iSup_eq_top
    hI'.isLocalRing_end_span_vertexIdempotent
    hf.isInternal_span_singleton.submodule_iSupIndep
    hf.isInternal_span_singleton.submodule_iSup_eq_top hind
  obtain ⟨u, hu⟩ := ((CompleteOrthogonalIdempotents.equiv τ).mpr hf)
    |>.exists_units_mul_mul_eq_of_linearEquiv he' fun j ↦ (hτ j).some.symm
  refine ⟨τ.symm, φ.trans (MulSemiringAction.toRingEquiv _ _ (ConjAct.toConjAct u⁻¹)), fun i ↦ ?_⟩
  have := hu (τ.symm i)
  simp only [Function.comp_apply, Equiv.apply_symm_apply] at this
  simpa [ConjAct.units_smul_def] using this

end TauCeti.IsAdmissibleIdeal
