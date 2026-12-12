/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RepresentationTheory.KLR.GradedFinite
public import TauCeti.RepresentationTheory.KLR.Cyclotomic.Grading
public import TauCeti.RingTheory.Idempotents.Lifting.Grading

/-!
# Lifting degree-zero idempotents from cyclotomic strand algebras

The degree-zero part of the quiver Hecke algebra is finite over the coefficient ring.
Over an Artinian commutative coefficient ring, integral idempotent lifting therefore applies
to the cyclotomic quotient in degree zero.
-/

public section

namespace TauCeti.KLR.CyclotomicQuiverHeckeAlgebra

variable {I k : Type*} [Fintype I] [DecidableEq I] [CommRing k]
  {A : SymmetrizableDatum I} {P : Parameters A k} {Λ : I → ℕ} {n : ℕ}
  [IsArtinianRing k] [Fact P.IsHomogeneous]

/-- **Degree-zero idempotents lift from cyclotomic quotients.** For homogeneous parameters over
an Artinian commutative ring, every idempotent of degree zero of `R^Λₙ` is the image of an
idempotent of degree zero of `Rₙ`. -/
theorem exists_isIdempotentElem_mem_gradedPiece_zero_mkAlgHom_eq
    {x : CyclotomicQuiverHeckeAlgebra P n Λ}
    (hx : x ∈ gradedPiece P n Λ 0) (hxe : IsIdempotentElem x) :
    ∃ a ∈ QuiverHeckeAlgebra.gradedPiece P n 0, IsIdempotentElem a ∧ mkAlgHom a = x := by
  obtain ⟨b, hb, rfl⟩ := mem_gradedPiece_iff.mp hx
  exact SetLike.GradeZero.exists_isIdempotentElem_map_eq _ mkAlgHom.toRingHom hb hxe

end TauCeti.KLR.CyclotomicQuiverHeckeAlgebra
