/-
Copyright (c) 2026 Han Jiadong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Han Jiadong
-/
module

public import TauCeti.RingTheory.Huber.OpenMapping
public import TauCeti.RingTheory.Huber.QuotientMapping

/-!
# Strongly Zariski closed morphisms and the open mapping theorem

If `A` is a complete Tate ring and `B` is a `T₀` Baire space, the open mapping theorem shows that
a strongly Zariski closed morphism of Huber pairs `(A, A⁺) → (B, B⁺)` is a quotient mapping:
`IsStronglyZariskiClosed.isQuotientMapping`.

## References

* P. Scholze, *Étale cohomology of diamonds*, arXiv:1709.07343, Definition 5.7.
-/

public section

namespace TauCeti.Huber.Pair.Hom

section Tate

variable {A B : Type*} [CommRing A] [UniformSpace A] [IsUniformAddGroup A] [IsTopologicalRing A]
  [IsTateRing A] [CompleteSpace A]
  [CommRing B] [TopologicalSpace B] [IsTopologicalRing B] [IsHuberRing B] [T0Space B]
  [BaireSpace B] {S : Pair A} {T : Pair B}

/-- A strongly Zariski closed morphism from a complete Tate pair to a pair on a `T₀` Baire
ring is a quotient mapping: its ring map is open. -/
theorem IsStronglyZariskiClosed.isQuotientMapping {f : Hom S T}
    (hf : IsStronglyZariskiClosed f) : IsQuotientMapping f := by
  algebraize [f.toRingHom]
  exact (isQuotientMapping_iff f).mpr ⟨hf, (Algebra.linearMap A B).isOpenMap_of_isTateRing
    hf.surjective f.continuous_toRingHom.continuousAt⟩

/-- On a complete Tate pair with a `T₀` Baire target, the strongly Zariski closed
morphisms are the quotient mappings. -/
theorem isStronglyZariskiClosed_iff_isQuotientMapping (f : Hom S T) :
    IsStronglyZariskiClosed f ↔ IsQuotientMapping f :=
  ⟨fun hf ↦ hf.isQuotientMapping, fun hf ↦ hf.isStronglyZariskiClosed⟩

end Tate

end TauCeti.Huber.Pair.Hom
