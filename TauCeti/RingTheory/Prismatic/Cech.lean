/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RingTheory.Flat.Amitsur.Completion
public import TauCeti.RingTheory.Prismatic.Hom

/-!
# Čech restriction maps on prisms

For a bounded prism `(A, I)`, the two structure rings are `A` and `A/I`. On the overlap
of two maps to `B` and `C` the matching equations are taken in the `(p,I)`-adic
completion of `B ⊗[A] C` and its quotient by the extension of `I`, respectively.

## References

* B. Bhatt and P. Scholze, *Prisms and prismatic cohomology*, Corollary 3.12.
-/

public section

open Algebra.TensorProduct
open scoped TensorProduct

namespace TauCeti.Prism

variable {p : ℕ} [Fact p.Prime] {A B C : Type*} [CommRing A] [CommRing B] [CommRing C]
  [DeltaRing p A] [DeltaRing p B] [DeltaRing p C]
  {P : Prism p A} {Q : Prism p B} {R : Prism p C}

/-- The ideal of definition `(p,I)` on the prism `(A,I)`. -/
abbrev idealOfDefinition (P : Prism p A) : Ideal A :=
  Ideal.span {(p : A)} ⊔ P.ideal

namespace Hom

/-- The morphism of Hodge–Tate structure rings induced by a map of prisms. -/
@[expose] def quotientMap (f : Hom P Q) : (A ⧸ P.ideal) →+* (B ⧸ Q.ideal) :=
  Ideal.quotientMap _ f.toRingHom (Ideal.map_le_iff_le_comap.mp f.map_ideal_le)

@[simp]
theorem quotientMap_mk (f : Hom P Q) (a : A) :
    f.quotientMap (Ideal.Quotient.mk P.ideal a) = Ideal.Quotient.mk Q.ideal (f a) :=
  rfl

/-- The map from `B/IB` to `D/ID` associated to an `A`-algebra map from `B` to `D`. -/
@[expose] def quotientTo (f : Hom P Q) {D : Type*} [CommRing D] [Algebra A D] :
    letI := f.toRingHom.toAlgebra
    (B →ₐ[A] D) → (B ⧸ Q.ideal) →+* (D ⧸ P.ideal.map (algebraMap A D)) := by
  let := f.toRingHom.toAlgebra
  intro φ
  refine Ideal.quotientMap _ φ.toRingHom (Ideal.map_le_iff_le_comap.mp ?_)
  rw [← f.map_ideal_eq, Ideal.map_map]
  exact le_of_eq (congrArg (fun g ↦ P.ideal.map g) (RingHom.ext φ.commutes))

/-- First restriction to the completed tensor product. -/
@[expose] noncomputable def cechLeft (f : Hom P Q) (g : Hom P R) :
    letI := f.toRingHom.toAlgebra
    letI := g.toRingHom.toAlgebra
    B →ₐ[A] adicCompletion P.idealOfDefinition B C := by
  let := f.toRingHom.toAlgebra
  let := g.toRingHom.toAlgebra
  exact (IsScalarTower.toAlgHom A (B ⊗[A] C) _).comp includeLeft

/-- Second restriction to the completed tensor product. -/
@[expose] noncomputable def cechRight (f : Hom P Q) (g : Hom P R) :
    letI := f.toRingHom.toAlgebra
    letI := g.toRingHom.toAlgebra
    C →ₐ[A] adicCompletion P.idealOfDefinition B C := by
  let := f.toRingHom.toAlgebra
  let := g.toRingHom.toAlgebra
  exact (IsScalarTower.toAlgHom A (B ⊗[A] C) _).comp includeRight

end Hom

end TauCeti.Prism
