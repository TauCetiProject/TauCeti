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

A morphism of prisms induces `quotientTo` for each algebra map out of its target.
For two morphisms to rings `B` and `C`, the maps `cechLeft` and `cechRight` restrict
sections to the `(p,I)`-adic completion of `B ⊗[A] C`. These maps define the matching
conditions for degree-zero descent. No boundedness is required to define them.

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

namespace Hom

/-- The map from `B/IB` to `D/ID` associated to an `A`-algebra map from `B` to `D`. -/
def quotientTo (f : Hom P Q) {D : Type*} [CommRing D] [Algebra A D] :
    letI := f.toRingHom.toAlgebra
    (B →ₐ[A] D) → (B ⧸ Q.ideal) →+* (D ⧸ P.ideal.map (algebraMap A D)) := by
  let := f.toRingHom.toAlgebra
  intro φ
  refine Ideal.quotientMap _ φ.toRingHom (Ideal.map_le_iff_le_comap.mp ?_)
  rw [← f.map_ideal_eq, Ideal.map_map]
  exact le_of_eq (congrArg (fun g ↦ P.ideal.map g) (RingHom.ext φ.commutes))

/-- First restriction to the completed tensor product. -/
noncomputable def cechLeft (f : Hom P Q) (g : Hom P R) :
    letI := f.toRingHom.toAlgebra
    letI := g.toRingHom.toAlgebra
    B →ₐ[A] adicCompletion P.idealOfDefinition B C := by
  let := f.toRingHom.toAlgebra
  let := g.toRingHom.toAlgebra
  exact (IsScalarTower.toAlgHom A (B ⊗[A] C) _).comp includeLeft

/-- Second restriction to the completed tensor product. -/
noncomputable def cechRight (f : Hom P Q) (g : Hom P R) :
    letI := f.toRingHom.toAlgebra
    letI := g.toRingHom.toAlgebra
    C →ₐ[A] adicCompletion P.idealOfDefinition B C := by
  let := f.toRingHom.toAlgebra
  let := g.toRingHom.toAlgebra
  exact (IsScalarTower.toAlgHom A (B ⊗[A] C) _).comp includeRight

@[simp]
theorem quotientTo_mk (f : Hom P Q) {D : Type*} [CommRing D] [Algebra A D] :
    letI := f.toRingHom.toAlgebra
    ∀ (φ : B →ₐ[A] D) (b : B),
      f.quotientTo φ (Ideal.Quotient.mk Q.ideal b) = Ideal.Quotient.mk _ (φ b) := by
  intro φ b
  rfl

@[simp]
theorem cechLeft_apply (f : Hom P Q) (g : Hom P R) (b : B) :
    letI := f.toRingHom.toAlgebra
    letI := g.toRingHom.toAlgebra
    f.cechLeft g b = algebraMap (B ⊗[A] C) (adicCompletion P.idealOfDefinition B C)
      (b ⊗ₜ[A] (1 : C)) := by
  rfl

@[simp]
theorem cechRight_apply (f : Hom P Q) (g : Hom P R) (c : C) :
    letI := f.toRingHom.toAlgebra
    letI := g.toRingHom.toAlgebra
    f.cechRight g c = algebraMap (B ⊗[A] C) (adicCompletion P.idealOfDefinition B C)
      ((1 : B) ⊗ₜ[A] c) := by
  rfl

end Hom

end TauCeti.Prism
