/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RingTheory.AdicCompletion.TensorProduct.Defs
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
theorem cechLeft_apply (f : Hom P Q) (g : Hom P R) (b : B) :
    letI := f.toRingHom.toAlgebra
    letI := g.toRingHom.toAlgebra
    f.cechLeft g b = algebraMap (B ⊗[A] C) (adicCompletion P.idealOfDefinition B C)
      (b ⊗ₜ[A] (1 : C)) := by
  simp only [cechLeft, AlgHom.comp_apply, IsScalarTower.toAlgHom_apply, includeLeft_apply]

@[simp]
theorem cechRight_apply (f : Hom P Q) (g : Hom P R) (c : C) :
    letI := f.toRingHom.toAlgebra
    letI := g.toRingHom.toAlgebra
    f.cechRight g c = algebraMap (B ⊗[A] C) (adicCompletion P.idealOfDefinition B C)
      ((1 : B) ⊗ₜ[A] c) := by
  simp only [cechRight, AlgHom.comp_apply, IsScalarTower.toAlgHom_apply, includeRight_apply]

end Hom

end TauCeti.Prism
