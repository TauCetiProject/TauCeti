/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RingTheory.AdicCompletion.CompletedTensorProduct
public import TauCeti.RingTheory.Prismatic.Hom

/-!
# The two restriction maps to the completed overlap of maps of prisms

For maps of prisms `f : (A, I) → (B, J)` and `g : (A, I) → (C, K)`, the overlap of `f` and `g` is
the completed tensor product `D` of `B` and `C` over `A` along `(p, I)`
(`Ideal.completedTensorProduct`). The maps `f.cechLeft g : B → D` and `f.cechRight g : C → D` are
the `A`-algebra maps `b ↦ b ⊗ 1` and `c ↦ 1 ⊗ c`. Two sections `b : B` and `c : C` *match* when they
have the same image in `D`. No boundedness is required to define these maps, and `D` is only a ring
here; `TauCeti.RingTheory.Prismatic.Cech.Pushout` makes it a prism.

## Main definitions

* `TauCeti.Prism.Hom.cechLeft`, `TauCeti.Prism.Hom.cechRight`: the two restriction maps.

## Main results

* `TauCeti.Prism.Hom.cechLeft_map_eq_cechRight_map`: the two images of a section over `(A, I)`
  match.

## References

* B. Bhatt and P. Scholze, *Prisms and prismatic cohomology*, Ann. of Math. 196 (2022),
  Corollary 3.12.
-/

public section

open Algebra.TensorProduct
open scoped TensorProduct

namespace TauCeti.Prism

variable {p : ℕ} [Fact p.Prime] {A B C : Type*} [CommRing A] [CommRing B] [CommRing C]
  [DeltaRing p A] [DeltaRing p B] [DeltaRing p C]
  {P : Prism p A} {Q : Prism p B} {R : Prism p C}

namespace Hom

/-- The restriction `b ↦ b ⊗ 1` from the first factor to the completed tensor product. -/
noncomputable def cechLeft (f : Hom P Q) (g : Hom P R) :
    letI := f.toRingHom.toAlgebra
    letI := g.toRingHom.toAlgebra
    B →ₐ[A] P.idealOfDefinition.completedTensorProduct B C := by
  let := f.toRingHom.toAlgebra
  let := g.toRingHom.toAlgebra
  exact (IsScalarTower.toAlgHom A (B ⊗[A] C) _).comp includeLeft

/-- The restriction `c ↦ 1 ⊗ c` from the second factor to the completed tensor product. -/
noncomputable def cechRight (f : Hom P Q) (g : Hom P R) :
    letI := f.toRingHom.toAlgebra
    letI := g.toRingHom.toAlgebra
    C →ₐ[A] P.idealOfDefinition.completedTensorProduct B C := by
  let := f.toRingHom.toAlgebra
  let := g.toRingHom.toAlgebra
  exact (IsScalarTower.toAlgHom A (B ⊗[A] C) _).comp includeRight

/-- `cechLeft` sends `b` to the image of `b ⊗ 1`. -/
@[simp]
theorem cechLeft_apply (f : Hom P Q) (g : Hom P R) (b : B) :
    letI := f.toRingHom.toAlgebra
    letI := g.toRingHom.toAlgebra
    f.cechLeft g b = algebraMap (B ⊗[A] C) (P.idealOfDefinition.completedTensorProduct B C)
      (b ⊗ₜ[A] (1 : C)) := by
  simp only [cechLeft, AlgHom.comp_apply, IsScalarTower.toAlgHom_apply, includeLeft_apply]

/-- `cechRight` sends `c` to the image of `1 ⊗ c`. -/
@[simp]
theorem cechRight_apply (f : Hom P Q) (g : Hom P R) (c : C) :
    letI := f.toRingHom.toAlgebra
    letI := g.toRingHom.toAlgebra
    f.cechRight g c = algebraMap (B ⊗[A] C) (P.idealOfDefinition.completedTensorProduct B C)
      ((1 : B) ⊗ₜ[A] c) := by
  simp only [cechRight, AlgHom.comp_apply, IsScalarTower.toAlgHom_apply, includeRight_apply]

/-- The two images of a section over the source agree on the overlap. -/
theorem cechLeft_map_eq_cechRight_map (f : Hom P Q) (g : Hom P R) (a : A) :
    letI := f.toRingHom.toAlgebra
    letI := g.toRingHom.toAlgebra
    f.cechLeft g (f a) = f.cechRight g (g a) := by
  let := f.toRingHom.toAlgebra
  let := g.toRingHom.toAlgebra
  simpa only [RingHom.algebraMap_toAlgebra, coe_toRingHom] using
    ((f.cechLeft g).commutes a).trans ((f.cechRight g).commutes a).symm

end Hom

end TauCeti.Prism
