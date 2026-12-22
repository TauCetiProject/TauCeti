/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RingTheory.Huber.ModuleTopology.Pair
public import TauCeti.RingTheory.Huber.TensorProduct.Pushout

/-!
# Pushouts of Huber pairs along finite algebras

Let `(A, A⁺) → (C, C⁺)` be a morphism of Huber pairs and `B` a finite `A`-algebra with its natural
topology. The uncompleted tensor product `C ⊗[A] B` is a finite `C`-algebra. Its Huber pair, with
the natural topology over `C` and plus ring the integral closure of the image of `C⁺`, is a
completed pushout of `(C, C⁺)` and `(B, B⁺)` over `(A, A⁺)`: compatible morphisms into every
complete Hausdorff Huber pair factor uniquely through it. Neither completeness of `C ⊗[A] B` nor
adicness of the structure maps is needed: a map out of `C ⊗[A] B` that is linear over `C` is
automatically continuous, and it respects the plus rings because plus rings are integrally closed.

## Main definitions and results

* `TauCeti.Huber.Pair.finiteAlgebra.includeRight`: the morphism `(B, B⁺) → (C ⊗[A] B, (C ⊗[A] B)⁺)`.
* `TauCeti.Huber.Pair.finiteAlgebra.isCompletedPushout`: the completed pushout property of the
  square.

## References

* P. Scholze, *Perfectoid spaces*, Publ. Math. IHÉS 116 (2012), §7, Lemma 7.3(ii).
-/

public section

open TensorProduct

namespace TauCeti.Huber.Pair.finiteAlgebra

universe u v w

section IncludeRight

variable {A : Type u} {B : Type v} {C : Type w} [CommRing A] [CommRing B] [CommRing C]
  [Algebra A B] [Algebra A C] [Module.Finite A B]
  [TopologicalSpace A] [IsTopologicalRing A] [IsHuberRing A]
  [TopologicalSpace B] [IsTopologicalRing B] [IsHuberRing B] [IsModuleTopology A B]
  [TopologicalSpace C] [IsTopologicalRing C] [IsHuberRing C]
  [TopologicalSpace (C ⊗[A] B)] [IsTopologicalRing (C ⊗[A] B)] [IsHuberRing (C ⊗[A] B)]
  [IsModuleTopology C (C ⊗[A] B)]
  {S : Pair A} {T : Pair C}

/-- The morphism `b ↦ 1 ⊗ b` from the Huber pair of a finite `A`-algebra `B` to the Huber pair of
its base change `C ⊗[A] B` along a morphism `(A, A⁺) → (C, C⁺)`. -/
noncomputable def includeRight (f : Hom S T) (hf : f.toRingHom = algebraMap A C) :
    Hom (S.finiteAlgebra B) (T.finiteAlgebra (C ⊗[A] B)) :=
  lift ((algebraHom T (C ⊗[A] B)).comp f)
    (by rw [Hom.toRingHom_comp, algebraHom_toRingHom, hf, ← IsScalarTower.algebraMap_eq])
    Algebra.TensorProduct.includeRight

/-- The underlying map of `includeRight` is `b ↦ 1 ⊗ b`. -/
@[simp]
theorem includeRight_toRingHom (f : Hom S T) (hf : f.toRingHom = algebraMap A C) :
    (includeRight (B := B) f hf).toRingHom =
      (Algebra.TensorProduct.includeRight : B →ₐ[A] C ⊗[A] B).toRingHom :=
  lift_toRingHom _ _ _

/-- The base-change square of the Huber pair of a finite algebra commutes. -/
@[simp]
theorem includeRight_comp_algebraHom (f : Hom S T) (hf : f.toRingHom = algebraMap A C) :
    (includeRight f hf).comp (algebraHom S B) = (algebraHom T (C ⊗[A] B)).comp f :=
  lift_comp_algebraHom _ _ _

end IncludeRight

variable {A B C : Type u} [CommRing A] [CommRing B] [CommRing C]
  [Algebra A B] [Algebra A C] [Module.Finite A B]
  [TopologicalSpace A] [IsTopologicalRing A] [IsHuberRing A]
  [TopologicalSpace B] [IsTopologicalRing B] [IsHuberRing B] [IsModuleTopology A B]
  [TopologicalSpace C] [IsTopologicalRing C] [IsHuberRing C]
  [TopologicalSpace (C ⊗[A] B)] [IsTopologicalRing (C ⊗[A] B)] [IsHuberRing (C ⊗[A] B)]
  [IsModuleTopology C (C ⊗[A] B)]
  {S : Pair A} {T : Pair C}

/-- **Base change of a finite algebra is a completed pushout of Huber pairs.** For a morphism
`f : (A, A⁺) → (C, C⁺)` of Huber pairs and a finite `A`-algebra `B`, compatible morphisms from
`(B, B⁺)` and `(C, C⁺)` into any complete Hausdorff Huber pair factor uniquely through the Huber
pair `(C ⊗[A] B, (C ⊗[A] B)⁺)` of the finite `C`-algebra `C ⊗[A] B`. -/
theorem isCompletedPushout (f : Hom S T) (hf : f.toRingHom = algebraMap A C) :
    IsCompletedPushout (algebraHom S B) f (includeRight f hf) (algebraHom T (C ⊗[A] B)) := by
  refine .of_existsUnique_desc (includeRight_comp_algebraHom f hf)
    fun D _ _ _ _ _ _ _ V a b hab ↦ ?_
  let : Algebra C D := b.toRingHom.toAlgebra
  let : Algebra A D := (b.toRingHom.comp f.toRingHom).toAlgebra
  have hC : algebraMap C D = b.toRingHom := RingHom.algebraMap_toAlgebra _
  have hA : algebraMap A D = b.toRingHom.comp f.toRingHom := RingHom.algebraMap_toAlgebra _
  have : IsScalarTower A C D := .of_algebraMap_eq' (by rw [hA, hC, hf])
  have hab' : a.toRingHom.comp (algebraMap A B) = algebraMap A D := by
    simpa [hA] using congrArg Hom.toRingHom hab
  let a' : B →ₐ[A] D := { a.toRingHom with commutes' := fun r ↦ congrArg (· r) hab' }
  let k : C ⊗[A] B →ₐ[C] D :=
    Algebra.TensorProduct.lift (Algebra.ofId C D) a' fun _ _ ↦ Commute.all _ _
  refine ⟨lift b hC.symm k, ⟨Hom.ext (RingHom.ext fun x ↦ ?_), lift_comp_algebraHom _ _ _⟩,
    fun k' ⟨hk₁, hk₂⟩ ↦ Hom.ext (Algebra.TensorProduct.ringHom_ext ?_ ?_)⟩
  · simp [k, a']
  · ext c
    simpa [k, hC] using congrArg (fun φ : Hom T V ↦ φ.toRingHom c) hk₂
  · ext x
    simpa [k, a'] using congrArg (fun φ : Hom (S.finiteAlgebra B) V ↦ φ.toRingHom x) hk₁

end TauCeti.Huber.Pair.finiteAlgebra
