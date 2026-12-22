/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RingTheory.Huber.ModuleTopology.Pair
public import TauCeti.RingTheory.Huber.TensorProduct.Pushout
import Mathlib.RingTheory.Finiteness.ModuleFinitePresentation
import Mathlib.RingTheory.Flat.EquationalCriterion
import TauCeti.RingTheory.Huber.ModuleTopology.NaturallyComplete

/-!
# Pushouts of Huber pairs along finite algebras

Let `(A, A⁺) → (C, C⁺)` be a morphism of Huber pairs and `B` a finite `A`-algebra with its natural
topology. The uncompleted tensor product `C ⊗[A] B` is a finite `C`-algebra. Its Huber pair, with
the natural topology over `C` and plus ring the integral closure of the image of `C⁺`, is the
pushout of `(C, C⁺)` and `(B, B⁺)` over `(A, A⁺)`. Neither completeness nor adicness of the
structure maps is needed: a map out of `C ⊗[A] B` that is linear over `C` is automatically
continuous, and it respects the plus rings because plus rings are integrally closed.

## Main definitions and results

* `TauCeti.Huber.Pair.finiteAlgebra.includeRight`: the morphism `(B, B⁺) → (C ⊗[A] B, (C ⊗[A] B)⁺)`.
* `TauCeti.Huber.Pair.finiteAlgebra.isCompletedPushout`: the pushout property of the square.
* `TauCeti.Huber.Pair.Hom.IsFiniteEtale.exists_isCompletedPushout`: a finite étale morphism of Huber
  pairs has a pushout along every morphism into a complete Hausdorff Huber pair, and the pushout
  morphism is finite étale.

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

/-- **Base change of a finite algebra is a pushout of Huber pairs.** For a morphism
`f : (A, A⁺) → (C, C⁺)` of Huber pairs and a finite `A`-algebra `B`, the Huber pair of the finite
`C`-algebra `C ⊗[A] B` is the pushout of the Huber pair of `B` along `f`. -/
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

namespace TauCeti.Huber.Pair

universe u

variable {A B C : Type u} [CommRing A] [CommRing B] [CommRing C]
  [TopologicalSpace A] [IsTopologicalRing A] [IsHuberRing A]
  [TopologicalSpace B] [IsTopologicalRing B] [IsHuberRing B]
  [UniformSpace C] [IsUniformAddGroup C] [IsTopologicalRing C] [IsHuberRing C]
  [CompleteSpace C] [T2Space C] {S : Pair A} {T : Pair B} {U : Pair C}

/-- `Hom.IsFiniteEtale.exists_isCompletedPushout` for structure morphisms of given algebras. -/
private theorem Hom.IsFiniteEtale.exists_isCompletedPushout_of_algebra [Algebra A B] [Algebra A C]
    {φ : Hom S T} (hφ : φ.IsFiniteEtale) (hφA : φ.toRingHom = algebraMap A B)
    (ψ : Hom S U) (hψ : ψ.toRingHom = algebraMap A C) :
    ∃ (E : Type u) (_ : CommRing E) (_ : UniformSpace E) (_ : IsUniformAddGroup E)
      (_ : IsTopologicalRing E) (_ : IsHuberRing E) (_ : CompleteSpace E) (_ : T2Space E)
      (V : Pair E) (i : Hom T V) (j : Hom U V), IsCompletedPushout φ ψ i j ∧ j.IsFiniteEtale := by
  have : Module.Finite A B := RingHom.finite_algebraMap.mp (hφA ▸ hφ.finite)
  have : Algebra.Etale A B := RingHom.etale_algebraMap.mp (hφA ▸ hφ.etale)
  have : IsModuleTopology A B := by
    have h := hφ.isModuleTopology
    rwa [hφA, _root_.toAlgebra_algebraMap] at h
  have : Module.FinitePresentation A B := .of_finite_of_finitePresentation A B
  have : Module.Projective A B := Module.Flat.projective_of_finitePresentation
  let : TopologicalSpace (C ⊗[A] B) := moduleTopology C (C ⊗[A] B)
  have : IsModuleTopology C (C ⊗[A] B) := ⟨rfl⟩
  have : IsTopologicalRing (C ⊗[A] B) := IsModuleTopology.isTopologicalRing C _
  have : IsHuberRing (C ⊗[A] B) := IsHuberRing.of_isModuleTopology (A := C)
  let : UniformSpace (C ⊗[A] B) := IsTopologicalAddGroup.rightUniformSpace _
  have : IsUniformAddGroup (C ⊗[A] B) := isUniformAddGroup_of_addCommGroup
  obtain ⟨_, _⟩ := isNaturallyComplete_iff.mp
    (IsNaturallyComplete.of_projective (A := C) (M := C ⊗[A] B))
  obtain rfl : T = S.finiteAlgebra B :=
    Pair.ext (by rw [finiteAlgebra_plus, hφ.plus_eq, hφA])
  obtain rfl : φ = finiteAlgebra.algebraHom S B :=
    Hom.ext (hφA.trans (finiteAlgebra.algebraHom_toRingHom S B).symm)
  exact ⟨C ⊗[A] B, inferInstance, inferInstance, inferInstance, inferInstance, inferInstance,
    inferInstance, inferInstance, U.finiteAlgebra (C ⊗[A] B), finiteAlgebra.includeRight ψ hψ,
    finiteAlgebra.algebraHom U (C ⊗[A] B), finiteAlgebra.isCompletedPushout ψ hψ,
    finiteAlgebra.isFiniteEtale_algebraHom U (C ⊗[A] B)⟩

/-- **Pushouts of finite étale morphisms of Huber pairs.** A finite étale morphism
`φ : (A, A⁺) → (B, B⁺)` has a pushout along every morphism `ψ : (A, A⁺) → (C, C⁺)` into a complete
Hausdorff Huber pair, and the pushout morphism out of `(C, C⁺)` is finite étale. The pushout ring is
`C ⊗[A] B`, which is complete and Hausdorff for its natural topology over `C`. -/
theorem Hom.IsFiniteEtale.exists_isCompletedPushout {φ : Hom S T} (hφ : φ.IsFiniteEtale)
    (ψ : Hom S U) :
    ∃ (E : Type u) (_ : CommRing E) (_ : UniformSpace E) (_ : IsUniformAddGroup E)
      (_ : IsTopologicalRing E) (_ : IsHuberRing E) (_ : CompleteSpace E) (_ : T2Space E)
      (V : Pair E) (i : Hom T V) (j : Hom U V), IsCompletedPushout φ ψ i j ∧ j.IsFiniteEtale :=
  let : Algebra A B := φ.toRingHom.toAlgebra
  let : Algebra A C := ψ.toRingHom.toAlgebra
  hφ.exists_isCompletedPushout_of_algebra (RingHom.algebraMap_toAlgebra _).symm ψ
    (RingHom.algebraMap_toAlgebra _).symm

end TauCeti.Huber.Pair
