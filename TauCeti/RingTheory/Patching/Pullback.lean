/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.RingTheory.TensorProduct.Maps
public import TauCeti.Algebra.Category.Ring.Pullback
public import TauCeti.Algebra.Category.Ring.Pullback.Flat
public import TauCeti.RingTheory.Patching.ExactSquare
import TauCeti.RingTheory.TensorProduct.Maps

/-!
# Flat base change of affine pinching squares

A ring square is a pullback iff its diagonal is injective and its difference sequence
is exact in the middle. Along a surjection this gives an exact square. After tensoring, exactness
in the middle still gives existence of lifts of compatible pairs. Injectivity of the
patching diagonal is precisely the remaining condition for the new square to be a
pullback. Flat base change preserves any ring pullback, as needed for
pinching along a closed immersion (Ferrand, *Conducteur, descente et pincement*,
§4.4). The other leg need not be finite.
-/

public section

open CategoryTheory TensorProduct TauCeti

universe u

variable {R B D C : Type u} [CommRing R] [CommRing B] [CommRing D] [CommRing C]
variable [Algebra R B] [Algebra R D] [Algebra B C] [Algebra D C]

/-- A pullback along a surjection has a short exact patching sequence. -/
theorem CategoryTheory.IsPullback.exactSquare_of_surjective
    (h : IsPullback (CommRingCat.ofHom (algebraMap R B)) (CommRingCat.ofHom (algebraMap R D))
      (CommRingCat.ofHom (algebraMap B C)) (CommRingCat.ofHom (algebraMap D C)))
    (hp : Function.Surjective (algebraMap B C)) : ExactSquare R B D C := by
  obtain ⟨hi, he⟩ := TauCeti.isPullback_ofHom_iff_injective_and_exact.mp h
  refine ⟨hi, he, ?_⟩
  intro c
  obtain ⟨b, rfl⟩ := hp c
  exact ⟨(b, 0), by simp⟩

variable [Algebra R C] [IsScalarTower R B C] [IsScalarTower R D C]

/-- If the patching sequence tensored with `S` is exact in the middle, the base-changed
square is a pullback in `CommRingCat` if and only if the diagonal map
`S → (B ⊗[R] S) × (D ⊗[R] S)` is injective. -/
theorem TauCeti.isPullback_rTensor_iff_of_exact
    (S : Type u) [CommRing S] [Algebra R S]
    (hex : Function.Exact (patchingDiagonal R B D S) (patchingDifference R B D C S)) :
    IsPullback
      (CommRingCat.ofHom (Algebra.TensorProduct.includeRight : S →ₐ[R] B ⊗[R] S).toRingHom)
      (CommRingCat.ofHom (Algebra.TensorProduct.includeRight : S →ₐ[R] D ⊗[R] S).toRingHom)
      (CommRingCat.ofHom (Algebra.TensorProduct.map (IsScalarTower.toAlgHom R B C)
        (AlgHom.id R S)).toRingHom)
      (CommRingCat.ofHom (Algebra.TensorProduct.map (IsScalarTower.toAlgHom R D C)
        (AlgHom.id R S)).toRingHom) ↔
      Function.Injective (patchingDiagonal R B D S) := by
  rw [TauCeti.isPullback_ofHom_iff_injective_and_exact]
  rw [funext (patchingDiagonal_apply (R := R) (R₁ := B) (R₂ := D) (M := S))] at hex ⊢
  simp only [AlgHom.toRingHom_eq_coe, AlgHom.coe_toRingHom,
    Algebra.TensorProduct.includeRight_apply, ← AlgHom.rTensor_toLinearMap_apply]
  refine and_iff_left ?_
  intro x
  simpa only [patchingDifference_apply] using hex x

/-- Scalar extension preserves the pullback exactly when the two base-changed
structure maps are jointly injective. -/
theorem TauCeti.ExactSquare.isPullback_rTensor_iff (h : ExactSquare R B D C)
    (S : Type u) [CommRing S] [Algebra R S] :
    IsPullback
      (CommRingCat.ofHom (Algebra.TensorProduct.includeRight : S →ₐ[R] B ⊗[R] S).toRingHom)
      (CommRingCat.ofHom (Algebra.TensorProduct.includeRight : S →ₐ[R] D ⊗[R] S).toRingHom)
      (CommRingCat.ofHom (Algebra.TensorProduct.map (IsScalarTower.toAlgHom R B C)
        (AlgHom.id R S)).toRingHom)
      (CommRingCat.ofHom (Algebra.TensorProduct.map (IsScalarTower.toAlgHom R D C)
        (AlgHom.id R S)).toRingHom) ↔
      Function.Injective (patchingDiagonal R B D S) :=
  isPullback_rTensor_iff_of_exact S (h.exact_patchingDiagonal_patchingDifference S)

/-- Flat base change preserves ring pullbacks without any surjectivity assumption. -/
theorem CategoryTheory.IsPullback.rTensor
    (h : IsPullback (CommRingCat.ofHom (algebraMap R B)) (CommRingCat.ofHom (algebraMap R D))
      (CommRingCat.ofHom (algebraMap B C)) (CommRingCat.ofHom (algebraMap D C)))
    (S : Type u) [CommRing S] [Algebra R S] [Module.Flat R S] :
    IsPullback
      (CommRingCat.ofHom (Algebra.TensorProduct.includeRight : S →ₐ[R] B ⊗[R] S).toRingHom)
      (CommRingCat.ofHom (Algebra.TensorProduct.includeRight : S →ₐ[R] D ⊗[R] S).toRingHom)
      (CommRingCat.ofHom (Algebra.TensorProduct.map (IsScalarTower.toAlgHom R B C)
        (AlgHom.id R S)).toRingHom)
      (CommRingCat.ofHom (Algebra.TensorProduct.map (IsScalarTower.toAlgHom R D C)
        (AlgHom.id R S)).toRingHom) := by
  refine h.of_isPushout_of_flat (RingHom.flat_algebraMap_iff.mpr ‹Module.Flat R S›)
    (CommRingCat.isPushout_tensorProduct R B S) (CommRingCat.isPushout_tensorProduct R D S)
    (d := CommRingCat.ofHom (S := C ⊗[R] S) Algebra.TensorProduct.includeLeftRingHom)
    ?_ ?_ ?_ ?_
  · rw [← CommRingCat.ofHom_comp, ← IsScalarTower.algebraMap_eq R B C]
    convert CommRingCat.isPushout_tensorProduct R C S using 1
    ext x
    simp
  all_goals ext x; simp
