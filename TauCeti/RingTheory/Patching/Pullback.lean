/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Category.Ring.Limits
public import Mathlib.CategoryTheory.Limits.Shapes.Pullback.IsPullback.Basic
public import Mathlib.RingTheory.TensorProduct.Maps
public import TauCeti.RingTheory.Patching.ExactSquare
import Mathlib.CategoryTheory.Limits.Preserves.Finite
import Mathlib.CategoryTheory.Limits.Types.Pullbacks

/-!
# Flat base change of affine pinching squares

A ring pullback along a surjection gives an exact square. After tensoring, exactness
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
  [Algebra R B] [Algebra R D] [Algebra B C] [Algebra D C]

/-- A ring pullback gives a left exact sequence with the diagonal and difference maps. -/
theorem CategoryTheory.IsPullback.injective_and_exact_algebraMap
    (h : IsPullback (CommRingCat.ofHom (algebraMap R B)) (CommRingCat.ofHom (algebraMap R D))
      (CommRingCat.ofHom (algebraMap B C)) (CommRingCat.ofHom (algebraMap D C))) :
    (Function.Injective fun r : R ↦ (algebraMap R B r, algebraMap R D r)) ∧
      Function.Exact (fun r : R ↦ (algebraMap R B r, algebraMap R D r))
        fun x : B × D ↦ algebraMap B C x.1 - algebraMap D C x.2 := by
  obtain ⟨hw, hi, he⟩ := (Limits.Types.isPullback_iff ..).mp (h.map (forget CommRingCat))
  refine ⟨fun x y hxy ↦ hi x y (Prod.mk.inj hxy), ?_⟩
  rintro ⟨b, d⟩
  rw [sub_eq_zero]
  constructor
  · intro hd
    obtain ⟨x, hx, hy⟩ := he b d hd
    exact ⟨x, Prod.ext hx hy⟩
  · rintro ⟨x, hx⟩
    rw [← hx]
    exact ConcreteCategory.congr_hom hw x

/-- A pullback along a surjection has a short exact patching sequence. -/
theorem CategoryTheory.IsPullback.exactSquare_of_surjective
    (h : IsPullback (CommRingCat.ofHom (algebraMap R B)) (CommRingCat.ofHom (algebraMap R D))
      (CommRingCat.ofHom (algebraMap B C)) (CommRingCat.ofHom (algebraMap D C)))
    (hp : Function.Surjective (algebraMap B C)) : ExactSquare R B D C := by
  obtain ⟨hi, he⟩ := h.injective_and_exact_algebraMap
  refine ⟨hi, he, ?_⟩
  intro c
  obtain ⟨b, rfl⟩ := hp c
  exact ⟨(b, 0), by simp⟩

variable [Algebra R C] [IsScalarTower R B C] [IsScalarTower R D C]

/-- Middle exactness supplies compatible lifts, leaving only joint injectivity to check. -/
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
  constructor
  · intro hp x y he
    rw [patchingDiagonal_apply, patchingDiagonal_apply] at he
    exact (Limits.Types.isPullback_iff ..).mp (hp.map (forget CommRingCat)) |>.2.1 x y
      (Prod.mk.inj he)
  · intro hi
    refine IsPullback.of_map_of_faithful (forget CommRingCat) ?_
    rw [Limits.Types.isPullback_iff]
    refine ⟨?_, fun x y hxy ↦ hi ?_, fun b d hbd ↦ ?_⟩
    · ext s
      simp
    · rw [patchingDiagonal_apply, patchingDiagonal_apply]
      exact Prod.ext hxy.1 hxy.2
    · have hz : patchingDifference R B D C S (b, d) = 0 := by
        rw [patchingDifference_apply, sub_eq_zero]
        -- Tensoring the algebra maps with the identity acts by rTensor on modules.
        exact hbd
      obtain ⟨s, hs⟩ := (hex (b, d)).mp hz
      rw [patchingDiagonal_apply] at hs
      exact ⟨s, Prod.mk.inj hs⟩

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
  obtain ⟨hi, he⟩ := h.injective_and_exact_algebraMap
  exact (isPullback_rTensor_iff_of_exact S
    (exact_patchingDiagonal_patchingDifference_of_flat S he)).mpr
      (injective_patchingDiagonal_of_injective S hi)
