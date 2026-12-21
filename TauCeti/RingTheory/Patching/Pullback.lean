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
pullback. In particular flat base change preserves the pullback, as needed for
pinching along a closed immersion (Ferrand, *Conducteur, descente et pincement*,
§4.4). The other leg need not be finite.
-/

public section

open CategoryTheory TensorProduct

universe u

namespace TauCeti.ExactSquare

variable {R B D C : Type u} [CommRing R] [CommRing B] [CommRing D] [CommRing C]
  [Algebra R B] [Algebra R D] [Algebra B C] [Algebra D C]

/-- A pullback along a surjection has a short exact patching sequence. -/
theorem of_isPullback_of_surjective
    (h : IsPullback (CommRingCat.ofHom (algebraMap R B)) (CommRingCat.ofHom (algebraMap R D))
      (CommRingCat.ofHom (algebraMap B C)) (CommRingCat.ofHom (algebraMap D C)))
    (hp : Function.Surjective (algebraMap B C)) : ExactSquare R B D C := by
  obtain ⟨hw, hi, he⟩ := (Limits.Types.isPullback_iff ..).mp (h.map (forget CommRingCat))
  refine ⟨fun x y hxy ↦ hi x y (Prod.mk.inj hxy), ?_, ?_⟩
  · rintro ⟨b, d⟩
    rw [sub_eq_zero]
    constructor
    · intro hd
      obtain ⟨x, hx, hy⟩ := he b d hd
      exact ⟨x, Prod.ext hx hy⟩
    · rintro ⟨x, hx⟩
      rw [← hx]
      exact ConcreteCategory.congr_hom hw x
  · intro c
    obtain ⟨b, rfl⟩ := hp c
    exact ⟨(b, 0), by simp⟩

variable [Algebra R C] [IsScalarTower R B C] [IsScalarTower R D C]
  (h : ExactSquare R B D C) (S : Type u) [CommRing S] [Algebra R S]

include h

/-- Scalar extension preserves the pullback exactly when the two base-changed
structure maps are jointly injective. -/
theorem isPullback_rTensor_iff :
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
      obtain ⟨s, hs⟩ := (h.exact_patchingDiagonal_patchingDifference S (b, d)).mp hz
      rw [patchingDiagonal_apply] at hs
      exact ⟨s, Prod.mk.inj hs⟩

/-- Flat base change of an exact square gives a pullback of commutative rings. -/
theorem isPullback_rTensor [Module.Flat R S] :
    IsPullback
      (CommRingCat.ofHom (Algebra.TensorProduct.includeRight : S →ₐ[R] B ⊗[R] S).toRingHom)
      (CommRingCat.ofHom (Algebra.TensorProduct.includeRight : S →ₐ[R] D ⊗[R] S).toRingHom)
      (CommRingCat.ofHom (Algebra.TensorProduct.map (IsScalarTower.toAlgHom R B C)
        (AlgHom.id R S)).toRingHom)
      (CommRingCat.ofHom (Algebra.TensorProduct.map (IsScalarTower.toAlgHom R D C)
        (AlgHom.id R S)).toRingHom) :=
  (h.isPullback_rTensor_iff S).mpr (h.injective_patchingDiagonal S)

end TauCeti.ExactSquare
