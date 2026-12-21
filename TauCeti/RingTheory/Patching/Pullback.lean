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

/-- A square of commutative rings is a pullback exactly when its diagonal is injective
and its image is the kernel of the difference map. -/
theorem TauCeti.isPullback_ofHom_iff_injective_and_exact
    {f : R →+* B} {g : R →+* D} {p : B →+* C} {q : D →+* C} :
    IsPullback (CommRingCat.ofHom f) (CommRingCat.ofHom g)
        (CommRingCat.ofHom p) (CommRingCat.ofHom q) ↔
      Function.Injective (fun r ↦ (f r, g r)) ∧
        Function.Exact (fun r ↦ (f r, g r)) (fun x : B × D ↦ p x.1 - q x.2) := by
  constructor
  · intro h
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
  · rintro ⟨hi, he⟩
    refine IsPullback.of_map_of_faithful (forget CommRingCat) ?_
    rw [Limits.Types.isPullback_iff]
    refine ⟨?_, fun x y hxy ↦ hi (Prod.ext hxy.1 hxy.2), fun b d hbd ↦ ?_⟩
    · ext r
      exact sub_eq_zero.mp ((he (f r, g r)).mpr ⟨r, rfl⟩)
    · obtain ⟨r, hr⟩ := (he (b, d)).mp (sub_eq_zero.mpr hbd)
      exact ⟨r, Prod.mk.inj hr⟩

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
  rw [TauCeti.isPullback_ofHom_iff_injective_and_exact]
  rw [funext (patchingDiagonal_apply (R := R) (R₁ := B) (R₂ := D) (M := S))] at hex ⊢
  -- Tensoring each map with the identity acts by rTensor on the underlying modules.
  refine and_iff_left ?_
  intro x
  specialize hex x
  rw [patchingDifference_apply] at hex
  exact hex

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
  obtain ⟨hi, he⟩ := TauCeti.isPullback_ofHom_iff_injective_and_exact.mp h
  exact (isPullback_rTensor_iff_of_exact S
    (exact_patchingDiagonal_patchingDifference_of_flat S he)).mpr
      (injective_patchingDiagonal_of_injective S hi)
