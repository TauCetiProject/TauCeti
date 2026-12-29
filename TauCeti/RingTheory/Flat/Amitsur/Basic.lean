/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.RingTheory.Flat.FaithfullyFlat.Basic
public import TauCeti.LinearAlgebra.TensorProduct.Basic

public import Mathlib.RingTheory.TensorProduct.IncludeLeftSubRight

import TauCeti.RingTheory.TensorProduct.Maps

/-!
# Degree-one exactness of the Amitsur complex

For an `R`-algebra `S` and an `R`-module `M`, let `C₀ = S ⊗[R] M` and
`Cᵢ₊₁ = S ⊗[R] Cᵢ`. This file defines the first two differentials
`TauCeti.Amitsur.d₀ : C₀ →ₗ[R] C₁` and `TauCeti.Amitsur.d₁ : C₁ →ₗ[R] C₂`.
The sign of `d₀` agrees with `Module.FaithfullyFlat.exact_mk_one_lTensor_sub_mk_one`:
the insertion on the right has positive sign. The three insertions in `d₁` have signs
`+ - +`, starting on the left.

For a faithfully flat algebra, `TauCeti.Amitsur.exact_d₀_d₁` says that every additive
descent cocycle is a coboundary. This is the module-theoretic input for trivializing
vector-group torsors over affine schemes. The ambiguity of a primitive is exactly an
element `1 ⊗ m`, by `TauCeti.Amitsur.d₀_eq_d₀_iff` and degree-zero exactness.
The scalar version `TauCeti.Amitsur.exists_includeLeftSubRight_eq` removes the trailing
tensor unit and writes the cocycle equation directly in the tensor cube. In
`TauCeti.Amitsur.exists_tmul_one_sub_one_tmul_eq` it is written as `c₁₂ + c₂₃ = c₁₃`, with the
algebra maps out of `S ⊗[R] S` which also express the condition on unit cocycles.

Degree-zero exactness is also stated for vectors of `B ⊗[k] M`, where `A → B` is a faithfully flat
map of algebras over a base ring `k` and `M` is a `k`-module, in
`Module.FaithfullyFlat.existsUnique_rTensor_eq`.

The contracting homotopy after tensoring with `S` multiplies the first two factors,
as in the degree-zero proof originally in `TauCeti.RingTheory.Flat.EffectiveDescent`.

## References

* The Stacks Project, Lemma 35.3.6, Tag 023M (exactness of the extended Amitsur complex).
-/

public section

open TensorProduct

namespace TauCeti.Amitsur

variable {R : Type*} [CommSemiring R] (S M : Type*) [Ring S] [Algebra R S]
  [AddCommMonoid M] [Module R M]

/-- The degree-zero Amitsur differential, with the right insertion positive. -/
noncomputable def d₀ : S ⊗[R] M →ₗ[R] S ⊗[R] (S ⊗[R] M) :=
  (TensorProduct.assoc R S S M).toLinearMap ∘ₗ
    (Algebra.TensorProduct.includeLeftSubRight R S).rTensor M

/-- The degree-one Amitsur differential: unit insertions with signs `+ - +`
from the left. -/
noncomputable def d₁ : S ⊗[R] (S ⊗[R] M) →ₗ[R] S ⊗[R] (S ⊗[R] (S ⊗[R] M)) :=
  TensorProduct.mk R S (S ⊗[R] (S ⊗[R] M)) 1 + (d₀ S M).lTensor S

theorem d₀_def : d₀ (R := R) S M =
    (TensorProduct.mk R S M 1).lTensor S - TensorProduct.mk R S (S ⊗[R] M) 1 := by
  ext s m
  simp [d₀, sub_tmul]

/-- Express the degree-one differential as left unit insertion plus the tensored `d₀`. -/
theorem d₁_def : d₁ (R := R) S M =
    TensorProduct.mk R S (S ⊗[R] (S ⊗[R] M)) 1 + (d₀ S M).lTensor S :=
  (rfl)

@[simp]
theorem d₀_tmul (s : S) (m : M) :
    d₀ S M (s ⊗ₜ[R] m) = s ⊗ₜ[R] (1 ⊗ₜ[R] m) - 1 ⊗ₜ[R] (s ⊗ₜ[R] m) := by
  simp [d₀_def]

@[simp]
theorem d₁_tmul (s t : S) (m : M) :
    d₁ S M (s ⊗ₜ[R] (t ⊗ₜ[R] m)) =
      1 ⊗ₜ[R] (s ⊗ₜ[R] (t ⊗ₜ[R] m)) - s ⊗ₜ[R] (1 ⊗ₜ[R] (t ⊗ₜ[R] m)) +
        s ⊗ₜ[R] (t ⊗ₜ[R] (1 ⊗ₜ[R] m)) := by
  simp [d₁, tmul_sub]
  abel

/-- The augmentation followed by the degree-zero Amitsur differential is zero. -/
@[simp]
theorem d₀_comp_mk_one : d₀ (R := R) S M ∘ₗ TensorProduct.mk R S M 1 = 0 := by
  ext m
  simp

/-- Multiplication of the first two factors annihilates the degree-zero differential. -/
@[simp]
theorem tensorProductMulLeft_comp_d₀ : tensorProductMulLeft (R := R) S M ∘ₗ d₀ S M = 0 := by
  ext s m
  simp

/-- The first two Amitsur differentials compose to zero over any algebra. -/
@[simp]
theorem d₁_comp_d₀ : d₁ (R := R) S M ∘ₗ d₀ S M = 0 := by
  ext s m
  simp

/-- Applying successive Amitsur differentials to any cochain gives zero. -/
@[simp]
theorem d₁_d₀ (x : S ⊗[R] M) : d₁ S M (d₀ S M x) = 0 :=
  DFunLike.congr_fun (d₁_comp_d₀ S M) x

end TauCeti.Amitsur

section

variable {R : Type*} [CommRing R] (S M : Type*) [Ring S] [Algebra R S]
  [AddCommGroup M] [Module R M]

/-- **Amitsur exactness.** If `S` is a faithfully flat `R`-algebra, then for every `R`-module
`M` the sequence `M → S ⊗[R] M → S ⊗[R] (S ⊗[R] M)`, with maps `m ↦ 1 ⊗ m` and
`s ⊗ m ↦ s ⊗ (1 ⊗ m) - 1 ⊗ (s ⊗ m)`, is exact. -/
theorem Module.FaithfullyFlat.exact_mk_one_lTensor_sub_mk_one [Module.FaithfullyFlat R S] :
    Function.Exact (TensorProduct.mk R S M 1) (TauCeti.Amitsur.d₀ S M) := by
  -- Multiplication of the first two factors contracts the complex after base change.
  let h := TauCeti.tensorProductMulLeft (R := R) S M
  let h' := TauCeti.tensorProductMulLeft (R := R) S (S ⊗[R] M)
  have key : h' ∘ₗ (TauCeti.Amitsur.d₀ S M).lTensor S =
      (TensorProduct.mk R S M 1).lTensor S ∘ₗ h - LinearMap.id := by
    ext s t m
    simp [TauCeti.Amitsur.d₀_def, h, h']
  apply Module.FaithfullyFlat.lTensor_reflects_exact R S
  refine LinearMap.exact_of_comp_of_mem_range ?_ fun y hy ↦ ?_
  · rw [← LinearMap.lTensor_comp, TauCeti.Amitsur.d₀_comp_mk_one, LinearMap.lTensor_zero]
  · refine ⟨h y, ?_⟩
    have hk := congr($key y)
    simp only [LinearMap.comp_apply, hy, map_zero, LinearMap.sub_apply,
      LinearMap.id_apply] at hk
    exact sub_eq_zero.mp hk.symm

/-- **Descent of vectors.** Let `A → B` be a faithfully flat map of `k`-algebras and `M` a
`k`-module. A vector of `B ⊗[k] M` whose two images in `(B ⊗[A] B) ⊗[k] M` agree comes from a unique
vector of `A ⊗[k] M`. -/
theorem Module.FaithfullyFlat.existsUnique_rTensor_eq {k A : Type*} (B M : Type*) [CommRing k]
    [CommRing A] [CommRing B] [Algebra k A] [Algebra k B] [Algebra A B] [IsScalarTower k A B]
    [AddCommGroup M] [Module k M] [Module.FaithfullyFlat A B] {x : B ⊗[k] M}
    (hx : ((Algebra.TensorProduct.includeLeft : B →ₐ[A] B ⊗[A] B).restrictScalars
        k).toLinearMap.rTensor M x =
      ((Algebra.TensorProduct.includeRight : B →ₐ[A] B ⊗[A] B).restrictScalars
        k).toLinearMap.rTensor M x) :
    ∃! y : A ⊗[k] M, (IsScalarTower.toAlgHom k A B).toLinearMap.rTensor M y = x := by
  -- Under `B ⊗[k] M ≃ B ⊗[A] (A ⊗[k] M)` this is Amitsur exactness for the `A`-module `A ⊗[k] M`.
  let e := AlgebraTensorModule.cancelBaseChange k A A B M
  have he (y : A ⊗[k] M) :
      e (1 ⊗ₜ y) = (IsScalarTower.toAlgHom k A B).toLinearMap.rTensor M y := by
    induction y using TensorProduct.inductionOn with
    | tmul a m => simp [e, Algebra.smul_def]
    | add y z hy hz => rw [tmul_add, map_add, map_add, hy, hz]
  let ψ : (B ⊗[A] B) ⊗[k] M →ₗ[A] B ⊗[A] (B ⊗[A] (A ⊗[k] M)) :=
    e.symm.toLinearMap.lTensor B ∘ₗ (AlgebraTensorModule.assoc k A A B B M).toLinearMap
  have hψ (z : B ⊗[k] M) : TauCeti.Amitsur.d₀ B (A ⊗[k] M) (e.symm z) =
      ψ (((Algebra.TensorProduct.includeLeft : B →ₐ[A] B ⊗[A] B).restrictScalars
          k).toLinearMap.rTensor M z) -
        ψ (((Algebra.TensorProduct.includeRight : B →ₐ[A] B ⊗[A] B).restrictScalars
          k).toLinearMap.rTensor M z) := by
    induction z using TensorProduct.inductionOn with
    | tmul b m => simp [ψ, e]
    | add y z hy hz => simp only [map_add, hy, hz, add_sub_add_comm]
  obtain ⟨y, hy⟩ := (Module.FaithfullyFlat.exact_mk_one_lTensor_sub_mk_one B (A ⊗[k] M)
    (e.symm x)).mp (by rw [hψ, hx, sub_self])
  refine ⟨y, (he y).symm.trans (e.eq_symm_apply.mp hy), fun z hz ↦ ?_⟩
  exact Module.FaithfullyFlat.tensorProduct_mk_injective (A := A) (B := B) (A ⊗[k] M)
    ((e.eq_symm_apply.mpr ((he z).trans hz)).trans hy.symm)

namespace TauCeti.Amitsur

/-- Over a faithfully flat algebra, every degree-one Amitsur cocycle is a coboundary. -/
theorem exact_d₀_d₁ [Module.FaithfullyFlat R S] :
    Function.Exact (d₀ (R := R) S M) (d₁ S M) := by
  -- Multiplication of the first two factors contracts the complex after base change.
  let h' := tensorProductMulLeft (R := R) S (S ⊗[R] M)
  let h'' := tensorProductMulLeft (R := R) S (S ⊗[R] (S ⊗[R] M))
  have key : h'' ∘ₗ (d₁ S M).lTensor S =
      LinearMap.id + (d₀ S M).lTensor S ∘ₗ h' := by
    ext s t u m
    simp [h', h'', d₁, d₀_def]
  apply Module.FaithfullyFlat.lTensor_reflects_exact R S
  refine LinearMap.exact_of_comp_of_mem_range ?_ fun y hy ↦ ?_
  · rw [← LinearMap.lTensor_comp, d₁_comp_d₀, LinearMap.lTensor_zero]
  · refine ⟨-h' y, ?_⟩
    have hk := congr($key y)
    simp only [LinearMap.comp_apply, hy, map_zero, LinearMap.add_apply,
      LinearMap.id_apply] at hk
    simpa only [map_neg] using (eq_neg_of_add_eq_zero_left hk.symm).symm

/-- Two primitives have the same coboundary precisely when their difference comes from `M`. -/
theorem d₀_eq_d₀_iff [Module.FaithfullyFlat R S] (x y : S ⊗[R] M) :
    d₀ S M x = d₀ S M y ↔ ∃ m : M, x - y = 1 ⊗ₜ[R] m := by
  rw [← sub_eq_zero, ← map_sub]
  exact (Module.FaithfullyFlat.exact_mk_one_lTensor_sub_mk_one S M (x - y)).trans
    (exists_congr fun _ ↦ eq_comm)

end TauCeti.Amitsur

end

namespace TauCeti.Amitsur

open scoped TensorProduct

variable {R S : Type*} [CommRing R] [Ring S] [Algebra R S]

/-- A scalar additive descent cocycle over a faithfully flat cover is the difference
of the two pullbacks of an element of the covering algebra. -/
theorem exists_includeLeftSubRight_eq [Module.FaithfullyFlat R S] (c : S ⊗[R] S)
    (hc : (Algebra.TensorProduct.includeLeft : S →ₐ[R] S ⊗[R] S).toLinearMap.lTensor S c -
      (Algebra.TensorProduct.includeRight : S →ₐ[R] S ⊗[R] S).toLinearMap.lTensor S c +
        1 ⊗ₜ[R] c = 0) :
    ∃ b : S, Algebra.TensorProduct.includeLeftSubRight R S b = c := by
  let e := (TensorProduct.rid R S).symm.lTensor S
  let j := e.lTensor S
  have key : d₁ S R ∘ₗ e.toLinearMap = j.toLinearMap ∘ₗ
      ((Algebra.TensorProduct.includeLeft : S →ₐ[R] S ⊗[R] S).toLinearMap.lTensor S -
        (Algebra.TensorProduct.includeRight : S →ₐ[R] S ⊗[R] S).toLinearMap.lTensor S +
          TensorProduct.mk R S (S ⊗[R] S) 1) := by
    ext s t
    simp [e, j, d₁_tmul]
    abel
  have hcycle : d₁ S R (e c) = 0 := by
    have hk := DFunLike.congr_fun key c
    simpa only [LinearMap.comp_apply, LinearMap.add_apply, LinearMap.sub_apply,
      TensorProduct.mk_apply, hc, map_zero, LinearEquiv.coe_toLinearMap] using hk
  have key₀ (x : S ⊗[R] R) :
      e (Algebra.TensorProduct.includeLeftSubRight R S (TensorProduct.rid R S x)) =
        d₀ S R x := by
    induction x using TensorProduct.inductionOn with
    | tmul s r => simp [e, d₀_tmul, smul_sub, ← TensorProduct.tmul_smul]
    | add x y hx hy => simp only [map_add, hx, hy]
  obtain ⟨x, hx⟩ := (exact_d₀_d₁ S R (e c)).mp hcycle
  exact ⟨TensorProduct.rid R S x, e.injective ((key₀ x).trans hx)⟩

/-- **Additive cocycles are coboundaries.** Let `S` be a faithfully flat `R`-algebra and `c` an
element of `S ⊗[R] S` with `c₁₂ + c₂₃ = c₁₃` in `S ⊗[R] (S ⊗[R] S)`. Then `c = b ⊗ 1 - 1 ⊗ b` for
some `b` in `S`. -/
theorem exists_tmul_one_sub_one_tmul_eq [Module.FaithfullyFlat R S] {c : S ⊗[R] S}
    (h : Algebra.TensorProduct.map (.id R S)
          (Algebra.TensorProduct.includeLeft : S →ₐ[R] S ⊗[R] S) c + 1 ⊗ₜ c =
      Algebra.TensorProduct.map (.id R S)
        (Algebra.TensorProduct.includeRight : S →ₐ[R] S ⊗[R] S) c) :
    ∃ b : S, b ⊗ₜ 1 - 1 ⊗ₜ b = c :=
  exists_includeLeftSubRight_eq c (by
    rw [AlgHom.lTensor_toLinearMap_apply, AlgHom.lTensor_toLinearMap_apply, ← h,
      sub_add_cancel_left, neg_add_cancel])

end TauCeti.Amitsur
