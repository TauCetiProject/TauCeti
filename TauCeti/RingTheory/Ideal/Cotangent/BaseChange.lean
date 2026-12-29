/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.RingTheory.Ideal.Cotangent
public import Mathlib.RingTheory.IsTensorProduct
import Mathlib.RingTheory.TensorProduct.IsBaseChangeRightExact
import TauCeti.RingTheory.Ideal.Cotangent.Basic
import TauCeti.RingTheory.TensorProduct.IsBaseChange

/-!
# Base change of the conormal module of an ideal

Let `φ : A → B` be a homomorphism from an `R`-algebra to an `R'`-algebra, over `R → R'`, sending
an ideal `I` of `A` into an ideal `J` of `B`. This file proves that the conormal module commutes
with base change, without flatness of the new scalars, whenever the ideal does: if the restriction
`I → J` of `φ` exhibits `J` as the base change `R' ⊗[R] I`, then `I / I² → J / J²` exhibits
`J / J²` as the base change `R' ⊗[R] I / I²` (`AlgHom.isBaseChange_mapCotangent`), since the
conormal module is the cokernel of the multiplication `I ⊗ I → I` and cokernels commute with base
change.

Whenever the induced map `R' ⊗[R] I / I² → J / J²` is injective, an element `∑ cᵢ ⊗ xᵢ` of
`R' ⊗[R] I / I²` vanishes if and only if `∑ cᵢ • φ xᵢ` lies in `J²`
(`AlgHom.sum_tmul_toCotangent_eq_zero_iff`).

In particular, for an ideal `I` of `R` and an `R`-algebra `S` such that `S ⊗[R] I → S ⊗[R] R` is
injective (for instance, when `S` or `R ⧸ I` is flat over `R`), the extension map
`I / I² → (I S) / (I S)²` exhibits `(I S) / (I S)²` as the base change of `I / I²` to `S`
(`Ideal.isBaseChange_mapCotangent`).

## Main results

* `AlgHom.isBaseChange_mapCotangent`: if `J` is the base change of `I`, then `J / J²` is the base
  change of `I / I²`.
* `AlgHom.sum_tmul_toCotangent_eq_zero_iff`: when `R' ⊗[R] I / I² → J / J²` is injective,
  `∑ cᵢ ⊗ xᵢ = 0` in `R' ⊗[R] I / I²` if and only if `∑ cᵢ • φ xᵢ ∈ J²`.
* `Ideal.isBaseChange_mapCotangent`: if `S ⊗[R] I → S ⊗[R] R` is injective, then `(I S) / (I S)²`
  is the base change of `I / I²` to `S`.
-/

public section

open TensorProduct

namespace AlgHom

variable {R A R' B : Type*} [CommRing R] [CommRing A] [Algebra R A] [CommSemiring R'] [CommRing B]
  [Algebra R' B] [Algebra R R'] [Algebra R B] [IsScalarTower R R' B]

/-- **The conormal module of a base-changed ideal.** Let `φ : A → B` be a homomorphism from an
`R`-algebra to an `R'`-algebra, over `R → R'`, sending an ideal `I` of `A` into an ideal `J` of
`B`. If the restriction `ψ : I → J` of `φ` exhibits `J` as the base change of `I` to `R'`, then
`I / I² → J / J²` exhibits `J / J²` as the base change of `I / I²` to `R'`. Neither `R'` nor `B`
is assumed flat. -/
theorem isBaseChange_mapCotangent {I : Ideal A} {J : Ideal B} (φ : A →ₐ[R] B)
    {ψ : I →ₗ[R] J} (hψ : ∀ x, (ψ x : B) = φ x) (hbc : IsBaseChange R' ψ) :
    IsBaseChange R' (Ideal.mapCotangent I J φ fun x hx ↦ by simp [← hψ ⟨x, hx⟩]) := by
  let : CommRing R' := (algebraMap R R').commSemiringToCommRing
  -- Compare the presentations `I ⊗ I → I → I / I² → 0` and `J ⊗ J → J → J / J² → 0`.
  refine IsBaseChange.of_right_exact R'
    (TensorProduct.mapOfCompatibleSMul R' R R J J ∘ₗ TensorProduct.map ψ ψ) ψ
    (Ideal.mapCotangent I J φ fun x hx ↦ by simp [← hψ ⟨x, hx⟩])
    (f := LinearMap.mul' R I) (g := I.toCotangent.restrictScalars R)
    (f' := LinearMap.mul' R' J) (g' := J.toCotangent.restrictScalars R') ?_ ?_
    (hbc.tensorProduct hbc) hbc (I.exact_mul'_toCotangent R) I.toCotangent_surjective
    (J.exact_mul'_toCotangent R') J.toCotangent_surjective
  · exact TensorProduct.ext' fun x y ↦ Subtype.ext (by simp [hψ])
  · have hφ (x : I) : (⟨φ x, hψ x ▸ (ψ x).property⟩ : J) = ψ x := Subtype.ext (hψ x).symm
    exact LinearMap.ext fun x ↦ by simp [hφ]

/-- When `R' ⊗[R] I / I² → J / J²` is injective, an element `∑ cᵢ ⊗ xᵢ` of `R' ⊗[R] I / I²`
vanishes if and only if `∑ cᵢ • φ xᵢ` lies in `J²`. -/
theorem sum_tmul_toCotangent_eq_zero_iff {I : Ideal A} {J : Ideal B} (φ : A →ₐ[R] B)
    {h : I ≤ J.comap φ} (hinj : Function.Injective ((I.mapCotangent J φ h).liftBaseChange R'))
    {ι : Type*} (t : Finset ι) (c : ι → R') (x : ι → I) :
    ∑ i ∈ t, c i ⊗ₜ[R] I.toCotangent (x i) = 0 ↔ ∑ i ∈ t, c i • φ (x i) ∈ J ^ 2 := by
  rw [← hinj.eq_iff, map_zero, map_sum]
  simp only [LinearMap.liftBaseChange_tmul, Ideal.mapCotangent_toCotangent,
    ← LinearMap.map_smul_of_tower, ← map_sum, Ideal.toCotangent_eq_zero,
    Submodule.coe_sum, Submodule.coe_smul_of_tower]

end AlgHom

namespace Ideal

variable {R : Type*} [CommRing R] (I : Ideal R) (S : Type*) [CommRing S] [Algebra R S]

/-- If `S ⊗[R] I → S ⊗[R] R` is injective (for instance, when `S` is flat over `R` or `R ⧸ I` is
flat over `R`), then `I / I² → (I S) / (I S)²` exhibits `(I S) / (I S)²` as the base change of
`I / I²` to `S`. -/
theorem isBaseChange_mapCotangent (hI : Function.Injective (I.subtype.lTensor S)) :
    IsBaseChange S
      (I.mapCotangent (I.map (algebraMap R S)) (Algebra.ofId R S) le_comap_map) := by
  have hbc : IsBaseChange S (Algebra.idealMap S I) := by
    refine (IsBaseChange.restrict_iff_injective_and_injOn_and_eq_span
      (f := (Algebra.ofId R S).toLinearMap) fun _ ↦ rfl).2 ⟨hI, ?_, rfl⟩
    have he : (Algebra.ofId R S).toLinearMap.liftBaseChange S =
        (TensorProduct.AlgebraTensorModule.rid R S S).toLinearMap := by
      ext
      simp
    rw [he]
    exact (TensorProduct.AlgebraTensorModule.rid R S S).injective.injOn
  exact (Algebra.ofId R S).isBaseChange_mapCotangent (fun _ ↦ rfl) hbc

end Ideal
