/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.RingTheory.Ideal.CotangentBaseChange
import Mathlib.RingTheory.TensorProduct.IsBaseChangeRightExact
import TauCeti.RingTheory.Ideal.Cotangent.Basic
import TauCeti.RingTheory.TensorProduct.IsBaseChange

/-!
# Base change of the conormal module of an ideal

Let `S` be a flat `R`-algebra and `I` an ideal of `R`. Mathlib's
`Ideal.tensorCotangentHom_injective_of_flat` says that `S ⊗[R] I / I²` embeds into the cotangent
space of the extended ideal of `S ⊗[R] R`. Transporting along `S ⊗[R] R ≃ S`, this file states
the result as a criterion inside `S`: an element `∑ cᵢ ⊗ xᵢ` of `S ⊗[R] I / I²` vanishes if and
only if `∑ cᵢ xᵢ` lies in `(IS)²`.

It also proves that the conormal module commutes with base change, without flatness of the new
scalars, whenever the ideal does. Let `φ : A → B` be a homomorphism from an `R`-algebra to an
`R'`-algebra, over `R → R'`, sending an ideal `I` of `A` into an ideal `J` of `B`. If the
restriction `I → J` of `φ` exhibits `J` as the base change `R' ⊗[R] I`, then `I / I² → J / J²`
exhibits `J / J²` as the base change `R' ⊗[R] I / I²` (`AlgHom.isBaseChange_mapCotangent`): the
conormal module is the cokernel of the multiplication `I ⊗ I → I`, and cokernels commute with base
change.

## Main results

* `Ideal.sum_tmul_toCotangent_eq_zero_iff_of_flat`: over a flat `R`-algebra `S`,
  `∑ cᵢ ⊗ xᵢ = 0` in `S ⊗[R] I / I²` if and only if `∑ cᵢ xᵢ ∈ (IS)²`.
* `AlgHom.isBaseChange_mapCotangent`: if `J` is the base change of `I`, then `J / J²` is the base
  change of `I / I²`.
-/

public section

open TensorProduct

namespace Ideal

variable {R S : Type*} [CommRing R] [CommRing S] [Algebra R S]

/-- Over a flat `R`-algebra `S`, an element `∑ cᵢ ⊗ xᵢ` of `S ⊗[R] I / I²` vanishes if and only
if `∑ cᵢ xᵢ` lies in the square of the extension of `I` to `S`. -/
theorem sum_tmul_toCotangent_eq_zero_iff_of_flat [Module.Flat R S] (I : Ideal R) {ι : Type*}
    (t : Finset ι) (c : ι → S) (x : ι → I) :
    ∑ i ∈ t, c i ⊗ₜ[R] I.toCotangent (x i) = 0 ↔
      ∑ i ∈ t, c i * algebraMap R S (x i) ∈ I.map (algebraMap R S) ^ 2 := by
  -- Transport the membership in `S ⊗[R] R` along `S ⊗[R] R ≃ S`.
  let e := (Algebra.TensorProduct.rid R S S).toRingEquiv
  have he : (e : S ⊗[R] R →+* S).comp Algebra.TensorProduct.includeRight.toRingHom =
      algebraMap R S := by ext; simp [e, Algebra.smul_def]
  rw [← (tensorCotangentHom_injective_of_flat R S I).eq_iff, map_zero, map_sum]
  simp only [tensorCotangentHom_tmul, ← LinearMap.map_smul_of_tower, ← map_sum,
    toCotangent_eq_zero, Submodule.coe_sum, Submodule.coe_smul_of_tower]
  rw [← apply_mem_of_equiv_iff (f := e), Ideal.map_pow, Ideal.map_map, he]
  simp [e, Algebra.smul_def, mul_comm]

end Ideal

namespace AlgHom

variable {R A R' B : Type*} [CommRing R] [CommRing A] [Algebra R A] [CommRing R'] [CommRing B]
  [Algebra R' B] [Algebra R R'] [Algebra R B] [IsScalarTower R R' B]

/-- **The conormal module of a base-changed ideal.** Let `φ : A → B` be a homomorphism from an
`R`-algebra to an `R'`-algebra, over `R → R'`, sending an ideal `I` of `A` into an ideal `J` of
`B`. If the restriction `ψ : I → J` of `φ` exhibits `J` as the base change of `I` to `R'`, then
`I / I² → J / J²` exhibits `J / J²` as the base change of `I / I²` to `R'`. Neither `R'` nor `B`
is assumed flat. -/
theorem isBaseChange_mapCotangent {I : Ideal A} {J : Ideal B} (φ : A →ₐ[R] B)
    (h : I ≤ J.comap φ) {ψ : I →ₗ[R] J} (hψ : ∀ x, (ψ x : B) = φ x) (hbc : IsBaseChange R' ψ) :
    IsBaseChange R' (Ideal.mapCotangent I J φ h) := by
  -- Compare the presentations `I ⊗ I → I → I / I² → 0` and `J ⊗ J → J → J / J² → 0`.
  refine IsBaseChange.of_right_exact R'
    (TensorProduct.mapOfCompatibleSMul R' R R J J ∘ₗ TensorProduct.map ψ ψ) ψ
    (Ideal.mapCotangent I J φ h) (f := LinearMap.mul' R I) (g := I.toCotangent.restrictScalars R)
    (f' := LinearMap.mul' R' J) (g' := J.toCotangent.restrictScalars R') ?_ ?_
    (hbc.tensorProduct hbc) hbc (I.exact_mul'_toCotangent R) I.toCotangent_surjective
    (J.exact_mul'_toCotangent R') J.toCotangent_surjective
  · exact TensorProduct.ext' fun x y ↦ Subtype.ext (by simp [hψ])
  · have hφ (x : I) : (⟨φ x, h x.property⟩ : J) = ψ x := Subtype.ext (hψ x).symm
    exact LinearMap.ext fun x ↦ by simp [hφ]

end AlgHom
