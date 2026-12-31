/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RingTheory.GradedAlgebra.CoeffSubalgebra.Away
public import TauCeti.RingTheory.GradedAlgebra.EigenspaceRing.Basic
import TauCeti.RingTheory.Localization.Away.Eigen

/-!
# Homogeneous localizations of the graded ring of eigenspaces

Let `B` be a commutative `E`-algebra with an endomorphism `φ`, let `π : E`, and let
`P = ⨁ₙ B^{φ = πⁿ}` be the graded ring `AlgHom.eigenspaceRing φ π`. Let `f ∈ B^{φ = πᵈ}`, and
write `f Xᵈ` for the corresponding homogeneous element of `P`. This file computes the homogeneous
localization of `P` at `f Xᵈ`: it is the ring of elements of `B[1/f]` fixed by `φ`,

`P_(f Xᵈ) ≃ B[1/f]^{φ = 1}`, `b Xⁿᵈ / (f Xᵈ)ⁿ ↦ b / fⁿ`.

More generally let `L` be a `B`-algebra with a compatible endomorphism `φ'`, in which `f` is
invertible. Then `b Xⁿᵈ / (f Xᵈ)ⁿ ↦ b / fⁿ` defines a homomorphism `P_(f Xᵈ) → L^{φ' = 1}`, natural
in `L`, in `(B, φ)`, and in `f`. For the Fargues–Fontaine curve this is applied to rings `L` of
analytic functions on Frobenius-stable open subsets of `𝒴` on which `f` is invertible.

The same description holds for all eigenspaces of `B[1/f]`: the elements of `B[1/f]^{φ = πᵐ}`,
the sections of the twist `𝒪(m)` over the chart of `f`, are the fractions `b / fⁿ` with
`b ∈ B^{φ = πⁿᵈ⁺ᵐ}`.

Neither `f` nor `π` is assumed to be a nonzerodivisor, and `π` need not be a unit. When `f` is
nilpotent both sides are zero (`HomogeneousLocalization.subsingleton`).

## Main definitions

* `TauCeti.eigenspaceRingAwayLift`: the homomorphism `P_(f Xᵈ) → L^{φ' = 1}`.
* `TauCeti.eigenspaceRingAwayToFixed`: the same homomorphism with values in a ring `S` with a given
  isomorphism `S ≃ L^{φ' = 1}`.
* `TauCeti.eigenspaceRingAwayEquiv`: the isomorphism `P_(f Xᵈ) ≃ B[1/f]^{φ = 1}`.

## Main results

* `TauCeti.eigenspaceRingAwayLift_mk_eq_iff`: the defining property of the image of a fraction.
* `TauCeti.eigenspaceRingAwayLift_awayMap`: compatibility with the overlap maps
  `P_(f) → P_(fg)`.
* `TauCeti.eigenspaceRingAwayLift_map`: compatibility with homomorphisms `(B, φ) → (C, ρ)`.
* `TauCeti.map_eigenspaceRingAwayToFixed`, `TauCeti.eigenspaceRingAwayToFixed_awayMap`:
  compatibility of `TauCeti.eigenspaceRingAwayToFixed` with homomorphisms `L → L'` and with the
  overlap maps.
* `TauCeti.mem_powEigenspace_iff_of_away`: the description of `B[1/f]^{φ = πᵐ}`.

For the powers of `f`, `HomogeneousLocalization.awayMap_pow_bijective` identifies `P_(f)` with
`P_(fᵃ⁺¹)`; by `TauCeti.eigenspaceRingAwayLift_awayMap` this identification is the identity on
`B[1/f]^{φ = 1}`.

## References

* L. Fargues and P. Scholze, *Geometrization of the local Langlands correspondence*,
  arXiv:2102.13459 (2021), Proposition II.2.7 and its proof.
* L. Fargues and J.-M. Fontaine, *Courbes et fibrés vectoriels en théorie de Hodge p-adique*,
  Astérisque 406 (2018).
-/

public section

open Polynomial HomogeneousLocalization

namespace TauCeti

variable {E B L : Type*} [CommRing E] [CommRing B] [CommRing L] [Algebra E B] [Algebra B L]
  [Algebra E L] [IsScalarTower E B L] {φ : B →ₐ[E] B} {φ' : L →ₐ[E] L} {π : E}

/-- **Eigenvectors in a localization.** Let `L` be the localization of `B` away from an element
`f` with `φ f = πᵈ f`, and let `φ'` lift `φ` to `L`. Then `φ' y = πᵐ y` if and only if `y` is a
fraction `b / fⁿ` with `φ b = πⁿᵈ⁺ᵐ b`. -/
theorem mem_powEigenspace_iff_of_away (hφ' : ∀ b, φ' (algebraMap B L b) = algebraMap B L (φ b))
    {d : ℕ} {f : B} (hf : f ∈ φ.powEigenspace π d) [IsLocalization.Away f L] {m : ℕ} {y : L} :
    y ∈ φ'.powEigenspace π m ↔ ∃ n : ℕ, ∃ b ∈ φ.powEigenspace π (n • d + m),
      y * algebraMap B L f ^ n = algebraMap B L b := by
  have h := ringHom_apply_eq_mul_iff_of_away f φ.toRingHom φ'.toRingHom hφ'
    (u := algebraMap E B (π ^ d)) (by simpa [Algebra.smul_def] using hf)
    (algebraMap E B (π ^ m)) y
  simp only [AlgHom.mem_powEigenspace_iff, Algebra.smul_def]
  rw [IsScalarTower.algebraMap_apply E B L]
  refine h.trans ?_
  simp [pow_add, pow_mul', ← map_pow]

variable {d : ℕ} {f : φ.eigenspaceRing π}

/-- The homomorphism `P_(f Xᵈ) → L` takes values in the elements fixed by `φ'`. -/
private theorem apply_awayLift (hφ' : ∀ b, φ' (algebraMap B L b) = algebraMap B L (φ b))
    (hf : f ∈ φ.eigenspaceRingGrade π d) (hu : IsUnit (algebraMap B L ((f : B[X]).coeff d)))
    (z : Away (φ.eigenspaceRingGrade π) f) :
    φ' (coeffSubalgebra.awayLift hf hu z) = coeffSubalgebra.awayLift hf hu z := by
  obtain ⟨n, x, hx, rfl⟩ := Away.mk_surjective _ hf z
  set a := algebraMap B L ((f : B[X]).coeff d)
  set y := coeffSubalgebra.awayLift hf hu (Away.mk _ hf n x hx)
  have hy : y * a ^ n = algebraMap B L ((x : B[X]).coeff (n • d)) :=
    coeffSubalgebra.awayLift_mk_mul_pow hf hu hx
  have ha : φ' a = π ^ d • a := by
    rw [hφ', AlgHom.mem_eigenspaceRing_iff.mp f.property, algebraMap.smul]
  -- `φ'` multiplies both `y aⁿ` and `aⁿ` by `πⁿᵈ`, and the unit `φ' aⁿ` cancels
  refine ((hu.map φ').pow n).mul_left_inj.mp ?_
  calc φ' y * φ' a ^ n = φ' (y * a ^ n) := by rw [map_mul, map_pow]
    _ = π ^ (n • d) • (y * a ^ n) := by
      rw [hy, hφ', AlgHom.mem_eigenspaceRing_iff.mp x.property, algebraMap.smul]
    _ = y * (π ^ d • a) ^ n := by rw [smul_pow, mul_smul_comm, ← pow_mul, smul_eq_mul, mul_comm n]
    _ = y * φ' a ^ n := by rw [ha]

/-- Let `L` be a `B`-algebra with an endomorphism `φ'` compatible with `φ`, in which
`f ∈ B^{φ = πᵈ}` is invertible. This is the homomorphism from the homogeneous localization of
`⨁ₙ B^{φ = πⁿ}` at `f Xᵈ` to `L^{φ' = 1}` that sends `b Xⁿᵈ / (f Xᵈ)ⁿ` to `b / fⁿ`. -/
noncomputable def eigenspaceRingAwayLift
    (hφ' : ∀ b, φ' (algebraMap B L b) = algebraMap B L (φ b))
    (hf : f ∈ φ.eigenspaceRingGrade π d) (hu : IsUnit (algebraMap B L ((f : B[X]).coeff d))) :
    Away (φ.eigenspaceRingGrade π) f →ₐ[E] AlgHom.equalizer φ' (AlgHom.id E L) :=
  (coeffSubalgebra.awayLift hf hu).codRestrict _ fun z ↦
    (AlgHom.mem_equalizer _ _ _).mpr (apply_awayLift hφ' hf hu z)

/-- In `L`, the homomorphism `TauCeti.eigenspaceRingAwayLift` is
`TauCeti.coeffSubalgebra.awayLift`. -/
theorem coe_eigenspaceRingAwayLift (hφ' : ∀ b, φ' (algebraMap B L b) = algebraMap B L (φ b))
    (hf : f ∈ φ.eigenspaceRingGrade π d) (hu : IsUnit (algebraMap B L ((f : B[X]).coeff d)))
    (z : Away (φ.eigenspaceRingGrade π) f) :
    (eigenspaceRingAwayLift hφ' hf hu z : L) = coeffSubalgebra.awayLift hf hu z :=
  (rfl)

/-- The value `y` of `TauCeti.eigenspaceRingAwayLift` at `b Xⁿᵈ / (f Xᵈ)ⁿ` is characterized by
`y fⁿ = b` in `L`. -/
theorem eigenspaceRingAwayLift_mk_eq_iff
    (hφ' : ∀ b, φ' (algebraMap B L b) = algebraMap B L (φ b))
    (hf : f ∈ φ.eigenspaceRingGrade π d) (hu : IsUnit (algebraMap B L ((f : B[X]).coeff d)))
    {n : ℕ} {x : φ.eigenspaceRing π} (hx : x ∈ φ.eigenspaceRingGrade π (n • d))
    {y : AlgHom.equalizer φ' (AlgHom.id E L)} :
    eigenspaceRingAwayLift hφ' hf hu (Away.mk _ hf n x hx) = y ↔
      (y : L) * algebraMap B L ((f : B[X]).coeff d) ^ n =
        algebraMap B L ((x : B[X]).coeff (n • d)) := by
  rw [Subtype.ext_iff, coe_eigenspaceRingAwayLift, coeffSubalgebra.awayLift_mk_eq_iff]

/-- The value of `TauCeti.eigenspaceRingAwayLift` at `b Xⁿᵈ / (f Xᵈ)ⁿ`, multiplied by `fⁿ`,
is `b`. -/
@[simp]
theorem eigenspaceRingAwayLift_mk_mul_pow
    (hφ' : ∀ b, φ' (algebraMap B L b) = algebraMap B L (φ b))
    (hf : f ∈ φ.eigenspaceRingGrade π d) (hu : IsUnit (algebraMap B L ((f : B[X]).coeff d)))
    {n : ℕ} {x : φ.eigenspaceRing π} (hx : x ∈ φ.eigenspaceRingGrade π (n • d)) :
    (eigenspaceRingAwayLift hφ' hf hu (Away.mk _ hf n x hx) : L) *
        algebraMap B L ((f : B[X]).coeff d) ^ n =
      algebraMap B L ((x : B[X]).coeff (n • d)) :=
  (eigenspaceRingAwayLift_mk_eq_iff hφ' hf hu hx).mp rfl

/-- On the degree-zero part `B^{φ = 1}` of `⨁ₙ B^{φ = πⁿ}`, the homomorphism
`TauCeti.eigenspaceRingAwayLift` is the map `B → L`. -/
@[simp]
theorem coe_eigenspaceRingAwayLift_algebraMap
    (hφ' : ∀ b, φ' (algebraMap B L b) = algebraMap B L (φ b))
    (hf : f ∈ φ.eigenspaceRingGrade π d) (hu : IsUnit (algebraMap B L ((f : B[X]).coeff d)))
    (a : φ.eigenspaceRingGrade π 0) :
    (eigenspaceRingAwayLift hφ' hf hu
        ((algebraMap (φ.eigenspaceRingGrade π 0) (Away (φ.eigenspaceRingGrade π) f) : _ →+* _)
          a) : L) =
      algebraMap B L (((a : φ.eigenspaceRing π) : B[X]).coeff 0) := by
  rw [coe_eigenspaceRingAwayLift, coeffSubalgebra.awayLift_algebraMap]

/-- **Overlaps.** Let `x = f * g`, let `f` be invertible in `L` and `x` in `L'`, and let
`ψ : L → L'` be a homomorphism of `B`-algebras. The overlap map `P_(f) → P_(x)` followed by
`P_(x) → L'` is `P_(f) → L` followed by `ψ`. So when `L = B[1/f]` and `L' = B[1/x]`, the overlap map
is the restriction of `ψ` to fixed elements. -/
theorem eigenspaceRingAwayLift_awayMap {L' : Type*} [CommRing L'] [Algebra B L'] [Algebra E L']
    [IsScalarTower E B L'] {φ'' : L' →ₐ[E] L'} {e m : ℕ} {g x : φ.eigenspaceRing π}
    (hφ' : ∀ b, φ' (algebraMap B L b) = algebraMap B L (φ b))
    (hφ'' : ∀ b, φ'' (algebraMap B L' b) = algebraMap B L' (φ b)) (ψ : L →ₐ[B] L')
    (hf : f ∈ φ.eigenspaceRingGrade π d) (hg : g ∈ φ.eigenspaceRingGrade π e)
    (hxm : x ∈ φ.eigenspaceRingGrade π m) (hx : x = f * g)
    (hu : IsUnit (algebraMap B L ((f : B[X]).coeff d)))
    (hux : IsUnit (algebraMap B L' ((x : B[X]).coeff m)))
    (z : Away (φ.eigenspaceRingGrade π) f) :
    (eigenspaceRingAwayLift hφ'' hxm hux (awayMap (φ.eigenspaceRingGrade π) hg hx z) : L') =
      ψ (eigenspaceRingAwayLift hφ' hf hu z) := by
  rw [coe_eigenspaceRingAwayLift, coe_eigenspaceRingAwayLift, coeffSubalgebra.map_awayLift,
    coeffSubalgebra.awayLift_awayMap hf hg hxm hx]

/-- **Change of rings.** Let `ψ : B → C` commute with the endomorphisms `φ` and `ρ`, and let
`ψ' : L → L'` lift `ψ`. The map of homogeneous localizations induced by `ψ`, followed by the
homomorphism to `L'`, is the homomorphism to `L` followed by `ψ'`. -/
theorem eigenspaceRingAwayLift_map {C L' : Type*} [CommRing C] [CommRing L'] [Algebra E C]
    [Algebra C L'] [Algebra E L'] [IsScalarTower E C L'] {ρ : C →ₐ[E] C} {ρ' : L' →ₐ[E] L'}
    (hφ' : ∀ b, φ' (algebraMap B L b) = algebraMap B L (φ b))
    (hρ' : ∀ c, ρ' (algebraMap C L' c) = algebraMap C L' (ρ c))
    (ψ : B →ₐ[E] C) (hψ : ρ.comp ψ = ψ.comp φ) (ψ' : L →+* L')
    (hψ' : ∀ b, ψ' (algebraMap B L b) = algebraMap C L' (ψ b))
    (hf : f ∈ φ.eigenspaceRingGrade π d)
    (hu : IsUnit (algebraMap B L ((f : B[X]).coeff d)))
    (hu' : IsUnit (algebraMap C L' ((AlgHom.eigenspaceRingMap π ψ hψ f : C[X]).coeff d)))
    (z : Away (φ.eigenspaceRingGrade π) f) :
    (eigenspaceRingAwayLift hρ'
        (Graded.map_mem (AlgHom.eigenspaceRingMap π ψ hψ).toGradedRingHom hf) hu'
        (Away.map (AlgHom.eigenspaceRingMap π ψ hψ).toGradedRingHom f z) : L') =
      ψ' (eigenspaceRingAwayLift hφ' hf hu z) := by
  rw [coe_eigenspaceRingAwayLift, coe_eigenspaceRingAwayLift]
  exact coeffSubalgebra.awayLift_map (AlgHom.eigenspaceRingMap π ψ hψ).toGradedRingHom ψ'
    (fun n x _ ↦ by simpa using hψ' ((x : B[X]).coeff n)) hf hu hu' z

/-! ### Homomorphisms to a ring identified with the fixed elements -/

section ToFixed

variable {S : Type*} [CommRing S] (e : S ≃+* AlgHom.equalizer φ' (AlgHom.id E L))

/-- The homomorphism `TauCeti.eigenspaceRingAwayLift` followed by the inverse of an isomorphism
`e : S ≃ L^{φ' = 1}`: it sends `b Xⁿᵈ / (f Xᵈ)ⁿ` to the element of `S` corresponding to `b / fⁿ`.
In the applications `S` is the ring of functions on an open of a quotient by Frobenius. -/
noncomputable def eigenspaceRingAwayToFixed
    (hφ' : ∀ b, φ' (algebraMap B L b) = algebraMap B L (φ b))
    (hf : f ∈ φ.eigenspaceRingGrade π d) (hu : IsUnit (algebraMap B L ((f : B[X]).coeff d))) :
    Away (φ.eigenspaceRingGrade π) f →+* S :=
  (e.symm : _ →+* S).comp (eigenspaceRingAwayLift hφ' hf hu).toRingHom

@[simp]
theorem apply_eigenspaceRingAwayToFixed
    (hφ' : ∀ b, φ' (algebraMap B L b) = algebraMap B L (φ b))
    (hf : f ∈ φ.eigenspaceRingGrade π d) (hu : IsUnit (algebraMap B L ((f : B[X]).coeff d)))
    (z : Away (φ.eigenspaceRingGrade π) f) :
    e (eigenspaceRingAwayToFixed e hφ' hf hu z) = eigenspaceRingAwayLift hφ' hf hu z :=
  e.apply_symm_apply _

/-- The value `s` of `TauCeti.eigenspaceRingAwayToFixed` at `b Xⁿᵈ / (f Xᵈ)ⁿ` is characterized by
`s fⁿ = b` in `L`. -/
theorem eigenspaceRingAwayToFixed_mk_eq_iff
    (hφ' : ∀ b, φ' (algebraMap B L b) = algebraMap B L (φ b))
    (hf : f ∈ φ.eigenspaceRingGrade π d) (hu : IsUnit (algebraMap B L ((f : B[X]).coeff d)))
    {n : ℕ} {x : φ.eigenspaceRing π} (hx : x ∈ φ.eigenspaceRingGrade π (n • d)) {s : S} :
    eigenspaceRingAwayToFixed e hφ' hf hu (Away.mk _ hf n x hx) = s ↔
      (e s : L) * algebraMap B L ((f : B[X]).coeff d) ^ n =
        algebraMap B L ((x : B[X]).coeff (n • d)) := by
  rw [← e.injective.eq_iff, apply_eigenspaceRingAwayToFixed, eigenspaceRingAwayLift_mk_eq_iff]

/-- On the degree-zero part `B^{φ = 1}`, the homomorphism `TauCeti.eigenspaceRingAwayToFixed` is
the map `B → L`. -/
theorem eigenspaceRingAwayToFixed_algebraMap_eq_iff
    (hφ' : ∀ b, φ' (algebraMap B L b) = algebraMap B L (φ b))
    (hf : f ∈ φ.eigenspaceRingGrade π d) (hu : IsUnit (algebraMap B L ((f : B[X]).coeff d)))
    (a : φ.eigenspaceRingGrade π 0) {s : S} :
    eigenspaceRingAwayToFixed e hφ' hf hu
        ((algebraMap (φ.eigenspaceRingGrade π 0) (Away (φ.eigenspaceRingGrade π) f) : _ →+* _)
          a) = s ↔
      (e s : L) = algebraMap B L (((a : φ.eigenspaceRing π) : B[X]).coeff 0) := by
  rw [← e.injective.eq_iff, apply_eigenspaceRingAwayToFixed, Subtype.ext_iff,
    coe_eigenspaceRingAwayLift_algebraMap, eq_comm]

/-- **Change of target.** Let `ψ : L → L'` be a homomorphism of rings over `B` and let `σ : S → S'`
be the homomorphism corresponding to it under isomorphisms `S ≃ L^{φ' = 1}` and `S' ≃ L'^{φ'' = 1}`.
Then `P_(f) → S` followed by `σ` is `P_(f) → S'`. In the applications `σ` is the restriction of
functions to a smaller open. -/
theorem map_eigenspaceRingAwayToFixed {L' S' : Type*} [CommRing L'] [Algebra B L'] [Algebra E L']
    [IsScalarTower E B L'] [CommRing S'] {φ'' : L' →ₐ[E] L'}
    (e' : S' ≃+* AlgHom.equalizer φ'' (AlgHom.id E L'))
    (hφ' : ∀ b, φ' (algebraMap B L b) = algebraMap B L (φ b))
    (hφ'' : ∀ b, φ'' (algebraMap B L' b) = algebraMap B L' (φ b)) (ψ : L →+* L')
    (hψ : ∀ b, ψ (algebraMap B L b) = algebraMap B L' b) (σ : S →+* S')
    (hσ : ∀ s, (e' (σ s) : L') = ψ (e s))
    (hf : f ∈ φ.eigenspaceRingGrade π d) (hu : IsUnit (algebraMap B L ((f : B[X]).coeff d)))
    (z : Away (φ.eigenspaceRingGrade π) f) :
    σ (eigenspaceRingAwayToFixed e hφ' hf hu z) =
      eigenspaceRingAwayToFixed e' hφ'' hf (by simpa only [hψ] using hu.map ψ) z := by
  refine e'.injective (Subtype.ext ?_)
  rw [hσ, apply_eigenspaceRingAwayToFixed, apply_eigenspaceRingAwayToFixed,
    coe_eigenspaceRingAwayLift, coe_eigenspaceRingAwayLift]
  exact coeffSubalgebra.map_awayLift { ψ with commutes' := hψ } hf hu z

/-- **Overlaps.** For a product `x = f * g` that is invertible in `L`, the homomorphisms
`TauCeti.eigenspaceRingAwayToFixed` for `f` and `x` are compatible with the overlap map
`P_(f) → P_(x)`. -/
theorem eigenspaceRingAwayToFixed_awayMap {k m : ℕ} {g x : φ.eigenspaceRing π}
    (hφ' : ∀ b, φ' (algebraMap B L b) = algebraMap B L (φ b))
    (hf : f ∈ φ.eigenspaceRingGrade π d) (hg : g ∈ φ.eigenspaceRingGrade π k)
    (hxm : x ∈ φ.eigenspaceRingGrade π m) (hx : x = f * g)
    (hu : IsUnit (algebraMap B L ((f : B[X]).coeff d)))
    (hux : IsUnit (algebraMap B L ((x : B[X]).coeff m)))
    (z : Away (φ.eigenspaceRingGrade π) f) :
    eigenspaceRingAwayToFixed e hφ' hxm hux (awayMap (φ.eigenspaceRingGrade π) hg hx z) =
      eigenspaceRingAwayToFixed e hφ' hf hu z := by
  refine e.injective (Subtype.ext ?_)
  rw [apply_eigenspaceRingAwayToFixed, apply_eigenspaceRingAwayToFixed]
  exact eigenspaceRingAwayLift_awayMap hφ' hφ' (AlgHom.id B L) hf hg hxm hx hu hux z

end ToFixed

section IsLocalization

variable [IsLocalization.Away ((f : B[X]).coeff d) L]

/-- When `L` is the localization `B[1/f]`, the homomorphism `P_(f Xᵈ) → B[1/f]^{φ = 1}` is
bijective. -/
theorem eigenspaceRingAwayLift_bijective
    (hφ' : ∀ b, φ' (algebraMap B L b) = algebraMap B L (φ b))
    (hf : f ∈ φ.eigenspaceRingGrade π d) (hu : IsUnit (algebraMap B L ((f : B[X]).coeff d))) :
    Function.Bijective (eigenspaceRingAwayLift hφ' hf hu) := by
  refine ⟨?_, fun y ↦ ?_⟩
  · rw [eigenspaceRingAwayLift, AlgHom.injective_codRestrict]
    exact coeffSubalgebra.awayLift_injective hf hu
  have hy : (y : L) ∈ φ'.powEigenspace π 0 := (AlgHom.toSubmodule_equalizer_id φ' π).le y.property
  obtain ⟨z, hz⟩ := (coeffSubalgebra.mem_range_awayLift_iff hf hu).mpr
    (by simpa only [add_zero] using
      (mem_powEigenspace_iff_of_away hφ' (mem_coeffSubalgebra_iff.mp f.property d)).mp hy)
  exact ⟨z, Subtype.ext ((coe_eigenspaceRingAwayLift hφ' hf hu z).trans hz)⟩

/-- **The homogeneous localizations of `⨁ₙ B^{φ = πⁿ}`.** For `f ∈ B^{φ = πᵈ}`, the homogeneous
localization at `f Xᵈ` is isomorphic to the ring `B[1/f]^{φ = 1}` of fixed elements of the
localization `L = B[1/f]`: the fraction `b Xⁿᵈ / (f Xᵈ)ⁿ` corresponds to `b / fⁿ`. -/
noncomputable def eigenspaceRingAwayEquiv
    (hφ' : ∀ b, φ' (algebraMap B L b) = algebraMap B L (φ b))
    (hf : f ∈ φ.eigenspaceRingGrade π d) :
    Away (φ.eigenspaceRingGrade π) f ≃ₐ[E] AlgHom.equalizer φ' (AlgHom.id E L) :=
  AlgEquiv.ofBijective
    (eigenspaceRingAwayLift hφ' hf (IsLocalization.Away.algebraMap_isUnit _))
    (eigenspaceRingAwayLift_bijective hφ' hf _)

/-- The isomorphism `TauCeti.eigenspaceRingAwayEquiv` is given by
`TauCeti.eigenspaceRingAwayLift`. -/
@[simp]
theorem eigenspaceRingAwayEquiv_apply
    (hφ' : ∀ b, φ' (algebraMap B L b) = algebraMap B L (φ b))
    (hf : f ∈ φ.eigenspaceRingGrade π d) (z : Away (φ.eigenspaceRingGrade π) f) :
    eigenspaceRingAwayEquiv hφ' hf z =
      eigenspaceRingAwayLift hφ' hf (IsLocalization.Away.algebraMap_isUnit _) z :=
  (rfl)

/-- The inverse of `TauCeti.eigenspaceRingAwayEquiv` sends a fixed element `y` of `B[1/f]` with
`y fⁿ = b`, for `b ∈ B^{φ = πⁿᵈ}`, to `b Xⁿᵈ / (f Xᵈ)ⁿ`. -/
theorem eigenspaceRingAwayEquiv_symm_apply_of_mul_pow_eq
    (hφ' : ∀ b, φ' (algebraMap B L b) = algebraMap B L (φ b))
    (hf : f ∈ φ.eigenspaceRingGrade π d) {n : ℕ} {b : B} (hb : b ∈ φ.powEigenspace π (n • d))
    {y : AlgHom.equalizer φ' (AlgHom.id E L)}
    (hy : (y : L) * algebraMap B L ((f : B[X]).coeff d) ^ n = algebraMap B L b) :
    (eigenspaceRingAwayEquiv hφ' hf).symm y =
      Away.mk _ hf n (coeffSubalgebra.monomial _ _ b hb)
        (coeffSubalgebra.monomial_mem_grade _ _ _) := by
  rw [AlgEquiv.symm_apply_eq, eigenspaceRingAwayEquiv_apply, eq_comm,
    eigenspaceRingAwayLift_mk_eq_iff]
  simpa using hy

end IsLocalization

end TauCeti
