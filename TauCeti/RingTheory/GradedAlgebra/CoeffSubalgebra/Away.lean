/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RingTheory.GradedAlgebra.CoeffSubalgebra.Basic
public import TauCeti.RingTheory.GradedAlgebra.HomogeneousLocalization.Basic

/-!
# Homogeneous localizations of the graded algebra of a graded family of submodules

Let `B` be a commutative `R`-algebra and `M : ℕ → Submodule R B` a graded family of submodules, and
let `f Xᵈ`, with `f ∈ M d`, be a homogeneous element of the graded algebra
`TauCeti.coeffSubalgebra M = ⨁ₙ Mₙ Xⁿ`. Let `L` be a `B`-algebra in which `f` is invertible.
Evaluation at `X = 1` induces an `R`-algebra homomorphism

`(⨁ₙ Mₙ Xⁿ)_(f Xᵈ) → L`, `b Xⁿᵈ / (f Xᵈ)ⁿ ↦ b / fⁿ`,

whose image consists of the fractions `b / fⁿ` with `b ∈ M (n d)`. It is injective when `L` is the
localization of `B` away from `f`. So the homogeneous localization at `f Xᵈ`, the coordinate ring
of the chart `D₊(f Xᵈ)` of `Proj` when `d > 0`, is a subring of `B[1/f]`.

A homogeneous element `F` of degree `d` is `f Xᵈ` for its coefficient `f = F.coeff d`, and
the statements are about `F`.

## Main definitions

* `TauCeti.coeffSubalgebra.awayLift`: the homomorphism `b Xⁿᵈ / (f Xᵈ)ⁿ ↦ b / fⁿ`.

## Main results

* `TauCeti.coeffSubalgebra.awayLift_mk_eq_iff`: the defining property of the image of a fraction.
* `TauCeti.coeffSubalgebra.awayLift_algebraMap`: the values on the degree-zero part.
* `TauCeti.coeffSubalgebra.mem_range_awayLift_iff`: the image is the set of fractions `b / fⁿ` with
  `b ∈ M (n d)`.
* `TauCeti.coeffSubalgebra.awayLift_injective`: injectivity when `L` is `B[1/f]`.
* `TauCeti.coeffSubalgebra.awayLift_awayMap`, `TauCeti.coeffSubalgebra.map_awayLift` and
  `TauCeti.coeffSubalgebra.awayLift_map`: compatibility with the overlap maps
  between charts, with maps in `L`, and with graded ring homomorphisms.
-/

public section

open Polynomial HomogeneousLocalization

namespace TauCeti.coeffSubalgebra

variable {R B L : Type*} [CommRing R] [CommRing B] [CommRing L] [Algebra R B] [Algebra B L]
  [Algebra R L] [IsScalarTower R B L] {M : ℕ → Submodule R B} [SetLike.GradedMonoid M]
  {d : ℕ} {f : coeffSubalgebra M}

/-- Evaluation at `X = 1` followed by `B → L` sends a homogeneous element to the image of its
coefficient. -/
private theorem algebraMap_evalOne {n : ℕ} {x : coeffSubalgebra M} (hx : x ∈ grade M n) :
    ((IsScalarTower.toAlgHom R B L).comp (evalOne M)).toRingHom x =
      algebraMap B L ((x : B[X]).coeff n) := by
  simp [evalOne_apply, eval_one_of_mem_grade hx]

/-- For a homogeneous element `f Xᵈ` of `⨁ₙ Mₙ Xⁿ` such that `f` is invertible in the `B`-algebra
`L`, the homomorphism from the homogeneous localization at `f Xᵈ` to `L` sending
`b Xⁿᵈ / (f Xᵈ)ⁿ` to `b / fⁿ`. -/
noncomputable def awayLift (hf : f ∈ grade M d)
    (hu : IsUnit (algebraMap B L ((f : B[X]).coeff d))) : Away (grade M) f →ₐ[R] L where
  __ := Away.lift (grade M) ((IsScalarTower.toAlgHom R B L).comp (evalOne M)).toRingHom
    (f := f) (by rwa [algebraMap_evalOne hf])
  commutes' r := by
    simp [HomogeneousLocalization.algebraMap_eq_comp, ← HomogeneousLocalization.algebraMap_eq]

/-- `TauCeti.coeffSubalgebra.awayLift` is the lift `HomogeneousLocalization.Away.lift` of evaluation
at `X = 1` followed by `B → L`. -/
theorem awayLift_apply (hf : f ∈ grade M d)
    (hu : IsUnit (algebraMap B L ((f : B[X]).coeff d))) (z : Away (grade M) f) :
    awayLift hf hu z = Away.lift (grade M)
      ((IsScalarTower.toAlgHom R B L).comp (evalOne M)).toRingHom (f := f)
      (by simpa [evalOne_apply, eval_one_of_mem_grade hf] using hu) z := by
  rw [awayLift, AlgHom.coe_mk]

/-- On the degree-zero part, `TauCeti.coeffSubalgebra.awayLift` is the map `M₀ → L`. -/
@[simp]
theorem awayLift_algebraMap (hf : f ∈ grade M d)
    (hu : IsUnit (algebraMap B L ((f : B[X]).coeff d))) (a : grade M 0) :
    awayLift hf hu ((algebraMap (grade M 0) (Away (grade M) f) : _ →+* _) a) =
      algebraMap B L (((a : coeffSubalgebra M) : B[X]).coeff 0) := by
  rw [awayLift_apply, Away.lift_algebraMap, algebraMap_evalOne a.property]

/-- The value `y` of `TauCeti.coeffSubalgebra.awayLift` at `b Xⁿᵈ / (f Xᵈ)ⁿ` is characterized by
`y fⁿ = b`. -/
theorem awayLift_mk_eq_iff (hf : f ∈ grade M d)
    (hu : IsUnit (algebraMap B L ((f : B[X]).coeff d))) {n : ℕ} {x : coeffSubalgebra M}
    (hx : x ∈ grade M (n • d)) {y : L} :
    awayLift hf hu (Away.mk _ hf n x hx) = y ↔
      y * algebraMap B L ((f : B[X]).coeff d) ^ n = algebraMap B L ((x : B[X]).coeff (n • d)) := by
  rw [awayLift_apply, Away.lift_mk, algebraMap_evalOne hx, Units.mul_inv_eq_iff_eq_mul,
    Units.val_pow_eq_pow_val, IsUnit.unit_spec, algebraMap_evalOne hf]
  exact eq_comm

/-- The value of `TauCeti.coeffSubalgebra.awayLift` at `b Xⁿᵈ / (f Xᵈ)ⁿ`, multiplied by `fⁿ`,
is `b`. -/
@[simp]
theorem awayLift_mk_mul_pow (hf : f ∈ grade M d)
    (hu : IsUnit (algebraMap B L ((f : B[X]).coeff d))) {n : ℕ} {x : coeffSubalgebra M}
    (hx : x ∈ grade M (n • d)) :
    awayLift hf hu (Away.mk _ hf n x hx) * algebraMap B L ((f : B[X]).coeff d) ^ n =
      algebraMap B L ((x : B[X]).coeff (n • d)) :=
  (awayLift_mk_eq_iff hf hu hx).mp rfl

/-- The image of `TauCeti.coeffSubalgebra.awayLift` consists of the fractions `b / fⁿ` with
`b ∈ M (n d)`. -/
theorem mem_range_awayLift_iff (hf : f ∈ grade M d)
    (hu : IsUnit (algebraMap B L ((f : B[X]).coeff d))) {y : L} :
    y ∈ (awayLift hf hu).range ↔ ∃ n : ℕ, ∃ b ∈ M (n • d),
      y * algebraMap B L ((f : B[X]).coeff d) ^ n = algebraMap B L b := by
  rw [AlgHom.mem_range]
  constructor
  · rintro ⟨z, rfl⟩
    obtain ⟨n, x, hx, rfl⟩ := Away.mk_surjective _ hf z
    exact ⟨n, _, mem_coeffSubalgebra_iff.mp x.property _, awayLift_mk_mul_pow hf hu hx⟩
  · rintro ⟨n, b, hb, h⟩
    exact ⟨Away.mk _ hf n (monomial M _ b hb) (monomial_mem_grade _ _ _),
      (awayLift_mk_eq_iff hf hu _).mpr (by simpa using h)⟩

/-- When `L` is the localization of `B` away from `f`, the homogeneous localization at `f Xᵈ`
embeds in `L`. -/
theorem awayLift_injective [IsLocalization.Away ((f : B[X]).coeff d) L] (hf : f ∈ grade M d)
    (hu : IsUnit (algebraMap B L ((f : B[X]).coeff d))) :
    Function.Injective (awayLift hf hu) := by
  refine (injective_iff_map_eq_zero _).mpr fun z hz ↦ ?_
  obtain ⟨n, x, hx, rfl⟩ := Away.mk_surjective _ hf z
  rw [awayLift_mk_eq_iff, zero_mul, eq_comm,
    IsLocalization.map_eq_zero_iff (Submonoid.powers ((f : B[X]).coeff d))] at hz
  obtain ⟨⟨_, k, rfl⟩, hk⟩ := hz
  refine (Away.mk_eq_zero_iff hf hx).mpr ⟨k, Subtype.ext ?_⟩
  rw [MulMemClass.coe_mul, SubmonoidClass.coe_pow, ← mem_grade_iff_monomial_coeff.mp hf,
    ← mem_grade_iff_monomial_coeff.mp hx, monomial_pow, monomial_mul_monomial, hk, map_zero,
    ZeroMemClass.coe_zero]

/-- `TauCeti.coeffSubalgebra.awayLift` is compatible with the overlap map from the homogeneous
localization at `f` to the one at a product `x = f * g`. -/
theorem awayLift_awayMap {e m : ℕ} {g x : coeffSubalgebra M} (hf : f ∈ grade M d)
    (hg : g ∈ grade M e) (hxm : x ∈ grade M m) (hx : x = f * g)
    (hu : IsUnit (algebraMap B L ((f : B[X]).coeff d)))
    (hux : IsUnit (algebraMap B L ((x : B[X]).coeff m))) (z : Away (grade M) f) :
    awayLift hxm hux (awayMap (grade M) hg hx z) = awayLift hf hu z := by
  rw [awayLift_apply, awayLift_apply, ← RingHom.comp_apply, Away.lift_comp_awayMap]

/-- `TauCeti.coeffSubalgebra.awayLift` is compatible with homomorphisms `L → L'` of
`B`-algebras. -/
@[simp]
theorem map_awayLift {L' : Type*} [CommRing L'] [Algebra B L'] [Algebra R L']
    [IsScalarTower R B L'] (ψ : L →ₐ[B] L') (hf : f ∈ grade M d)
    (hu : IsUnit (algebraMap B L ((f : B[X]).coeff d))) (z : Away (grade M) f) :
    ψ (awayLift hf hu z) = awayLift hf (by simpa only [ψ.commutes] using hu.map ψ) z := by
  obtain ⟨n, x, hx, rfl⟩ := Away.mk_surjective _ hf z
  refine ((awayLift_mk_eq_iff hf _ hx).mpr ?_).symm
  simpa only [map_mul, map_pow, ψ.commutes] using congrArg ψ (awayLift_mk_mul_pow hf hu hx)

/-- `TauCeti.coeffSubalgebra.awayLift` is compatible with graded ring homomorphisms
`F : ⨁ₙ Mₙ Xⁿ → ⨁ₙ Nₙ Xⁿ`: here `ψ : L → L'` is a ring homomorphism compatible with the action of
`F` on coefficients of homogeneous elements. The coefficient rings `R` and `S` may differ. -/
theorem awayLift_map {S C L' : Type*} [CommRing S] [CommRing C] [CommRing L'] [Algebra S C]
    [Algebra C L'] [Algebra S L'] [IsScalarTower S C L'] {N : ℕ → Submodule S C}
    [SetLike.GradedMonoid N] (F : grade M →+*ᵍ grade N) (ψ : L →+* L')
    (hψ : ∀ n, ∀ x ∈ grade M n,
      ψ (algebraMap B L ((x : B[X]).coeff n)) = algebraMap C L' ((F x : C[X]).coeff n))
    (hf : f ∈ grade M d)
    (hu : IsUnit (algebraMap B L ((f : B[X]).coeff d)))
    (hu' : IsUnit (algebraMap C L' ((F f : C[X]).coeff d))) (z : Away (grade M) f) :
    awayLift (Graded.map_mem F hf) hu' (Away.map F f z) = ψ (awayLift hf hu z) := by
  obtain ⟨n, x, hx, rfl⟩ := Away.mk_surjective _ hf z
  have h := congrArg ψ (awayLift_mk_mul_pow hf hu hx)
  rw [map_mul, map_pow, hψ _ _ hf, hψ _ _ hx] at h
  rw [Away.map_mk]
  exact (awayLift_mk_eq_iff _ hu' _).mpr h

end TauCeti.coeffSubalgebra
