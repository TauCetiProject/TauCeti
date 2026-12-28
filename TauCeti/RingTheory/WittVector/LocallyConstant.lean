/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.RingTheory.WittVector.Complete
public import TauCeti.Algebra.Regular.SMul
public import TauCeti.RingTheory.WittVector.PadicInt
public import TauCeti.Topology.LocallyConstant.CharP

import TauCeti.RingTheory.WittVector.Defs
import TauCeti.RingTheory.WittVector.MapEquiv
import TauCeti.RingTheory.WittVector.Units
import TauCeti.Topology.LocallyConstant.Basic

/-!
# Witt vectors of locally constant functions to a perfect ring

Let `ℓ` be a prime and `R` a perfect ring of characteristic `ℓ`, such as `𝔽_ℓ`. For a topological
space `X`, the ring `LC(X, R)` of locally constant functions `X → R` is again perfect of
characteristic `ℓ` (or zero), so its ring of `ℓ`-typical Witt vectors `W(LC(X, R))` has no
`ℓ`-torsion, and a Witt vector is a multiple of `ℓ ^ k` exactly when its first `k` coordinates
vanish. The Witt vectors are a `ℤ_ℓ`-algebra through `ℤ_ℓ → W(R) → W(LC(X, R))`, whose second map is
induced by the constant functions.

## Main definitions

* `WittVector.instAlgebraPadicIntLocallyConstant`: the `ℤ_ℓ`-algebra `W(LC(X, R))`.
* `LocallyConstant.wittComap ℓ f`: the pull-back `W(LC(Y, R)) → W(LC(X, R))` along a continuous
  map `f : X → Y`, a map of `ℤ_ℓ`-algebras.
* `LocallyConstant.truncateWitt ℓ X k`: truncation of Witt vectors to length `k`, pointwise on `X`,
  a ring homomorphism `W(LC(X, R)) → LC(X, W_k(R))`.

## Main results

* `WittVector.isSMulRegular_locallyConstant`: `W(LC(X, R))` has no `ℓ ^ k`-torsion; it is enough
  here that `R` is reduced.
* `WittVector.exists_pow_mul_eq_iff_locallyConstant`: the multiples of `ℓ ^ k` in `W(LC(X, R))`
  are the Witt vectors whose first `k` coordinates vanish.
* `WittVector.isSMulReductionMod_coeff_zero_locallyConstant` and
  `LocallyConstant.isSMulReductionMod_truncateWitt`: the zeroth coordinate and the truncation to
  length `k` are reductions modulo `ℓ` and modulo `ℓ ^ k`.
* `LocallyConstant.truncateWitt_surjective`: truncation is onto, for every commutative ring `R`.
* `LocallyConstant.truncateWitt_wittComap`: truncation commutes with pull-back.

## Provenance

Adapted from `grh-lean`, https://github.com/lsernau/grh-lean at commit
`72fead102f663d5c7a407964a13dc0cf9d977207`, file
`src/Lib/Cohomology/Etale/EllAdicCohomology.lean` (the algebra behind `New.Variety.ellAdicCoeff`
and `New.Variety.exists_ellAdicCoeff_modShortExact_pow`); Apache 2.0, Copyright 2026 Anthropic,
PBC.
-/

public section

open TauCeti

namespace WittVector

variable (ℓ : ℕ) [Fact ℓ.Prime]

local notation "𝕎" => WittVector ℓ

variable {X : Type*} [TopologicalSpace X] {R : Type*} [CommRing R]

/-- A Witt vector of `LC(X, R)` is a multiple of `ℓ ^ k` exactly when its first `k` coordinates
vanish. -/
theorem exists_pow_mul_eq_iff_locallyConstant [CharP R ℓ] [PerfectRing R ℓ] (k : ℕ)
    (x : 𝕎 (LocallyConstant X R)) :
    (∃ z, (ℓ : 𝕎 (LocallyConstant X R)) ^ k * z = x) ↔ ∀ i < k, x.coeff i = 0 := by
  rcases isEmpty_or_nonempty X with hX | hX
  · exact ⟨fun _ _ _ ↦ Subsingleton.elim _ _, fun _ ↦ ⟨0, Subsingleton.elim _ _⟩⟩
  · rw [← mem_span_p_pow_iff_le_coeff_eq_zero, Ideal.mem_span_singleton']
    simp only [mul_comm]

section Algebra

variable [CharP R ℓ]

/-- The `ℤ_ℓ`-algebra structure of `W(LC(X, R))`: the structure map is
`TauCeti.WittVector.padicIntHom : ℤ_ℓ → W(R)` followed by the map `W(R) → W(LC(X, R))` induced by
the constant functions. -/
noncomputable instance instAlgebraPadicIntLocallyConstant :
    Algebra ℤ_[ℓ] (𝕎 (LocallyConstant X R)) :=
  ((WittVector.map LocallyConstant.constRingHom).comp
    (TauCeti.WittVector.padicIntHom ℓ R)).toAlgebra

/-- The structure map `ℤ_ℓ → W(LC(X, R))` is the structure map `ℤ_ℓ → W(R)` followed by the map
induced by the constant functions. -/
theorem algebraMap_locallyConstant (r : ℤ_[ℓ]) :
    algebraMap ℤ_[ℓ] (𝕎 (LocallyConstant X R)) r =
      WittVector.map LocallyConstant.constRingHom (TauCeti.WittVector.padicIntHom ℓ R r) :=
  rfl

/-- Multiplication by `ℓ ^ k` on the `ℤ_ℓ`-module `W(LC(X, R))` is multiplication by the Witt
vector `ℓ ^ k`. -/
theorem pow_smul_locallyConstant (k : ℕ) (x : 𝕎 (LocallyConstant X R)) :
    (ℓ : ℤ_[ℓ]) ^ k • x = (ℓ : 𝕎 (LocallyConstant X R)) ^ k * x := by
  rw [Algebra.smul_def, map_pow, map_natCast]

/-- If `R` is reduced, multiplication by `ℓ ^ k` on the `ℤ_ℓ`-module `W(LC(X, R))` is injective. -/
theorem isSMulRegular_locallyConstant [IsReduced R] (k : ℕ) :
    IsSMulRegular (𝕎 (LocallyConstant X R)) ((ℓ : ℤ_[ℓ]) ^ k) := fun x y hxy ↦ by
  have hreg := (isRegular_iff_mem_nonZeroDivisors.2
    (p_mem_nonZeroDivisors_of_isReduced (p := ℓ) (R := LocallyConstant X R))).pow k
  exact hreg.left (by simpa only [pow_smul_locallyConstant] using hxy)

variable [PerfectRing R ℓ]

/-- The zeroth Witt coordinate `W(LC(X, R)) → LC(X, R)` is a reduction modulo `ℓ`: it is
onto, and its kernel is the multiples of `ℓ`. -/
theorem isSMulReductionMod_coeff_zero_locallyConstant :
    IsSMulReductionMod (ℓ : ℤ_[ℓ]) fun x : 𝕎 (LocallyConstant X R) ↦ x.coeff 0 := by
  refine (isSMulReductionMod_iff _ _).2 ⟨constantCoeff_surjective ℓ, fun x ↦ ?_⟩
  have hsmul (y : 𝕎 (LocallyConstant X R)) : (ℓ : ℤ_[ℓ]) • y = ℓ * y := by
    simpa using pow_smul_locallyConstant ℓ 1 y
  have h := exists_pow_mul_eq_iff_locallyConstant ℓ 1 x
  simp only [pow_one, Nat.lt_one_iff, forall_eq] at h
  simp only [Set.mem_range, hsmul]
  exact h.symm

end Algebra

end WittVector

namespace LocallyConstant

open WittVector

variable (ℓ : ℕ) [Fact ℓ.Prime]

local notation "𝕎" => WittVector ℓ

variable {R : Type*} [CommRing R]

section Comap

variable [CharP R ℓ]

/-- Pulling back along a continuous map `f : X → Y` is a map of `ℤ_ℓ`-algebras
`W(LC(Y, R)) → W(LC(X, R))`. -/
noncomputable def wittComap {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y]
    (f : C(X, Y)) :
    𝕎 (LocallyConstant Y R) →ₐ[ℤ_[ℓ]] 𝕎 (LocallyConstant X R) :=
  -- pulling back a constant function gives the same constant function
  (LocallyConstant.comapRingHom f).wittVectorMapAlgHom fun _ ↦
    WittVector.ext fun _ ↦ LocallyConstant.ext fun _ ↦ rfl

/-- The pull-back `wittComap ℓ f` pulls back the coordinates along `f`. -/
@[simp]
theorem coeff_wittComap {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y]
    (f : C(X, Y)) (x : 𝕎 (LocallyConstant Y R)) (n : ℕ) :
    (wittComap ℓ f x).coeff n = (x.coeff n).comap f := by
  ext a
  simp [wittComap]

/-- Pulling back along the identity is the identity. -/
@[simp]
theorem wittComap_id {X : Type*} [TopologicalSpace X] :
    wittComap ℓ (ContinuousMap.id X) = AlgHom.id ℤ_[ℓ] (𝕎 (LocallyConstant X R)) :=
  AlgHom.ext fun _ ↦ WittVector.ext fun _ ↦ LocallyConstant.ext fun _ ↦ by simp

/-- Pulling back along a composite is the composite of the pull-backs. -/
theorem wittComap_comp {X Y Z : Type*} [TopologicalSpace X] [TopologicalSpace Y]
    [TopologicalSpace Z] (g : C(Y, Z)) (f : C(X, Y)) :
    wittComap ℓ (g.comp f) = (wittComap (R := R) ℓ f).comp (wittComap ℓ g) :=
  AlgHom.ext fun _ ↦ WittVector.ext fun _ ↦ LocallyConstant.ext fun _ ↦ by simp

end Comap

/-- Truncation to length `k` of a Witt vector of `LC(X, R)`, pointwise on `X`, as a locally
constant function with values in `W_k(R)`. -/
noncomputable def truncateWitt (X : Type*) [TopologicalSpace X] (k : ℕ) :
    𝕎 (LocallyConstant X R) →+* LocallyConstant X (TruncatedWittVector ℓ k R) where
  toFun x :=
    { toFun a := truncate k (WittVector.map (FunLike.evalRingHom (LocallyConstant X R) a) x)
      isLocallyConstant := by
        -- the function has the locally constant coordinates `x.coeff i` for `i < k`
        convert ((LocallyConstant.unflip fun i : Fin k ↦ x.coeff i).map
          (TruncatedWittVector.mk ℓ)).isLocallyConstant using 1
        funext a
        exact TruncatedWittVector.ext fun i ↦ by simp [LocallyConstant.unflip] }
  map_zero' := by ext a : 1; simp
  map_one' := by ext a : 1; simp
  map_add' x y := by ext a : 1; simp
  map_mul' x y := by ext a : 1; simp

/-- The coordinates of `truncateWitt ℓ X k x` at a point `a` are the values at `a` of the first
`k` coordinates of `x`. -/
@[simp]
theorem coeff_truncateWitt {X : Type*} [TopologicalSpace X] {k : ℕ}
    (x : 𝕎 (LocallyConstant X R)) (a : X) (i : Fin k) :
    (truncateWitt ℓ X k x a).coeff i = x.coeff i a := by
  simp [truncateWitt]

/-- Truncation commutes with pull-back along a continuous map. -/
@[simp]
theorem truncateWitt_wittComap [CharP R ℓ] {X Y : Type*} [TopologicalSpace X]
    [TopologicalSpace Y] (k : ℕ) (f : C(X, Y)) (x : 𝕎 (LocallyConstant Y R)) :
    truncateWitt ℓ X k (wittComap ℓ f x) = (truncateWitt ℓ Y k x).comap f :=
  LocallyConstant.ext fun _ ↦ TruncatedWittVector.ext fun _ ↦ by simp

/-- Pointwise truncation `W(LC(X, R)) → LC(X, W_k(R))` is onto, for every commutative ring `R`. -/
theorem truncateWitt_surjective (X : Type*) [TopologicalSpace X] (k : ℕ) :
    Function.Surjective (truncateWitt (R := R) ℓ X k) := fun y ↦
  ⟨WittVector.mk ℓ fun i ↦ y.map (·.out.coeff i),
    LocallyConstant.ext fun _ ↦ TruncatedWittVector.ext fun _ ↦ by simp⟩

/-- `truncateWitt ℓ X k` is a reduction modulo `ℓ ^ k`: it is onto, and its kernel is the
multiples of `ℓ ^ k`. -/
theorem isSMulReductionMod_truncateWitt [CharP R ℓ] [PerfectRing R ℓ] (X : Type*)
    [TopologicalSpace X] (k : ℕ) :
    IsSMulReductionMod ((ℓ : ℤ_[ℓ]) ^ k) (truncateWitt (R := R) ℓ X k) := by
  refine (isSMulReductionMod_iff _ _).2 ⟨truncateWitt_surjective ℓ X k, fun x ↦ ?_⟩
  simp only [pow_smul_locallyConstant, Set.mem_range]
  rw [exists_pow_mul_eq_iff_locallyConstant]
  refine ⟨fun h i hi ↦ LocallyConstant.ext fun a ↦ ?_, fun h ↦ ?_⟩
  · simpa using congr(($h a).coeff ⟨i, hi⟩)
  · exact LocallyConstant.ext fun a ↦ TruncatedWittVector.ext fun i ↦ by simp [h i i.isLt]

end LocallyConstant
