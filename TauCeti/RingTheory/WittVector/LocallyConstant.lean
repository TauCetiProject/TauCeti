/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.RingTheory.WittVector.Compare
public import Mathlib.RingTheory.WittVector.Complete
public import Mathlib.Topology.LocallyConstant.Algebra
public import TauCeti.Algebra.Regular.SMul

import Mathlib.FieldTheory.Finite.Basic
import TauCeti.RingTheory.WittVector.Teichmuller.Coeff

/-!
# Witt vectors of locally constant functions to `𝔽_ℓ`

Let `ℓ` be a prime. For a topological space `X`, the ring `LC(X, 𝔽_ℓ)` of locally constant
functions `X → 𝔽_ℓ` satisfies `f ^ ℓ = f`, so its ring of `ℓ`-typical Witt vectors
`W(LC(X, 𝔽_ℓ))` has no `ℓ`-torsion, and a Witt vector is a multiple of `ℓ ^ k` exactly when its
first `k` coordinates vanish. The Witt vectors are a `ℤ_ℓ`-algebra through
`ℤ_ℓ = W(𝔽_ℓ) → W(LC(X, 𝔽_ℓ))`, the map induced by the constant functions.

## Main definitions

* `WittVector.instAlgebraPadicIntLocallyConstant`: the `ℤ_ℓ`-algebra `W(LC(X, 𝔽_ℓ))`.
* `LocallyConstant.wittMap ℓ f`: the pull-back `W(LC(Y, 𝔽_ℓ)) → W(LC(X, 𝔽_ℓ))` along a continuous
  map `f : X → Y`, a map of `ℤ_ℓ`-algebras.
* `LocallyConstant.truncateWitt ℓ X k`: truncation of Witt vectors to length `k`, pointwise on `X`.

## Main results

* `LocallyConstant.charP` and `LocallyConstant.perfectRing`: `LC(X, R)` inherits the
  characteristic of `R` when `X` is nonempty, and perfectness of `R` for every `X`.
* `WittVector.eq_zero_of_pow_mul_eq_zero_locallyConstant` and
  `WittVector.exists_pow_mul_eq_iff_locallyConstant`: `W(LC(X, 𝔽_ℓ))` has no `ℓ ^ k`-torsion,
  and its multiples of `ℓ ^ k` are the Witt vectors whose first `k` coordinates vanish.
* `WittVector.isSMulReductionMod_coeff_zero_locallyConstant` and
  `LocallyConstant.isSMulReductionMod_truncateWitt`: the zeroth coordinate and the truncation to
  length `k` are reductions modulo `ℓ` and modulo `ℓ ^ k`.

## Provenance

Adapted from `grh-lean`, https://github.com/lsernau/grh-lean at commit
`72fead102f663d5c7a407964a13dc0cf9d977207`, file
`src/Lib/Cohomology/Etale/EllAdicCohomology.lean` (the algebra behind `New.Variety.ellAdicCoeff`
and `New.Variety.exists_ellAdicCoeff_modShortExact_pow`); Apache 2.0, Copyright 2026 Anthropic,
PBC.
-/

public section

open TauCeti

universe v

namespace LocallyConstant

variable {X : Type*} [TopologicalSpace X] {R : Type*}

/-- On a nonempty space, `LC(X, R)` has the characteristic of `R`: the constant functions embed
`R`. -/
instance charP [NonAssocSemiring R] (p : ℕ) [CharP R p] [Nonempty X] :
    CharP (LocallyConstant X R) p :=
  charP_of_injective_ringHom (f := constRingHom) (fun a b hab ↦ by
    simpa using DFunLike.congr_fun hab (Classical.arbitrary X)) p

/-- If `R` is perfect, so is `LC(X, R)`: the `p`-th power map acts pointwise. This holds for empty
`X` too, where `LC(X, R)` is zero. -/
instance perfectRing (p : ℕ) [Monoid R] [PerfectRing R p] :
    PerfectRing (LocallyConstant X R) p where
  bijective_frobenius := by
    have hR := PerfectRing.bijective_frobenius (R := R) (p := p)
    refine ⟨fun f g h ↦ LocallyConstant.ext fun x ↦ hR.injective ?_, fun g ↦
      ⟨g.map (Equiv.ofBijective _ hR).symm, LocallyConstant.ext fun x ↦ ?_⟩⟩
    · simpa using DFunLike.congr_fun h x
    · simpa using Equiv.ofBijective_apply_symm_apply _ hR (g x)

end LocallyConstant

namespace WittVector

variable (ℓ : ℕ) [Fact ℓ.Prime]

local notation "𝕎" => WittVector ℓ

variable {X : Type v} [TopologicalSpace X]

/-- Over an empty space the ring `LC(X, R)` is zero, and so are its Witt vectors. -/
instance subsingleton_locallyConstant {R : Type*} [CommRing R] [IsEmpty X] :
    Subsingleton (𝕎 (LocallyConstant X R)) :=
  ⟨fun _ _ ↦ WittVector.ext fun _ ↦ LocallyConstant.ext fun a ↦ isEmptyElim a⟩

/-- The Witt vectors of `LC(X, 𝔽_ℓ)` have no `ℓ ^ k`-torsion. -/
theorem eq_zero_of_pow_mul_eq_zero_locallyConstant {k : ℕ}
    {x : 𝕎 (LocallyConstant X (ZMod ℓ))} (h : (ℓ : 𝕎 (LocallyConstant X (ZMod ℓ))) ^ k * x = 0) :
    x = 0 := by
  rcases isEmpty_or_nonempty X with hX | hX
  · exact Subsingleton.elim _ _
  · exact ((isRegular_natCast (p := ℓ)).pow k).left (by simpa only [mul_zero] using h)

/-- A Witt vector of `LC(X, 𝔽_ℓ)` is a multiple of `ℓ ^ k` exactly when its first `k`
coordinates vanish. -/
theorem exists_pow_mul_eq_iff_locallyConstant (k : ℕ) (x : 𝕎 (LocallyConstant X (ZMod ℓ))) :
    (∃ z, (ℓ : 𝕎 (LocallyConstant X (ZMod ℓ))) ^ k * z = x) ↔ ∀ i < k, x.coeff i = 0 := by
  rcases isEmpty_or_nonempty X with hX | hX
  · exact ⟨fun _ i _ ↦ LocallyConstant.ext fun a ↦ isEmptyElim a,
      fun _ ↦ ⟨0, Subsingleton.elim _ _⟩⟩
  · rw [← mem_span_p_pow_iff_le_coeff_eq_zero, Ideal.mem_span_singleton']
    simp only [mul_comm]

/-- The `ℤ_ℓ`-algebra structure of `W(LC(X, 𝔽_ℓ))`: the structure map is
`ℤ_ℓ = W(𝔽_ℓ) → W(LC(X, 𝔽_ℓ))`, induced by the constant functions. -/
noncomputable instance instAlgebraPadicIntLocallyConstant (X : Type v) [TopologicalSpace X] :
    Algebra ℤ_[ℓ] (𝕎 (LocallyConstant X (ZMod ℓ))) :=
  ((WittVector.map LocallyConstant.constRingHom).comp (fromPadicInt ℓ)).toAlgebra

/-- The structure map `ℤ_ℓ → W(LC(X, 𝔽_ℓ))` is induced by the constant functions. -/
theorem algebraMap_locallyConstant (r : ℤ_[ℓ]) :
    algebraMap ℤ_[ℓ] (𝕎 (LocallyConstant X (ZMod ℓ))) r =
      WittVector.map LocallyConstant.constRingHom (fromPadicInt ℓ r) :=
  rfl

/-- Multiplication by `ℓ ^ k` on the `ℤ_ℓ`-module `W(LC(X, 𝔽_ℓ))` is multiplication by the Witt
vector `ℓ ^ k`. -/
theorem pow_smul_locallyConstant (k : ℕ) (x : 𝕎 (LocallyConstant X (ZMod ℓ))) :
    (ℓ : ℤ_[ℓ]) ^ k • x = (ℓ : 𝕎 (LocallyConstant X (ZMod ℓ))) ^ k * x := by
  rw [Algebra.smul_def, map_pow, map_natCast]

/-- Multiplication by `ℓ ^ k` on the `ℤ_ℓ`-module `W(LC(X, 𝔽_ℓ))` is injective. -/
theorem isSMulRegular_locallyConstant (k : ℕ) :
    IsSMulRegular (𝕎 (LocallyConstant X (ZMod ℓ))) ((ℓ : ℤ_[ℓ]) ^ k) := fun x y hxy ↦ by
  dsimp only at hxy
  rw [pow_smul_locallyConstant, pow_smul_locallyConstant, ← sub_eq_zero, ← mul_sub] at hxy
  exact sub_eq_zero.1 (eq_zero_of_pow_mul_eq_zero_locallyConstant ℓ hxy)

/-- The zeroth Witt coordinate `W(LC(X, 𝔽_ℓ)) → LC(X, 𝔽_ℓ)` is a reduction modulo `ℓ`: it is
onto, and its kernel is the multiples of `ℓ`. -/
theorem isSMulReductionMod_coeff_zero_locallyConstant :
    IsSMulReductionMod (ℓ : ℤ_[ℓ]) fun x : 𝕎 (LocallyConstant X (ZMod ℓ)) ↦ x.coeff 0 := by
  refine (isSMulReductionMod_iff _ _).2
    ⟨fun y ↦ ⟨WittVector.mk ℓ fun i ↦ if i = 0 then y else 0, by simp⟩, fun x ↦ ?_⟩
  have hsmul (y : 𝕎 (LocallyConstant X (ZMod ℓ))) : (ℓ : ℤ_[ℓ]) • y = ℓ * y := by
    simpa using pow_smul_locallyConstant ℓ 1 y
  have h := exists_pow_mul_eq_iff_locallyConstant ℓ 1 x
  simp only [pow_one, Nat.lt_one_iff, forall_eq] at h
  simp only [Set.mem_range, hsmul]
  exact h.symm

end WittVector

namespace LocallyConstant

open WittVector

variable (ℓ : ℕ) [Fact ℓ.Prime]

local notation "𝕎" => WittVector ℓ

/-- Pulling back along a continuous map `f : X → Y` is a map of `ℤ_ℓ`-algebras
`W(LC(Y, 𝔽_ℓ)) → W(LC(X, 𝔽_ℓ))`. -/
noncomputable def wittMap {X Y : Type v} [TopologicalSpace X] [TopologicalSpace Y]
    (f : C(X, Y)) :
    𝕎 (LocallyConstant Y (ZMod ℓ)) →ₐ[ℤ_[ℓ]] 𝕎 (LocallyConstant X (ZMod ℓ)) where
  toRingHom := WittVector.map (LocallyConstant.comapRingHom f)
  -- pulling back a constant function gives the same constant function
  commutes' _ := WittVector.ext fun _ ↦ LocallyConstant.ext fun _ ↦ rfl

/-- The pull-back `wittMap ℓ f` pulls back the coordinates along `f`. -/
@[simp]
theorem coeff_wittMap {X Y : Type v} [TopologicalSpace X] [TopologicalSpace Y]
    (f : C(X, Y)) (x : 𝕎 (LocallyConstant Y (ZMod ℓ))) (n : ℕ) :
    (wittMap ℓ f x).coeff n = (x.coeff n).comap f :=
  (rfl)

/-- Pulling back along the identity is the identity. -/
@[simp]
theorem wittMap_id {X : Type v} [TopologicalSpace X] :
    wittMap ℓ (ContinuousMap.id X) = AlgHom.id ℤ_[ℓ] (𝕎 (LocallyConstant X (ZMod ℓ))) :=
  AlgHom.ext fun _ ↦ WittVector.ext fun _ ↦ LocallyConstant.ext fun _ ↦ by simp

/-- Pulling back along a composite is the composite of the pull-backs. -/
theorem wittMap_comp {X Y Z : Type v} [TopologicalSpace X] [TopologicalSpace Y]
    [TopologicalSpace Z] (g : C(Y, Z)) (f : C(X, Y)) :
    wittMap ℓ (g.comp f) = (wittMap ℓ f).comp (wittMap ℓ g) :=
  AlgHom.ext fun _ ↦ WittVector.ext fun _ ↦ LocallyConstant.ext fun _ ↦ by simp

/-- Truncation to length `k` of a Witt vector of `LC(X, 𝔽_ℓ)`, pointwise on `X`, as a locally
constant function with values in `W_k(𝔽_ℓ)`. -/
noncomputable def truncateWitt (X : Type v) [TopologicalSpace X] (k : ℕ) :
    𝕎 (LocallyConstant X (ZMod ℓ)) →+ LocallyConstant X (TruncatedWittVector ℓ k (ZMod ℓ)) where
  toFun x :=
    { toFun a := truncate k (WittVector.map (FunLike.evalRingHom (LocallyConstant X (ZMod ℓ)) a) x)
      isLocallyConstant := by
        -- the function has the locally constant coordinates `x.coeff i` for `i < k`
        convert ((LocallyConstant.unflip fun i : Fin k ↦ x.coeff i).map
          (TruncatedWittVector.mk ℓ)).isLocallyConstant using 1
        funext a
        exact TruncatedWittVector.ext fun i ↦ by simp [LocallyConstant.unflip] }
  map_zero' := by ext a : 1; simp
  map_add' x y := by ext a : 1; simp

/-- The coordinates of `truncateWitt ℓ X k x` at a point `a` are the values at `a` of the first
`k` coordinates of `x`. -/
@[simp]
theorem coeff_truncateWitt {X : Type v} [TopologicalSpace X] {k : ℕ}
    (x : 𝕎 (LocallyConstant X (ZMod ℓ))) (a : X) (i : Fin k) :
    (truncateWitt ℓ X k x a).coeff i = x.coeff i a := by
  simp [truncateWitt]

/-- `truncateWitt ℓ X k` is a reduction modulo `ℓ ^ k`: it is onto, and its kernel is the
multiples of `ℓ ^ k`. -/
theorem isSMulReductionMod_truncateWitt (X : Type v) [TopologicalSpace X] (k : ℕ) :
    IsSMulReductionMod ((ℓ : ℤ_[ℓ]) ^ k) (truncateWitt ℓ X k) := by
  refine (isSMulReductionMod_iff _ _).2 ⟨fun y ↦ ?_, fun x ↦ ?_⟩
  · -- lift the coordinates of `y` and pad with zeros
    refine ⟨WittVector.mk ℓ fun i ↦ if h : i < k then y.map (·.coeff ⟨i, h⟩) else 0,
      LocallyConstant.ext fun a ↦ TruncatedWittVector.ext fun i ↦ ?_⟩
    simp [i.isLt]
  · simp only [pow_smul_locallyConstant, Set.mem_range]
    rw [exists_pow_mul_eq_iff_locallyConstant]
    refine ⟨fun h i hi ↦ LocallyConstant.ext fun a ↦ ?_, fun h ↦ ?_⟩
    · simpa using congr(($h a).coeff ⟨i, hi⟩)
    · exact LocallyConstant.ext fun a ↦ TruncatedWittVector.ext fun i ↦ by simp [h i i.isLt]

end LocallyConstant
