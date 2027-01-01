/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.CharP.Frobenius.Fixed
public import Mathlib.NumberTheory.Padics.PadicIntegers
public import Mathlib.RingTheory.Localization.Defs
public import Mathlib.RingTheory.WittVector.Basic
import Mathlib.RingTheory.WittVector.DiscreteValuationRing
import TauCeti.RingTheory.DiscreteValuationRing.AlgebraicRatio
import TauCeti.RingTheory.WittVector.FiniteField

/-!
# Algebraic ratios over the Witt vectors of a finite field

This file specializes the descent of algebraic ratios to a discrete valuation ring
(`exists_pow_smul_eq_smul_of_localization_ratio`) to the Witt vectors `W(k)` of the finite field `k`
of elements fixed by a power of the Frobenius of a domain `P` of characteristic `p`. The ambient
rings are algebras over `W(P)`, as the period rings of `p`-adic Hodge theory are.

## Main result

* `TauCeti.WittVector.exists_natCast_pow_mul_eq_mul_of_coordinates`.

## Provenance

Adapted from `src/Lib/PadicHodge/Crystalline/FixedRatios.lean` of
https://github.com/leanprover-community/riemann-hypothesis at commit `bc0e48a9c6` (Apache 2.0,
Copyright 2026 Anthropic, PBC), descending from https://github.com/lsernau/grh-lean:
`New.Lift.Chart.exists_wittFq_mul_eq_of_eq_mul` and
`New.Period.exists_pow_mul_eq_wittFq_mul_of_isChartOf`, stated there for the period rings.
-/

public section

open _root_.WittVector

namespace TauCeti.WittVector

variable {p : ℕ} [Fact p.Prime] {f : ℕ}

/-- **Descent of algebraic ratios to the Witt vectors of a finite field.** Let `P` be a domain of
characteristic `p` and `Λ = W(k)`, for `k` the field of elements of `P` fixed by the `p ^ f`-power
Frobenius. Let `M` be a `W(P)`-algebra which embeds in a domain `L`, and let `B` be a localization
of `M` with a compatible map to `L`. Suppose that `M` is `z`-adically separated and has separating
coordinates `coord l` with values in a `z`-saturated subset `S`, whose elements are congruent modulo
`z` to elements of `Λ` after multiplication by powers of `p`. If the coordinates preserve ratios by
an algebraic number `β`, and `a = β b` in `L` for `a, b ∈ B`, then `p ^ r a = w b` in `B` for some
`r` and some `w ∈ Λ`.

For `P = 𝓞_ℂ_p♭` this is applied to `M = B⁺_max`, `B = B_max` and `L = B_dR`. -/
theorem exists_natCast_pow_mul_eq_mul_of_coordinates {P M B L ι : Type*}
    [CommRing P] [CharP P p] [IsDomain P] [Algebra ℤ_[p] (WittVector p P)] (hf : f ≠ 0)
    [CommRing M] [Algebra (WittVector p P) M] [Algebra ℤ_[p] M] [Algebra ℚ_[p] M]
    [IsScalarTower ℤ_[p] (WittVector p P) M] [IsScalarTower ℤ_[p] ℚ_[p] M]
    [CommRing B] [Algebra M B] [Algebra (WittVector p P) B]
    [IsScalarTower (WittVector p P) M B] (T : Submonoid M) [IsLocalization T B]
    [CommRing L] [IsDomain L] [Algebra ℚ_[p] L] {i : M →ₐ[ℚ_[p]] L} (hi : Function.Injective i)
    {g : B →+* L} (hg : ∀ x, g (algebraMap M B x) = i x)
    {z : M} (hz : ∀ x : M, (∀ n : ℕ, z ^ n ∣ x) → x = 0)
    {S : Set M} (hsat : ∀ n x, IsLeftRegular (z ^ n) → z ^ n * x ∈ S → x ∈ S)
    (hdec : ∀ x ∈ S, ∀ᶠ m : ℕ in Filter.atTop,
      ∃ w : WittVector p (frobeniusFixedSubring P p f), ∃ u ∈ S, (p : M) ^ m * x =
        algebraMap (WittVector p P) M
          (WittVector.map (frobeniusFixedSubring P p f).subtype w) + z * u)
    {β : L} (hβ : IsIntegral ℚ_[p] β) (coord : ι → M → M) (hmem : ∀ l x, coord l x ∈ S)
    (hsep : ∀ x, (∀ l, coord l x = 0) → x = 0)
    (hratio : ∀ l {x y : M}, i x = β * i y → i (coord l x) = β * i (coord l y))
    {a b : B} (hab : g a = β * g b) :
    ∃ (r : ℕ) (w : WittVector p (frobeniusFixedSubring P p f)),
      (p : B) ^ r * a = algebraMap (WittVector p P) B
        (WittVector.map (frobeniusFixedSubring P p f).subtype w) * b := by
  have := hi.isDomain i.toRingHom
  let : Algebra M L := i.toRingHom.toAlgebra
  let : Algebra B L := g.toAlgebra
  have : IsScalarTower ℚ_[p] M L := .of_algebraMap_eq fun x ↦ (i.commutes x).symm
  have : IsScalarTower M B L := .of_algebraMap_eq fun x ↦ (hg x).symm
  have : FaithfulSMul M L := (faithfulSMul_iff_algebraMap_injective M L).mpr hi
  -- the generic descent along separating coordinates, for `Λ → M → B → L`
  set k := frobeniusFixedSubring P p f
  let : Field k := (isField_frobeniusFixedSubring P p hf).toField
  have : Finite k := finite_frobeniusFixedSubring P p f hf
  let : Algebra (WittVector p k) M :=
    ((algebraMap (WittVector p P) M).comp (WittVector.map k.subtype)).toAlgebra
  let : Algebra (WittVector p k) B := ((algebraMap M B).comp (algebraMap _ M)).toAlgebra
  let : Algebra (WittVector p k) L := ((algebraMap M L).comp (algebraMap _ M)).toAlgebra
  have : IsScalarTower (WittVector p k) M B := .of_algebraMap_eq fun _ ↦ rfl
  have : IsScalarTower (WittVector p k) M L := .of_algebraMap_eq fun _ ↦ rfl
  have : IsScalarTower (WittVector p k) B L := IsScalarTower.to₁₃₄ (WittVector p k) M B L
  have hcop : IsCoprime z (algebraMap (WittVector p k) M p) := by
    rw [map_natCast]
    have hpM : IsUnit (p : M) := by
      simpa using (Ne.isUnit (NeZero.ne (p : ℚ_[p]))).map (algebraMap ℚ_[p] M)
    obtain ⟨u, hu⟩ := hpM
    exact ⟨0, ↑u⁻¹, by rw [← hu, zero_mul, zero_add, u.inv_mul]⟩
  obtain ⟨r, w, h⟩ :=
    (WittVector.irreducible p (k := k)).exists_pow_smul_eq_smul_of_localization_ratio (M := T)
      (fun w ↦ (((isIntegral_map_frobeniusFixedSubring hf w).algebraMap
        (B := M)).tower_top (A := ℚ_[p])).algebraMap) hcop hz
      (fun n x h0 ↦ hsat n x (IsRegular.of_ne_zero h0).left)
      (fun y hy ↦ (hdec y hy).mono
        fun m ⟨w, u, _, h⟩ ↦ ⟨w, u, by rwa [Algebra.smul_def, map_pow, map_natCast]⟩)
      hβ coord hmem hsep hratio hab
  refine ⟨r, w, ?_⟩
  simp only [Algebra.smul_def, map_pow, map_natCast] at h
  rw [h, IsScalarTower.algebraMap_apply (WittVector p k) M B,
    IsScalarTower.algebraMap_apply (WittVector p P) M B]
  -- `algebraMap (W k) M` is by construction the composite through `W(P)`
  rfl

end TauCeti.WittVector
