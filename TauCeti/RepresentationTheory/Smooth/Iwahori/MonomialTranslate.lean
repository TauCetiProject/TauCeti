/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Topology.Algebra.Group.Matrix
public import Mathlib.Topology.Algebra.Valued.ValuationTopology
public import TauCeti.LinearAlgebra.Matrix.GeneralLinearGroup.Diagonal.Dominant
public import TauCeti.LinearAlgebra.Matrix.GeneralLinearGroup.Diagonal.Normalizer
public import TauCeti.LinearAlgebra.Matrix.GeneralLinearGroup.UpperTriangular.Iwahori.Basic
public import TauCeti.RepresentationTheory.Smooth.Exponent

import TauCeti.LinearAlgebra.Matrix.GeneralLinearGroup.UpperTriangular.Iwahori.Parahoric.Conj
import TauCeti.LinearAlgebra.Matrix.GeneralLinearGroup.UpperTriangular.Iwahori.Valuation
import TauCeti.RingTheory.Valuation.Basic

/-!
# Values of pro-`p` Iwahori exponents on monomial translates

Let `K` be a valued field with valuation subring `𝒪` and maximal ideal `𝔪`, `m` a finite linearly
ordered index type, and `I₁ ⊆ GL_m(K)` the image of `TauCeti.iwahoriOne m 𝒪`. For a smooth
`R`-linear representation `ρ` of `GL_m(K)` with `I₁` compact of invertible pro-order over `R` and
an exponent `ℓ : V →ₗ[R] W` for `I₁` and the dominant diagonal submonoid `T⁺` with character `ξ`:

* `Representation.IsExponent.map_apply_diagGL_apply_diagGL_mul_permutationGL`: if `y : V` is fixed
  by the congruence-1 elements of `TauCeti.parahoricSubgroup τ 𝔪` and `(s, σ, τ)` satisfy the
  valuation condition, then the averaging projector `e_{I₁}` drops out at
  `ρ (diagGL s * permutationGL σ) y` for every dominant `d`.
* `Representation.IsExponent.map_apply_diagGL_mul_permutationGL`: when `ξ` extends to a character
  `ξ' : (m → Kˣ) →* R`, `ℓ (ρ (diagGL t * permutationGL σ) y) = ξ' t • ℓ (ρ (permutationGL σ) y)`.
* `TauCeti.mem_map_iwahoriOne_of_mem_map_parahoricSubgroup_toDual`: an element of the
  `OrderDual.toDual`-parahoric subgroup with diagonal entries `≡ 1` mod `𝔪` lies in `I₁`.

## References

* W. Casselman, *The unramified principal series of `p`-adic groups. I. The spherical function*,
  Compositio Math. **40** (1980), 387–406.
* T. Haines, R. Kottwitz, and A. Prasad, *Iwahori–Hecke algebras*, J. Ramanujan Math. Soc. **25**
  (2010), 113–145.
* Adapted from `src/Lib/LocalGL/Iwahori/QuadraticRelation.lean` in grh-lean
  (https://github.com/lsernau/grh-lean, Apache 2.0, Copyright 2026 Anthropic PBC):
  `New.IsExponent.apply_diagGL_apply_diagGL_mul_permGL` and
  `New.IsExponent.apply_monomial_translate`, generalised to any valued field, finite linear order,
  commutative ring `R`, and `R`-module codomain `W`.
-/

public section

open Matrix TauCeti

namespace Representation

variable {R K Γ₀ V W m α : Type*} [CommRing R] [Field K] [LinearOrderedCommGroupWithZero Γ₀]
  [Valued K Γ₀] [AddCommGroup V] [Module R V] [AddCommGroup W] [Module R W]
  [Fintype m] [LinearOrder m] [LinearOrder α]
  {ρ : Representation R (GL m K) V} [IsSmooth ρ]
  [CompactSpace ((TauCeti.iwahoriOne m (Valued.v (R := K)).valuationSubring).map
    (GeneralLinearGroup.map (algebraMap _ K)))]
  {hI : TauCeti.HasUnitProOrder R
    ((TauCeti.iwahoriOne m (Valued.v (R := K)).valuationSubring).map
      (GeneralLinearGroup.map (algebraMap _ K)))}
  {ξ : (Valued.v (R := K)).valuationSubring.valuation.dominantDiagSubmonoid m →* R}
  {ℓ : V →ₗ[R] W} {τ : m → α} {y : V}

/-- Dropping the pro-`p` Iwahori averaging projector at a monomial translate: if `ℓ` is an exponent
for `I₁` and `T⁺` with character `ξ`, `y` is fixed by the elements of `parahoricSubgroup τ 𝔪` with
diagonal entries `≡ 1` mod `𝔪`, `d` is dominant, and `s` satisfies the valuation condition for `σ`
and `τ`, then `ℓ (ρ (diagGL d) (ρ (diagGL s * permutationGL σ) y)) = ξ (diagGL d) • ℓ (...)`. -/
theorem IsExponent.map_apply_diagGL_apply_diagGL_mul_permutationGL
    (hℓ : IsExponent ρ ((TauCeti.iwahoriOne m (Valued.v (R := K)).valuationSubring).map
      (GeneralLinearGroup.map (algebraMap _ K))) hI
      ((Valued.v (R := K)).valuationSubring.valuation.dominantDiagSubmonoid m) ξ ℓ)
    (hy : ∀ g ∈ (TauCeti.parahoricSubgroup τ (IsLocalRing.maximalIdeal
        (Valued.v (R := K)).valuationSubring)).map (GeneralLinearGroup.map (algebraMap _ K)),
      (∀ i : m, (Valued.v (R := K)).valuationSubring.valuation ((g : Matrix m m K) i i - 1) < 1) →
      ρ g y = y)
    (σ : Equiv.Perm m) {d s : m → Kˣ}
    (hd : Monotone fun i ↦ (Valued.v (R := K)).valuationSubring.valuation (d i : K))
    (hs : ∀ i j : m, σ j < σ i →
      (Valued.v (R := K)).valuationSubring.valuation (s (σ j) : K) ≤
        (Valued.v (R := K)).valuationSubring.valuation (s (σ i) : K) ∨
      (τ j ≤ τ i ∧ ∀ x : K, (Valued.v (R := K)).valuationSubring.valuation x < 1 →
        (Valued.v (R := K)).valuationSubring.valuation x *
          (Valued.v (R := K)).valuationSubring.valuation (s (σ j) : K) ≤
          (Valued.v (R := K)).valuationSubring.valuation (s (σ i) : K))) :
    ℓ (ρ (TauCeti.diagGL d) (ρ (TauCeti.diagGL s * TauCeti.permutationGL σ) y)) =
      ξ ⟨TauCeti.diagGL d, (Valuation.diagGL_mem_dominantDiagSubmonoid_iff _).mpr hd⟩ •
        ℓ (ρ (TauCeti.diagGL s * TauCeti.permutationGL σ) y) := by
  let 𝒪 := (Valued.v (R := K)).valuationSubring; let g₀ := diagGL s * permutationGL σ
  refine hℓ.map_apply_of_factor (t := ⟨TauCeti.diagGL d,
    (Valuation.diagGL_mem_dominantDiagSubmonoid_iff _).mpr hd⟩) fun c hc ↦ ?_
  obtain ⟨u, hu_ut, hu_mem, hlow⟩ :=
    𝒪.exists_mem_upperUnitriangularGroup_isLowerTriangular_inv_mul hc
  refine ⟨u, u⁻¹ * c, (mul_inv_cancel_left u c).symm,
    TauCeti.diagGL_mul_mul_inv_mem_map_iwahoriOne_of_isUpperTriangular 𝒪 hd hu_mem
      (TauCeti.UpperUnitriangularGroup.mem_iff.mp hu_ut).isUpperTriangular, ?_⟩
  set b : GL m K := u⁻¹ * c; have hb_mem : b ∈ _ := mul_mem (inv_mem hu_mem) hc
  obtain ⟨hb1, hblow, hbdiag⟩ := (TauCeti.mem_map_iwahoriOne_iff 𝒪).mp hb_mem
  let h : GL m K := g₀⁻¹ * b * g₀
  have hdet_b : 𝒪.valuation (b : Matrix m m K).det = 1 := by
    rw [Matrix.det_of_isLowerTriangular _ hlow, map_prod]
    simp [TauCeti.valuation_diag_eq_one_of_mem_map_iwahoriOne hb_mem]
  have hh_bound (i j : m) :
      𝒪.valuation ((b : Matrix m m K) (σ i) (σ j)) * 𝒪.valuation (s (σ j) : K) ≤
        𝒪.valuation (s (σ i) : K) ∧
      (τ i < τ j → 𝒪.valuation ((b : Matrix m m K) (σ i) (σ j)) * 𝒪.valuation (s (σ j) : K) <
        𝒪.valuation (s (σ i) : K)) := by
    rcases lt_trichotomy (σ i) (σ j) with hlt | heq | hgt
    · have h0 : (b : Matrix m m K) (σ i) (σ j) = 0 := hlow hlt; simp [h0, pos_iff_ne_zero]
    · obtain rfl : i = j := σ.injective heq
      exact ⟨mul_le_of_le_one_left' (hb1 (σ i) (σ i)), fun hlt ↦ (lt_irrefl _ hlt).elim⟩
    · rcases hs i j hgt with hle | ⟨hτ, hmul⟩
      · have hlt1 : 𝒪.valuation ((b : Matrix m m K) (σ i) (σ j)) * 𝒪.valuation (s (σ j) : K) <
            𝒪.valuation (s (σ i) : K) :=
          (mul_lt_mul_of_pos_right (hblow hgt) (pos_iff_ne_zero.mpr (by simp))).trans_le
            (by simpa using hle)
        exact ⟨hlt1.le, fun _ ↦ hlt1⟩
      · exact ⟨hmul _ (hblow hgt), fun hlt ↦ (not_lt_of_ge hτ hlt).elim⟩
  have hh_mem : h ∈ (TauCeti.parahoricSubgroup τ (IsLocalRing.maximalIdeal 𝒪)).map
      (GeneralLinearGroup.map (algebraMap 𝒪 K)) := by
    simpa only [h, g₀, TauCeti.diagGL_mul_permutationGL] using
      𝒪.permutationGL_mul_diagGL_inv_mul_mul_mem_map_parahoricSubgroup τ σ (fun i ↦ s (σ i))
        hdet_b (fun i j ↦ (hh_bound i j).left) (fun i j ↦ (hh_bound i j).right)
  have hfix : ρ h y = y := hy h hh_mem fun i ↦ by
    simpa only [h, g₀, TauCeti.diagGL_mul_permutationGL,
      TauCeti.coe_permutationGL_mul_diagGL_inv_mul_mul_apply_self] using hbdiag (σ i)
  simpa [g₀, h, mul_assoc, map_mul] using congrArg (ρ g₀) hfix

/-- Evaluating a pro-`p` Iwahori exponent on a monomial translate: if `ℓ` is an exponent for `I₁`
and `T⁺` whose character extends to `ξ' : (m → Kˣ) →* R`, `y` is fixed by the elements of
`parahoricSubgroup τ 𝔪` with diagonal entries `≡ 1` mod `𝔪`, and `t` satisfies the valuation
condition for `σ` and `τ`, then
`ℓ (ρ (diagGL t * permutationGL σ) y) = ξ' t • ℓ (ρ (permutationGL σ) y)`. -/
theorem IsExponent.map_apply_diagGL_mul_permutationGL
    {ξ' : (m → Kˣ) →* R}
    (hξ : ∀ (t : m → Kˣ)
      (ht : Monotone fun i ↦ (Valued.v (R := K)).valuationSubring.valuation (t i : K)),
      ξ ⟨TauCeti.diagGL t, (Valuation.diagGL_mem_dominantDiagSubmonoid_iff _).mpr ht⟩ = ξ' t)
    (hℓ : IsExponent ρ ((TauCeti.iwahoriOne m (Valued.v (R := K)).valuationSubring).map
      (GeneralLinearGroup.map (algebraMap _ K))) hI
      ((Valued.v (R := K)).valuationSubring.valuation.dominantDiagSubmonoid m) ξ ℓ)
    (hy : ∀ g ∈ (TauCeti.parahoricSubgroup τ (IsLocalRing.maximalIdeal
        (Valued.v (R := K)).valuationSubring)).map (GeneralLinearGroup.map (algebraMap _ K)),
      (∀ i : m, (Valued.v (R := K)).valuationSubring.valuation ((g : Matrix m m K) i i - 1) < 1) →
      ρ g y = y)
    (σ : Equiv.Perm m) (t : m → Kˣ)
    (ht : ∀ i j : m, σ j < σ i →
      (Valued.v (R := K)).valuationSubring.valuation (t (σ j) : K) ≤
        (Valued.v (R := K)).valuationSubring.valuation (t (σ i) : K) ∨
      (τ j ≤ τ i ∧ ∀ x : K, (Valued.v (R := K)).valuationSubring.valuation x < 1 →
        (Valued.v (R := K)).valuationSubring.valuation x *
          (Valued.v (R := K)).valuationSubring.valuation (t (σ j) : K) ≤
          (Valued.v (R := K)).valuationSubring.valuation (t (σ i) : K))) :
    ℓ (ρ (TauCeti.diagGL t * TauCeti.permutationGL σ) y) =
      ξ' t • ℓ (ρ (TauCeti.permutationGL σ) y) := by
  obtain ⟨d, hd, hdt⟩ := (Valued.v (R := K)).valuationSubring.valuation.exists_monotone_mul t
  have hmul : ξ' d • ℓ (ρ (TauCeti.diagGL t * TauCeti.permutationGL σ) y) =
      ξ' d • (ξ' t • ℓ (ρ (TauCeti.permutationGL σ) y)) := by
    calc ξ' d • ℓ (ρ (TauCeti.diagGL t * TauCeti.permutationGL σ) y)
        = ℓ (ρ (TauCeti.diagGL d) (ρ (TauCeti.diagGL t * TauCeti.permutationGL σ) y)) := by
          rw [hℓ.map_apply_diagGL_apply_diagGL_mul_permutationGL hy σ hd ht, hξ d hd]
      _ = ℓ (ρ (TauCeti.diagGL (d * t)) (ρ (TauCeti.diagGL 1 * TauCeti.permutationGL σ) y)) := by
          simp [map_mul]
      _ = ξ' (d * t) • ℓ (ρ (TauCeti.diagGL 1 * TauCeti.permutationGL σ) y) := by
          rw [hℓ.map_apply_diagGL_apply_diagGL_mul_permutationGL hy σ hdt
            (fun _ _ _ ↦ .inl le_rfl), hξ (d * t) hdt]
      _ = ξ' d • (ξ' t • ℓ (ρ (TauCeti.permutationGL σ) y)) := by simp [map_mul, mul_smul]
  simpa [smul_smul, ← map_mul] using congrArg (ξ' d⁻¹ • ·) hmul

end Representation

/-- Every element of `TauCeti.parahoricSubgroup OrderDual.toDual (IsLocalRing.maximalIdeal A)` in
`GL m K` whose diagonal entries satisfy `A.valuation (g i i - 1) < 1` lies in the pro-`p` Iwahori
subgroup `I₁`. -/
theorem TauCeti.mem_map_iwahoriOne_of_mem_map_parahoricSubgroup_toDual {K m : Type*} [Field K]
    [Fintype m] [LinearOrder m] (A : ValuationSubring K) {g : GL m K}
    (hg : g ∈ (TauCeti.parahoricSubgroup (fun i : m ↦ OrderDual.toDual i)
      (IsLocalRing.maximalIdeal A)).map (GeneralLinearGroup.map (algebraMap A K)))
    (hdiag : ∀ i : m, A.valuation ((g : Matrix m m K) i i - 1) < 1) :
    g ∈ (TauCeti.iwahoriOne m A).map (GeneralLinearGroup.map (algebraMap A K)) := by
  obtain ⟨h1, hlow, _⟩ := (TauCeti.mem_map_parahoricSubgroup_iff A).mp hg
  exact (TauCeti.mem_map_iwahoriOne_iff A).mpr
    ⟨h1, fun i j hji ↦ hlow i j (OrderDual.toDual_lt_toDual.mpr hji), hdiag⟩
