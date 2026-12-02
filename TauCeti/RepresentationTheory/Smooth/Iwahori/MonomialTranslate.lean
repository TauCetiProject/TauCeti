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

import Mathlib.Data.Fintype.Order
import TauCeti.LinearAlgebra.Matrix.GeneralLinearGroup.UpperTriangular.Iwahori.Valuation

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
  have hh_entry (i j : m) : (h : Matrix m m K) i j =
      ((s (σ i))⁻¹ : Kˣ) * (b : Matrix m m K) (σ i) (σ j) * (s (σ j) : Kˣ) := by
    have h1 : h = (TauCeti.permutationGL σ)⁻¹ * ((TauCeti.diagGL s)⁻¹ * b * TauCeti.diagGL s) *
        TauCeti.permutationGL σ := by simp [h, g₀, mul_assoc]
    rw [h1, TauCeti.coe_permutationGL_inv_mul_mul_permutationGL_apply,
      TauCeti.diagGL_inv_mul_mul_apply]
  have hh_val (i j : m) : 𝒪.valuation ((h : Matrix m m K) i j) ≤ 1 ∧
      (τ i < τ j → 𝒪.valuation ((h : Matrix m m K) i j) < 1) := by
    rw [hh_entry]; rcases lt_trichotomy (σ i) (σ j) with hlt | heq | hgt
    · have h0 : (b : Matrix m m K) (σ i) (σ j) = 0 := hlow hlt; simp [h0]
    · obtain rfl : i = j := σ.injective heq; simpa [mul_right_comm] using hb1 (σ i) (σ i)
    · have hsi : 0 < 𝒪.valuation (s (σ i) : K) := pos_iff_ne_zero.mpr (by simp)
      rw [map_mul, map_mul, Units.val_inv_eq_inv_val, map_inv₀]
      rcases hs i j hgt with hle | ⟨hτ, hmul⟩
      · have hlt1 := (mul_le_of_le_one_left'
          ((inv_mul_le_iff₀ hsi).mpr (by simpa using hle))).trans_lt (hblow hgt)
        rw [mul_right_comm]; exact ⟨hlt1.le, fun _ ↦ hlt1⟩
      · exact ⟨by rw [mul_assoc, inv_mul_le_iff₀ hsi, mul_one]; exact hmul _ (hblow hgt),
          fun hlt ↦ (not_lt_of_ge hτ hlt).elim⟩
  let M : Matrix m m 𝒪 := Matrix.of fun i j ↦ ⟨_, (𝒪.valuation_le_one_iff _).mp (hh_val i j).left⟩
  have hM_map : (algebraMap 𝒪 K).mapMatrix M = (h : Matrix m m K) := by ext i j; simp [M]
  have hdet_unit : IsUnit M.det := by
    have hdet_h : (h : Matrix m m K).det = (b : Matrix m m K).det := congrArg Units.val
      (by simp [h, mul_comm] : GeneralLinearGroup.det h = GeneralLinearGroup.det b)
    rw [← IsLocalRing.notMem_maximalIdeal, 𝒪.valuation_lt_one_iff,
      ← ValuationSubring.algebraMap_apply, RingHom.map_det, hM_map, hdet_h,
      Matrix.det_of_isLowerTriangular _ hlow, map_prod]
    simp [TauCeti.valuation_diag_eq_one_of_mem_map_iwahoriOne hb_mem]
  have hfix : ρ h y = y := hy h (Subgroup.mem_map.mpr ⟨GeneralLinearGroup.mk'' M hdet_unit,
    (TauCeti.mem_parahoricSubgroup _ _).mpr fun i j hij ↦
      (𝒪.valuation_lt_one_iff _).mpr ((hh_val i j).right hij),
    by ext i j; simpa using congr_fun₂ hM_map i j⟩)
    fun i ↦ by simpa [hh_entry, mul_right_comm] using hbdiag (σ i)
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
  classical
  let 𝒪 := (Valued.v (R := K)).valuationSubring
  let S : Finset Kˣ :=
    insert 1 ((Finset.univ ×ˢ Finset.univ).image fun p : m × m ↦ t p.fst * (t p.snd)⁻¹)
  obtain ⟨u, -, hu⟩ := S.exists_max_image (fun x : Kˣ ↦ 𝒪.valuation (x : K)) ⟨1, by simp [S]⟩
  have hu1 : 1 ≤ 𝒪.valuation (u : K) := by simpa using hu 1 (by simp [S])
  have hu_ratio (i j : m) :
      𝒪.valuation (t i : K) ≤ 𝒪.valuation (u : K) * 𝒪.valuation (t j : K) := by
    have hle := hu _ (Finset.mem_insert_of_mem (Finset.mem_image.mpr ⟨(i, j), by simp, rfl⟩))
    rw [Units.val_mul, map_mul, Units.val_inv_eq_inv_val, map_inv₀] at hle
    exact (mul_inv_le_iff₀ (pos_iff_ne_zero.mpr (by simp))).mp hle
  let e : m ≃o Fin (Fintype.card m) := (Fintype.orderIsoFinOfCardEq m rfl).symm
  let d : m → Kˣ := fun i ↦ u ^ (e i : ℕ)
  have hd : Monotone fun i ↦ 𝒪.valuation (d i : K) := fun i j hij ↦ by
    simpa [d] using pow_le_pow_right₀ hu1 (e.monotone hij)
  have hdt : Monotone fun i ↦ 𝒪.valuation ((d * t) i : K) := fun i j hij ↦ by
    rcases hij.eq_or_lt with rfl | hlt
    · exact le_rfl
    · have hpow := pow_le_pow_right₀ hu1 (Nat.succ_le_of_lt (e.strictMono hlt))
      calc 𝒪.valuation ((d * t) i : K)
          = 𝒪.valuation (u : K) ^ (e i : ℕ) * 𝒪.valuation (t i : K) := by simp [d]
        _ ≤ 𝒪.valuation (u : K) ^ (e i : ℕ) * (𝒪.valuation (u : K) * 𝒪.valuation (t j : K)) :=
            mul_le_mul' le_rfl (hu_ratio i j)
        _ = 𝒪.valuation (u : K) ^ ((e i : ℕ) + 1) * 𝒪.valuation (t j : K) := by
            rw [pow_succ, mul_assoc]
        _ ≤ 𝒪.valuation (u : K) ^ (e j : ℕ) * 𝒪.valuation (t j : K) := mul_le_mul' hpow le_rfl
        _ = 𝒪.valuation ((d * t) j : K) := by simp [d]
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
