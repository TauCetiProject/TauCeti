/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RepresentationTheory.GL2.Classification.Basic
import TauCeti.Data.Fin.Basic
import TauCeti.Data.ZMod.IntUnitsPower
import TauCeti.Data.ZMod.Two

/-!
# Isomorphisms between the irreducible admissible `(𝔤𝔩₂(ℂ), O(2))`-modules

`TauCeti.GKModule.IsCompatible.gl2Finite_or_principalSeries_or_discreteSeries` lists the irreducible
admissible compatible `(𝔤𝔩₂(ℂ), O(2))`-modules up to isomorphism: the finite-dimensional modules
`TauCeti.gl2FiniteGKModule n δ μ`, the irreducible principal series
`TauCeti.principalSeriesGKModule ε δ k μ`, and `TauCeti.discreteSeriesGKModule k μ` for `k ≥ 1`.
This file decides which of these are isomorphic. The only coincidences are

* the principal series with parameters `(ε, δ, k, μ)` and `(ε, δ + ε, 2 - k, μ)`;
* `D₁(μ)` and the principal series with parameters `(1, δ, 1, μ)`, for both values of `δ`.

## The argument

All these modules are submodules of `TauCeti.CompactWeightModule k μ`, spanned by weight vectors. An
injective morphism between two such submodules maps `v_ℓ` to a nonzero multiple of `v_ℓ`, since it
commutes with `H_c`; so the weights of the source are weights of the target. The central scalars `μ`
agree, and so do the Casimir scalars `k (k - 2) / 4`, which determine `k` up to `k ↦ 2 - k`. The
signs of the reflection `A` are compared on `v_0`, where `A` acts by `(-1) ^ δ`, or on `v_1`, where
`A Y_c` acts by `(-1) ^ δ (k - 1) / 2`.

## Main results

* `TauCeti.GKModule.Hom.eq_or_eq_two_sub_of_injective_principalSeriesGKModule`,
  `TauCeti.GKModule.Hom.eq_one_of_injective_principalSeriesGKModule_discreteSeriesGKModule`,
  `TauCeti.GKModule.Hom.eq_and_eq_of_injective_discreteSeriesGKModule`,
  `TauCeti.GKModule.Hom.eq_and_eq_and_eq_of_injective_gl2FiniteGKModule`: the conditions on the
  parameters imposed by an injective morphism, without irreducibility.
* `TauCeti.GKModule.exists_bijective_principalSeriesGKModuleHom_iff`: isomorphisms between
  irreducible principal series.
* `TauCeti.GKModule.exists_bijective_discreteSeriesGKModuleHom_iff`: `D_k(μ)` and `D_k'(μ')` are
  isomorphic only when they are equal.
* `TauCeti.GKModule.exists_bijective_principalSeriesGKModuleHom_discreteSeriesGKModule_iff`: a
  principal series is isomorphic to some `D_m(μ')` only for `ε = 1`, `k = 1`, `m = 1`, `μ' = μ`.
* `TauCeti.GKModule.exists_bijective_gl2FiniteGKModuleHom_iff`: the modules
  `TauCeti.gl2FiniteGKModule n δ μ` are pairwise non-isomorphic.
* `TauCeti.GKModule.Hom.not_injective_principalSeriesGKModule`,
  `TauCeti.GKModule.Hom.not_injective_discreteSeriesGKModule`: a finite-dimensional module, such as
  `TauCeti.gl2FiniteGKModule n δ μ`, is isomorphic to no principal series and to no `D_k(μ)`.
* `TauCeti.GKModule.IsIrreducible.exists_bijective_gl2FiniteGKModuleHom`: every irreducible
  finite-dimensional `(𝔤𝔩₂(ℂ), O(2))`-module with compact weights is one of them.

## References

* A. W. Knapp, *Local Langlands correspondence: the Archimedean case*, in *Motives*, Proc. Sympos.
  Pure Math. 55, part 2, Amer. Math. Soc., 1994, pp. 393–410, §2, pp. 398–400.
-/

public section

noncomputable section

open Matrix

attribute [local instance 100] LieRing.ofAssociativeRing

namespace TauCeti

open CompactWeightModule

namespace GKModule

/-! ### Invariants of submodules of the modules of compact weights -/

section Invariants

variable {k k' μ μ' : ℂ} {δ δ' : ZMod 2} {ℓ : ℤ}
  {N : LieSubmodule ℂ (Matrix (Fin 2) (Fin 2) ℂ) (CompactWeightModule k μ)}
  {N' : LieSubmodule ℂ (Matrix (Fin 2) (Fin 2) ℂ) (CompactWeightModule k' μ')}
  {M : GKModule (orthogonalAd (Fin 2)) N} {M' : GKModule (orthogonalAd (Fin 2)) N'}

/-- An injective morphism maps `v_ℓ` to a nonzero multiple of `v_ℓ`. -/
private theorem exists_coe_apply_weightVector (φ : Hom M M') (hφ : Function.Injective φ)
    (hℓ : weightVector k μ ℓ ∈ N) :
    ∃ c : ℂ, c ≠ 0 ∧ (φ ⟨_, hℓ⟩ : CompactWeightModule k' μ') = c • weightVector k' μ' ℓ := by
  have h : ⁅compactCartanH, (⟨_, hℓ⟩ : N)⁆ = (ℓ : ℂ) • ⟨_, hℓ⟩ := Subtype.ext (by simp)
  have h' := congrArg (Subtype.val ∘ φ) h
  simp only [Function.comp_apply, Hom.map_lie, map_smul, LieSubmodule.coe_bracket,
    LieSubmodule.coe_smul] at h'
  have h'' := eq_smul_weightVector_of_lie_compactCartanH h'
  refine ⟨_, fun h0 ↦ ?_, h''⟩
  rw [h0, zero_smul] at h''
  exact weightVector_ne_zero ℓ
    (congrArg Subtype.val (hφ ((Subtype.ext h'').trans (map_zero φ).symm)))

/-- The weights of the source of an injective morphism are weights of its target. -/
private theorem weightVector_mem_of_injective (φ : Hom M M') (hφ : Function.Injective φ)
    (hℓ : weightVector k μ ℓ ∈ N) : weightVector k' μ' ℓ ∈ N' := by
  obtain ⟨c, hc, h⟩ := exists_coe_apply_weightVector φ hφ hℓ
  exact (N'.toSubmodule.smul_mem_iff hc).1 (h ▸ (φ ⟨_, hℓ⟩).property)

/-- Modules related by an injective morphism from a nonzero module have the same central scalar. -/
private theorem central_eq [Nontrivial N] (φ : Hom M M') (hφ : Function.Injective φ) : μ = μ' := by
  obtain ⟨x, hx⟩ := exists_ne (0 : N)
  have h := φ.map_lie 1 x
  rw [one_lie_lieSubmodule, one_lie_lieSubmodule, map_smul] at h
  exact smul_left_injective ℂ ((map_ne_zero_iff φ hφ).2 hx) h

/-- Modules related by an injective morphism from a nonzero module have the same Casimir scalar, so
their parameters are equal or have sum `2`. -/
private theorem eq_or_eq_two_sub [Nontrivial N] (φ : Hom M M') (hφ : Function.Injective φ) :
    k' = k ∨ k' = 2 - k := by
  obtain ⟨x, hx⟩ := exists_ne (0 : N)
  have h : φ (gl2Casimir N x) = gl2Casimir N' (φ x) := by simp [gl2Casimir_apply]
  rw [gl2Casimir_lieSubmodule, gl2Casimir_lieSubmodule, map_smul] at h
  have h := smul_left_injective ℂ ((map_ne_zero_iff φ hφ).2 hx) h
  have : (k' - k) * (k' - (2 - k)) = 0 := by linear_combination -4 * h
  simpa [sub_eq_zero] using this

variable (hM : ∀ x : N, (M.ρ (orthogonalDiagonalReflection ℝ 1) x : CompactWeightModule k μ) =
    ((-1 : ℂ) ^ δ.val) • reflection k μ x)
  (hM' : ∀ x : N', (M'.ρ (orthogonalDiagonalReflection ℝ 1) x : CompactWeightModule k' μ') =
    ((-1 : ℂ) ^ δ'.val) • reflection k' μ' x)

include hM in
/-- `A` acts on a multiple of `v_0` by the sign `(-1) ^ δ`. -/
private theorem ρ_reflection_of_coe_eq {x : N} {c : ℂ} (hx : (x : CompactWeightModule k μ) =
    c • weightVector k μ 0) :
    M.ρ (orthogonalDiagonalReflection ℝ 1) x = ((-1 : ℂ) ^ δ.val) • x :=
  Subtype.ext (by simp [hM, hx])

include hM in
/-- `A Y_c` acts on a multiple of `v_1` by `(-1) ^ δ (k - 1) / 2`. -/
private theorem ρ_reflection_lie_of_coe_eq {x : N} {c : ℂ} (hx : (x : CompactWeightModule k μ) =
    c • weightVector k μ 1) :
    M.ρ (orthogonalDiagonalReflection ℝ 1) ⁅compactCartanY, x⁆ =
      ((-1 : ℂ) ^ δ.val * ((k - 1) / 2)) • x :=
  Subtype.ext (by simp [hM, hx, smul_smul]; ring_nf)

include hM hM' in
/-- The signs of the reflection agree if `0` is a weight. -/
private theorem sign_eq_of_zero_mem (φ : Hom M M') (hφ : Function.Injective φ)
    (h0 : weightVector k μ 0 ∈ N) : δ' = δ := by
  obtain ⟨c, -, h⟩ := exists_coe_apply_weightVector φ hφ h0
  have h1 := φ.map_ρ_apply (orthogonalDiagonalReflection ℝ 1) ⟨_, h0⟩
  rw [ρ_reflection_of_coe_eq hM' h, ρ_reflection_of_coe_eq hM (one_smul ℂ _).symm, map_smul] at h1
  have hne : φ ⟨_, h0⟩ ≠ 0 := (map_ne_zero_iff φ hφ).2 fun h' ↦
    weightVector_ne_zero 0 (congrArg Subtype.val h')
  exact (eq_of_neg_one_pow_val_mul_eq (R := ℂ) (c := 1) (by norm_num)
    (by simpa using smul_left_injective ℂ hne h1)).symm

include hM hM' in
/-- The signed scalars of `A Y_c` agree if `1` is a weight. -/
private theorem signed_eq_of_one_mem (φ : Hom M M') (hφ : Function.Injective φ)
    (h0 : weightVector k μ 1 ∈ N) :
    (-1 : ℂ) ^ δ.val * (k - 1) = (-1 : ℂ) ^ δ'.val * (k' - 1) := by
  obtain ⟨c, -, h⟩ := exists_coe_apply_weightVector φ hφ h0
  have h1 := φ.map_ρ_apply (orthogonalDiagonalReflection ℝ 1) ⁅compactCartanY, ⟨_, h0⟩⁆
  rw [φ.map_lie, ρ_reflection_lie_of_coe_eq hM' h,
    ρ_reflection_lie_of_coe_eq hM (one_smul ℂ _).symm, map_smul] at h1
  have hne : φ ⟨_, h0⟩ ≠ 0 := (map_ne_zero_iff φ hφ).2 fun h' ↦
    weightVector_ne_zero 1 (congrArg Subtype.val h')
  linear_combination 2 * smul_left_injective ℂ hne h1

end Invariants

/-! ### Principal series -/

section PrincipalSeries

variable {ε ε' δ δ' : ZMod 2} {k k' μ μ' : ℂ}

/-- The parameters of two principal series related by an injective morphism, neither assumed
irreducible, are equal or related by `(ε, δ, k, μ) ↦ (ε, δ + ε, 2 - k, μ)`. -/
theorem Hom.eq_or_eq_two_sub_of_injective_principalSeriesGKModule
    (φ : Hom (principalSeriesGKModule ε' δ' k' μ') (principalSeriesGKModule ε δ k μ))
    (hφ : Function.Injective φ) :
    ε' = ε ∧ μ' = μ ∧ (k' = k ∧ δ' = δ ∨ k' = 2 - k ∧ δ' = δ + ε) := by
  have hmem : weightVector k' μ' ε'.val ∈ principalSeries ε' k' μ' :=
    weightVector_mem_principalSeries (by simp)
  obtain rfl : ε' = ε := by simpa using weightVector_mem_of_injective φ hφ hmem
  refine ⟨rfl, central_eq φ hφ, ?_⟩
  have hk := eq_or_eq_two_sub φ hφ
  rcases ε'.eq_zero_or_eq_one with rfl | rfl
  · have := sign_eq_of_zero_mem principalSeriesGKModule_ρ_orthogonalDiagonalReflection_apply_coe
      principalSeriesGKModule_ρ_orthogonalDiagonalReflection_apply_coe φ hφ (by simp)
    subst this
    rcases hk with rfl | rfl <;> simp
  · have h := signed_eq_of_one_mem
      principalSeriesGKModule_ρ_orthogonalDiagonalReflection_apply_coe
      principalSeriesGKModule_ρ_orthogonalDiagonalReflection_apply_coe φ hφ
      (by simp)
    by_cases hk1 : k' = 1
    · subst hk1
      obtain rfl : k = 1 := by rcases hk with rfl | hk <;> [rfl; linear_combination hk]
      exact (eq_or_ne δ' δ).imp (⟨rfl, ·⟩) fun h ↦
        ⟨by norm_num, (ZMod.add_one_eq_iff_ne.2 h.symm).symm⟩
    have hne : k' - 1 ≠ -(k' - 1) := fun h0 ↦ hk1 (by linear_combination h0 / 2)
    rcases hk with rfl | rfl
    · exact .inl ⟨rfl, eq_of_neg_one_pow_val_mul_eq hne h⟩
    · refine .inr ⟨by ring, eq_of_neg_one_pow_val_mul_eq hne (h.trans ?_)⟩
      -- `ZMod 2` is `Fin 2` by definition.
      have hsign : (-1 : ℂ) ^ (δ + 1).val = -(-1 : ℂ) ^ δ.val :=
        neg_one_pow_val_add_one (n := 2) even_two δ
      rw [hsign]
      ring

/-- **Isomorphisms between irreducible principal series.** An irreducible principal series with
parameters `(ε, δ, k, μ)` is isomorphic to that with parameters `(ε', δ', k', μ')` exactly when
`ε' = ε`, `μ' = μ` and `(k', δ')` is `(k, δ)` or `(2 - k, δ + ε)`. -/
theorem exists_bijective_principalSeriesGKModuleHom_iff
    (hirr : (principalSeriesGKModule ε δ k μ).IsIrreducible) :
    (∃ φ : Hom (principalSeriesGKModule ε' δ' k' μ') (principalSeriesGKModule ε δ k μ),
      Function.Bijective φ) ↔
      ε' = ε ∧ μ' = μ ∧ (k' = k ∧ δ' = δ ∨ k' = 2 - k ∧ δ' = δ + ε) := by
  refine ⟨fun ⟨φ, hφ⟩ ↦ φ.eq_or_eq_two_sub_of_injective_principalSeriesGKModule hφ.injective, ?_⟩
  rintro ⟨rfl, rfl, ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩⟩
  · exact ⟨Hom.id _, by rw [Hom.coe_id]; exact Function.bijective_id⟩
  · exact exists_bijective_principalSeriesGKModuleHom_two_sub hirr

/-- A principal series with an injective morphism to `D_m(μ')`, `m ≥ 1`, has parameters
`ε = k = 1`, and then `m = 1` and `μ' = μ`. -/
theorem Hom.eq_one_of_injective_principalSeriesGKModule_discreteSeriesGKModule {m : ℕ}
    (φ : Hom (principalSeriesGKModule ε δ k μ) (discreteSeriesGKModule m μ'))
    (hφ : Function.Injective φ) (hm : 1 ≤ m) : ε = 1 ∧ k = 1 ∧ m = 1 ∧ μ' = μ := by
  have hw := weightVector_mem_discreteSeries_iff.1 (weightVector_mem_of_injective φ hφ
    (weightVector_mem_principalSeries (ℓ := ε.val) (by simp)))
  rw [mem_discreteSeriesWeights, abs_of_nonneg (by omega)] at hw
  have hε := ε.val_lt
  obtain ⟨rfl, hε1⟩ : m = 1 ∧ ε.val = 1 := by omega
  refine ⟨(ZMod.val_eq_one one_lt_two ε).1 hε1, ?_, rfl, (central_eq φ hφ).symm⟩
  rcases eq_or_eq_two_sub φ hφ with h | h
  · simpa using h.symm
  · push_cast at h
    linear_combination h

/-- **A principal series is isomorphic to a discrete series or its limit only at `k = 1`**: the
principal series with parameters `(ε, δ, k, μ)` is isomorphic to `D_m(μ')`, `m ≥ 1`, exactly when
`ε = 1`, `k = 1`, `m = 1` and `μ' = μ`. -/
theorem exists_bijective_principalSeriesGKModuleHom_discreteSeriesGKModule_iff {m : ℕ}
    (hm : 1 ≤ m) :
    (∃ φ : Hom (principalSeriesGKModule ε δ k μ) (discreteSeriesGKModule m μ'),
      Function.Bijective φ) ↔ ε = 1 ∧ k = 1 ∧ m = 1 ∧ μ' = μ := by
  refine ⟨fun ⟨φ, hφ⟩ ↦
    φ.eq_one_of_injective_principalSeriesGKModule_discreteSeriesGKModule hφ.injective hm, ?_⟩
  rintro ⟨rfl, rfl, rfl, rfl⟩
  exact exists_bijective_principalSeriesGKModuleHom_discreteSeriesGKModule_one δ μ'

end PrincipalSeries

/-! ### Discrete series -/

/-- An injective morphism from `D_k(μ)` to `D_k'(μ')` exists only when `k = k'` and `μ = μ'`. The
Casimir scalar alone does not separate `D₀(μ)` from `D₂(μ)`, but `Y_c v_2` vanishes only in
`D₂(μ)`. -/
theorem Hom.eq_and_eq_of_injective_discreteSeriesGKModule {k k' : ℕ} {μ μ' : ℂ}
    (φ : Hom (discreteSeriesGKModule k μ) (discreteSeriesGKModule k' μ'))
    (hφ : Function.Injective φ) : k = k' ∧ μ = μ' := by
  refine ⟨?_, central_eq φ hφ⟩
  have hmem : weightVector (k : ℂ) μ k ∈ discreteSeries k μ :=
    weightVector_mem_discreteSeries (by simp)
  have hle : k' ≤ k := by
    have := weightVector_mem_discreteSeries_iff.1 (weightVector_mem_of_injective φ hφ hmem)
    simpa using (mem_discreteSeriesWeights.1 this).1
  rcases eq_or_eq_two_sub φ hφ with h | h
  · exact_mod_cast h.symm
  have hsum : k' + k = 2 := by
    have : (k' : ℂ) + k = 2 := by linear_combination h
    exact_mod_cast this
  -- The remaining case is `k = 2`, `k' = 0`, where `Y_c v_2 = 0` in the source only.
  by_contra hne
  obtain ⟨rfl, rfl⟩ : k = 2 ∧ k' = 0 := by omega
  obtain ⟨c, hc, hv⟩ := exists_coe_apply_weightVector φ hφ hmem
  have hY : ⁅compactCartanY, (⟨_, hmem⟩ : discreteSeries 2 μ)⁆ = 0 := Subtype.ext (by simp)
  have h0 := congrArg Subtype.val (φ.map_lie compactCartanY ⟨_, hmem⟩)
  rw [hY, map_zero, LieSubmodule.coe_bracket, hv, lie_smul, lie_compactCartanY_weightVector] at h0
  exact smul_ne_zero hc (smul_ne_zero (by norm_num) (weightVector_ne_zero _)) h0.symm

/-- **`D_k(μ)` and `D_k'(μ')` are isomorphic only when `k = k'` and `μ = μ'`.** -/
theorem exists_bijective_discreteSeriesGKModuleHom_iff {k k' : ℕ} {μ μ' : ℂ} :
    (∃ φ : Hom (discreteSeriesGKModule k μ) (discreteSeriesGKModule k' μ'),
      Function.Bijective φ) ↔ k = k' ∧ μ = μ' := by
  refine ⟨fun ⟨φ, hφ⟩ ↦ φ.eq_and_eq_of_injective_discreteSeriesGKModule hφ.injective, ?_⟩
  rintro ⟨rfl, rfl⟩
  exact ⟨Hom.id _, by rw [Hom.coe_id]; exact Function.bijective_id⟩

/-! ### Finite-dimensional modules -/

/-- An injective morphism from `TauCeti.gl2FiniteGKModule n δ μ` to
`TauCeti.gl2FiniteGKModule n' δ' μ'` exists only when the parameters are equal. -/
theorem Hom.eq_and_eq_and_eq_of_injective_gl2FiniteGKModule {n n' : ℕ} {δ δ' : ZMod 2} {μ μ' : ℂ}
    (φ : Hom (gl2FiniteGKModule n δ μ) (gl2FiniteGKModule n' δ' μ')) (hφ : Function.Injective φ) :
    n = n' ∧ δ = δ' ∧ μ = μ' := by
  obtain rfl : n = n' := by
    rcases eq_or_eq_two_sub φ hφ with h | h
    · exact_mod_cast (neg_injective h).symm
    · have : (n' : ℂ) + n + 2 = 0 := by linear_combination -h
      norm_cast at this
  refine ⟨rfl, ?_, central_eq φ hφ⟩
  rcases n.even_or_odd with ⟨j, hj⟩ | ⟨j, hj⟩
  · refine (sign_eq_of_zero_mem gl2FiniteGKModule_ρ_orthogonalDiagonalReflection_apply_coe
      gl2FiniteGKModule_ρ_orthogonalDiagonalReflection_apply_coe φ hφ ?_).symm
    rw [weightVector_mem_gl2FiniteModule_iff, mem_gl2FiniteWeights, abs_zero]
    omega
  · refine eq_of_neg_one_pow_val_mul_eq (fun h ↦ ?_) (signed_eq_of_one_mem
      gl2FiniteGKModule_ρ_orthogonalDiagonalReflection_apply_coe
      gl2FiniteGKModule_ρ_orthogonalDiagonalReflection_apply_coe φ hφ ?_)
    · have : (n : ℂ) + 1 = 0 := by linear_combination -h / 2
      exact n.cast_add_one_ne_zero this
    · rw [weightVector_mem_gl2FiniteModule_iff, mem_gl2FiniteWeights, abs_one]
      omega

/-- **The irreducible finite-dimensional modules `TauCeti.gl2FiniteGKModule n δ μ` are pairwise
non-isomorphic.** -/
theorem exists_bijective_gl2FiniteGKModuleHom_iff {n n' : ℕ} {δ δ' : ZMod 2} {μ μ' : ℂ} :
    (∃ φ : Hom (gl2FiniteGKModule n δ μ) (gl2FiniteGKModule n' δ' μ'), Function.Bijective φ) ↔
      n = n' ∧ δ = δ' ∧ μ = μ' := by
  refine ⟨fun ⟨φ, hφ⟩ ↦ φ.eq_and_eq_and_eq_of_injective_gl2FiniteGKModule hφ.injective, ?_⟩
  rintro ⟨rfl, rfl, rfl⟩
  exact ⟨Hom.id _, by rw [Hom.coe_id]; exact Function.bijective_id⟩

section FiniteDimensional

variable {V : Type*} [AddCommGroup V] [Module ℂ V] [LieRingModule (Matrix (Fin 2) (Fin 2) ℂ) V]
  [LieModule ℂ (Matrix (Fin 2) (Fin 2) ℂ) V] {M : GKModule (orthogonalAd (Fin 2)) V}

/-- **No principal series is isomorphic to a finite-dimensional `(𝔤𝔩₂(ℂ), O(2))`-module**, such as
`TauCeti.gl2FiniteGKModule n δ μ`: a morphism from a principal series to a finite-dimensional module
is not injective. -/
theorem Hom.not_injective_principalSeriesGKModule [FiniteDimensional ℂ V] {ε δ : ZMod 2} {k μ : ℂ}
    (φ : Hom (principalSeriesGKModule ε δ k μ) M) : ¬Function.Injective φ := fun hφ ↦
  not_finiteDimensional_principalSeries ε k μ
    (Module.Finite.of_injective φ.toLieModuleHom.toLinearMap hφ)

/-- **No `D_k(μ)` is isomorphic to a finite-dimensional `(𝔤𝔩₂(ℂ), O(2))`-module**, such as
`TauCeti.gl2FiniteGKModule n δ μ`: a morphism from `D_k(μ)` to a finite-dimensional module is not
injective. -/
theorem Hom.not_injective_discreteSeriesGKModule [FiniteDimensional ℂ V] {k : ℕ} {μ : ℂ}
    (φ : Hom (discreteSeriesGKModule k μ) M) : ¬Function.Injective φ := fun hφ ↦
  not_finiteDimensional_discreteSeries k μ
    (Module.Finite.of_injective φ.toLieModuleHom.toLinearMap hφ)

/-- **The irreducible finite-dimensional `(𝔤𝔩₂(ℂ), O(2))`-modules** with compact weights are the
modules `TauCeti.gl2FiniteGKModule n δ μ`. By
`TauCeti.GKModule.exists_bijective_gl2FiniteGKModuleHom_iff` the parameters are unique. -/
theorem IsIrreducible.exists_bijective_gl2FiniteGKModuleHom [FiniteDimensional ℂ V]
    (hM : M.IsIrreducible) (h : M.HasCompactWeights) :
    ∃ (n : ℕ) (δ : ZMod 2) (μ : ℂ), ∃ φ : Hom (gl2FiniteGKModule n δ μ) M,
      Function.Bijective φ := by
  rcases hM.gl2Finite_or_principalSeries_or_discreteSeries
    (Representation.hasFiniteMultiplicities_of_finiteDimensional _) h with
    h | ⟨ε, δ, k, μ, -, φ, hφ⟩ | ⟨k, μ, -, φ, hφ⟩
  · exact h
  · exact absurd hφ.injective φ.not_injective_principalSeriesGKModule
  · exact absurd hφ.injective φ.not_injective_discreteSeriesGKModule

open scoped Matrix.Norms.Operator in
attribute [local instance] NormedAddCommGroup.toSeminormedAddCommGroup
  Matrix.linftyOpTopologicalSpace Matrix.linftyOpContinuousStar in
/-- **The irreducible finite-dimensional compatible `(𝔤𝔩₂(ℂ), O(2))`-modules** are the modules
`TauCeti.gl2FiniteGKModule n δ μ`. -/
theorem IsCompatible.exists_bijective_gl2FiniteGKModuleHom [FiniteDimensional ℂ V]
    (hcomp : M.IsCompatible (orthogonalLieInclusion (Fin 2))) (hM : M.IsIrreducible) :
    ∃ (n : ℕ) (δ : ZMod 2) (μ : ℂ), ∃ φ : Hom (gl2FiniteGKModule n δ μ) M,
      Function.Bijective φ :=
  hM.exists_bijective_gl2FiniteGKModuleHom hcomp.hasCompactWeights

end FiniteDimensional

end GKModule

end TauCeti
