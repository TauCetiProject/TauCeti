/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.GroupTheory.Nilpotent
public import TauCeti.RingTheory.PowerSeries.Coordinate.Jet
public import TauCeti.RingTheory.PowerSeries.Coordinate.SemidirectProduct
import TauCeti.RingTheory.PowerSeries.Substitution

/-!
# The congruence filtration of formal coordinates

For `N : ℕ` write `K_N = TauCeti.FormalCoordinate.jetKernel R N` for the formal coordinates over a
commutative ring `R` that are congruent to `X` modulo `X ^ (N + 1)`. Then `K_0` is the whole group
`Aut(O)(R)` of formal coordinates and `K_1` is the subgroup `Aut⁺(O)(R)` of strict coordinates, the
kernel of the linear coefficient (`TauCeti.FormalCoordinate.jetKernel_one`). This file shows that
the descending filtration `K_1 ⊇ K_2 ⊇ ⋯` of `Aut⁺(O)(R)` behaves like the filtration of a
pro-unipotent group, over every commutative ring `R`, nonreduced ones included.

The basic estimate is that a coordinate `φ ∈ K_N` moves every series divisible by `X ^ j` by a
series divisible by `X ^ (j + N)`. Applied to `φ - X` and `ψ - X`, it shows that composition is
addition to first order: for `φ ∈ K_N` and `ψ ∈ K_M`,
`φ ∘ ψ ≡ φ + ψ - X ≡ ψ ∘ φ` modulo `X ^ (N + M + 1)`. Two consequences follow.

* The filtration is central: `⁅K_N, K_M⁆ ≤ K_(N + M)`.
* For `N ≥ 1` the coefficient of `X ^ (N + 1)` is a surjective homomorphism from `K_N` onto the
  additive group of `R` with kernel `K_(N + 1)`, so that `K_N / K_(N + 1) ≃ 𝔾_a(R)`, naturally in
  `R`. The coordinate `u⁻¹ φ(u X)`, that is `homothety u⁻¹ * φ * homothety u`, has `u ^ N` times
  the leading coefficient of `φ`; so the action `TauCeti.FormalCoordinate.homothetyConj` of `u`
  on strict coordinates, conjugation `φ ↦ u φ(u⁻¹ X)` by the homothety `X ↦ u X`, preserves each
  `K_N` and acts on this quotient through the character `u⁻ᴺ`.

Finally the filtration is separated, `⨅ N, K_N = ⊥` (`TauCeti.FormalCoordinate.iInf_jetKernel`),
and `Aut(O)(R)` is the inverse limit of its jet groups (`TauCeti.FormalCoordinate.jetLimitEquiv`).

## Main definitions

* `TauCeti.FormalCoordinate.jetKernelLeadingCoeff R N`: for `N : ℕ+`, the coefficient of
  `X ^ (N + 1)` as a homomorphism from `K_N` to `Multiplicative R`.
* `TauCeti.FormalCoordinate.jetKernelQuotientMulEquiv R N`: the isomorphism
  `K_N / K_(N + 1) ≃* Multiplicative R` for `N : ℕ+`.

## Main results

* `TauCeti.FormalCoordinate.X_pow_dvd_subst_sub`: if `φ ∈ K_N` and `X ^ j ∣ f`, then
  `X ^ (j + N) ∣ f (φ) - f`.
* `TauCeti.FormalCoordinate.X_pow_dvd_toPowerSeries_mul_sub_add`: if `φ ∈ K_N` and `ψ ∈ K_M`,
  then `φ ∘ ψ ≡ φ + ψ - X` modulo `X ^ (N + M + 1)`.
* `TauCeti.FormalCoordinate.commutator_jetKernel_le`: `⁅K_N, K_M⁆ ≤ K_(N + M)`.
* `TauCeti.FormalCoordinate.ker_jetKernelLeadingCoeff`,
  `TauCeti.FormalCoordinate.jetKernelLeadingCoeff_surjective`: the leading coefficient of
  `K_N` is onto with kernel `K_(N + 1)`.
* `TauCeti.FormalCoordinate.jetKernelLeadingCoeff_homothety_inv_mul_mul_homothety`: the
  coordinate `u⁻¹ φ(u X)` has `u ^ N` times the leading coefficient of `φ`.
* `TauCeti.FormalCoordinate.homothetyConj_mem_jetKernel`,
  `TauCeti.FormalCoordinate.jetKernelLeadingCoeff_homothetyConj`: the action `homothetyConj u`
  of `u` on strict coordinates preserves `K_N` and multiplies the leading coefficient by `u⁻ᴺ`.

## References

* E. Frenkel, *Langlands correspondence for loop groups*, Cambridge University Press (2007),
  §3.5.3.
-/

public section

open PowerSeries

open scoped commutatorElement

namespace TauCeti.FormalCoordinate

variable {R : Type*} [CommRing R]

/-! ### The basic estimate -/

/-- A coordinate in `jetKernel R N` moves every series divisible by `X ^ j` by a series divisible
by `X ^ (j + N)`: if `φ ≡ X` modulo `X ^ (N + 1)` and `X ^ j ∣ f`, then
`X ^ (j + N) ∣ f (φ) - f`. -/
theorem X_pow_dvd_subst_sub {N j : ℕ} {φ : FormalCoordinate R} (hφ : φ ∈ jetKernel R N)
    {f : R⟦X⟧} (hf : X ^ j ∣ f) : X ^ (j + N) ∣ f.subst φ.toPowerSeries - f := by
  obtain ⟨g, rfl⟩ := hf
  -- Write `φ = X u`; then `X ^ N ∣ u - 1`.
  set u : R⟦X⟧ := PowerSeries.mk fun n ↦ coeff (n + 1) φ.toPowerSeries
  have hφu : φ.toPowerSeries = X * u := toPowerSeries_eq_X_mul φ
  have hu : X ^ N ∣ u - 1 := by
    obtain ⟨c, hc⟩ := (mem_jetKernel.mp hφ)
    refine ⟨c, X_mul_cancel ?_⟩
    rw [mul_sub, mul_one, ← hφu, hc, pow_succ', mul_assoc]
  -- Since `g (φ) ≡ g` modulo `X ^ (N + 1)`, the difference is
  -- `X ^ j (u ^ j (g (φ) - g) + (u ^ j - 1) g)`.
  have hg : X ^ N ∣ g.subst φ.toPowerSeries - g := by
    have h := X_pow_dvd_subst_sub_subst φ.constantCoeff_toPowerSeries (mem_jetKernel.mp hφ) g
    rw [X_subst] at h
    exact (pow_dvd_pow X N.le_succ).trans h
  have heq : (X ^ j * g).subst φ.toPowerSeries - X ^ j * g =
      X ^ j * (u ^ j * (g.subst φ.toPowerSeries - g) + (u ^ j - 1) * g) := by
    rw [subst_mul φ.hasSubst, subst_pow φ.hasSubst, subst_X φ.hasSubst, hφu]
    ring
  rw [heq, pow_add]
  exact mul_dvd_mul_left _ (dvd_add (hg.mul_left _)
    ((hu.trans (by simpa using sub_dvd_pow_sub_pow u 1 j)).mul_right _))

/-- Composition is addition to first order: if `φ ≡ X` modulo `X ^ (N + 1)` and `ψ ≡ X` modulo
`X ^ (M + 1)`, then `φ ∘ ψ ≡ φ + ψ - X` modulo `X ^ (N + M + 1)`. -/
theorem X_pow_dvd_toPowerSeries_mul_sub_add {N M : ℕ} {φ ψ : FormalCoordinate R}
    (hφ : φ ∈ jetKernel R N) (hψ : ψ ∈ jetKernel R M) :
    X ^ (N + M + 1) ∣ (φ * ψ).toPowerSeries - (φ.toPowerSeries + ψ.toPowerSeries - X) := by
  -- With `φ = X + a`, the composite is `ψ + a (ψ)`, and `a (ψ) ≡ a` modulo `X ^ (N + 1 + M)`.
  have h := X_pow_dvd_subst_sub hψ (mem_jetKernel.mp hφ)
  rw [subst_sub ψ.hasSubst, subst_X ψ.hasSubst] at h
  rw [toPowerSeries_mul, add_right_comm]
  convert h using 1
  ring

/-- If `φ ≡ X` modulo `X ^ (N + 1)` and `ψ ≡ X` modulo `X ^ (M + 1)`, then `φ` and `ψ` commute
modulo `X ^ (N + M + 1)`. -/
theorem X_pow_dvd_toPowerSeries_mul_sub_mul {N M : ℕ} {φ ψ : FormalCoordinate R}
    (hφ : φ ∈ jetKernel R N) (hψ : ψ ∈ jetKernel R M) :
    X ^ (N + M + 1) ∣ (φ * ψ).toPowerSeries - (ψ * φ).toPowerSeries := by
  have h := X_pow_dvd_toPowerSeries_mul_sub_add hψ hφ
  rw [add_comm M N, add_comm ψ.toPowerSeries] at h
  simpa using dvd_sub (X_pow_dvd_toPowerSeries_mul_sub_add hφ hψ) h

/-! ### The filtration is central -/

/-- The commutator of a coordinate congruent to `X` modulo `X ^ (N + 1)` and one congruent to
`X` modulo `X ^ (M + 1)` is congruent to `X` modulo `X ^ (N + M + 1)`. -/
theorem commutatorElement_mem_jetKernel {N M : ℕ} {φ ψ : FormalCoordinate R}
    (hφ : φ ∈ jetKernel R N) (hψ : ψ ∈ jetKernel R M) : ⁅φ, ψ⁆ ∈ jetKernel R (N + M) := by
  -- `⁅φ, ψ⁆ = (φ ψ) (ψ φ)⁻¹`, and right composition preserves congruence modulo `X ^ n`.
  have h := X_pow_dvd_mul_sub_mul_right (ψ * φ)⁻¹ (X_pow_dvd_toPowerSeries_mul_sub_mul hφ hψ)
  rw [mul_inv_cancel, toPowerSeries_one] at h
  rw [mem_jetKernel, commutatorElement_def]
  simpa [mul_assoc] using h

/-- **The congruence filtration is central**: `⁅K_N, K_M⁆ ≤ K_(N + M)`. -/
theorem commutator_jetKernel_le (N M : ℕ) :
    ⁅jetKernel R N, jetKernel R M⁆ ≤ jetKernel R (N + M) :=
  Subgroup.commutator_le.mpr fun _ hφ _ hψ ↦ commutatorElement_mem_jetKernel hφ hψ

variable (R) in
/-- **The finite quotients of the strict coordinates are nilpotent**: the images of
`K_1 ⊇ K_2 ⊇ ⋯ ⊇ K_N` form a descending central series of `K_1 / K_N`. -/
instance isNilpotent_jetKernel_one_quotient (N : ℕ) :
    Group.IsNilpotent (jetKernel R 1 ⧸ (jetKernel R N).subgroupOf (jetKernel R 1)) := by
  rw [Subgroup.nilpotent_iff_finite_descending_central_series]
  refine ⟨N, fun i ↦ ((jetKernel R (i + 1)).subgroupOf (jetKernel R 1)).map (QuotientGroup.mk' _),
    ⟨?_, ?_⟩, ?_⟩
  · simp only [zero_add, Subgroup.subgroupOf_self]
    exact Subgroup.map_top_of_surjective _ (QuotientGroup.mk'_surjective _)
  · rintro _ i ⟨a, ha, rfl⟩ g
    obtain ⟨b, rfl⟩ := QuotientGroup.mk'_surjective _ g
    refine ⟨⁅a, b⁆, ?_, map_commutatorElement _ _ _⟩
    rw [SetLike.mem_coe, Subgroup.mem_subgroupOf] at ha ⊢
    -- The inclusion of `K_1` into all coordinates preserves commutators.
    rw [← Subgroup.coe_subtype, map_commutatorElement]
    exact commutatorElement_mem_jetKernel ha b.property
  · rw [Subgroup.map_eq_bot_iff, QuotientGroup.ker_mk']
    exact Subgroup.subgroupOf_mono _ (jetKernel_mono N.le_succ)

/-! ### The graded pieces -/

section Graded

variable (N : ℕ+)

/-- For `N ≥ 1` the identity coordinate `X` has no term in degree `N + 1`. -/
private theorem coeff_succ_X : coeff (N + 1) (X : R⟦X⟧) = 0 := by
  simp [coeff_X]

variable (R) in
/-- For `N ≥ 1`, the **leading coefficient** of a coordinate `φ = X + a X ^ (N + 1) + ⋯`
congruent to `X` modulo `X ^ (N + 1)` is `a`. It is a homomorphism to the additive group of `R`,
since composition in `jetKernel R N` is addition modulo `X ^ (2 N + 1)`. -/
noncomputable def jetKernelLeadingCoeff : jetKernel R N →* Multiplicative R where
  toFun φ := .ofAdd (coeff (N + 1) (φ : FormalCoordinate R).toPowerSeries)
  map_one' := by
    rw [Subgroup.coe_one, toPowerSeries_one, coeff_succ_X, ofAdd_zero]
  map_mul' φ ψ := by
    rw [← ofAdd_add, Subgroup.coe_mul]
    congr 1
    -- The composite agrees with `φ + ψ - X` in degree `N + 1 < 2 N + 1`.
    have h := X_pow_dvd_iff.mp (X_pow_dvd_toPowerSeries_mul_sub_add φ.property ψ.property) (N + 1)
      (by have := N.pos; omega)
    rwa [map_sub, sub_eq_zero, map_sub, map_add, coeff_succ_X, sub_zero] at h

@[simp]
theorem toAdd_jetKernelLeadingCoeff_apply (φ : jetKernel R N) :
    (jetKernelLeadingCoeff R N φ).toAdd = coeff (N + 1) (φ : FormalCoordinate R).toPowerSeries :=
  (rfl)

/-- The coordinate `X + a X ^ (N + 1)` lies in `jetKernel R N`. -/
theorem ofStrictCoeffs_single_mem_jetKernel (a : R) :
    ofStrictCoeffs (Pi.single N a) ∈ jetKernel R N := by
  rw [mem_jetKernel, toPowerSeries_ofStrictCoeffs_single, add_sub_cancel_left]
  exact dvd_mul_left _ _

/-- The leading coefficient of `X + a X ^ (N + 1)` is `a`. -/
@[simp]
theorem jetKernelLeadingCoeff_ofStrictCoeffs_single (a : R) :
    jetKernelLeadingCoeff R N
      ⟨ofStrictCoeffs (Pi.single N a),
        ofStrictCoeffs_single_mem_jetKernel N a⟩ = .ofAdd a := by
  refine Multiplicative.toAdd.injective ?_
  rw [toAdd_jetKernelLeadingCoeff_apply, toAdd_ofAdd]
  exact (coeff_succ_ofStrictCoeffs _ N).trans (Pi.single_eq_same _ _)

/-- Every element of `R` is the leading coefficient of some coordinate in `jetKernel R N`. -/
theorem jetKernelLeadingCoeff_surjective : Function.Surjective (jetKernelLeadingCoeff R N) :=
  fun a ↦ ⟨_, jetKernelLeadingCoeff_ofStrictCoeffs_single N a.toAdd⟩

/-- A coordinate in `jetKernel R N` has leading coefficient `0` exactly when it lies in
`jetKernel R (N + 1)`. -/
theorem ker_jetKernelLeadingCoeff :
    (jetKernelLeadingCoeff R N).ker = (jetKernel R (N + 1)).subgroupOf (jetKernel R N) := by
  ext φ
  rw [MonoidHom.mem_ker, Subgroup.mem_subgroupOf, mem_jetKernel, ← toAdd_eq_zero,
    toAdd_jetKernelLeadingCoeff_apply]
  -- Divisibility by `X ^ (N + 2)` adds the vanishing of the coefficient of `X ^ (N + 1)` to
  -- divisibility by `X ^ (N + 1)`.
  have hφ := X_pow_dvd_iff.mp (mem_jetKernel.mp φ.property)
  rw [X_pow_dvd_iff]
  have hX := coeff_succ_X (R := R) N
  constructor
  · intro h m hm
    rcases Nat.lt_succ_iff_lt_or_eq.mp hm with hm | rfl
    · exact hφ m hm
    · rw [map_sub, h, hX, sub_zero]
  · intro h
    simpa [hX] using h (N + 1) (Nat.lt_succ_self _)

variable (R) in
/-- **The graded pieces of the congruence filtration are additive groups**: for `N ≥ 1`, the
leading coefficient identifies `K_N / K_(N + 1)` with the additive group of `R`. -/
noncomputable def jetKernelQuotientMulEquiv :
    jetKernel R N ⧸ (jetKernel R (N + 1)).subgroupOf (jetKernel R N) ≃* Multiplicative R :=
  (QuotientGroup.quotientMulEquivOfEq (ker_jetKernelLeadingCoeff N).symm).trans
    (QuotientGroup.quotientKerEquivOfSurjective _ (jetKernelLeadingCoeff_surjective N))

@[simp]
theorem jetKernelQuotientMulEquiv_mk (φ : jetKernel R N) :
    jetKernelQuotientMulEquiv R N φ = jetKernelLeadingCoeff R N φ :=
  (rfl)

/-- The leading coefficient is natural in the coefficients: base change along `f` applies `f` to
it. -/
theorem jetKernelLeadingCoeff_map {S : Type*} [CommRing S] (f : R →+* S) (φ : jetKernel R N) :
    jetKernelLeadingCoeff S N ⟨map f φ, jetKernel_le_comap_map f N φ.property⟩ =
      .ofAdd (f (jetKernelLeadingCoeff R N φ).toAdd) := by
  refine Multiplicative.toAdd.injective ?_
  rw [toAdd_jetKernelLeadingCoeff_apply, toAdd_jetKernelLeadingCoeff_apply, toAdd_ofAdd,
    toPowerSeries_map, coeff_map]

/-- The coordinate `u⁻¹ φ(u X)`, that is `homothety u⁻¹ * φ * homothety u`, has `u ^ N` times the
leading coefficient of `φ`. So conjugation `φ ↦ u φ(u⁻¹ X)` by the homothety `X ↦ u X` acts on
the leading coefficient through the character `u⁻ᴺ`. -/
theorem jetKernelLeadingCoeff_homothety_inv_mul_mul_homothety (u : Rˣ) (φ : jetKernel R N) :
    (jetKernelLeadingCoeff R N
        ⟨homothety u⁻¹ * φ * homothety u,
          homothety_inv_mul_mul_homothety_mem_jetKernel u φ.property⟩).toAdd =
      (u : R) ^ (N : ℕ) * (jetKernelLeadingCoeff R N φ).toAdd := by
  rw [toAdd_jetKernelLeadingCoeff_apply, toAdd_jetKernelLeadingCoeff_apply,
    coeff_homothety_inv_mul_mul_homothety, pow_succ', ← mul_assoc, Units.inv_mul, one_mul]

end Graded

/-! ### The action of `𝔾_m` on the filtration -/

/-- The action `homothetyConj u` of a unit on the strict coordinates, `φ ↦ u φ(u⁻¹ X)`, preserves
each congruence subgroup `jetKernel R N`. Here `jetKernel R 1` is the group of strict coordinates
on which `homothetyConj` acts, by `jetKernel_one`. -/
theorem homothetyConj_mem_jetKernel {N : ℕ} (u : Rˣ) {φ : (linearCoeff (R := R)).ker}
    (hφ : (φ : FormalCoordinate R) ∈ jetKernel R N) :
    (homothetyConj R u φ : FormalCoordinate R) ∈ jetKernel R N := by
  rw [coe_homothetyConj_apply]
  simpa using homothety_inv_mul_mul_homothety_mem_jetKernel u⁻¹ hφ

/-- **`𝔾_m` acts on the graded pieces through `u⁻ᴺ`**: for `N ≥ 1` the action `homothetyConj u`
of a unit on the strict coordinates multiplies the leading coefficient of a coordinate in
`jetKernel R N` by `u⁻ᴺ`. -/
theorem jetKernelLeadingCoeff_homothetyConj (N : ℕ+) (u : Rˣ) {φ : (linearCoeff (R := R)).ker}
    (hφ : (φ : FormalCoordinate R) ∈ jetKernel R N) :
    (jetKernelLeadingCoeff R N ⟨homothetyConj R u φ, homothetyConj_mem_jetKernel u hφ⟩).toAdd =
      ((u⁻¹ : Rˣ) : R) ^ (N : ℕ) * (jetKernelLeadingCoeff R N ⟨φ, hφ⟩).toAdd := by
  have h := jetKernelLeadingCoeff_homothety_inv_mul_mul_homothety N u⁻¹ ⟨φ, hφ⟩
  simp only [inv_inv] at h
  rw [← h]
  congr 3
  exact coe_homothetyConj_apply u φ

end TauCeti.FormalCoordinate
