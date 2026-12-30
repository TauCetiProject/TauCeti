/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.RingTheory.RootsOfUnity.PrimitiveRoots
public import Mathlib.RingTheory.Valuation.RamificationGroup
public import Mathlib.RingTheory.DedekindDomain.AdicValuation.Valuation
public import TauCeti.RingTheory.Valuation.Center.Basic
import TauCeti.RingTheory.Valuation.Ramification.Group

/-!
# Tame generators of inertia at a place of `Ω`

Let `R` be a Dedekind domain with fraction field `K` (for example `𝓞 K` for a number field `K`,
or a henselian discrete valuation ring), `K ⊆ Ω` a field extension, `v` a height-one prime of `R`
and `A` a valuation subring of `Ω` (a place of `Ω`), with inertia group `I_A ≤ Gal(Ω/K)`. An
element `γ` of `I_A` is a *tame generator* at `A` above `v` (`ValuationSubring.IsTameGeneratorAt A
v γ`) if for every `n` prime to the residue characteristic of `v`, that is `(n : R) ∉ v`, there
are a uniformiser
`π ∈ K` at `v` and `y ∈ Ω` with `y ^ n = π` such that `γ y / y` is a primitive `n`-th root of
unity. The uniformiser and the root may depend on `n`, and the primitive root is not prescribed.

## Main definitions

* `ValuationSubring.IsTameGeneratorAt A v γ`: `γ` is a tame generator of inertia at `A` above `v`.
  `ValuationSubring.isTameGeneratorAt_iff` unfolds it into its two conditions.

## Main results

* `ValuationSubring.IsCenteredAt.isTameGeneratorAt_iff`: for `A` centred at `v` (for number
  fields, `A.LiesOver v`), the predicate with the condition on `n` read at `A`
  (`A.valuation n = 1`).
* `ValuationSubring.IsTameGeneratorAt.exists_root_apply_ne_self`: for `n ≥ 2` prime to `v`, a
  tame generator moves an `n`-th root of a uniformiser of `K` at `v`.
* `ValuationSubring.IsTameGeneratorAt.ne_one`, `ValuationSubring.not_isTameGeneratorAt_one`: a
  tame generator is not the identity.
* `ValuationSubring.IsTameGeneratorAt.inv`, `ValuationSubring.isTameGeneratorAt_inv_iff`: tame
  generators are stable under inversion.
* `ValuationSubring.IsTameGeneratorAt.of_semiconj`: tame generators transport along a ring
  automorphism of `Ω` restricting to an automorphism `τ` of `K` carrying the valuation of `v` to
  another height-one prime `w` (`w.valuation K (τ x) = v.valuation K x`).

## Implementation notes

The place `v` is a parameter, not read off `A`: the predicate makes sense for any `A`, and the
consumers assume `A` is centred at `v` (`A.LiesOver v` for number fields). Being prime to the
residue characteristic is `(n : R) ∉ v`, which for `A` centred at `v` is `A.valuation n = 1`
(`ValuationSubring.IsCenteredAt.valuation_natCast_eq_one_iff`); it excludes `n = 0`. A uniformiser
at `v` is `v.valuation K π = exp (-1)`, which for a number field and `A` over `v` is
irreducibility in `A ∩ K` (`ValuationSubring.LiesOver.irreducible_iff`). This is the convention
of Tau Ceti's place API.
Inertia membership is stated in `Gal(Ω/K)`, as in `TauCeti.GaloisRep.inertiaAbove`, so a tame
generator at `A` over `v ∈ T` lies in `I_T`
(`TauCeti.GaloisRep.map_inertiaSubgroup_subset_inertiaAbove`). Tame generators are used to prescribe
the value of a tamely ramified character on inertia. The definition makes sense for any extension
`Ω` of `K`; tame generators need not exist for a general `Ω`. For a number field `K`,
`Ω = AlgebraicClosure K` and `A` over `v` they exist
(`ValuationSubring.LiesOver.exists_isTameGeneratorAt`, in
`TauCeti/NumberTheory/NumberField/AbsoluteGaloisGroup/Place/Padic/Tame/Generator.lean`).

## References

* [J.-P. Serre, *Corps locaux*][serre1968] (*Local Fields*), Chapter IV, §2, for tame inertia.
* J. Neukirch, *Algebraic Number Theory*, Grundlehren **322**, Springer, 1999, Chapter II, §9,
  for tamely ramified extensions.

## Provenance

The predicate follows `New.IsTameGenerator` (`src/Lib/ClassField/Local/ArtinMap.lean`) in
grh-lean (https://github.com/lsernau/grh-lean, commit `72fead102f663d5c7a407964a13dc0cf9d977207`,
Apache 2.0, Copyright 2026 Anthropic, PBC). **Adapted, not copied**: it is stated with Mathlib's
`ValuationSubring.inertiaSubgroup`, the `v`-adic valuation of a `HeightOneSpectrum` and an element
of `Gal(Ω/K)`, for any field extension `Ω` of `K`.
-/

public section

open IsDedekindDomain
open scoped Pointwise

namespace ValuationSubring

variable {R K Ω : Type*} [CommRing R] [IsDedekindDomain R] [Field K] [Algebra R K]
  [IsFractionRing R K] [Field Ω] [Algebra K Ω] (A : ValuationSubring Ω) (v : HeightOneSpectrum R)

/-- **A tame generator of inertia at a place of `Ω`.** The element `γ` of `Gal(Ω/K)` lies in the
inertia group of `A`, and for every `n` prime to the residue characteristic of `v` there are a
uniformiser `π ∈ K` at `v` and `y ∈ Ω` with `y ^ n = π` such that `γ y / y` is a primitive
`n`-th root of unity. It is meant for `A` lying over `v` (`ValuationSubring.LiesOver`), which the
results below assume where they need it. -/
@[mk_iff]
structure IsTameGeneratorAt (γ : Ω ≃ₐ[K] Ω) : Prop where
  /-- `γ` lies in the inertia group of `A`, read in `Gal(Ω/K)`. -/
  mem_inertia : γ ∈ (A.inertiaSubgroup K).map (A.decompositionSubgroup K).subtype
  /-- For `n` prime to `v`, `γ` multiplies an `n`-th root of a uniformiser at `v` by a primitive
  `n`-th root of unity. -/
  exists_root (n : ℕ) : (n : R) ∉ v.asIdeal → ∃ π : K,
    v.valuation K π = WithZero.exp (-1) ∧
      ∃ y : Ω, y ^ n = algebraMap K Ω π ∧ IsPrimitiveRoot (γ y / y) n

namespace IsTameGeneratorAt

variable {A v} {γ : Ω ≃ₐ[K] Ω}

/-- **A tame generator moves roots of uniformisers.** For `n ≥ 2` prime to `v`, a tame generator
moves some `n`-th root of a uniformiser of `K` at `v`. -/
theorem exists_root_apply_ne_self (h : A.IsTameGeneratorAt v γ) {n : ℕ}
    (hn : (n : R) ∉ v.asIdeal) (hn1 : 1 < n) : ∃ π : K, v.valuation K π = WithZero.exp (-1) ∧
      ∃ y : Ω, y ^ n = algebraMap K Ω π ∧ γ y ≠ y := by
  obtain ⟨π, hπ, y, hy, hprim⟩ := h.exists_root n hn
  have hy0 : y ≠ 0 := (div_ne_zero_iff.mp (hprim.ne_zero (by omega))).2
  exact ⟨π, hπ, y, hy, fun hγ ↦ hprim.ne_one hn1 (by rw [hγ, div_self hy0])⟩

/-- **A tame generator is not the identity.** -/
theorem ne_one (h : A.IsTameGeneratorAt v γ) : γ ≠ 1 := by
  have h23 : ((2 : ℕ) : R) ∉ v.asIdeal ∨ ((3 : ℕ) : R) ∉ v.asIdeal := by
    by_contra! hc
    have := v.isPrime
    exact Ideal.IsPrime.notMem_of_isCoprime_of_mem (by decide : Nat.Coprime 2 3).cast hc.1 hc.2
  rintro rfl
  rcases h23 with h2 | h3
  · obtain ⟨_, _, y, _, hy⟩ := h.exists_root_apply_ne_self h2 one_lt_two
    exact hy (AlgEquiv.one_apply y)
  · obtain ⟨_, _, y, _, hy⟩ := h.exists_root_apply_ne_self h3 (by norm_num)
    exact hy (AlgEquiv.one_apply y)

/-- The inverse of a tame generator is a tame generator. -/
theorem inv (h : A.IsTameGeneratorAt v γ) : A.IsTameGeneratorAt v γ⁻¹ where
  mem_inertia := inv_mem h.mem_inertia
  exists_root n hn := by
    obtain ⟨π, hπ, y, hy, hprim⟩ := h.exists_root n hn
    refine ⟨π, hπ, γ y, by rw [← map_pow, hy, AlgEquiv.commutes], ?_⟩
    simpa only [AlgEquiv.aut_inv, AlgEquiv.symm_apply_apply, inv_div] using hprim.inv

/-- **Tame generators transport along a ring automorphism.** Let `c` be a ring automorphism of `Ω`
restricting to `τ` on `K`, and let `w` be a finite place with
`w.valuation K (τ x) = v.valuation K x`. If `c ∘ γ = γ' ∘ c` and `γ` is a tame generator at `A`
above `v`, then `γ'` is a tame generator at `c • A` above `w`. -/
theorem of_semiconj (h : A.IsTameGeneratorAt v γ) {c : Ω ≃+* Ω} {τ : K ≃+* K}
    (hc : ∀ x, c (algebraMap K Ω x) = algebraMap K Ω (τ x)) {w : HeightOneSpectrum R}
    (hval : ∀ x : K, w.valuation K (τ x) = v.valuation K x)
    {γ' : Ω ≃ₐ[K] Ω} (hsem : Function.Semiconj c γ γ') :
    (c • A).IsTameGeneratorAt w γ' where
  mem_inertia := (mem_map_inertiaSubgroup_smul_iff_of_semiconj hsem A).mpr h.mem_inertia
  exists_root n hn := by
    have hnv : (n : R) ∉ v.asIdeal := by
      intro hmem
      have hlt : w.valuation K (algebraMap R K (n : R)) < 1 := by
        have hltv : v.valuation K (algebraMap R K (n : R)) < 1 :=
          (v.valuation_lt_one_iff_mem (n : R)).mpr hmem
        simpa [map_natCast] using (hval (n : K)).trans_lt (by simpa [map_natCast] using hltv)
      exact hn ((w.valuation_lt_one_iff_mem (n : R)).mp hlt)
    obtain ⟨π, hπ, y, hy, hprim⟩ := h.exists_root n hnv
    refine ⟨τ π, (hval π).trans hπ, c y, by rw [← map_pow, hy, hc], ?_⟩
    have hdiv : γ' (c y) / c y = c (γ y / y) := by rw [map_div₀, hsem y]
    rw [hdiv]
    exact hprim.map_of_injective c.injective

end IsTameGeneratorAt

/-- `γ⁻¹` is a tame generator exactly when `γ` is. -/
@[simp]
theorem isTameGeneratorAt_inv_iff {γ : Ω ≃ₐ[K] Ω} :
    A.IsTameGeneratorAt v γ⁻¹ ↔ A.IsTameGeneratorAt v γ :=
  ⟨fun h ↦ by simpa only [inv_inv] using h.inv, IsTameGeneratorAt.inv⟩

/-- The identity is not a tame generator. -/
@[simp]
theorem not_isTameGeneratorAt_one : ¬ A.IsTameGeneratorAt v (1 : Ω ≃ₐ[K] Ω) :=
  fun h ↦ h.ne_one rfl

/-- For `A` centred at `v`, `γ` is a tame generator exactly when it lies in the inertia group of
`A` and, for every `n` with `A.valuation n = 1`, it multiplies an `n`-th root of a uniformiser at
`v` by a primitive `n`-th root of unity. -/
theorem IsCenteredAt.isTameGeneratorAt_iff [Algebra R Ω] {A : ValuationSubring Ω}
    {v : HeightOneSpectrum R} (hA : A.IsCenteredAt v.asIdeal) {γ : Ω ≃ₐ[K] Ω} :
    A.IsTameGeneratorAt v γ ↔
      γ ∈ (A.inertiaSubgroup K).map (A.decompositionSubgroup K).subtype ∧
        ∀ n : ℕ, A.valuation (n : Ω) = 1 → ∃ π : K, v.valuation K π = WithZero.exp (-1) ∧
          ∃ y : Ω, y ^ n = algebraMap K Ω π ∧ IsPrimitiveRoot (γ y / y) n :=
  ⟨fun h ↦ ⟨h.mem_inertia, fun n hn ↦ h.exists_root n ((hA.valuation_natCast_eq_one_iff n).mp hn)⟩,
    fun h ↦ ⟨h.1, fun n hn ↦ h.2 n ((hA.valuation_natCast_eq_one_iff n).mpr hn)⟩⟩

end ValuationSubring
