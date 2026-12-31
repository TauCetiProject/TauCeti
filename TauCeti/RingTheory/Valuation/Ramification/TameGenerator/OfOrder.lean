/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.RingTheory.DedekindDomain.AdicValuation.Valuation
public import Mathlib.RingTheory.RootsOfUnity.PrimitiveRoots
public import TauCeti.Algebra.Algebra.Hom
public import TauCeti.RingTheory.Valuation.Ramification.DecompositionGroup.Basic

/-!
# Tame generators of a given order with a fixed root of unity

Let `R` be a Dedekind domain with fraction field `K`, `K ⊆ Ω` a field extension, `v` a height-one
prime of `R`, `A` a valuation subring of `Ω` (a place of `Ω`) and `G` a group acting on `Ω` by
ring automorphisms, for instance `Gal(Ω/K)` or the absolute Galois group of a number field acting
on a fixed algebraic closure. Fix `m : ℕ` and a primitive `m`-th root of unity `ζ ∈ Ω`, chosen
once for all places.

An element `γ ∈ G` is a *tame generator of order `m`* at `A` above `v` for `ζ`
(`ValuationSubring.IsTameGeneratorOfOrder A K v m ζ γ`) if `ζ` is a primitive `m`-th root of unity,
`γ` lies in the inertia group of `A`, and there are a uniformiser `π ∈ K` at `v` and `y ∈ Ω` with
`y ^ m = π` and `γ • y = ζ * y`.
Unlike `ValuationSubring.IsTameGeneratorAt`, which asks for every order prime to `v` and lets the
primitive root depend on the order, the order and the root of unity are prescribed here, so that
tame generators at different places are normalised by the same `ζ`.

## Main definitions

* `ValuationSubring.IsTameGeneratorOfOrder A K v m ζ γ`: `γ` is a tame generator of order `m` at
  `A` above `v` for `ζ`.

## Main results

* `ValuationSubring.IsTameGeneratorOfOrder.ne_zero`: the order is not `0`.
* `ValuationSubring.IsTameGeneratorOfOrder.exists_root_ne_zero`: the root of the uniformiser is
  nonzero.
* `ValuationSubring.IsTameGeneratorOfOrder.ne_one`: for `ζ ≠ 1`, a tame generator is not the
  identity.
* `ValuationSubring.IsTameGeneratorOfOrder.of_mul`: a tame generator of order `m * k` for `ζ` is
  one of order `m` for `ζ ^ k`.
* `ValuationSubring.IsTameGeneratorOfOrder.inv`: `γ⁻¹` is a tame generator for `(γ⁻¹ • ζ)⁻¹`,
  which is `ζ⁻¹` when `γ` fixes `ζ`; it does when `m` is a unit at `A` and `ζ ^ m = 1`, by
  `ValuationSubring.smul_eq_of_mem_inertiaGroup_of_pow_eq_one` applied to `mem_inertiaGroup`.

## Provenance

The predicate follows `New.IsTameGeneratorFor` in
`src/Lib/ClassField/GreenbergWiles/SelmerLevels.lean` of grh-lean
(https://github.com/lsernau/grh-lean, commit `72fead1`, Apache 2.0, Copyright 2026 Anthropic,
PBC). There the root of unity is the fixed `New.rootPowHom Ω m 1` and units of `Ω` are
written additively; here `ζ` is a parameter, the uniformiser is read through the `v`-adic
valuation of `K`, as in `ValuationSubring.IsTameGeneratorAt`, and the inertia group is
`ValuationSubring.inertiaGroup` for an arbitrary group acting on `Ω`.
-/

public section

open IsDedekindDomain

namespace ValuationSubring

variable {R K Ω : Type*} [CommRing R] [IsDedekindDomain R] [Field K] [Algebra R K]
  [IsFractionRing R K] [Field Ω] [Algebra K Ω] {G : Type*} [Group G] [MulSemiringAction G Ω]
  (A : ValuationSubring Ω) (v : HeightOneSpectrum R)

variable (K)

/-- **A tame generator of order `m` for `ζ`.** The element `ζ` is a primitive `m`-th root of
unity, the element `γ` of `G` lies in the inertia group of `A`, and there are a uniformiser
`π ∈ K` at `v` and an `m`-th root `y ∈ Ω` of `π` with `γ • y = ζ * y`. It is meant for `A` lying
over `v`. -/
@[mk_iff]
structure IsTameGeneratorOfOrder (m : ℕ) (ζ : Ω) (γ : G) : Prop where
  /-- `ζ` is a primitive `m`-th root of unity. -/
  isPrimitiveRoot : IsPrimitiveRoot ζ m
  /-- `γ` lies in the inertia group of `A`. -/
  mem_inertiaGroup : γ ∈ A.inertiaGroup G
  /-- `γ` multiplies an `m`-th root of a uniformiser at `v` by `ζ`. -/
  exists_root : ∃ π : K, v.valuation K π = WithZero.exp (-1) ∧
    ∃ y : Ω, y ^ m = algebraMap K Ω π ∧ γ • y = ζ * y

namespace IsTameGeneratorOfOrder

variable {A K v} {m : ℕ} {ζ : Ω} {γ : G}

/-- **The order is not `0`.** No uniformiser is a `0`-th power. -/
theorem ne_zero (h : A.IsTameGeneratorOfOrder K v m ζ γ) : m ≠ 0 := by
  obtain ⟨π, hπ, y, hy, -⟩ := h.exists_root
  -- a uniformiser has valuation `exp (-1) ≠ 1`, so it is not `1`
  have hπ1 : π ≠ 1 :=
    ne_one_of_map (f := v.valuation K) (by rw [hπ, Ne, WithZero.exp_eq_one]; norm_num)
  exact Algebra.ne_zero_of_pow_eq_algebraMap_of_injective (algebraMap K Ω).injective hπ1 hy

/-- **The root of the uniformiser is nonzero.** The root `y` in `exists_root` can be taken
nonzero; in fact every such root is nonzero, since a uniformiser is. -/
theorem exists_root_ne_zero (h : A.IsTameGeneratorOfOrder K v m ζ γ) :
    ∃ π : K, v.valuation K π = WithZero.exp (-1) ∧
      ∃ y : Ω, y ≠ 0 ∧ y ^ m = algebraMap K Ω π ∧ γ • y = ζ * y := by
  obtain ⟨π, hπ, y, hy, hγ⟩ := h.exists_root
  -- a uniformiser has valuation `exp (-1) ≠ 0`, so it and its image in `Ω` are nonzero
  have hπ0 : algebraMap K Ω π ≠ 0 :=
    (map_ne_zero _).mpr ((v.valuation K).ne_zero_iff.mp (hπ.trans_ne WithZero.exp_ne_zero))
  exact ⟨π, hπ, y, (pow_ne_zero_iff h.ne_zero).mp (hy.trans_ne hπ0), hy, hγ⟩

/-- **A tame generator for `ζ ≠ 1` is not the identity.** -/
theorem ne_one (h : A.IsTameGeneratorOfOrder K v m ζ γ) (hζ : ζ ≠ 1) : γ ≠ 1 := by
  rintro rfl
  obtain ⟨-, -, y, hy0, -, hγ⟩ := h.exists_root_ne_zero
  rw [one_smul] at hγ
  exact hζ ((mul_eq_right₀ hy0).1 hγ.symm)

/-- **Lowering the order.** A tame generator of order `m * k` for `ζ` is a tame generator of order
`m` for `ζ ^ k`: replace the root `y` of the uniformiser by `y ^ k`; `ζ ^ k` is a primitive `m`-th
root of unity. -/
theorem of_mul {k : ℕ} (h : A.IsTameGeneratorOfOrder K v (m * k) ζ γ) :
    A.IsTameGeneratorOfOrder K v m (ζ ^ k) γ := by
  obtain ⟨π, hπ, y, hy, hγ⟩ := h.exists_root
  refine ⟨h.isPrimitiveRoot.pow (Nat.pos_of_ne_zero h.ne_zero) (mul_comm m k), h.mem_inertiaGroup,
    π, hπ, y ^ k, ?_, ?_⟩
  · rw [← pow_mul, mul_comm, hy]
  · rw [smul_pow', hγ, mul_pow]

/-- **The inverse of a tame generator.** `γ⁻¹` is a tame generator for `(γ⁻¹ • ζ)⁻¹`, with the
same uniformiser and root; if `γ` fixes `ζ`, this is `ζ⁻¹`. The image of `ζ` under the ring
automorphism `γ⁻¹` is again a primitive `m`-th root of unity, and so is its inverse. -/
theorem inv (h : A.IsTameGeneratorOfOrder K v m ζ γ) :
    A.IsTameGeneratorOfOrder K v m (γ⁻¹ • ζ)⁻¹ γ⁻¹ := by
  obtain ⟨π, hπ, y, hy0, hy, hγ⟩ := h.exists_root_ne_zero
  -- apply `γ⁻¹` to `γ • y = ζ * y`
  have h_back : y = γ⁻¹ • ζ * γ⁻¹ • y := by rw [← smul_mul', ← hγ, inv_smul_smul]
  have hζ0 : γ⁻¹ • ζ ≠ 0 := left_ne_zero_of_mul (h_back.symm.trans_ne hy0)
  have hprim : IsPrimitiveRoot (γ⁻¹ • ζ)⁻¹ m :=
    (h.isPrimitiveRoot.map_of_injective (MulSemiringAction.toRingHom G Ω γ⁻¹).injective).inv
  refine ⟨hprim, inv_mem h.mem_inertiaGroup, π, hπ, y, hy, ?_⟩
  rw [eq_inv_mul_iff_mul_eq₀ hζ0, ← h_back]

end IsTameGeneratorOfOrder

end ValuationSubring
