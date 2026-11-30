/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.FieldTheory.IntermediateField.Basic
public import Mathlib.RingTheory.Algebraic.Defs
public import Mathlib.RingTheory.DiscreteValuationRing.Basic
public import Mathlib.RingTheory.Henselian
public import Mathlib.RingTheory.IntegralClosure.Algebra.Defs
public import Mathlib.RingTheory.Valuation.RamificationGroup
import Mathlib.RingTheory.DiscreteValuationRing.TFAE
import Mathlib.RingTheory.Valuation.LocalSubring
import TauCeti.RingTheory.Henselian.Integral
import TauCeti.RingTheory.Henselian.Quotient
import TauCeti.RingTheory.Valuation.AlgebraicExtension
import TauCeti.RingTheory.Valuation.RamificationGroup
import TauCeti.RingTheory.Valuation.ValuationSubring

/-!
# Unique prolongation of a henselian valuation

A henselian valuation subring `A` of `K` admits a unique prolongation to each algebraic
extension `L / K`: the unique valuation subring whose pullback to `K` is `A` is the
integral closure of `A` in `L`. Uniqueness means equality of valuation subrings, independent
of value groups or normalizations. This applies in particular to complete discrete valuation
rings, giving `Valuation.mem_integralClosure_iff_mem_integer` (together with
`Valuation.integers_integralClosure` and `Valuation.mem_integralClosure_iff_mem_comap_integer`)
for any valuation `v` on `E` bounded by `1` on a henselian discrete valuation ring `O` and
strictly `< 1` at a nonzero element of `O`. Every `K`-automorphism of `L` preserves the
prolongation, so the decomposition group for its ramification action is the full group.

## References

* J.-P. Serre, *Local Fields*, Chapter II, §2, Proposition 3 (the discrete case).
* A. J. Engler and A. Prestel, *Valued Fields*, Springer Monographs in Mathematics, 2005, §4.1.
-/

public section

namespace ValuationSubring

open IsLocalRing

variable {K L : Type*} [Field K] [Field L] [Algebra K L]

/-- A valuation subring dominating the local integral closure restricts to the base
valuation subring. -/
private theorem comap_eq_of_dominates_integralClosure {W : ValuationSubring L}
    {A : ValuationSubring K} (hW : (integralClosure A L).toSubring ≤ W.toSubring)
    (hlocal : IsLocalHom (Subring.inclusion hW)) : W.comap (algebraMap K L) = A := by
  let C := integralClosure A L
  have : IsLocalRing W.toSubring := inferInstanceAs (IsLocalRing W)
  have : IsLocalRing C := (Subring.inclusion hW).domain_isLocalRing
  refine comap_eq_of_map_maximalIdeal_le (algebraMap A C) (algebraMap C L)
    (map_maximalIdeal_le _) (fun c ↦ (W.mem_toSubring _).mp (hW c.property)) ?_
    (algebraMap K L) ?_
  · intro c hc
    exact coe_mem_nonunits_iff.mpr (map_nonunit (Subring.inclusion hW) c hc)
  · intro a
    -- Both scalar towers send `a` to its image in `L` under the same algebra map.
    simp only [← IsScalarTower.algebraMap_apply A C L, IsScalarTower.algebraMap_apply A K L,
      algebraMap_apply]

/-- In an algebraic extension, membership in a prolongation of a henselian valuation subring
forces integrality. -/
private theorem isIntegral_of_mem_of_comap_eq {B : ValuationSubring L} {A : ValuationSubring K}
    [HenselianRing A (maximalIdeal A)] [Algebra.IsAlgebraic K L]
    (hB : B.comap (algebraMap K L) = A) {x : L} (hx : x ∈ B) : IsIntegral A x := by
  let C := integralClosure A L
  let R : LocalSubring L :=
    { toSubring := C.toSubring, isLocalRing := TauCeti.IsIntegralClosure.isLocalRing A L C }
  by_contra hxA
  have hxC : x ∉ C.toSubring := fun h ↦
    hxA ((mem_integralClosure_iff A L).mp (Subalgebra.mem_toSubring.mp h))
  obtain ⟨W, hW, hxW⟩ := LocalSubring.exists_le_valuationSubring_of_isIntegrallyClosedIn
    (R := R) hxC
  have hBW : B ≠ W := fun h ↦ hxW (h ▸ hx)
  have : IsLocalRing R.toSubring := R.isLocalRing
  have : IsLocalHom (Subring.inclusion hW.1) := hW.2
  have hW' : W.comap (algebraMap K L) = A := comap_eq_of_dominates_integralClosure hW.1 hW.2
  obtain ⟨u, huB, huW, hu⟩ := exists_mem_nonunits_valuation_eq_one hBW (hB.trans hW'.symm)
  -- The separating element is integral and a unit in `W`, hence a unit in `C` and in `B`.
  have huA : IsIntegral A u :=
    A.isIntegral_iff_forall_comap_le.mpr (fun V hAV ↦ hu V (hB.le.trans hAV))
  have huC : u ∈ C.toSubring := Subalgebra.mem_toSubring.mpr ((mem_integralClosure_iff A L).mpr huA)
  have hunit : IsUnit (⟨u, huC⟩ : R.toSubring) :=
    IsUnit.of_map (Subring.inclusion hW.1) _ ((W.valuation_eq_one_iff ⟨u, hW.1 huC⟩).mpr huW)
  have hCB : C.toSubring ≤ B.toSubring := B.integralClosure_toSubring_le_iff.mpr hB.ge
  have huB' : IsUnit (⟨u, hCB huC⟩ : B) := hunit.map (Subring.inclusion hCB)
  exact notMem_maximalIdeal.mpr huB' (coe_mem_nonunits_iff.mp huB)

/-- An element algebraic over `K` belongs to a prolongation `B` of a henselian valuation
subring `A` of `K` exactly when it is integral over `A`. -/
theorem mem_iff_isIntegral_of_comap_eq {B : ValuationSubring L} {A : ValuationSubring K}
    [HenselianRing A (maximalIdeal A)] (hB : B.comap (algebraMap K L) = A)
    {x : L} (hx : IsAlgebraic K x) : x ∈ B ↔ IsIntegral A x := by
  constructor
  · intro hxB
    let E := IntermediateField.adjoin K {x}
    have : Algebra.IsAlgebraic K E := IntermediateField.isAlgebraic_adjoin_simple hx.isIntegral
    have hE : (B.comap (algebraMap E L)).comap (algebraMap K E) = A := by
      rwa [comap_comap, ← IsScalarTower.algebraMap_eq]
    let y : E := ⟨x, IntermediateField.mem_adjoin_simple_self K x⟩
    have hy : IsIntegral A y := isIntegral_of_mem_of_comap_eq hE (mem_comap.mpr hxB)
    simpa [y] using hy.map (IsScalarTower.toAlgHom A E L)
  · intro hxA
    exact (B.mem_toSubring x).mp (B.integralClosure_toSubring_le_iff.mpr hB.ge
      (Subalgebra.mem_toSubring.mpr ((mem_integralClosure_iff A L).mpr hxA)))

/-- A valuation subring prolonging a henselian valuation subring to an algebraic extension
is the integral closure of the base valuation subring. -/
theorem toSubring_eq_integralClosure_of_comap_eq {B : ValuationSubring L} {A : ValuationSubring K}
    [HenselianRing A (maximalIdeal A)] [Algebra.IsAlgebraic K L]
    (hB : B.comap (algebraMap K L) = A) : B.toSubring = (integralClosure A L).toSubring := by
  ext x
  simpa only [mem_toSubring, Subalgebra.mem_toSubring, mem_integralClosure_iff] using
    mem_iff_isIntegral_of_comap_eq hB (Algebra.IsAlgebraic.isAlgebraic x)

/-- A henselian valuation subring has a unique prolongation to every algebraic field extension.
Uniqueness is equality of valuation subrings, hence is independent of normalization. -/
theorem existsUnique_comap_eq_of_henselianRing (A : ValuationSubring K)
    [HenselianRing A (maximalIdeal A)] [Algebra.IsAlgebraic K L] :
    ∃! B : ValuationSubring L, B.comap (algebraMap K L) = A := by
  obtain ⟨B, hB⟩ := A.exists_comap_eq (algebraMap K L)
  exact ⟨B, hB, fun W hW ↦ toSubring_injective
    ((W.toSubring_eq_integralClosure_of_comap_eq hW).trans
      (B.toSubring_eq_integralClosure_of_comap_eq hB).symm)⟩

/-- Every `K`-automorphism of an algebraic extension `L / K` preserves a valuation subring `B`
that prolongs a henselian valuation subring of `K`. Thus its decomposition group is the whole
`K`-automorphism group. -/
theorem decompositionSubgroup_eq_top_of_comap_eq {B : ValuationSubring L} {A : ValuationSubring K}
    [HenselianRing A (maximalIdeal A)] [Algebra.IsAlgebraic K L]
    (hB : B.comap (algebraMap K L) = A) : B.decompositionSubgroup K = ⊤ := by
  apply (Subgroup.eq_top_iff' _).mpr
  intro σ
  rw [mem_decompositionSubgroup_iff]
  intro x
  rw [mem_iff_isIntegral_of_comap_eq hB (Algebra.IsAlgebraic.isAlgebraic (σ x)),
    mem_iff_isIntegral_of_comap_eq hB (Algebra.IsAlgebraic.isAlgebraic x)]
  simpa only [AlgEquiv.restrictScalars_apply] using
    isIntegral_algEquiv (σ.restrictScalars A) (x := x)

end ValuationSubring

namespace Valuation

open IsLocalRing

/-- For a henselian discrete valuation ring `O` with fraction field `K`, an algebraic element `x`
of an extension field `E / K` belongs to `integralClosure O E` iff `v x ≤ 1`, for any valuation `v`
on `E` that is `≤ 1` on `O` and `< 1` on some nonzero `ϖ : O`. -/
theorem mem_integralClosure_iff_mem_integer {O K E Γ₀ : Type*} [CommRing O] [IsDomain O]
    [IsDiscreteValuationRing O] [HenselianRing O (maximalIdeal O)] [Field K] [Algebra O K]
    [IsFractionRing O K] [Field E] [Algebra K E] [Algebra O E] [IsScalarTower O K E]
    [LinearOrderedCommGroupWithZero Γ₀] {v : Valuation E Γ₀}
    (hle : ∀ a : O, v (algebraMap O E a) ≤ 1) {ϖ : O} (hϖ0 : ϖ ≠ 0)
    (hϖ1 : v (algebraMap O E ϖ) < 1) {x : E} (hx : IsAlgebraic K x) :
    x ∈ integralClosure O E ↔ x ∈ v.integer := by
  let A : ValuationSubring K := (ValuationRing.valuation O K).valuationSubring
  let e : O ≃+* A := ValuationRing.equivInteger O K
  have : IsDiscreteValuationRing A :=
    IsDiscreteValuationRing.RingEquivClass.isDiscreteValuationRing e
  have : HenselianRing A (maximalIdeal A) := by
    rw [← IsLocalRing.map_maximalIdeal_of_surjective (e : O →+* A) e.surjective]
    exact e.henselianRing (maximalIdeal O)
  let B : ValuationSubring E := v.valuationSubring
  let B₁ : ValuationSubring K := B.comap (algebraMap K E)
  have hleA : A ≤ B₁ := by
    intro y hy
    obtain ⟨a, ha⟩ := (ValuationRing.mem_integer_iff O K y).1 hy
    rw [ValuationSubring.mem_comap, Valuation.mem_valuationSubring_iff, ← ha,
      ← IsScalarTower.algebraMap_apply O K E]
    exact hle a
  have hB₁_ne_top : B₁ ≠ ⊤ := by
    intro htop
    have hinv_mem : (algebraMap O K ϖ)⁻¹ ∈ B₁ := htop ▸ ValuationSubring.mem_top _
    have hϖK0 : algebraMap O K ϖ ≠ 0 :=
      IsFractionRing.to_map_ne_zero_of_mem_nonZeroDivisors (mem_nonZeroDivisors_of_ne_zero hϖ0)
    have hϖE0 : algebraMap O E ϖ ≠ 0 := by
      rw [IsScalarTower.algebraMap_apply O K E]
      exact map_ne_zero_of_mem_nonZeroDivisors _ (RingHom.injective _)
        (mem_nonZeroDivisors_of_ne_zero hϖK0)
    have hv_pos : 0 < v (algebraMap O E ϖ) :=
      pos_iff_ne_zero.2 (v.ne_zero_iff.2 hϖE0)
    have hv_inv : v (algebraMap K E (algebraMap O K ϖ)⁻¹) ≤ 1 :=
      (Valuation.mem_valuationSubring_iff v _).1 (ValuationSubring.mem_comap.1 hinv_mem)
    rw [map_inv₀, ← IsScalarTower.algebraMap_apply O K E, map_inv₀, inv_le_one₀ hv_pos] at hv_inv
    exact hv_inv.not_gt hϖ1
  have hcomap : B.comap (algebraMap K E) = A :=
    (ValuationSubring.eq_of_le_of_ne_top A hleA hB₁_ne_top).symm
  have hmemB : x ∈ v.integer ↔ IsIntegral A x :=
    ValuationSubring.mem_iff_isIntegral_of_comap_eq hcomap hx
  have halg_eq : (algebraMap A E).comp (e : O →+* A) = algebraMap O E := by
    ext a
    rw [RingHom.comp_apply, IsScalarTower.algebraMap_apply A K E,
      RingEquiv.coe_toRingHom]
    dsimp only [A, e]
    rw [ValuationSubring.algebraMap_apply, ValuationRing.coe_equivInteger_apply,
      ← IsScalarTower.algebraMap_apply O K E]
  rw [mem_integralClosure_iff, e.isIntegral_iff halg_eq x, ← hmemB]

/-- For a henselian discrete valuation ring `O` with fraction field `K` and an algebraic
extension `E / K`, `integralClosure O E` is a ring of integers for any valuation `v` on `E`
bounded by `1` on `O` and `< 1` at a nonzero element of `O`. -/
theorem integers_integralClosure {O K E Γ₀ : Type*} [CommRing O] [IsDomain O]
    [IsDiscreteValuationRing O] [HenselianRing O (maximalIdeal O)] [Field K] [Algebra O K]
    [IsFractionRing O K] [Field E] [Algebra K E] [Algebra.IsAlgebraic K E] [Algebra O E]
    [IsScalarTower O K E] [LinearOrderedCommGroupWithZero Γ₀] {v : Valuation E Γ₀}
    (hle : ∀ a : O, v (algebraMap O E a) ≤ 1) {ϖ : O} (hϖ0 : ϖ ≠ 0)
    (hϖ1 : v (algebraMap O E ϖ) < 1) :
    v.Integers (integralClosure O E) where
  hom_inj := Subtype.coe_injective
  map_le_one x := (mem_integralClosure_iff_mem_integer hle hϖ0 hϖ1
    (Algebra.IsAlgebraic.isAlgebraic (R := K) (x : E))).1 x.property
  exists_of_le_one r hr :=
    ⟨⟨r, (mem_integralClosure_iff_mem_integer hle hϖ0 hϖ1
      (Algebra.IsAlgebraic.isAlgebraic (R := K) r)).2 hr⟩, rfl⟩

/-- Specialization of `Valuation.mem_integralClosure_iff_mem_integer` to an intermediate field
`E₁ / K` inside `E / K`, using the restricted valuation `v.comap E₁.val.toRingHom`. -/
theorem mem_integralClosure_iff_mem_comap_integer {O K E Γ₀ : Type*} [CommRing O] [IsDomain O]
    [IsDiscreteValuationRing O] [HenselianRing O (maximalIdeal O)] [Field K] [Algebra O K]
    [IsFractionRing O K] [Field E] [Algebra K E] [Algebra O E] [IsScalarTower O K E]
    [LinearOrderedCommGroupWithZero Γ₀] {v : Valuation E Γ₀}
    (hle : ∀ a : O, v (algebraMap O E a) ≤ 1) {ϖ : O} (hϖ0 : ϖ ≠ 0)
    (hϖ1 : v (algebraMap O E ϖ) < 1) (E₁ : IntermediateField K E)
    [Algebra O E₁] [IsScalarTower O K E₁] {x : E₁} (hx : IsAlgebraic K x) :
    x ∈ integralClosure O E₁ ↔ x ∈ (v.comap E₁.val.toRingHom).integer := by
  have hle₁ : ∀ a : O, (v.comap E₁.val.toRingHom) (algebraMap O E₁ a) ≤ 1 := fun a => by
    rw [Valuation.comap_apply, AlgHom.toRingHom_eq_coe, RingHom.coe_coe,
      IsScalarTower.algebraMap_apply O K E₁, AlgHom.commutes,
      ← IsScalarTower.algebraMap_apply O K E]
    exact hle a
  have hϖ1₁ : (v.comap E₁.val.toRingHom) (algebraMap O E₁ ϖ) < 1 := by
    rw [Valuation.comap_apply, AlgHom.toRingHom_eq_coe, RingHom.coe_coe,
      IsScalarTower.algebraMap_apply O K E₁, AlgHom.commutes,
      ← IsScalarTower.algebraMap_apply O K E]
    exact hϖ1
  exact mem_integralClosure_iff_mem_integer hle₁ hϖ0 hϖ1₁ hx

end Valuation
