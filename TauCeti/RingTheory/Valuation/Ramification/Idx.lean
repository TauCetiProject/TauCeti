/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.GroupTheory.Index
public import Mathlib.LinearAlgebra.Dimension.Finite
public import Mathlib.LinearAlgebra.FreeModule.StrongRankCondition
public import Mathlib.RingTheory.Valuation.Extension
import TauCeti.RingTheory.Valuation.LinearIndependent
import TauCeti.RingTheory.Valuation.ValueGroupTransport

/-!
# The value-group ramification index of a valuation on an algebra

For a valuation `w` on an algebra `L` over a commutative ring `K`, the value group of
`w.comap (algebraMap K L)` is a subgroup of `w.valueGroup`. We define the value-group ramification
index `w.ramificationIdx K : ℕ` as its relative index in `w.valueGroup`, prove equivalence
invariance and tower multiplicativity, and deduce `[Γ_w : Γ_{w|_K}] ≤ [L : K]` for a finite
division-ring extension `L / K` from `Valuation.exists_linearIndependent_quotient_valueGroup`.

## Main definitions

* `Valuation.ramificationIdx`: the relative index `[Γ_w : Γ_{w|_K}]`.

## Main results

* `Valuation.natCard_quotient_valueGroup_eq_ramificationIdx`,
  `Valuation.ramificationIdx_eq_one_iff`, `Valuation.ramificationIdx_ne_zero_iff`, and
  `Valuation.ramificationIdx_pos`: basic index characterizations.
* `Valuation.IsEquiv.ramificationIdx_eq`: equivalence invariance of `ramificationIdx`.
* `Valuation.ramificationIdx_comap_mul_ramificationIdx` and `Valuation.ramificationIdx_tower`:
  multiplicativity in algebra towers.
* `Valuation.isFiniteRelIndex_valueGroup_comap`, `Valuation.ramificationIdx_le_finrank`,
  `Valuation.le_finrank_of_dvd_ramificationIdx`, and `Valuation.ramificationIdx_eq_finrank_of_dvd`:
  finiteness, `[Γ_w : Γ_{w|_K}] ≤ [L : K]`, and total ramification.

## References

* J. Neukirch, *Algebraic Number Theory*, Grundlehren 322, Springer, 1999, Chapter II, Prop. 6.8.
* N. Bourbaki, *Commutative Algebra*, Chapter VI, §8.
-/

public section

open MonoidWithZeroHom

namespace Valuation

section MonoidWithZero

variable {K L M Γ : Type*} [LinearOrderedCommMonoidWithZero Γ]

/-- The **value-group ramification index** `[Γ_w : Γ_{w|_K}]` of a valuation `w` on a `K`-algebra
`L`: the relative index of the restricted value group in `w.valueGroup` (`0` when infinite). -/
noncomputable def ramificationIdx {L : Type*} [Ring L]
    (w : Valuation L Γ) (K : Type*) [CommRing K] [Algebra K L] : ℕ :=
  ((w.comap (algebraMap K L)).valueGroup).relIndex w.valueGroup

/-- The defining formula of `Valuation.ramificationIdx`. -/
theorem ramificationIdx_def [CommRing K] [Ring L] [Algebra K L] (w : Valuation L Γ) :
    w.ramificationIdx K = ((w.comap (algebraMap K L)).valueGroup).relIndex w.valueGroup := (rfl)

/-- The value-group ramification index is the cardinality of the quotient of `w.valueGroup` by
the restricted value group. -/
theorem natCard_quotient_valueGroup_eq_ramificationIdx [CommRing K] [Ring L] [Algebra K L]
    (w : Valuation L Γ) :
    Nat.card (w.valueGroup ⧸ ((w.comap (algebraMap K L)).valueGroup).subgroupOf w.valueGroup) =
      w.ramificationIdx K := by
  rw [ramificationIdx_def, Subgroup.relIndex, Subgroup.index_eq_card]

/-- The value-group ramification index equals `1` if and only if restricting `w` to `K` has the
same value group as `w`. -/
theorem ramificationIdx_eq_one_iff [CommRing K] [Ring L] [Algebra K L] (w : Valuation L Γ) :
    w.ramificationIdx K = 1 ↔ (w.comap (algebraMap K L)).valueGroup = w.valueGroup := by
  rw [ramificationIdx_def, Subgroup.relIndex_eq_one]
  exact ⟨fun h ↦ le_antisymm (w.valueGroup_comap_le (algebraMap K L)) h, fun h ↦ h.ge⟩

/-- The value-group ramification index is nonzero if and only if the restricted value group has
finite relative index in `w.valueGroup`. -/
theorem ramificationIdx_ne_zero_iff [CommRing K] [Ring L] [Algebra K L] (w : Valuation L Γ) :
    w.ramificationIdx K ≠ 0 ↔
      ((w.comap (algebraMap K L)).valueGroup).IsFiniteRelIndex w.valueGroup :=
  Subgroup.isFiniteRelIndex_iff_relIndex_ne_zero.symm

/-- Whenever the restricted value group has finite relative index in `w.valueGroup`, the
value-group ramification index is positive. -/
theorem ramificationIdx_pos [CommRing K] [Ring L] [Algebra K L] (w : Valuation L Γ)
    [((w.comap (algebraMap K L)).valueGroup).IsFiniteRelIndex w.valueGroup] :
    0 < w.ramificationIdx K :=
  Nat.pos_of_ne_zero Subgroup.relIndex_ne_zero

/-- A valuation has ramification index `1` over its own ring. -/
@[simp]
theorem ramificationIdx_self [CommRing K] (w : Valuation K Γ) : w.ramificationIdx K = 1 := by
  simp [ramificationIdx_def]

/-- When `algebraMap K L` is surjective, every valuation on `L` has ramification index `1` over
`K`. -/
theorem ramificationIdx_eq_one_of_surjective [CommRing K] [Ring L] [Algebra K L]
    (w : Valuation L Γ) (h : Function.Surjective (algebraMap K L)) :
    w.ramificationIdx K = 1 := by
  rw [ramificationIdx_eq_one_iff, w.valueGroup_comap_eq_of_surjective h]

/-- Pulling back a valuation along a surjective `K`-algebra homomorphism preserves its ramification
index over `K`. -/
theorem ramificationIdx_comap_of_surjective [CommRing K] [Ring L] [Ring M] [Algebra K L]
    [Algebra K M] (w : Valuation M Γ) {f : L →+* M} (hf : Function.Surjective f)
    (hcomp : f.comp (algebraMap K L) = algebraMap K M) :
    (w.comap f).ramificationIdx K = w.ramificationIdx K := by
  rw [ramificationIdx_def, ramificationIdx_def, ← comap_comp, hcomp,
    w.valueGroup_comap_eq_of_surjective hf]

/-- Pulling back a valuation along a `K`-algebra equivalence preserves its ramification index over
`K`. -/
@[simp]
theorem ramificationIdx_comap_algEquiv [CommRing K] [Ring L] [Ring M] [Algebra K L] [Algebra K M]
    (w : Valuation M Γ) (e : L ≃ₐ[K] M) :
    (w.comap (e : L →+* M)).ramificationIdx K = w.ramificationIdx K :=
  w.ramificationIdx_comap_of_surjective e.surjective e.toAlgHom.comp_algebraMap

/-- **Multiplicativity of the value-group ramification index in a tower**, written via restriction
to the intermediate algebra. -/
theorem ramificationIdx_comap_mul_ramificationIdx [CommRing K] [CommRing L] [Ring M]
    [Algebra K L] [Algebra L M] [Algebra K M] [IsScalarTower K L M] (w : Valuation M Γ) :
    (w.comap (algebraMap L M)).ramificationIdx K * w.ramificationIdx L = w.ramificationIdx K := by
  have hcomp : w.comap (algebraMap K M) = (w.comap (algebraMap L M)).comap (algebraMap K L) := by
    rw [IsScalarTower.algebraMap_eq K L M, comap_comp]
  rw [ramificationIdx_def, ramificationIdx_def, ramificationIdx_def, hcomp]
  exact Subgroup.relIndex_mul_relIndex _ _ _
    ((w.comap (algebraMap L M)).valueGroup_comap_le (algebraMap K L))
    (w.valueGroup_comap_le (algebraMap L M))

end MonoidWithZero

section GroupWithZero

variable {K L M Γ₁ Γ₂ : Type*}
  [LinearOrderedCommGroupWithZero Γ₁] [LinearOrderedCommGroupWithZero Γ₂]

/-- **Equivalent valuations have the same value-group ramification index.** -/
theorem IsEquiv.ramificationIdx_eq [CommRing K] [Ring L] [Algebra K L]
    {w₁ : Valuation L Γ₁} {w₂ : Valuation L Γ₂} (h : w₁.IsEquiv w₂) :
    w₁.ramificationIdx K = w₂.ramificationIdx K := by
  rw [ramificationIdx_def, ramificationIdx_def, Subgroup.relIndex, Subgroup.relIndex,
    ← h.map_orderMonoidIso_subgroupOf_valueGroup_comap (algebraMap K L)]
  exact (Subgroup.index_map_equiv _ h.orderMonoidIso.toMulEquiv).symm

/-- Equivalent valuations agree on whether the restricted value group has finite relative index. -/
theorem IsEquiv.isFiniteRelIndex_valueGroup_comap_iff [CommRing K] [Ring L] [Algebra K L]
    {w₁ : Valuation L Γ₁} {w₂ : Valuation L Γ₂} (h : w₁.IsEquiv w₂) :
    ((w₁.comap (algebraMap K L)).valueGroup).IsFiniteRelIndex w₁.valueGroup ↔
      ((w₂.comap (algebraMap K L)).valueGroup).IsFiniteRelIndex w₂.valueGroup := by
  simp only [← ramificationIdx_ne_zero_iff, h.ramificationIdx_eq]

/-- **Multiplicativity of the value-group ramification index in a tower** `M/L/K`, when `w` on `M`
extends `v` on `L`. No valuation on `K` is needed. -/
theorem ramificationIdx_tower
    (K : Type*) {L M : Type*} [CommRing K] [CommRing L] [Ring M]
    [Algebra K L] [Algebra L M] [Algebra K M] [IsScalarTower K L M]
    (v : Valuation L Γ₁) (w : Valuation M Γ₂) [v.HasExtension w] :
    w.ramificationIdx K = v.ramificationIdx K * w.ramificationIdx L := by
  rw [← w.ramificationIdx_comap_mul_ramificationIdx (K := K) (L := L),
    (HasExtension.val_isEquiv_comap (vR := v) (vA := w)).ramificationIdx_eq]

end GroupWithZero

section DivisionRing

variable {K L Γ : Type*} [Field K] [DivisionRing L] [Algebra K L]
  [LinearOrderedCommGroupWithZero Γ] (w : Valuation L Γ)

section Finite

variable [Module.Finite K L]

/-- **Finiteness of the value-group index in a finite extension.** For any valuation `w` on a
division ring `L` finite over a field `K`, the restricted value group has finite relative index in
`w.valueGroup`. -/
instance isFiniteRelIndex_valueGroup_comap :
    ((w.comap (algebraMap K L)).valueGroup).IsFiniteRelIndex w.valueGroup := by
  obtain ⟨_, he, -⟩ := w.exists_linearIndependent_quotient_valueGroup (K := K)
  exact ⟨Nat.card_ne_zero.mpr ⟨inferInstance, he.finite⟩⟩

/-- **The value-group ramification index is at most the degree**: `[Γ_w : Γ_{w|_K}] ≤ [L : K]`. -/
theorem ramificationIdx_le_finrank : w.ramificationIdx K ≤ Module.finrank K L := by
  obtain ⟨_, he, -⟩ := w.exists_linearIndependent_quotient_valueGroup (K := K)
  let _ := @Fintype.ofFinite _ he.finite
  rw [← natCard_quotient_valueGroup_eq_ramificationIdx, Nat.card_eq_fintype_card]
  exact he.fintype_card_le_finrank

/-- Any divisor of `w.ramificationIdx K` is at most `[L : K]`. -/
theorem le_finrank_of_dvd_ramificationIdx {d : ℕ} (h : d ∣ w.ramificationIdx K) :
    d ≤ Module.finrank K L :=
  (Nat.le_of_dvd w.ramificationIdx_pos h).trans w.ramificationIdx_le_finrank

/-- **Total ramification from a divisor of the ramification index.** If `d` divides
`w.ramificationIdx K` and `[L : K] ≤ d`, then `w.ramificationIdx K = [L : K]`. -/
theorem ramificationIdx_eq_finrank_of_dvd {d : ℕ} (h : d ∣ w.ramificationIdx K)
    (hdeg : Module.finrank K L ≤ d) : w.ramificationIdx K = Module.finrank K L :=
  Nat.le_antisymm w.ramificationIdx_le_finrank (hdeg.trans (Nat.le_of_dvd w.ramificationIdx_pos h))

end Finite

end DivisionRing

end Valuation
