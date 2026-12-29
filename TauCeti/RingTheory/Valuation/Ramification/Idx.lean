/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.GroupTheory.Index
public import Mathlib.GroupTheory.Torsion
public import Mathlib.LinearAlgebra.Dimension.Finite
public import Mathlib.LinearAlgebra.FreeModule.StrongRankCondition
public import Mathlib.RingTheory.Algebraic.Defs
public import Mathlib.RingTheory.Valuation.Extension
import Mathlib.RingTheory.Valuation.Algebraic
import Mathlib.GroupTheory.SpecificGroups.Cyclic.Subgroup
import TauCeti.Algebra.GroupWithZero.Range
import TauCeti.RingTheory.Valuation.LinearIndependent
import TauCeti.RingTheory.Valuation.ValueGroupTransport

/-!
# The value-group ramification index of a valuation on an algebra

For a valuation `w` on an algebra `L` over a commutative ring `K`, the value group of
`w.comap (algebraMap K L)` is a subgroup of `w.valueGroup`. We define the value-group ramification
index `w.ramificationIdx K : ℕ` as its relative index in `w.valueGroup`, prove equivalence
invariance and tower multiplicativity, and deduce `[Γ_w : Γ_{w|_K}] ≤ [L : K]` for a finite
division-ring extension `L / K` from `Valuation.exists_linearIndependent_quotient_valueGroup`.
For an algebraic extension `L / K` the quotient `Γ_w / Γ_{w|_K}` is a torsion group, since some
positive power of the value of an algebraic `x ∈ L` is the value of an element of `K`
(`Valuation.exists_map_pow_eq_map_algebraMap_of_isAlgebraic`).

## Main definitions

* `Valuation.ramificationIdx`: the relative index `[Γ_w : Γ_{w|_K}]`.

## Main results

* `Valuation.natCard_quotient_valueGroup_eq_ramificationIdx`,
  `Valuation.ramificationIdx_eq_one_iff`, `Valuation.ramificationIdx_ne_zero_iff`, and
  `Valuation.ramificationIdx_pos`: basic index characterizations.
* `Valuation.ramificationIdx_eq_one_of_forall_exists_map_sub_lt`: the index is `1` when every
  element `c` of nonzero value has an `a ∈ K` with `w (c - a) < w c`.
* `Valuation.IsEquiv.ramificationIdx_eq`: equivalence invariance of `ramificationIdx`.
* `Valuation.ramificationIdx_comap_mul_ramificationIdx` and `Valuation.ramificationIdx_tower`:
  multiplicativity in algebra towers.
* `Valuation.isFiniteRelIndex_valueGroup_comap`, `Valuation.ramificationIdx_le_finrank`,
  `Valuation.le_finrank_of_dvd_ramificationIdx`, and `Valuation.ramificationIdx_eq_finrank_of_dvd`:
  finiteness, `[Γ_w : Γ_{w|_K}] ≤ [L : K]`, and total ramification.
* `Valuation.exists_map_algebraMap_eq_pow_of_ramificationIdx_dvd`: if the index divides `n`, then
  `n`-th powers of values of `w` are values of elements of `K`.
* `Valuation.isMulTorsion_quotient_valueGroup`, with the pointwise
  `Valuation.isOfFinOrder_mk_valueGroup_of_isAlgebraic`: for `L / K` algebraic, `Γ_w / Γ_{w|_K}`
  is a torsion group.
* `Valuation.finite_range_inter_Ico_of_isFiniteRelIndex` and
  `Valuation.ncard_range_inter_Ico_le_ramificationIdx`: for nonzero `a ∈ K` such that every value
  of `w` on `K` below `1` is at most `w a`, the values of `w` in `[w a, 1)` lie in distinct cosets
  of `Γ_{w|_K}`, so there are at most `[Γ_w : Γ_{w|_K}]` of them when this index is finite.
* `Valuation.orderOf_mk_valueGroup_of_map_pow_eq` and
  `Valuation.dvd_ramificationIdx_of_map_pow_eq`: if `w β ^ ℓ`, but not `w β`, is the value of an
  element of `K`, for a prime `ℓ`, then the class of `w β` in `Γ_w / Γ_{w|_K}` has order `ℓ`, so
  `ℓ` divides `[Γ_w : Γ_{w|_K}]`.
* `Valuation.exists_map_eq_pow_mul_of_prime_ramificationIdx`: if `[Γ_w : Γ_{w|_K}]` is prime and
  `w β` is not the value of an element of `K`, every value of `w` is `w β ^ k` times the value of
  an element of `K`.

## References

* J. Neukirch, *Algebraic Number Theory*, Grundlehren 322, Springer, 1999, Chapter II, Prop. 6.8.
* N. Bourbaki, *Commutative Algebra*, Chapter VI, §8.
* A. Prestel and P. Roquette, *Formally p-adic Fields*, Lecture Notes in Mathematics 1050,
  Springer, 1984, proof of Lemma 2.7, for the values in `[w a, 1)`.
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

/-- **Approximation forces ramification index `1`.** If every `c ∈ L` of nonzero value is
approximated by some `a ∈ K` with `w (c - a) < w c`, then every nonzero value of `w` is the value
of an element of `K`, so `[Γ_w : Γ_{w|_K}] = 1`. -/
theorem ramificationIdx_eq_one_of_forall_exists_map_sub_lt [CommRing K] [Ring L] [Algebra K L]
    {w : Valuation L Γ} (h : ∀ c : L, w c ≠ 0 → ∃ a : K, w (c - algebraMap K L a) < w c) :
    w.ramificationIdx K = 1 := by
  rw [ramificationIdx_eq_one_iff]
  exact w.valueGroup_comap_eq_of_forall_exists_map_eq fun c hc ↦
    (h c hc).imp fun _ ha ↦ w.map_eq_of_sub_lt (by rwa [w.map_sub_swap])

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

section Algebraic

variable {K L Γ : Type*} [Field K] [LinearOrderedCommGroupWithZero Γ]

/-- **Values of algebraic elements are torsion modulo the base value group.** If `x ∈ L` is
algebraic over `K` with `w x = g`, then the class of `g` in `Γ_w / Γ_{w|_K}` has finite order. -/
theorem isOfFinOrder_mk_valueGroup_of_isAlgebraic [Ring L] [Algebra K L] (w : Valuation L Γ)
    {x : L} (hx : IsAlgebraic K x) {g : w.valueGroup} (hg : w x = ((g : Γˣ) : Γ)) :
    IsOfFinOrder (QuotientGroup.mk
      (s := ((w.comap (algebraMap K L)).valueGroup).subgroupOf w.valueGroup) g) := by
  -- Some positive power `w x ^ n` is the value of an element `r` of `K`.
  obtain ⟨n, r, hn, -, hr⟩ := w.exists_map_pow_eq_map_algebraMap_of_isAlgebraic hx
  refine isOfFinOrder_iff_pow_eq_one.mpr ⟨n, hn, ?_⟩
  rw [← QuotientGroup.mk_pow, QuotientGroup.eq_one_iff, Subgroup.mem_subgroupOf]
  exact MonoidWithZeroHom.mem_valueGroup _ ⟨r, by simp [← hr, hg]⟩

/-- If the ramification index of `w` divides `n`, then the `n`-th power of every value of `w` is the
value of an element of `K`. -/
theorem exists_map_algebraMap_eq_pow_of_ramificationIdx_dvd [Ring L] [Algebra K L]
    (w : Valuation L Γ) (x : L) {n : ℕ} (hn : w.ramificationIdx K ∣ n) :
    ∃ a : K, w (algebraMap K L a) = w x ^ n := by
  rcases eq_or_ne (w x) 0 with hx | hx
  · rcases eq_or_ne n 0 with rfl | hn0
    exacts [⟨1, by simp⟩, ⟨0, by simp [hx, hn0]⟩]
  let g : w.valueGroup := ⟨Units.mk0 (w x) hx, mem_valueGroup _ ⟨x, rfl⟩⟩
  have hg : g ^ n ∈ ((w.comap (algebraMap K L)).valueGroup).subgroupOf w.valueGroup := by
    obtain ⟨m, rfl⟩ := hn
    rw [pow_mul]
    exact pow_mem (Subgroup.pow_index_mem _ g) m
  obtain ⟨a, ha⟩ := mem_valueGroup_iff.1 (Subgroup.mem_subgroupOf.1 hg)
  exact ⟨a, by simpa [g] using ha⟩

/-- **In an algebraic extension the value-group quotient is torsion**: `Γ_w / Γ_{w|_K}` is a
torsion group. -/
theorem isMulTorsion_quotient_valueGroup [DivisionRing L] [Algebra K L] (w : Valuation L Γ)
    [Algebra.IsAlgebraic K L] :
    IsMulTorsion
      (w.valueGroup ⧸ ((w.comap (algebraMap K L)).valueGroup).subgroupOf w.valueGroup) := by
  intro q
  induction q using QuotientGroup.induction_on with | H g => ?_
  obtain ⟨x, hx⟩ : ∃ x : L, w x = ((g : Γˣ) : Γ) := by
    simpa only [coe_toMonoidWithZeroHom] using MonoidWithZeroHom.mem_valueGroup_iff.mp g.property
  exact w.isOfFinOrder_mk_valueGroup_of_isAlgebraic (Algebra.IsAlgebraic.isAlgebraic x) hx

end Algebraic

section PrimeOrder

/-! ### A value of prime order modulo `Γ_K`

Let `β ∈ L` be such that `w β ^ ℓ` is the value of an element of `K`, for a prime `ℓ`, but `w β`
is not. Then the class of `w β` in `Γ_w / Γ_{w|_K}` has order `ℓ`, so `ℓ` divides
`[Γ_w : Γ_{w|_K}]`. If `[Γ_w : Γ_{w|_K}]` is prime, then any value `w β` that is not the value of
an element of `K` generates `Γ_w / Γ_{w|_K}`: every value of `w` is `w β ^ k` times the value of an
element of `K`. -/

variable {K L Γ : Type*} [Field K] [Ring L] [Algebra K L] [LinearOrderedCommGroupWithZero Γ]
  {w : Valuation L Γ} {ℓ : ℕ} {β : L} {x : K}

/-- **A value of prime order modulo `Γ_K`.** If `ℓ` is prime and `w β ^ ℓ`, but not `w β`, is the
value of an element of `K`, then the class of `w β` in `Γ_w / Γ_{w|_K}` has order `ℓ`. -/
theorem orderOf_mk_valueGroup_of_map_pow_eq (hℓ : ℓ.Prime) (hx : w (algebraMap K L x) = w β ^ ℓ)
    (hβ : ∀ c : K, w (algebraMap K L c) ≠ w β) {g : w.valueGroup} (hg : w β = ((g : Γˣ) : Γ)) :
    orderOf (QuotientGroup.mk
      (s := ((w.comap (algebraMap K L)).valueGroup).subgroupOf w.valueGroup) g) = ℓ := by
  have : Fact ℓ.Prime := ⟨hℓ⟩
  refine orderOf_eq_prime ?_ ?_
  · rw [← QuotientGroup.mk_pow, QuotientGroup.eq_one_iff, Subgroup.mem_subgroupOf]
    exact MonoidWithZeroHom.mem_valueGroup _ ⟨x, by simp [hx, hg]⟩
  · rw [Ne, QuotientGroup.eq_one_iff, Subgroup.mem_subgroupOf,
      MonoidWithZeroHom.mem_valueGroup_iff]
    rintro ⟨c, hc⟩
    exact hβ c (by simpa [hg] using hc)

/-- If `ℓ` is prime and `w β ^ ℓ`, but not `w β`, is the value of an element of `K`, then `ℓ`
divides `[Γ_w : Γ_{w|_K}]`. -/
theorem dvd_ramificationIdx_of_map_pow_eq (hℓ : ℓ.Prime) (hx : w (algebraMap K L x) = w β ^ ℓ)
    (hβ : ∀ c : K, w (algebraMap K L c) ≠ w β) : ℓ ∣ w.ramificationIdx K := by
  have hβ0 : w β ≠ 0 := fun h0 ↦ hβ 0 (by simp [h0])
  rw [ramificationIdx_def, Subgroup.relIndex, Subgroup.index_eq_card,
    ← orderOf_mk_valueGroup_of_map_pow_eq hℓ hx hβ
      (g := ⟨Units.mk0 (w β) hβ0, MonoidWithZeroHom.mem_valueGroup _ ⟨β, rfl⟩⟩) rfl]
  exact orderOf_dvd_natCard _

/-- **Values in an extension of prime ramification index.** If `[Γ_w : Γ_{w|_K}]` is prime and
`w β` is not the value of an element of `K`, then every `z ∈ L` has `w z = w β ^ k * w c` for some
natural number `k` and some `c ∈ K`. -/
theorem exists_map_eq_pow_mul_of_prime_ramificationIdx (hram : (w.ramificationIdx K).Prime)
    (hβ : ∀ c : K, w (algebraMap K L c) ≠ w β) (z : L) :
    ∃ k : ℕ, ∃ c : K, w z = w β ^ k * w (algebraMap K L c) := by
  have : Fact (w.ramificationIdx K).Prime := ⟨hram⟩
  by_cases hz : w z = 0
  · exact ⟨0, 0, by simp [hz]⟩
  have hβ0 : w β ≠ 0 := fun h0 ↦ hβ 0 (by simp [h0])
  let g : w.valueGroup := ⟨Units.mk0 (w β) hβ0, MonoidWithZeroHom.mem_valueGroup _ ⟨β, rfl⟩⟩
  let u : w.valueGroup := ⟨Units.mk0 (w z) hz, MonoidWithZeroHom.mem_valueGroup _ ⟨z, rfl⟩⟩
  -- `Γ_w / Γ_{w|_K}` has prime order, so the nontrivial class of `w β` generates it.
  have hcard : Nat.card (w.valueGroup ⧸
      ((w.comap (algebraMap K L)).valueGroup).subgroupOf w.valueGroup) = w.ramificationIdx K := by
    rw [← Subgroup.index_eq_card, ← Subgroup.relIndex, ← ramificationIdx_def]
  have hg : (QuotientGroup.mk g : w.valueGroup ⧸
      ((w.comap (algebraMap K L)).valueGroup).subgroupOf w.valueGroup) ≠ 1 := by
    rw [Ne, QuotientGroup.eq_one_iff, Subgroup.mem_subgroupOf,
      MonoidWithZeroHom.mem_valueGroup_iff]
    rintro ⟨c, hc⟩
    exact hβ c (by simpa [g] using hc)
  obtain ⟨k, hk⟩ := mem_powers_of_prime_card hcard hg (g' := QuotientGroup.mk u)
  dsimp only at hk
  rw [← QuotientGroup.mk_pow, QuotientGroup.eq, Subgroup.mem_subgroupOf,
    MonoidWithZeroHom.mem_valueGroup_iff] at hk
  obtain ⟨c, hc⟩ := hk
  refine ⟨k, c, ?_⟩
  simp only [g, u, coe_toMonoidWithZeroHom, comap_apply, Subgroup.coe_mul, Subgroup.coe_inv,
    SubmonoidClass.coe_pow, Units.val_mul, Units.val_inv_eq_inv_val, Units.val_pow_eq_pow_val,
    Units.val_mk0] at hc
  rw [hc, mul_inv_cancel_left₀ (pow_ne_zero _ hβ0)]

end PrimeOrder

section DivisionRing

variable {K L Γ : Type*} [Field K] [DivisionRing L] [Algebra K L]
  [LinearOrderedCommGroupWithZero Γ] (w : Valuation L Γ)

section Gap

/-! ### Values in `[w a, 1)` for a generator `a` of the maximal ideal of `K`

Let `a ∈ K` be nonzero such that every value of `w` on `K` below `1` is at most `w a`, as for a
generator of the maximal ideal of the valuation ring of the restriction of `w` to `K`. Distinct
values of `w` in `[w a, 1)` then lie in distinct cosets of the value group of `K`: their quotient
lies strictly between `w a` and `w a⁻¹`. -/

variable {w} {a : K}

/-- A value `w c` of an element of `K` relating a value `s < 1` to a value `t ≥ w a` by
`t = s * w c` is at least `1`. -/
private theorem one_le_map_algebraMap_of_eq_mul
    (ha : ∀ x : K, w (algebraMap K L x) < 1 → w (algebraMap K L x) ≤ w (algebraMap K L a))
    (ha0 : w (algebraMap K L a) ≠ 0) {s t : Γ} (hs : s < 1) (ht : w (algebraMap K L a) ≤ t)
    {c : K} (hc : t = s * w (algebraMap K L c)) : 1 ≤ w (algebraMap K L c) := by
  by_contra! hc1
  refine ht.not_gt ?_
  calc t = s * w (algebraMap K L c) := hc
    _ ≤ s * w (algebraMap K L a) := by gcongr; exact ha c hc1
    _ < w (algebraMap K L a) := mul_lt_of_lt_one_left (pos_iff_ne_zero.2 ha0) hs

/-- The values of `w` in `[w a, 1)` map injectively to the quotient of the value group of `w` by
the value group of `K`. -/
private theorem exists_injective_range_inter_Ico (ha0 : a ≠ 0)
    (ha : ∀ x : K, w (algebraMap K L x) < 1 → w (algebraMap K L x) ≤ w (algebraMap K L a)) :
    ∃ g : (Set.range w ∩ Set.Ico (w (algebraMap K L a)) 1 : Set Γ) →
      w.valueGroup ⧸ ((w.comap (algebraMap K L)).valueGroup).subgroupOf w.valueGroup,
      Function.Injective g := by
  have hfa : w (algebraMap K L a) ≠ 0 := by simpa using ha0
  have hne (s : (Set.range w ∩ Set.Ico (w (algebraMap K L a)) 1 : Set Γ)) : (s : Γ) ≠ 0 :=
    fun h ↦ hfa (nonpos_iff_eq_zero.1 (h ▸ s.property.2.1))
  refine ⟨fun s ↦ QuotientGroup.mk
    ⟨Units.mk0 s (hne s), mem_valueGroup_iff.2 (by simpa using s.property.1)⟩, fun s t hst ↦ ?_⟩
  rw [QuotientGroup.eq, Subgroup.mem_subgroupOf, mem_valueGroup_iff] at hst
  obtain ⟨c, hc⟩ := hst
  simp only [coe_toMonoidWithZeroHom, comap_apply, Subgroup.coe_mul, Subgroup.coe_inv,
    Units.val_mul, Units.val_inv_eq_inv_val, Units.val_mk0] at hc
  have ht : (t : Γ) = s * w (algebraMap K L c) := by rw [hc, mul_inv_cancel_left₀ (hne s)]
  have hs : (s : Γ) = t * w (algebraMap K L c⁻¹) := by
    rw [map_inv₀, map_inv₀, hc, mul_inv_rev, inv_inv, mul_inv_cancel_left₀ (hne t)]
  refine Subtype.ext (le_antisymm ?_ ?_)
  · rw [ht]
    exact le_mul_of_one_le_right' (one_le_map_algebraMap_of_eq_mul ha hfa s.property.2.2
      t.property.2.1 ht)
  · rw [hs]
    exact le_mul_of_one_le_right' (one_le_map_algebraMap_of_eq_mul ha hfa t.property.2.2
      s.property.2.1 hs)

variable [((w.comap (algebraMap K L)).valueGroup).IsFiniteRelIndex w.valueGroup]

/-- **Finitely many values in `[w a, 1)`.** Let `a ∈ K` be nonzero such that every value of `w` on
`K` below `1` is at most `w a`. If the value group of `K` has finite index in the value group of
`w`, then `w` takes finitely many values in `[w a, 1)`. -/
theorem finite_range_inter_Ico_of_isFiniteRelIndex (ha0 : a ≠ 0)
    (ha : ∀ x : K, w (algebraMap K L x) < 1 → w (algebraMap K L x) ≤ w (algebraMap K L a)) :
    (Set.range w ∩ Set.Ico (w (algebraMap K L a)) 1).Finite := by
  obtain ⟨g, hg⟩ := exists_injective_range_inter_Ico ha0 ha
  have := Finite.of_injective g hg
  exact Set.toFinite _

/-- **The values in `[w a, 1)` are at most `[Γ_w : Γ_{w|_K}]` in number.** Let `a ∈ K` be nonzero
such that every value of `w` on `K` below `1` is at most `w a`. If the value group of `K` has finite
index in the value group of `w`, then the number of values of `w` in `[w a, 1)` is at most
`w.ramificationIdx K`. -/
theorem ncard_range_inter_Ico_le_ramificationIdx (ha0 : a ≠ 0)
    (ha : ∀ x : K, w (algebraMap K L x) < 1 → w (algebraMap K L x) ≤ w (algebraMap K L a)) :
    (Set.range w ∩ Set.Ico (w (algebraMap K L a)) 1).ncard ≤ w.ramificationIdx K := by
  obtain ⟨g, hg⟩ := exists_injective_range_inter_Ico ha0 ha
  rw [← Nat.card_coe_set_eq, ramificationIdx_def, Subgroup.relIndex, Subgroup.index_eq_card]
  exact Nat.card_le_card_of_injective g hg

end Gap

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
