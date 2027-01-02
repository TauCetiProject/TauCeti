/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.SetTheory.Cardinal.Arithmetic
public import TauCeti.SetTheory.Cardinal.HasCardinalLT
public import TauCeti.SetTheory.Ordinal.ToType

/-!
# Ranks into the countable ordinals

A map `r : X → Ordinal` whose values are all countable ordinals (below `ω₁`) controls the size
of `X` and the countability of its subsets as soon as its fibres are small:

* if every fibre has at most `c` elements, then `X` has at most `ℵ₁ * c` elements; with fibres of
  size at most `ℵ₁`, `X` has at most `ℵ₁` elements, and exactly `ℵ₁` when it is uncountable;
* with countable fibres, a subset of `X` is countable exactly when `r` is bounded below `ω₁`
  on it.

These are the cardinal estimates behind stratifying a class of countable structures by a
Scott-rank-like invariant: there are `ℵ₁` strata, each stratum is small, and a family of
structures is countable precisely when its ranks are bounded below `ω₁`. The ordinals may live in
any universe, independent of the universe of `X`.

Most results specialize general cardinal-ordinal theorems from
`TauCeti.SetTheory.Cardinal.Arithmetic`, `TauCeti.SetTheory.Cardinal.HasCardinalLT`, and
`TauCeti.SetTheory.Ordinal.ToType` to `ℵ₁` and `ω₁`.

## Main results

* `TauCeti.fact_isRegular_aleph_one`: `ℵ₁` is regular as a `Fact`.
* `TauCeti.hasCardinalLT_aleph_one_iff`: a type has cardinality `< ℵ₁` iff it is countable.
* `TauCeti.aleph_one_le_mk_iff`: a set has at least `ℵ₁` elements iff it is uncountable.
* `TauCeti.mk_le_aleph_one_mul_of_mk_preimage_le`: fibres of size at most `c` give `#X ≤ ℵ₁ * c`.
* `TauCeti.mk_le_aleph_one_of_mk_preimage_le`: fibres of size at most `ℵ₁` give `#X ≤ ℵ₁`.
* `TauCeti.mk_eq_aleph_one_of_mk_preimage_le`: if moreover `X` is uncountable, `#X = ℵ₁`.
* `Set.Countable.exists_lt_omega_one_forall_lt`: on a countable set, a rank below `ω₁` is bounded
  below `ω₁`.
* `Monotone.exists_forall_le_eq_of_countable_iUnion`: an increasing family indexed by the
  countable ordinals stabilizes if its union is countable.
* `TauCeti.countable_preimage_Iio_iff`: below a countable ordinal, `r ⁻¹' Iio β` is countable iff
  every fibre below `β` is countable.
* `TauCeti.countable_iff_exists_lt_omega_one_forall_lt`: with countable fibres on `s`, `s` is
  countable iff the rank is bounded below `ω₁` on it.
* `TauCeti.nonempty_toType_equiv_iff_omega0_le_and_lt_omega_one`: the canonical well-order of `α`
  is in bijection with a countably infinite type iff `ω ≤ α < ω₁`.
* `TauCeti.countable_Ico_omega_one_iff`: `[a, ω₁)` is countable iff `ω₁ ≤ a`.
* `TauCeti.exists_surjective_Iio_omega_one_iff`: a type maps onto the countable ordinals iff it is
  uncountable.

## References

The countable-fibre statements, for ranks into `Ordinal.{0}`, are also proved in
`InfinitaryLogic/OrdinalCountability.lean` of Cameron Freer's Lean formalization
`cameronfreer/infinitary-logic` (checkpoint `518a366`, Apache-2.0).
-/

public section

universe u w

open Cardinal Ordinal Set

variable {X : Type u} {r : X → Ordinal.{w}}

namespace TauCeti

/-- `ℵ₁` is regular as a `Fact`, for use with `IsCardinalPresentable` and cardinal-filtered
categories. -/
theorem fact_isRegular_aleph_one : Fact (Cardinal.aleph.{u} 1).IsRegular :=
  ⟨Cardinal.isRegular_aleph_one⟩

/-- A type has cardinality strictly less than `ℵ₁` if and only if it is countable. -/
@[simp]
theorem hasCardinalLT_aleph_one_iff (α : Type*) :
    HasCardinalLT α (Cardinal.aleph.{u} 1) ↔ Countable α := by
  simp [HasCardinalLT, Cardinal.mk_le_aleph0_iff]

/-- A set has at least `ℵ₁` elements if and only if it is uncountable. -/
theorem aleph_one_le_mk_iff {s : Set X} : ℵ₁ ≤ #s ↔ ¬s.Countable := by
  rw [aleph_one_le_iff, ← not_le, le_aleph0_iff_set_countable]

end TauCeti

/-- **A countable set of countable ordinals is bounded below `ω₁`.** If `r` takes values below
`ω₁` on a countable set `s`, some single countable ordinal strictly bounds `r` on `s`. -/
theorem Set.Countable.exists_lt_omega_one_forall_lt {s : Set X} (hs : s.Countable)
    (hr : ∀ x ∈ s, r x < ω₁) : ∃ β < ω₁, ∀ x ∈ s, r x < β := by
  simpa using HasCardinalLT.exists_lt_forall_lt (f := fun x : s ↦ r x.val)
    (by simpa [Set.countable_coe_iff] using hs) fun x ↦ hr x x.property

/-- An increasing family of sets indexed by the countable ordinals is constant from some
countable ordinal onward if its union is countable. -/
theorem Monotone.exists_forall_le_eq_of_countable_iUnion {T : Iio (ω₁ : Ordinal.{w}) → Set X}
    (hT : Monotone T) (h : (⋃ i, T i).Countable) : ∃ a, ∀ b, a ≤ b → T a = T b := by
  have := h.to_subtype
  -- Bound one witnessing index for each point in the union.
  choose r hr using fun x : ↥(⋃ i, T i) ↦ mem_iUnion.1 x.property
  let a : Iio (ω₁ : Ordinal.{w}) := ⟨⨆ x, (r x).val, iSup_lt_omega_one fun x ↦ (r x).property⟩
  refine ⟨a, fun b hab ↦ Subset.antisymm (hT hab) ?_⟩
  intro x hx
  let p : ↥(⋃ i, T i) := ⟨x, mem_iUnion.2 ⟨b, hx⟩⟩
  have hp : r p ≤ a := Ordinal.le_iSup (fun y ↦ (r y).val) p
  exact hT hp (hr p)

namespace TauCeti

/-- **Bounding a set by a rank below `ω₁`.** If `r` takes values below `ω₁` and every fibre of
`r` over a countable ordinal has at most `c` elements, then `X` has at most `ℵ₁ * c` elements. -/
theorem mk_le_aleph_one_mul_of_mk_preimage_le {c : Cardinal.{u}} (hr : ∀ x, r x < ω₁)
    (hc : ∀ o < ω₁, #(r ⁻¹' {o}) ≤ c) : #X ≤ ℵ₁ * c := by
  have h := lift_mk_le_lift_card_mul_of_lift_mk_preimage_le hr fun o ho ↦
    Cardinal.lift_le.2 (hc o ho)
  rw [← Cardinal.lift_le.{w}]
  simpa using h

/-- **Fibres of size at most `ℵ₁` over the countable ordinals bound a set by `ℵ₁`.** If `r` takes
values below `ω₁` and each of its fibres over a countable ordinal has at most `ℵ₁` elements, then
`#X ≤ ℵ₁`. -/
theorem mk_le_aleph_one_of_mk_preimage_le (hr : ∀ x, r x < ω₁)
    (hc : ∀ o < ω₁, #(r ⁻¹' {o}) ≤ ℵ₁) : #X ≤ ℵ₁ := by
  simpa [mul_eq_self (aleph0_le_aleph 1)] using mk_le_aleph_one_mul_of_mk_preimage_le hr hc

/-- **An uncountable set with a rank below `ω₁` and fibres of size at most `ℵ₁` has exactly `ℵ₁`
elements.** -/
theorem mk_eq_aleph_one_of_mk_preimage_le [Uncountable X] (hr : ∀ x, r x < ω₁)
    (hc : ∀ o < ω₁, #(r ⁻¹' {o}) ≤ ℵ₁) : #X = ℵ₁ :=
  (mk_le_aleph_one_of_mk_preimage_le hr hc).antisymm
    (aleph_one_le_iff.2 (aleph0_lt_mk_iff.2 ‹_›))

/-- **Countably many countable fibres.** Below a countable ordinal `β`, the set of points of rank
below `β` is countable if and only if each fibre over an ordinal below `β` is countable. -/
theorem countable_preimage_Iio_iff {β : Ordinal.{w}} (hβ : β < ω₁) :
    (r ⁻¹' Iio β).Countable ↔ ∀ o < β, (r ⁻¹' {o}).Countable := by
  simpa [Set.countable_coe_iff] using
    isRegular_aleph_one.{w}.hasCardinalLT_preimage_Iio_iff (r := r)
      (hasCardinalLT_Iio_iff.2 (by simpa using hβ))

/-- **Countable means bounded below `ω₁`.** For a rank `r` below `ω₁` on `s` whose fibres in `s`
over the countable ordinals are countable, `s` is countable exactly when `r` is bounded on `s` by a
countable ordinal. -/
theorem countable_iff_exists_lt_omega_one_forall_lt {s : Set X} (hr : ∀ x ∈ s, r x < ω₁)
    (hfib : ∀ o < ω₁, (s ∩ r ⁻¹' {o}).Countable) :
    s.Countable ↔ ∃ β < ω₁, ∀ x ∈ s, r x < β := by
  have hfib' : ∀ o < (ℵ₁ : Cardinal.{w}).ord,
      HasCardinalLT ((fun x : s ↦ r x.val) ⁻¹' {o} : Set s) (ℵ₁ : Cardinal.{w}) := by
    intro o ho
    rw [hasCardinalLT_aleph_one_iff, Set.countable_coe_iff]
    refine ((hfib o (by simpa using ho)).preimage Subtype.val_injective).mono fun x hx ↦ ?_
    exact ⟨x.property, hx⟩
  simpa [Set.countable_coe_iff] using
    isRegular_aleph_one.hasCardinalLT_iff_exists_lt_ord_forall_lt (r := fun x : s ↦ r x.val)
      (fun x ↦ by simpa using hr x x.property) hfib'

/-- **Infinite countable ordinals live on any countably infinite type.** For a countably infinite
type `V`, in any universe, the canonical well-order of `α` is in bijection with `V` if and only if
`ω ≤ α < ω₁`. -/
theorem nonempty_toType_equiv_iff_omega0_le_and_lt_omega_one {V : Type*} [Countable V]
    [Infinite V] {α : Ordinal.{w}} : Nonempty (α.ToType ≃ V) ↔ ω ≤ α ∧ α < ω₁ := by
  simp [nonempty_toType_equiv_iff_ord_le_and_lt_ord_succ]

/-- The interval `[a, ω₁)` of countable ordinals is countable if and only if `ω₁ ≤ a` (so it is
empty). -/
@[simp]
theorem countable_Ico_omega_one_iff {a : Ordinal.{w}} :
    (Ico a ω₁ : Set Ordinal.{w}).Countable ↔ ω₁ ≤ a := by
  refine ⟨fun h ↦ not_lt.1 fun ha ↦ ?_, fun h ↦ by simp [Ico_eq_empty_of_le h]⟩
  have hmk := cardinalMk_Ico_ord (aleph0_le_aleph 1) (by simpa using ha)
  rw [ord_aleph] at hmk
  rw [← le_aleph0_iff_set_countable, hmk, lift_le_aleph0] at h
  exact aleph0_lt_aleph_one.not_ge h

/-- **An uncountable type maps onto the countable ordinals.** A type `X` maps surjectively onto
the countable ordinals, in any universe, if and only if `X` is uncountable. -/
theorem exists_surjective_Iio_omega_one_iff :
    (∃ f : X → Iio (ω₁ : Ordinal.{w}), Function.Surjective f) ↔ Uncountable X := by
  simpa [aleph0_lt_mk_iff] using exists_surjective_Iio_iff (X := X) (omega_pos.{w} 1)

end TauCeti
