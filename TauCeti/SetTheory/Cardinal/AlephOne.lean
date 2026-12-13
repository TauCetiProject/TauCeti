/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.SetTheory.Cardinal.HasCardinalLT
public import Mathlib.SetTheory.Cardinal.Regular

/-!
# Ranks into the countable ordinals

A map `r : X → Ordinal` whose values are all countable ordinals (below `ω₁`) controls the size
of `X` and the countability of its subsets as soon as its fibres are small:

* if every fibre has at most `c` elements, then `X` has at most `ℵ₁ * c` elements; with countable
  fibres, `X` has at most `ℵ₁` elements, and exactly `ℵ₁` when it is uncountable;
* with countable fibres, a subset of `X` is countable exactly when `r` is bounded below `ω₁`
  on it.

These are the cardinal estimates behind stratifying a class of countable structures by a
Scott-rank-like invariant: there are `ℵ₁` strata, each stratum is small, and a family of
structures is countable precisely when its ranks are bounded below `ω₁`. The ordinals may live in
any universe, independent of the universe of `X`.

## Main results

* `TauCeti.fact_isRegular_aleph_one`: `ℵ₁` is regular as a `Fact`.
* `TauCeti.hasCardinalLT_aleph_one_iff`: a type has cardinality `< ℵ₁` iff it is countable.
* `TauCeti.aleph_one_le_mk_iff`: a set has at least `ℵ₁` elements iff it is uncountable.
* `TauCeti.mk_le_aleph_one_mul_of_mk_preimage_le`: fibres of size at most `c` give `#X ≤ ℵ₁ * c`.
* `TauCeti.mk_le_aleph_one_of_countable_preimage`: countable fibres give `#X ≤ ℵ₁`.
* `TauCeti.mk_eq_aleph_one_of_countable_preimage`: if moreover `X` is uncountable, `#X = ℵ₁`.
* `Set.Countable.exists_lt_omega_one_forall_lt`: on a countable set, a rank below `ω₁` is bounded
  below `ω₁`.
* `TauCeti.countable_preimage_Iio_of_lt_omega_one`: below a countable ordinal, countably many
  countable fibres have a countable union.
* `TauCeti.countable_iff_exists_lt_omega_one_forall_lt`: with countable fibres, a set is countable
  iff the rank is bounded below `ω₁` on it.
* `TauCeti.countable_toType_add_one_of_lt_omega_one`: the successor of a countable ordinal has a
  countable canonical well-order.
* `TauCeti.nonempty_toType_equiv_of_omega0_le_of_lt_omega_one`: the canonical well-order of an
  infinite countable ordinal is in bijection with any countably infinite type.
* `TauCeti.not_countable_Ico_omega_one`: above any countable ordinal there are uncountably many
  countable ordinals.
* `TauCeti.exists_surjective_Iio_omega_one`: an uncountable type maps onto the countable ordinals,
  so a rank below `ω₁` can be unbounded on it.

## References

The countable-fibre statements, for ranks into `Ordinal.{0}`, are also proved in
`InfinitaryLogic/OrdinalCountability.lean` of Cameron Freer's Lean formalization
`cameronfreer/infinitary-logic` (checkpoint `518a366`, Apache-2.0).
-/

public section

universe u w

open Cardinal Ordinal Set

variable {X : Type u} {r : X → Ordinal.{w}}

/-- **A countable set of countable ordinals is bounded below `ω₁`.** If `r` takes values below
`ω₁` on a countable set `s`, some single countable ordinal strictly bounds `r` on `s`. -/
theorem Set.Countable.exists_lt_omega_one_forall_lt {s : Set X} (hs : s.Countable)
    (hr : ∀ x ∈ s, r x < ω₁) : ∃ β < ω₁, ∀ x ∈ s, r x < β := by
  have := hs.to_subtype
  refine ⟨⨆ x : s, Order.succ (r x),
    Ordinal.iSup_lt_omega_one fun x ↦ (isSuccLimit_omega 1).succ_lt (hr x x.property),
        fun x hx ↦ ?_⟩
  exact (Order.lt_succ (r x)).trans_le
    (Ordinal.le_iSup (fun x : s ↦ Order.succ (r x)) ⟨x, hx⟩)

namespace TauCeti

/-- `ℵ₁` is regular as a `Fact`, for use with `IsCardinalPresentable` and cardinal-filtered
categories. -/
theorem fact_isRegular_aleph_one : Fact (Cardinal.aleph.{u} 1).IsRegular :=
  ⟨Cardinal.isRegular_aleph_one⟩

/-- A type has cardinality strictly less than `ℵ₁` if and only if it is countable. -/
@[simp]
theorem hasCardinalLT_aleph_one_iff (α : Type*) :
    HasCardinalLT α (Cardinal.aleph.{u} 1) ↔ Countable α := by
  rw [HasCardinalLT, ← Cardinal.succ_aleph0]
  simp [Cardinal.mk_le_aleph0_iff]

/-- A set has at least `ℵ₁` elements if and only if it is uncountable. -/
theorem aleph_one_le_mk_iff {s : Set X} : ℵ₁ ≤ #s ↔ ¬s.Countable := by
  rw [aleph_one_le_iff, ← not_le, le_aleph0_iff_set_countable]

/-- **Bounding a set by a rank below `ω₁`.** If `r` takes values below `ω₁` and every fibre of
`r` over a countable ordinal has at most `c` elements, then `X` has at most `ℵ₁ * c` elements. -/
theorem mk_le_aleph_one_mul_of_mk_preimage_le {c : Cardinal.{u}} (hr : ∀ x, r x < ω₁)
    (hc : ∀ o < ω₁, #(r ⁻¹' {o}) ≤ c) : #X ≤ ℵ₁ * c := by
  -- Corestrict `r` to the countable ordinals, a set of size `ℵ₁`, and count fibre by fibre.
  let f : X → Iio (ω₁ : Ordinal.{w}) := fun x ↦ ⟨r x, hr x⟩
  have hf : ∀ o, lift.{w + 1} #(f ⁻¹' {o}) ≤ lift.{w + 1} c := fun o ↦ by
    have hpre : f ⁻¹' {o} = r ⁻¹' {o.val} := by
      ext x
      simp [f, Subtype.ext_iff]
    rw [hpre, Cardinal.lift_le]
    exact hc o.val o.property
  have h := lift_mk_le_lift_mk_mul_of_lift_mk_preimage_le f hf
  rw [← Cardinal.lift_le.{w + 1}]
  simpa using h

/-- **Countable fibres over the countable ordinals bound a set by `ℵ₁`.** If `r` takes values
below `ω₁` and each of its fibres over a countable ordinal is countable, then `#X ≤ ℵ₁`. -/
theorem mk_le_aleph_one_of_countable_preimage (hr : ∀ x, r x < ω₁)
    (hfib : ∀ o < ω₁, (r ⁻¹' {o}).Countable) : #X ≤ ℵ₁ := by
  have h := mk_le_aleph_one_mul_of_mk_preimage_le hr fun o ho ↦
    le_aleph0_iff_set_countable.2 (hfib o ho)
  rwa [mul_aleph0_eq (aleph0_le_aleph 1)] at h

/-- **An uncountable set with a rank below `ω₁` and countable fibres has exactly `ℵ₁`
elements.** -/
theorem mk_eq_aleph_one_of_countable_preimage [Uncountable X] (hr : ∀ x, r x < ω₁)
    (hfib : ∀ o < ω₁, (r ⁻¹' {o}).Countable) : #X = ℵ₁ :=
  (mk_le_aleph_one_of_countable_preimage hr hfib).antisymm
    (aleph_one_le_iff.2 (aleph0_lt_mk_iff.2 ‹_›))

/-- **Countably many countable fibres.** If the fibres of `r` over the ordinals below a countable
ordinal `β` are countable, then so is the set of points of rank below `β`. -/
theorem countable_preimage_Iio_of_lt_omega_one {β : Ordinal.{w}} (hβ : β < ω₁)
    (hfib : ∀ o < β, (r ⁻¹' {o}).Countable) : (r ⁻¹' Iio β).Countable := by
  rw [← biUnion_of_singleton (Iio β), preimage_iUnion₂]
  exact (countable_Iio_of_lt_omega_one hβ).biUnion hfib

/-- **Countable means bounded below `ω₁`.** For a rank `r` below `ω₁` on `s` whose fibres over
the countable ordinals are countable, `s` is countable exactly when `r` is bounded on `s` by a
countable ordinal. -/
theorem countable_iff_exists_lt_omega_one_forall_lt {s : Set X} (hr : ∀ x ∈ s, r x < ω₁)
    (hfib : ∀ o < ω₁, (r ⁻¹' {o}).Countable) :
    s.Countable ↔ ∃ β < ω₁, ∀ x ∈ s, r x < β :=
  ⟨fun hs ↦ hs.exists_lt_omega_one_forall_lt hr, fun ⟨_, hβ, hs⟩ ↦
    (countable_preimage_Iio_of_lt_omega_one hβ fun o ho ↦ hfib o (ho.trans hβ)).mono
      fun x hx ↦ hs x hx⟩

/-- The successor of a countable ordinal is countable, so its canonical well-order is a countable
type. -/
theorem countable_toType_add_one_of_lt_omega_one {α : Ordinal.{w}} (hα : α < ω₁) :
    Countable (α + 1).ToType :=
  countable_toType_of_lt_omega_one ((isSuccLimit_omega 1).add_one_lt hα)

/-- **Infinite countable ordinals live on any countably infinite type.** For `ω ≤ α < ω₁`, the
canonical well-order of `α` is in bijection with any countably infinite type `V`, in any universe;
this is how such an order type is coded on `V`. -/
theorem nonempty_toType_equiv_of_omega0_le_of_lt_omega_one {V : Type*} [Countable V]
    [Infinite V] {α : Ordinal.{w}} (hωα : ω ≤ α) (hα : α < ω₁) : Nonempty (α.ToType ≃ V) := by
  have := countable_toType_of_lt_omega_one hα
  have : Infinite α.ToType := infinite_iff.2 <| by
    simpa [mk_toType] using Ordinal.card_le_card hωα
  exact nonempty_equiv_of_countable

/-- For a countable ordinal `a`, the interval `[a, ω₁)` of countable ordinals is uncountable. -/
theorem not_countable_Ico_omega_one {a : Ordinal.{w}} (ha : a < ω₁) :
    ¬ (Ico a ω₁ : Set Ordinal.{w}).Countable := by
  intro h
  have hIio : (Iio ω₁ : Set Ordinal.{w}).Countable :=
    Iio_union_Ico_eq_Iio ha.le ▸ (countable_Iio_of_lt_omega_one ha).union h
  rw [← le_aleph0_iff_set_countable, cardinalMk_Iio, card_omega, lift_le_aleph0] at hIio
  exact aleph0_lt_aleph_one.not_ge hIio

/-- **An uncountable type maps onto the countable ordinals.** Some rank on an uncountable type
takes every value below `ω₁`, in any universe of ordinals. -/
theorem exists_surjective_Iio_omega_one [Uncountable X] :
    ∃ f : X → Iio (ω₁ : Ordinal.{w}), Function.Surjective f := by
  have : Nonempty (Iio (ω₁ : Ordinal.{w})) := ⟨⟨0, omega_pos 1⟩⟩
  -- The countable ordinals number `ℵ₁`, so they embed into `X`; invert the embedding.
  obtain ⟨g⟩ : Nonempty (Iio (ω₁ : Ordinal.{w}) ↪ X) := by
    rw [← lift_mk_le']
    simp
  exact ⟨Function.invFun g, Function.invFun_surjective g.injective⟩

end TauCeti
