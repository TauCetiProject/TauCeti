/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.SetTheory.Cardinal.HasCardinalLT

/-!
# Ranks into regular cardinals and `HasCardinalLT`

Complementing Mathlib's `Mathlib.SetTheory.Cardinal.HasCardinalLT` and
`Mathlib.SetTheory.Cardinal.Regular`, this file proves universe-polymorphic boundedness and
small-fibre results for ordinal-valued ranks:

* an initial segment `Set.Iio o` has cardinality less than `κ` iff `o < κ.ord` (after lifting);
* the well-ordered type of a cardinal `lam` has cardinality less than `κ` iff `lam < κ`;
* a family of ordinals below `a` indexed by fewer than `a.cof` elements is strictly bounded
  below `a`;
* for a regular cardinal `κ`, the preimage of `Set.Iio β` (with `HasCardinalLT (Set.Iio β) κ`)
  has cardinality less than `κ` iff each fibre below `β` does;
* for a regular cardinal `κ` and a rank `r : X → Ordinal` below `κ.ord` with fibres of cardinality
  less than `κ`, `X` has cardinality less than `κ` iff `r` is strictly bounded below `κ.ord`.

## Main results

* `TauCeti.hasCardinalLT_Iio_iff`: `HasCardinalLT (Set.Iio o) κ ↔ lift o < lift κ.ord`.
* `Cardinal.hasCardinalLT_ord_toType_iff`: `HasCardinalLT lam.ord.ToType κ ↔ lam < κ`.
* `HasCardinalLT.exists_lt_forall_lt`: fewer than `a.cof` ordinals below `a` are strictly bounded
  below `a`.
* `Cardinal.IsRegular.hasCardinalLT_preimage_Iio_iff`: for regular `κ` and `β` with
  `HasCardinalLT (Set.Iio β) κ`, `r ⁻¹' Set.Iio β` has cardinality `< κ` iff every fibre over `o <
  β` does.
* `Cardinal.IsRegular.hasCardinalLT_iff_exists_lt_ord_forall_lt`: for regular `κ` and a rank below
  `κ.ord` with `< κ`-small fibres, `X` has cardinality `< κ` iff `r` is bounded below `κ.ord`.
-/

public section

universe u v w

open Cardinal Ordinal Set

/-- An initial segment `Set.Iio o` has cardinality strictly less than `κ` if and only if
`Ordinal.lift o < Ordinal.lift κ.ord`. -/
theorem TauCeti.hasCardinalLT_Iio_iff {o : Ordinal.{w}} {κ : Cardinal.{v}} :
    HasCardinalLT (Iio o) κ ↔ Ordinal.lift.{v} o < Ordinal.lift.{w} κ.ord := by
  rw [hasCardinalLT_iff_of_equiv Ordinal.ToType.mk.toEquiv κ]
  simp only [HasCardinalLT, Cardinal.mk_toType, Ordinal.lift_card, Cardinal.lift_ord,
    Cardinal.lt_ord]

/-- The well-ordered type of a cardinal `lam` has fewer than `κ` elements if and only if
`lam < κ`. -/
@[simp]
theorem Cardinal.hasCardinalLT_ord_toType_iff {lam κ : Cardinal.{w}} :
    HasCardinalLT lam.ord.ToType κ ↔ lam < κ := by
  rw [hasCardinalLT_iff_cardinal_mk_lt, Cardinal.mk_toType, Cardinal.card_ord]

/-- **Fewer than `a.cof` ordinals below `a` are strictly bounded below `a`.** -/
theorem HasCardinalLT.exists_lt_forall_lt {ι : Type u} {f : ι → Ordinal.{w}} {a : Ordinal.{w}}
    (hι : HasCardinalLT ι a.cof) (hf : ∀ i, f i < a) : ∃ β < a, ∀ i, f i < β := by
  have := hι.small
  refine ⟨⨆ i, f i + 1, Ordinal.lift_iSup_add_one_lt_of_lt_cof ?_ hf,
    Ordinal.lt_iSup_add_one f⟩
  simpa [HasCardinalLT] using hι

namespace Cardinal.IsRegular

/-- **Regular unions of small fibres.** For a regular cardinal `κ` and `β` with
`HasCardinalLT (Set.Iio β) κ`, the preimage `r ⁻¹' Set.Iio β` has cardinality `< κ` if and only if
each fibre `r ⁻¹' {o}` for `o < β` does. -/
theorem hasCardinalLT_preimage_Iio_iff {X : Type u} {r : X → Ordinal.{w}} {κ : Cardinal.{v}}
    (hκ : κ.IsRegular) {β : Ordinal.{w}} (hβ : HasCardinalLT (Iio β) κ) :
    HasCardinalLT (r ⁻¹' Iio β : Set X) κ ↔ ∀ o < β, HasCardinalLT (r ⁻¹' {o} : Set X) κ := by
  refine ⟨fun h o ho ↦ h.of_injective (Set.inclusion fun x hx ↦ ?_) (Set.inclusion_injective _),
    fun h ↦ ?_⟩
  · simpa [mem_preimage, mem_Iio, mem_singleton_iff.1 hx] using ho
  · have : Fact κ.IsRegular := ⟨hκ⟩
    have hEq : (⋃ o : Iio β, r ⁻¹' {o.val}) = r ⁻¹' Iio β := by
      ext x
      simp
    rw [← hEq]
    exact hasCardinalLT_iUnion (fun o : Iio β ↦ r ⁻¹' {o.val}) hβ fun o ↦ h o.val o.property

/-- **Small means bounded below `κ.ord`.** For a regular cardinal `κ` and a rank `r : X → Ordinal`
taking values below `κ.ord` whose fibres have cardinality `< κ`, `X` has cardinality `< κ` if and
only if `r` is strictly bounded below `κ.ord`. -/
theorem hasCardinalLT_iff_exists_lt_ord_forall_lt {X : Type u} {r : X → Ordinal.{w}}
    {κ : Cardinal.{w}} (hκ : κ.IsRegular) (hr : ∀ x, r x < κ.ord)
    (hfib : ∀ o < κ.ord, HasCardinalLT (r ⁻¹' {o} : Set X) κ) :
    HasCardinalLT X κ ↔ ∃ β < κ.ord, ∀ x, r x < β := by
  refine ⟨fun hX ↦ HasCardinalLT.exists_lt_forall_lt (by rwa [hκ.cof_ord]) hr,
    fun ⟨β, hβ, hbound⟩ ↦ ?_⟩
  have hpre : HasCardinalLT (r ⁻¹' Iio β : Set X) κ :=
    (hκ.hasCardinalLT_preimage_Iio_iff (TauCeti.hasCardinalLT_Iio_iff.2 (by simpa using hβ))).2
      fun o ho ↦ hfib o (ho.trans hβ)
  exact (hasCardinalLT_iff_of_equiv (Equiv.Set.univ X) κ).1
    (hpre.of_injective (Set.inclusion fun x _ ↦ hbound x) (Set.inclusion_injective _))

end Cardinal.IsRegular
