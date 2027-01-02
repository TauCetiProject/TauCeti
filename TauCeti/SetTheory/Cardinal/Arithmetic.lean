/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.SetTheory.Cardinal.Arithmetic

/-!
# Cardinal arithmetic

Elementary bounds on the cardinalities of unions, ordinal intervals, surjections onto initial
segments of ordinals, and types stratified by an ordinal-valued rank, complementing Mathlib's
`Mathlib.SetTheory.Cardinal.Arithmetic`, an avoidance principle for sets indexed by finite
tuples, and the replacement of a map by one with values in the universe of its domain.

## Main results

* `Set.Finite.mk_biUnion_lt`: a finite union of sets of cardinality less than an infinite cardinal
  `c` has cardinality less than `c`.
* `Cardinal.mk_Iic_le_max_aleph0_mk_Iio`: a closed initial segment `Iic a` has at most
  `max ℵ₀ #(Iio a)` elements.
* `Cardinal.le_powerlt_of_two_le`, `Cardinal.powerlt_aleph0_of_two_le`: lower bounds on `a ^< b`
  for `2 ≤ a`, and the value `a ^< ℵ₀ = max a ℵ₀`.
* `TauCeti.lift_mk_le_lift_card_mul_of_lift_mk_preimage_le`: a map `r : X → Ordinal` below `a`
  with fibres of size at most `c` gives `lift #X ≤ lift a.card * c`.
* `TauCeti.cardinalMk_Ico_ord`: for an infinite cardinal `κ` and `a < κ.ord`, the interval
  `[a, κ.ord)` has cardinality `lift κ`.
* `TauCeti.exists_surjective_Iio_iff`: a type `X` maps surjectively onto `Iio a` (for `0 < a`)
  iff `lift a.card ≤ lift #X`.
* `TauCeti.exists_notMem_forall_notMem`: if `#V ≤ κ < #α` for an infinite cardinal `κ`, and
  `S σ` has at most `κ` elements for each finite tuple `σ : ι → V`, then some point of `α` lies
  outside `V` and outside every `S σ`.
* `TauCeti.exists_surjective_lift_mk_le_and_apply_eq_iff_apply_eq`: every map `f : X → Y` has the
  same fibres as a surjection of `X` onto a type in the universe of `X` with at most `#Y` elements.
-/

public section

universe u v w

open Cardinal Set

/-- **A finite union of small sets is small.** If `c` is infinite, a union of finitely many sets of
cardinality less than `c` has cardinality less than `c`. -/
theorem Set.Finite.mk_biUnion_lt {α : Type u} {β : Type v} {s : Set β} (hs : s.Finite)
    {t : β → Set α} {c : Cardinal.{u}} (hc : ℵ₀ ≤ c) (h : ∀ b ∈ s, #(t b) < c) :
    #(⋃ b ∈ s, t b : Set α) < c := by
  induction s, hs using Set.Finite.induction_on with
  | empty => simpa using aleph0_pos.trans_le hc
  | @insert b s _ _ ih =>
    rw [biUnion_insert]
    exact (mk_union_le _ _).trans_lt <| add_lt_of_lt hc (h b (mem_insert b s))
      (ih fun b' hb' ↦ h b' (mem_insert_of_mem b hb'))

/-- A closed initial segment has at most one element more than the open one, so it has at most
`max ℵ₀ #(Iio a)` elements. -/
theorem Cardinal.mk_Iic_le_max_aleph0_mk_Iio {α : Type u} [PartialOrder α] (a : α) :
    #(Iic a) ≤ max ℵ₀ #(Iio a) := by
  rw [← insert_Iio]
  refine mk_insert_le.trans ((add_le_max _ _).trans_eq ?_)
  rw [max_assoc, max_eq_right one_le_aleph0, max_comm]

/-- For every cardinal `a ≥ 2` and every cardinal `b`, we have `b ≤ a ^< b`. -/
theorem Cardinal.le_powerlt_of_two_le {a b : Cardinal.{u}} (ha : 2 ≤ a) : b ≤ a ^< b := by
  by_contra! h
  exact (cantor (a ^< b)).not_ge ((power_le_power_right ha).trans (le_powerlt a h))

/-- For every cardinal `a ≥ 2`, `a ^< ℵ₀ = max a ℵ₀`. -/
theorem Cardinal.powerlt_aleph0_of_two_le {a : Cardinal.{u}} (ha : 2 ≤ a) :
    a ^< ℵ₀ = max a ℵ₀ := by
  refine le_antisymm (powerlt_aleph0_le a) (max_le ?_ (le_powerlt_of_two_le ha))
  simpa only [power_one] using le_powerlt a one_lt_aleph0

namespace TauCeti

/-- **Bounding a type by an ordinal-valued rank.** If `r : X → Ordinal` takes values below `a`
and every fibre of `r` over an ordinal below `a` has cardinality (after lifting) at most `c`,
then `lift #X ≤ lift a.card * c`. -/
theorem lift_mk_le_lift_card_mul_of_lift_mk_preimage_le {X : Type u} {r : X → Ordinal.{w}}
    {a : Ordinal.{w}} {c : Cardinal.{max u w}} (hr : ∀ x, r x < a)
    (hc : ∀ o < a, lift.{w} #(r ⁻¹' {o}) ≤ c) :
    lift.{w} #X ≤ lift.{u} a.card * c := by
  -- Transport `r` to `a.ToType`, of cardinality `a.card` in universe `w`, and count fibre by fibre.
  let f : X → a.ToType := fun x ↦ Ordinal.ToType.mk ⟨r x, hr x⟩
  have hf : ∀ o, lift.{w} #(f ⁻¹' {o}) ≤ c := fun o ↦ by
    have hpre : f ⁻¹' {o} = r ⁻¹' {(Ordinal.ToType.toOrd o).val} := by
      ext x
      simp [f, Subtype.ext_iff, ← OrderIso.eq_symm_apply]
    rw [hpre]
    exact hc _ (Ordinal.ToType.toOrd o).property
  simpa [Cardinal.mk_toType] using lift_mk_le_lift_mk_mul_of_lift_mk_preimage_le f hf

/-- For an infinite cardinal `κ` and `a < κ.ord`, the ordinal interval `[a, κ.ord)` has cardinality
`lift κ`. -/
theorem cardinalMk_Ico_ord {κ : Cardinal.{w}} (hκ : ℵ₀ ≤ κ) {a : Ordinal.{w}} (ha : a < κ.ord) :
    #(Ico a κ.ord : Set Ordinal.{w}) = lift.{w + 1} κ := by
  have hIco : Ico a κ.ord = Iio κ.ord \ Iio a := by
    rw [sdiff_eq, compl_Iio, inter_comm, Ici_inter_Iio]
  have hmk : #(Iio κ.ord : Set Ordinal.{w}) = lift.{w + 1} κ := by
    simp [Ordinal.cardinalMk_Iio]
  rw [hIco, mk_sdiff_eq_left, hmk]
  · rw [← aleph0_le_mk_set, hmk]
    exact aleph0_le_lift.2 hκ
  · simpa [hmk, Ordinal.cardinalMk_Iio, ← Ordinal.lift_card, lt_ord] using ha

/-- **Surjections onto an initial segment of ordinals.** A type `X` maps surjectively onto the
ordinals below a positive ordinal `a` if and only if `lift a.card ≤ lift #X`. -/
theorem exists_surjective_Iio_iff {X : Type u} {a : Ordinal.{w}} (ha : 0 < a) :
    (∃ f : X → Iio a, Function.Surjective f) ↔ lift.{u} a.card ≤ lift.{w} #X := by
  have : Nonempty (Iio a) := ⟨⟨0, ha⟩⟩
  rw [Function.exists_surjective_iff, and_iff_right ⟨fun _ ↦ Classical.arbitrary _⟩,
    (Equiv.embeddingCongr Ordinal.ToType.mk.toEquiv (Equiv.refl X)).nonempty_congr,
    ← lift_mk_le', Cardinal.mk_toType]

/-- **Avoiding sets indexed by finite tuples.** Let `κ` be an infinite cardinal and `V ⊆ α` a set
with `#V ≤ κ < #α`. If `S σ` has at most `κ` elements for every tuple `σ : ι → V` indexed by a
finite type `ι`, then some `x ∈ α` lies outside `V` and outside every `S σ`: there are at most
`κ` such tuples, so `V` together with all the sets `S σ` has at most `κ` elements. -/
theorem exists_notMem_forall_notMem {α : Type u} {ι : Type v} [Finite ι] {V : Set α}
    {κ : Cardinal.{u}} (hκ : ℵ₀ ≤ κ) (hV : #V ≤ κ) (hα : κ < #α) {S : (ι → V) → Set α}
    (hS : ∀ σ, #(S σ) ≤ κ) : ∃ x ∉ V, ∀ σ, x ∉ S σ := by
  have hκ' : ℵ₀ ≤ lift.{max u v} κ := aleph0_le_lift.mpr hκ
  have hT : #(⋃ σ, S σ) ≤ κ := by
    rw [← lift_le.{max u v}]
    refine (mk_iUnion_le_lift S).trans <|
      mul_le_of_le hκ' ?_ (ciSup_le' fun σ ↦ lift_le.mpr (hS σ))
    rw [mk_arrow, lift_power, lift_lift]
    exact (power_le_power_right (lift_le.mpr hV)).trans <|
      pow_le hκ' (lift_lt_aleph0.mpr (lift_lt_aleph0.mpr (mk_lt_aleph0 (α := ι))))
  obtain ⟨x, hx⟩ := compl_nonempty_of_mk_lt_mk <|
    ((mk_union_le V _).trans (add_le_of_le hκ hV hT)).trans_lt hα
  rw [Set.mem_compl_iff, Set.mem_union, not_or, Set.mem_iUnion, not_exists] at hx
  exact ⟨x, hx⟩

/-- **Moving the values of a map into the universe of its domain.** For every map `f : X → Y`
there is a surjection `q` of `X` onto a type `Z` in the universe of `X`, of cardinality at most that
of `Y`, which identifies the same points as `f`. -/
theorem exists_surjective_lift_mk_le_and_apply_eq_iff_apply_eq {X : Type u} {Y : Type v}
    (f : X → Y) :
    ∃ (Z : Type u) (q : X → Z), Function.Surjective q ∧ lift.{v} #Z ≤ lift.{u} #Y ∧
      ∀ x y, q x = q y ↔ f x = f y :=
  ⟨Quotient (Setoid.ker f), Quotient.mk _, Quotient.mk_surjective,
    lift_mk_le_lift_mk_of_injective (Setoid.kerLift_injective f), fun _ _ ↦ Quotient.eq⟩

lemma mk_iUnion_le_of_infinite {α ι : Type v} {κ : Cardinal.{v}} (hκ : ℵ₀ ≤ κ)
    (f : ι → Set α) (hι : #ι ≤ κ) (hf : ∀ i, #(f i) ≤ κ) : #(⋃ i, f i) ≤ κ :=
  (mk_iUnion_le f).trans <| (mul_le_mul' hι (ciSup_le' hf)).trans_eq
    (by rw [mul_eq_max hκ hκ, max_self])

end TauCeti

end
