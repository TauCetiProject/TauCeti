/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.SetTheory.Cardinal.Supercompact.Fine

/-!
# Strongly compact and supercompact cardinals

Let `κ` be an uncountable cardinal and `μ ≥ κ`. The cardinal `κ` is `μ`-strongly compact when the
subsets of a set of size `μ` with fewer than `κ` elements carry a fine `κ`-complete ultrafilter, and
`μ`-supercompact when they carry a normal `κ`-complete ultrafilter. It is strongly compact, or
supercompact, when this holds for every `μ ≥ κ`.

Neither notion depends on the chosen set of size `μ`, and both pass from `μ` to every cardinal
between `κ` and `μ`. For `μ = κ` both say that `κ` is measurable. In particular supercompact
cardinals are strongly compact, and strongly compact cardinals are measurable.

## Main definitions

* `Cardinal.IsStronglyCompactAt`, `Cardinal.IsSupercompactAt`: `μ`-strongly compact and
  `μ`-supercompact cardinals.
* `Cardinal.IsStronglyCompact`, `Cardinal.IsSupercompact`: strongly compact and supercompact
  cardinals.

## Main results

* `Cardinal.isStronglyCompactAt_iff_of_mk_eq`, `Cardinal.isSupercompactAt_iff_of_mk_eq`: the
  notions can be tested on any type of the given cardinality.
* `Cardinal.IsStronglyCompactAt.of_le`, `Cardinal.IsSupercompactAt.of_le`: the notions pass to
  smaller cardinals `μ`.
* `Cardinal.isStronglyCompactAt_self_iff`, `Cardinal.isSupercompactAt_self_iff`: at `μ = κ` both
  notions are measurability.
* `Cardinal.IsStronglyCompact.isMeasurable`: strongly compact cardinals are measurable.

## References

* A. Kanamori and M. Magidor, *The evolution of large cardinal axioms in set theory*, §14, p. 185,
  and §15, p. 189.
* T. Jech, *Set Theory*, Chapter 20.
* A. Kanamori, *The Higher Infinite*, §22.
-/

public section

open Filter

universe u

namespace Cardinal

variable {κ μ ν : Cardinal.{u}} {A B : Type u}

/-! ### Strong compactness and supercompactness at a cardinal -/

/-- An uncountable cardinal `κ ≤ μ` is `μ`-strongly compact when the subsets of `μ` with fewer than
`κ` elements carry a fine `κ`-complete ultrafilter. -/
def IsStronglyCompactAt (κ μ : Cardinal.{u}) : Prop :=
  ℵ₀ < κ ∧ κ ≤ μ ∧ ∃ U : Ultrafilter {s : Set μ.ord.ToType // #s < κ},
    CardinalInterFilter (U : Filter {s : Set μ.ord.ToType // #s < κ}) κ ∧ U.IsFine

/-- An uncountable cardinal `κ ≤ μ` is `μ`-supercompact when the subsets of `μ` with fewer than `κ`
elements carry a normal `κ`-complete ultrafilter. -/
def IsSupercompactAt (κ μ : Cardinal.{u}) : Prop :=
  ℵ₀ < κ ∧ κ ≤ μ ∧ ∃ U : Ultrafilter {s : Set μ.ord.ToType // #s < κ},
    CardinalInterFilter (U : Filter {s : Set μ.ord.ToType // #s < κ}) κ ∧ U.IsNormalFine

/-- A `μ`-strongly compact cardinal is uncountable. -/
theorem IsStronglyCompactAt.aleph0_lt (h : κ.IsStronglyCompactAt μ) : ℵ₀ < κ :=
  h.1

/-- A `μ`-strongly compact cardinal is at most `μ`. -/
theorem IsStronglyCompactAt.le (h : κ.IsStronglyCompactAt μ) : κ ≤ μ :=
  h.2.1

/-- A `μ`-supercompact cardinal is uncountable. -/
theorem IsSupercompactAt.aleph0_lt (h : κ.IsSupercompactAt μ) : ℵ₀ < κ :=
  h.1

/-- A `μ`-supercompact cardinal is at most `μ`. -/
theorem IsSupercompactAt.le (h : κ.IsSupercompactAt μ) : κ ≤ μ :=
  h.2.1

/-- A `μ`-supercompact cardinal is `μ`-strongly compact. -/
theorem IsSupercompactAt.isStronglyCompactAt (h : κ.IsSupercompactAt μ) :
    κ.IsStronglyCompactAt μ :=
  ⟨h.aleph0_lt, h.le, h.2.2.imp fun _ hU ↦ ⟨hU.1, hU.2.toIsFine⟩⟩

/-- Fine `κ`-complete ultrafilters on small subsets pass to types of smaller cardinality. -/
private theorem exists_isFine_of_mk_le (h : #A ≤ #B)
    (hB : ∃ U : Ultrafilter {s : Set B // #s < κ},
      CardinalInterFilter (U : Filter {s : Set B // #s < κ}) κ ∧ U.IsFine) :
    ∃ U : Ultrafilter {s : Set A // #s < κ},
      CardinalInterFilter (U : Filter {s : Set A // #s < κ}) κ ∧ U.IsFine := by
  obtain ⟨e⟩ := (le_def _ _).mp h
  obtain ⟨U, _, hU⟩ := hB
  exact ⟨U.map e.preimageMkLT, inferInstance, hU.map_preimageMkLT e⟩

/-- Normal `κ`-complete ultrafilters on small subsets pass to types of smaller cardinality. -/
private theorem exists_isNormalFine_of_mk_le (h : #A ≤ #B)
    (hB : ∃ U : Ultrafilter {s : Set B // #s < κ},
      CardinalInterFilter (U : Filter {s : Set B // #s < κ}) κ ∧ U.IsNormalFine) :
    ∃ U : Ultrafilter {s : Set A // #s < κ},
      CardinalInterFilter (U : Filter {s : Set A // #s < κ}) κ ∧ U.IsNormalFine := by
  obtain ⟨e⟩ := (le_def _ _).mp h
  obtain ⟨U, _, hU⟩ := hB
  exact ⟨U.map e.preimageMkLT, inferInstance, hU.map_preimageMkLT e⟩

/-- Strong compactness at `μ` can be tested on the small subsets of any type `A` of
cardinality `μ`. -/
theorem isStronglyCompactAt_iff_of_mk_eq (hA : #A = μ) :
    κ.IsStronglyCompactAt μ ↔ ℵ₀ < κ ∧ κ ≤ μ ∧ ∃ U : Ultrafilter {s : Set A // #s < κ},
      CardinalInterFilter (U : Filter {s : Set A // #s < κ}) κ ∧ U.IsFine :=
  and_congr_right' <| and_congr_right'
    ⟨exists_isFine_of_mk_le (by simp [hA]), exists_isFine_of_mk_le (by simp [hA])⟩

/-- Supercompactness at `μ` can be tested on the small subsets of any type `A` of
cardinality `μ`. -/
theorem isSupercompactAt_iff_of_mk_eq (hA : #A = μ) :
    κ.IsSupercompactAt μ ↔ ℵ₀ < κ ∧ κ ≤ μ ∧ ∃ U : Ultrafilter {s : Set A // #s < κ},
      CardinalInterFilter (U : Filter {s : Set A // #s < κ}) κ ∧ U.IsNormalFine :=
  and_congr_right' <| and_congr_right'
    ⟨exists_isNormalFine_of_mk_le (by simp [hA]), exists_isNormalFine_of_mk_le (by simp [hA])⟩

/-- A `μ`-strongly compact cardinal `κ` is `ν`-strongly compact for every `ν` between `κ` and
`μ`. -/
theorem IsStronglyCompactAt.of_le (h : κ.IsStronglyCompactAt μ) (hκ : κ ≤ ν) (hν : ν ≤ μ) :
    κ.IsStronglyCompactAt ν :=
  ⟨h.aleph0_lt, hκ, exists_isFine_of_mk_le (by simpa) h.2.2⟩

/-- A `μ`-supercompact cardinal `κ` is `ν`-supercompact for every `ν` between `κ` and `μ`. -/
theorem IsSupercompactAt.of_le (h : κ.IsSupercompactAt μ) (hκ : κ ≤ ν) (hν : ν ≤ μ) :
    κ.IsSupercompactAt ν :=
  ⟨h.aleph0_lt, hκ, exists_isNormalFine_of_mk_le (by simpa) h.2.2⟩

/-- A `μ`-strongly compact cardinal is measurable. -/
theorem IsStronglyCompactAt.isMeasurable (h : κ.IsStronglyCompactAt μ) : κ.IsMeasurable := by
  obtain ⟨hκ, hμ, U, _, hU⟩ := h
  exact hU.isMeasurable hκ (by simpa)

/-- A measurable cardinal `κ` is `κ`-supercompact. -/
theorem IsMeasurable.isSupercompactAt_self (h : κ.IsMeasurable) : κ.IsSupercompactAt κ := by
  obtain ⟨U, hU⟩ := h.exists_isNormal
  have := hU.cardinalInterFilter
  exact ⟨h.aleph0_lt, le_rfl, _, inferInstance,
    hU.isNormalFine_map_Iio fun a ↦ by simpa using mk_Iio_lt a (by simp)⟩

/-- A cardinal `κ` is `κ`-strongly compact exactly when it is measurable. -/
@[simp]
theorem isStronglyCompactAt_self_iff : κ.IsStronglyCompactAt κ ↔ κ.IsMeasurable :=
  ⟨fun h ↦ h.isMeasurable, fun h ↦ h.isSupercompactAt_self.isStronglyCompactAt⟩

/-- A cardinal `κ` is `κ`-supercompact exactly when it is measurable. -/
@[simp]
theorem isSupercompactAt_self_iff : κ.IsSupercompactAt κ ↔ κ.IsMeasurable :=
  ⟨fun h ↦ h.isStronglyCompactAt.isMeasurable, fun h ↦ h.isSupercompactAt_self⟩

/-! ### Strongly compact and supercompact cardinals -/

/-- A cardinal `κ` is strongly compact when it is `μ`-strongly compact for every `μ ≥ κ`. -/
def IsStronglyCompact (κ : Cardinal.{u}) : Prop :=
  ∀ μ ≥ κ, κ.IsStronglyCompactAt μ

/-- A cardinal `κ` is supercompact when it is `μ`-supercompact for every `μ ≥ κ`. -/
def IsSupercompact (κ : Cardinal.{u}) : Prop :=
  ∀ μ ≥ κ, κ.IsSupercompactAt μ

/-- The definition of a strongly compact cardinal. -/
theorem isStronglyCompact_iff : κ.IsStronglyCompact ↔ ∀ μ ≥ κ, κ.IsStronglyCompactAt μ :=
  Iff.rfl

/-- A strongly compact cardinal `κ` is `μ`-strongly compact for every `μ ≥ κ`. -/
theorem IsStronglyCompact.isStronglyCompactAt (h : κ.IsStronglyCompact) (hμ : κ ≤ μ) :
    κ.IsStronglyCompactAt μ :=
  h μ hμ

/-- The definition of a supercompact cardinal. -/
theorem isSupercompact_iff : κ.IsSupercompact ↔ ∀ μ ≥ κ, κ.IsSupercompactAt μ :=
  Iff.rfl

/-- A supercompact cardinal `κ` is `μ`-supercompact for every `μ ≥ κ`. -/
theorem IsSupercompact.isSupercompactAt (h : κ.IsSupercompact) (hμ : κ ≤ μ) :
    κ.IsSupercompactAt μ :=
  h μ hμ

/-- An uncountable cardinal `κ` is strongly compact exactly when, for every type `A` with at least
`κ` elements, the subsets of `A` with fewer than `κ` elements carry a fine `κ`-complete
ultrafilter. -/
theorem isStronglyCompact_iff_forall_exists_isFine :
    κ.IsStronglyCompact ↔ ℵ₀ < κ ∧ ∀ A : Type u, κ ≤ #A →
      ∃ U : Ultrafilter {s : Set A // #s < κ},
        CardinalInterFilter (U : Filter {s : Set A // #s < κ}) κ ∧ U.IsFine :=
  ⟨fun h ↦ ⟨(h κ le_rfl).aleph0_lt,
      fun A hA ↦ ((isStronglyCompactAt_iff_of_mk_eq rfl).mp (h #A hA)).2.2⟩,
    fun h μ hμ ↦ ⟨h.1, hμ, h.2 _ (by simpa)⟩⟩

/-- An uncountable cardinal `κ` is supercompact exactly when, for every type `A` with at least `κ`
elements, the subsets of `A` with fewer than `κ` elements carry a normal `κ`-complete
ultrafilter. -/
theorem isSupercompact_iff_forall_exists_isNormalFine :
    κ.IsSupercompact ↔ ℵ₀ < κ ∧ ∀ A : Type u, κ ≤ #A →
      ∃ U : Ultrafilter {s : Set A // #s < κ},
        CardinalInterFilter (U : Filter {s : Set A // #s < κ}) κ ∧ U.IsNormalFine :=
  ⟨fun h ↦ ⟨(h κ le_rfl).aleph0_lt,
      fun A hA ↦ ((isSupercompactAt_iff_of_mk_eq rfl).mp (h #A hA)).2.2⟩,
    fun h μ hμ ↦ ⟨h.1, hμ, h.2 _ (by simpa)⟩⟩

/-- A supercompact cardinal is strongly compact. -/
theorem IsSupercompact.isStronglyCompact (h : κ.IsSupercompact) : κ.IsStronglyCompact :=
  fun μ hμ ↦ (h μ hμ).isStronglyCompactAt

/-- A strongly compact cardinal is measurable. -/
theorem IsStronglyCompact.isMeasurable (h : κ.IsStronglyCompact) : κ.IsMeasurable :=
  (h κ le_rfl).isMeasurable

end Cardinal
