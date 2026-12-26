/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.SetTheory.Cardinal.Cofinality.Club
public import TauCeti.Order.Filter.CountableInter
public import TauCeti.SetTheory.Cardinal.Measurable.Basic
import Mathlib.Order.Interval.Set.Infinite
import TauCeti.SetTheory.Cardinal.Inaccessible
import TauCeti.SetTheory.Ordinal.ToType

/-!
# Normal ultrafilters

An ultrafilter on an ordered type is normal when it contains every final segment `Set.Ioi a` and
is closed under diagonal intersections `{a | ∀ b < a, a ∈ f b}`. Equivalently, it contains the
final segments and every function that is regressive on one of its sets is constant on one of its
sets.

A normal ultrafilter contains every closed unbounded set, so its sets are stationary, and it can
only live on an order of uncountable cofinality. On a cardinal `κ` normality implies
`κ`-completeness, and forces `κ` to be measurable. Conversely every measure on `κ` has a normal
image, under a function that is least, modulo the measure, among those constant on no set of the
measure. So a cardinal is measurable exactly when it carries a normal ultrafilter.

A normal ultrafilter on `κ` reflects properties of `κ` to smaller cardinals: it contains the set
of regular cardinals below `κ`, and the set of inaccessible cardinals below `κ`.

## Main definitions

* `Ultrafilter.IsNormal`: normal ultrafilters on a preorder.

## Main results

* `Ultrafilter.isNormal_iff_forall_regressive`: normality in terms of regressive functions.
* `Ultrafilter.IsNormal.eventually_isCofinal_preimage`: a given cofinal set is, for almost
  every point `a`, cofinal below `a`.
* `Ultrafilter.IsNormal.mem_of_isClub`: normal ultrafilters contain the closed unbounded sets.
* `Ultrafilter.IsNormal.cardinalInterFilter`: normal ultrafilters on `κ` are `κ`-complete.
* `Ultrafilter.exists_isNormal_map`: a measure on `κ` has a normal image.
* `Cardinal.isMeasurable_iff_exists_isNormal`: measurability in terms of normal ultrafilters.
* `Ultrafilter.IsNormal.eventually_isInaccessible`: almost all points are inaccessible cardinals.

## References

* A. Kanamori and M. Magidor, *The evolution of large cardinal axioms in set theory*, §2,
  pp. 111–112.
* T. Jech, *Set Theory*, Chapter 10.
* A. Kanamori, *The Higher Infinite*, §5.
-/

public section

open Filter Cardinal Set

universe u

namespace Ultrafilter

/-! ### Normality on an ordered type -/

section Order

variable {α : Type u}

/-- An ultrafilter on a preorder is normal when it contains every final segment and is closed
under diagonal intersections. -/
@[mk_iff]
structure IsNormal [Preorder α] (U : Ultrafilter α) : Prop where
  /-- A normal ultrafilter contains every final segment. -/
  Ioi_mem (a : α) : Ioi a ∈ U
  /-- A normal ultrafilter is closed under diagonal intersections. -/
  diag_mem (f : α → Set α) (hf : ∀ b, f b ∈ U) : {a | ∀ b < a, a ∈ f b} ∈ U

section Preorder

variable [Preorder α] {U : Ultrafilter α}

/-- A normal ultrafilter is nonprincipal. -/
theorem IsNormal.ne_pure (hU : U.IsNormal) (a : α) : U ≠ pure a := by
  rintro rfl
  exact lt_irrefl a (mem_pure.mp (hU.Ioi_mem a))

/-- A principal ultrafilter is closed under diagonal intersections. -/
theorem diag_mem_pure {a : α} {f : α → Set α} (hf : ∀ b, f b ∈ (pure a : Ultrafilter α)) :
    {a | ∀ b < a, a ∈ f b} ∈ (pure a : Ultrafilter α) :=
  mem_pure.mpr fun b _ ↦ mem_pure.mp (hf b)

/-- A principal ultrafilter is not normal: it does not contain the final segment above its
point. By `Ultrafilter.diag_mem_pure` it satisfies the other condition. -/
@[simp]
theorem not_isNormal_pure (a : α) : ¬ (pure a : Ultrafilter α).IsNormal :=
  fun h ↦ h.ne_pure a rfl

/-- An order carrying a normal ultrafilter has no maximal element. -/
theorem IsNormal.noMaxOrder (hU : U.IsNormal) : NoMaxOrder α :=
  ⟨fun a ↦ U.nonempty_of_mem (hU.Ioi_mem a)⟩

/-- Almost every point, for a normal ultrafilter, is closed under a given function. -/
theorem IsNormal.eventually_forall_lt (hU : U.IsNormal) (h : α → α) :
    ∀ᶠ a in U, ∀ b < a, h b < a :=
  hU.diag_mem (fun b ↦ Ioi (h b)) fun b ↦ hU.Ioi_mem (h b)

/-- Let `s` be a cofinal set. For almost every point `a`, with respect to a normal ultrafilter, the
points of `s` below `a` are cofinal among all the points below `a`. On a linear order this applies
to every set `s` of the ultrafilter, as `s` is stationary by
`Ultrafilter.IsNormal.isStationary_of_mem`. -/
theorem IsNormal.eventually_isCofinal_preimage (hU : U.IsNormal) {s : Set α} (hs : IsCofinal s) :
    ∀ᶠ a : α in U, IsCofinal ((↑) ⁻¹' s : Set (Iio a)) := by
  choose h hhs hh using hs
  filter_upwards [hU.eventually_forall_lt h] with a ha x
  exact ⟨⟨h x, ha x x.property⟩, hhs x, hh x⟩

/-- For almost every point `a`, a given cofinal set has at least as many points below `a` as the
cofinality of the set of all points below `a`. -/
theorem IsNormal.eventually_cof_Iio_le_mk (hU : U.IsNormal) {s : Set α} (hs : IsCofinal s) :
    ∀ᶠ a in U, Order.cof (Iio a) ≤ #(s ∩ Iio a : Set α) := by
  filter_upwards [hU.eventually_isCofinal_preimage hs] with a ha
  refine (Order.cof_le ha).trans_eq ?_
  rw [← mk_image_eq Subtype.val_injective, Subtype.image_preimage_coe, inter_comm]

/-- An ultrafilter is normal exactly when it contains every final segment and every function
that is regressive on one of its sets is constant on one of its sets. -/
theorem isNormal_iff_forall_regressive :
    U.IsNormal ↔ (∀ a, Ioi a ∈ U) ∧
      ∀ g : α → α, (∀ᶠ a in U, g a < a) → ∃ b, ∀ᶠ a in U, g a = b := by
  refine ⟨fun hU ↦ ⟨hU.Ioi_mem, fun g hg ↦ ?_⟩, fun ⟨hI, hreg⟩ ↦ ⟨hI, fun f hf ↦ ?_⟩⟩
  · by_contra hne
    have hne' (b : α) : ∀ᶠ a in U, g a ≠ b := eventually_not.mpr (not_exists.mp hne b)
    have hdiag := hU.diag_mem (fun b ↦ {a | g a ≠ b}) hne'
    obtain ⟨a, ha, hga⟩ := U.nonempty_of_mem (U.inter_mem hdiag hg)
    exact ha (g a) hga rfl
  · by_contra hdiag
    have hc : ∀ᶠ a in U, ∃ b < a, a ∉ f b := by
      filter_upwards [compl_mem_iff_notMem.mpr hdiag] with a ha
      simpa using ha
    choose! g hg using fun a (ha : ∃ b < a, a ∉ f b) ↦ ha
    obtain ⟨b, hb⟩ := hreg g (hc.mono fun a ha ↦ (hg a ha).1)
    obtain ⟨a, ⟨hac, hab⟩, haf⟩ := ((hc.and hb).and (hf b)).exists
    exact (hg a hac).2 (hab ▸ haf)

/-- A function that is regressive on a set of a normal ultrafilter is constant on a set of it. -/
theorem IsNormal.exists_eventually_eq (hU : U.IsNormal) {g : α → α}
    (hg : ∀ᶠ a in U, g a < a) : ∃ b, ∀ᶠ a in U, g a = b :=
  (isNormal_iff_forall_regressive.mp hU).2 g hg

/-- An order carrying a normal ultrafilter has uncountable cofinality. -/
theorem IsNormal.aleph0_lt_cof (hU : U.IsNormal) : ℵ₀ < Order.cof α := by
  by_contra! hle
  have : Nonempty α := U.neBot.nonempty
  have := hU.noMaxOrder
  obtain ⟨s, hs, hcard⟩ := Order.exists_cof_eq α
  have : NoMaxOrder s := ⟨fun x ↦ by
    obtain ⟨y, hxy⟩ := exists_gt (x : α)
    obtain ⟨z, hz, hyz⟩ := hs y
    exact ⟨⟨z, hz⟩, hxy.trans_le hyz⟩⟩
  have := hs.nonempty.to_subtype
  have : Infinite s := NoMaxOrder.infinite
  have : Countable s := mk_le_aleph0_iff.mp (hcard.trans_le hle)
  -- Enumerate a countable cofinal set without repetition, and let `h` map each term to the next.
  obtain ⟨e⟩ : Nonempty (ℕ ≃ s) := nonempty_equiv_of_countable
  have he : Function.Injective fun n ↦ (e n : α) := Subtype.val_injective.comp e.injective
  let h : α → α := Function.extend (fun n ↦ (e n : α)) (fun n ↦ (e (n + 1) : α)) id
  -- A point above the first term that is closed under `h` is above every term.
  obtain ⟨a, ha₀, ha⟩ := U.nonempty_of_mem <|
    U.inter_mem (hU.Ioi_mem (e 0 : α)) (hU.eventually_forall_lt h)
  have hlt (n : ℕ) : (e n : α) < a := by
    induction n with
    | zero => exact ha₀
    | succ n ih => simpa only [h, he.extend_apply] using ha _ ih
  obtain ⟨b, hb, hab⟩ := hs a
  exact (hlt (e.symm ⟨b, hb⟩)).not_ge (by simpa using hab)

/-- A countable preorder, such as `ℕ` or `Finset ℕ`, carries no normal ultrafilter. -/
theorem not_isNormal_of_countable [Countable α] (U : Ultrafilter α) : ¬ U.IsNormal :=
  fun hU ↦ (hU.aleph0_lt_cof.trans_le (Order.cof_le_cardinalMk α)).not_ge mk_le_aleph0

end Preorder

section LinearOrder

variable [LinearOrder α] {U : Ultrafilter α}

/-- The image of a nonprincipal ultrafilter under the successor function is not normal: the
predecessor function is regressive on it. -/
theorem not_isNormal_map_succ [SuccOrder α] (hU : ∀ a, U ≠ pure a) :
    ¬ (U.map Order.succ).IsNormal := by
  intro h
  have := h.noMaxOrder
  have : Nonempty α := U.neBot.nonempty
  have hinv := Function.leftInverse_invFun (Order.succ_injective (α := α))
  obtain ⟨b, hb⟩ := h.exists_eventually_eq (g := Function.invFun Order.succ)
    (mem_map.mpr <| univ_mem' fun a ↦ by simp [hinv a])
  refine hU b (map_id U ▸ map_eq_pure_iff.mpr ?_)
  filter_upwards [mem_map.mp hb] with a ha
  exact (hinv a).symm.trans ha

/-- A normal ultrafilter contains every closed unbounded set. -/
theorem IsNormal.mem_of_isClub (hU : U.IsNormal) {C : Set α} (hC : IsClub C) : C ∈ U := by
  have := hU.noMaxOrder
  obtain ⟨z, -⟩ := U.nonempty_of_mem univ_mem
  choose g hg using fun b : α ↦ exists_gt b
  -- A point above `z` that is closed under `g`, with `C` cofinal below it, is the supremum of the
  -- elements of `C` below it.
  filter_upwards [hU.Ioi_mem z, hU.eventually_forall_lt g,
    hU.eventually_isCofinal_preimage hC.isCofinal] with a hza ha hCa
  obtain ⟨c, hc, -⟩ := hCa ⟨z, hza⟩
  refine hC.isLUB_mem (t := C ∩ Iio a) inter_subset_left ⟨c, hc, c.property⟩
    ⟨fun x hx ↦ hx.2.le, fun x hx ↦ le_of_not_gt fun hxa ↦ ?_⟩
  obtain ⟨y, hy, hxy⟩ := hCa ⟨g x, ha x hxa⟩
  exact (hg x).not_ge ((Subtype.coe_le_coe.2 hxy).trans (hx ⟨hy, y.property⟩))

/-- Every set of a normal ultrafilter is stationary. -/
theorem IsNormal.isStationary_of_mem (hU : U.IsNormal) {s : Set α} (hs : s ∈ U) :
    IsStationary s :=
  fun _ hC ↦ U.nonempty_of_mem (U.inter_mem hs (hU.mem_of_isClub hC))

end LinearOrder

end Order

/-! ### Normal ultrafilters on a cardinal -/

section Cardinal

variable {κ : Cardinal.{u}} {U : Ultrafilter κ.ord.ToType}

/-- A normal ultrafilter on `κ` is `κ`-complete. -/
theorem IsNormal.cardinalInterFilter (hU : U.IsNormal) :
    CardinalInterFilter (U : Filter κ.ord.ToType) κ := by
  refine ⟨fun S hS hSU ↦ ?_⟩
  -- Index `S` by the points below some `b`; its intersection contains a diagonal intersection.
  let b : κ.ord.ToType := Ordinal.ToType.mk ⟨(#S).ord, ord_lt_ord.mpr hS⟩
  have hb : #(Iio b) = #S := by simp [b, Ordinal.ToType.cardinalMk_Iio]
  obtain ⟨e⟩ := Cardinal.eq.mp hb
  classical
  filter_upwards [hU.Ioi_mem b, hU.diag_mem (fun a ↦ if h : a < b then e ⟨a, h⟩ else univ)
    fun a ↦ by split_ifs with h; exacts [hSU _ (e ⟨a, h⟩).property, univ_mem]] with a hab ha s hs
  obtain ⟨⟨c, hc⟩, hcs⟩ := e.surjective ⟨s, hs⟩
  simpa [mem_Iio.mp hc, hcs] using ha c ((mem_Iio.mp hc).trans hab)

/-- A cardinal carrying a normal ultrafilter is measurable. In particular it is uncountable and
regular. -/
theorem IsNormal.isMeasurable (hU : U.IsNormal) : κ.IsMeasurable :=
  isMeasurable_iff.mpr ⟨hU.aleph0_lt_cof.trans_le
    (by simpa using Order.cof_le_cardinalMk κ.ord.ToType),
    U, hU.cardinalInterFilter, hU.ne_pure⟩

/-- A measure on `κ` is normal exactly when every function that is regressive on one of its sets
is constant on one of its sets. -/
theorem isNormal_iff_forall_regressive_of_ne_pure
    [CardinalInterFilter (U : Filter κ.ord.ToType) κ] (hU : ∀ a, U ≠ pure a) :
    U.IsNormal ↔ ∀ g : κ.ord.ToType → κ.ord.ToType,
      (∀ᶠ a in U, g a < a) → ∃ b, ∀ᶠ a in U, g a = b :=
  isNormal_iff_forall_regressive.trans (and_iff_right (U.Ioi_mem_ord_toType_of_ne_pure hU))

/-- Fewer than `κ` functions, each regressive on a set of a normal ultrafilter on `κ`, are
simultaneously constant on a set of it. -/
theorem IsNormal.exists_eventually_forall_eq (hU : U.IsNormal) {J : Type u} (hJ : #J < κ)
    {g : J → κ.ord.ToType → κ.ord.ToType} (hg : ∀ j, ∀ᶠ a in U, g j a < a) :
    ∃ b : J → κ.ord.ToType, ∀ᶠ a in U, ∀ j, g j a = b j := by
  have := hU.cardinalInterFilter
  choose b hb using fun j ↦ hU.exists_eventually_eq (hg j)
  exact ⟨b, (eventually_cardinal_forall hJ).mpr hb⟩

/-- **Existence of normal ultrafilters.** Let `U` be a `κ`-complete ultrafilter, with `κ`
uncountable, that some function `f` maps to a nonprincipal ultrafilter on `κ`. Then some function
maps `U` to a normal ultrafilter on `κ`. For a measure `U` on `κ` one can take `f = id`. -/
theorem exists_isNormal_map {I : Type u} {U : Ultrafilter I} (hκ : ℵ₀ < κ)
    [CardinalInterFilter (U : Filter I) κ] {f : I → κ.ord.ToType} (hf : ∀ a, U.map f ≠ pure a) :
    ∃ g : I → κ.ord.ToType, (U.map g).IsNormal := by
  have := CardinalInterFilter.toCountableInterFilter (U : Filter I) hκ
  -- Take `g` least, modulo `U`, among the functions that are constant on no set of `U`.
  obtain ⟨g, hg, hmin⟩ := (wellFounded_lt.eventually (U : Filter I)).has_min
    {g : I → κ.ord.ToType | ∀ a, U.map g ≠ pure a} ⟨f, hf⟩
  refine ⟨g, (isNormal_iff_forall_regressive_of_ne_pure hg).mpr fun h hh ↦ ?_⟩
  by_contra hne
  exact hmin (h ∘ g) (fun a ha ↦ hne ⟨a, map_eq_pure_iff.mp ha⟩) hh

/-- A normal ultrafilter on `κ` contains the set of regular cardinals below `κ`. -/
theorem IsNormal.eventually_isRegular (hU : U.IsNormal) :
    ∀ᶠ a : κ.ord.ToType in U, ∃ c : Cardinal.{u}, c.IsRegular ∧ (a.toOrd : Ordinal) = c.ord := by
  have hκ := hU.isMeasurable
  by_contra hreg
  rw [← Ultrafilter.eventually_not] at hreg
  let z : κ.ord.ToType := Ordinal.ToType.mk ⟨(ℵ₀ : Cardinal.{u}).ord, ord_lt_ord.mpr hκ.aleph0_lt⟩
  let g (a : κ.ord.ToType) : κ.ord.ToType :=
    Ordinal.ToType.mk ⟨(a.toOrd : Ordinal).cof.ord,
      (Ordinal.ord_cof_le _).trans_lt a.toOrd.property⟩
  have hg (a : κ.ord.ToType) : (g a).toOrd = (a.toOrd : Ordinal).cof.ord := by simp [g]
  -- The cofinality is regressive, hence almost everywhere equal to one cardinal below `κ`.
  have hglt : ∀ᶠ a in U, g a < a := by
    filter_upwards [hreg, hU.Ioi_mem z] with a ha hza
    rw [← Ordinal.ToType.mk.symm.lt_iff_lt, ← Subtype.coe_lt_coe, hg]
    refine (Ordinal.ord_cof_le _).lt_of_ne fun heq ↦ ha ⟨_, ⟨?_, ?_⟩, heq.symm⟩
    · rw [← ord_le_ord, heq]
      simpa [z] using (Subtype.coe_lt_coe.mpr (Ordinal.ToType.mk.symm.lt_iff_lt.mpr hza)).le
    · exact (Ordinal.cof_ord_cof _).ge
  obtain ⟨b, hb⟩ := hU.exists_eventually_eq hglt
  -- Below almost all `a`, enumerate a cofinal set by the points below `b`; almost everywhere it is
  -- the same set.
  have hex (a : κ.ord.ToType) (ha : g a = b) :
      ∃ f : Iio b → κ.ord.ToType, (∀ j, f j < a) ∧ ∀ x < a, ∃ j, x ≤ f j := by
    obtain ⟨s, hs, hcard⟩ := Order.exists_cof_eq (Iio a)
    obtain ⟨e⟩ : Nonempty (Iio b ≃ s) := Cardinal.eq.mp <| by
      rw [hcard, Order.cof_Iio, Ordinal.ToType.typein_lt_eq_toOrd,
        Ordinal.ToType.cardinalMk_Iio, ← ha, hg, card_ord]
    refine ⟨fun j ↦ e j, fun j ↦ (e j).val.property, fun x hx ↦ ?_⟩
    obtain ⟨y, hy, hxy⟩ := hs ⟨x, hx⟩
    exact ⟨e.symm ⟨y, hy⟩, by simpa using Subtype.coe_le_coe.mpr hxy⟩
  choose! f hflt hfcof using hex
  obtain ⟨c, hc⟩ := hU.exists_eventually_forall_eq (J := Iio b)
    (by simpa using mk_Iio_lt b (by simp)) (g := fun j a ↦ f a j)
    fun j ↦ hb.mono fun a ha ↦ hflt a ha j
  -- Two points with the same enumerated cofinal set are equal, but `U` is nonprincipal.
  obtain ⟨a₀, hb₀, hc₀⟩ := (hb.and hc).exists
  obtain ⟨a, ⟨hba, hca⟩, haa⟩ := ((hb.and hc).and (hU.Ioi_mem a₀)).exists
  obtain ⟨j, hj⟩ := hfcof a hba a₀ haa
  exact (hflt a₀ hb₀ j).not_ge (by rwa [hc₀ j, ← hca j])

end Cardinal

end Ultrafilter

/-- A normal ultrafilter on `κ` contains the set of inaccessible cardinals below `κ`. -/
theorem Ultrafilter.IsNormal.eventually_isInaccessible {κ : Cardinal.{u}}
    {U : Ultrafilter κ.ord.ToType} (hU : U.IsNormal) :
    ∀ᶠ a : κ.ord.ToType in U,
      ∃ c : Cardinal.{u}, c.IsInaccessible ∧ (a.toOrd : Ordinal) = c.ord := by
  have hκ := hU.isMeasurable
  obtain ⟨h, hh⟩ := hκ.isStrongLimit.exists_forall_isInaccessible hκ.aleph0_lt
  filter_upwards [hU.eventually_isRegular, hU.eventually_forall_lt h] with a ⟨c, hc, hac⟩ ha
  exact ⟨c, hh a ha c hc hac, hac⟩

/-- A measurable cardinal carries a normal ultrafilter. -/
theorem Cardinal.IsMeasurable.exists_isNormal {κ : Cardinal.{u}} (h : κ.IsMeasurable) :
    ∃ U : Ultrafilter κ.ord.ToType, U.IsNormal := by
  obtain ⟨hκ, U, hc, hU⟩ := isMeasurable_iff.mp h
  obtain ⟨g, hg⟩ := U.exists_isNormal_map hκ (f := id) (by simpa using hU)
  exact ⟨_, hg⟩

/-- A cardinal is measurable exactly when it carries a normal ultrafilter. -/
theorem Cardinal.isMeasurable_iff_exists_isNormal {κ : Cardinal.{u}} :
    κ.IsMeasurable ↔ ∃ U : Ultrafilter κ.ord.ToType, U.IsNormal :=
  ⟨fun h ↦ h.exists_isNormal, fun ⟨_, hU⟩ ↦ hU.isMeasurable⟩
