/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Data.Set.Countable
public import Mathlib.Order.Antichain
public import Mathlib.Order.PFilter
public import Mathlib.Order.UpperLower.Closure

import Mathlib.Data.Set.Finite.Basic
import Mathlib.Logic.Encodable.Basic
import Mathlib.Order.Cofinal
import Mathlib.Order.Zorn

/-!
# Conditions, density, genericity, and antichains in forcing preorders

This file develops the order-theoretic foundation for set forcing on a preorder `P` under the
convention that smaller conditions are stronger (`q ≤ p` means `q` extends `p`). No greatest
(weakest) condition is assumed.

* **Density and dense-open sets.** Density is Mathlib's `IsCoinitial`, local density below `p` is
  `IsCoinitialFor (Set.Iic p) D`, and dense-open sets are `IsCoinitial D ∧ IsLowerSet D`.
  Finite intersections of dense-open sets remain dense-open
  (`IsCoinitial.inter_of_isLowerSet_left`, `IsCoinitial.iInter_of_finite`).
* **Compatibility and predensity.** Two conditions `p, q : P` are compatible
  (`TauCeti.Forcing.Compatible p q`) when they have a common strengthening `r ≤ p` and `r ≤ q`.
  A set `A` is predense (`TauCeti.Forcing.IsPredense A`) when every condition is compatible with
  some member of `A`, equivalently when its downward closure `(lowerClosure A : Set P)` is dense
  (`TauCeti.Forcing.isPredense_iff_isCoinitial_lowerClosure`).
* **Filters and genericity.** A forcing filter is `Order.PFilter P`. Meeting a set is equivalent
  to meeting its downward closure (`Order.PFilter.exists_mem_lowerClosure_iff`), and meeting a
  lower set can be localized below any condition in the filter
  (`Order.PFilter.exists_mem_le_of_isLowerSet`). Genericity relative to a family of tests
  `𝒟 : Set (Set P)` (`TauCeti.Forcing.GenericFor 𝒟 G`) enjoys monotonicity, transport under
  refinements, and the countable Rasiowa–Sikorski existence theorem through any condition
  (`TauCeti.Forcing.genericFilterOfCountable`, `TauCeti.Forcing.exists_genericFor`), derived from
  Mathlib's `Order.idealOfCofinals` in `Pᵒᵈ`.
* **Incompatibility antichains.** A maximal `Compatible`-antichain is a predense
  `Compatible`-antichain (`TauCeti.Forcing.maximalAntichain_iff`). Every dense set contains a
  maximal `Compatible`-antichain (`TauCeti.Forcing.exists_isMaxAntichain_subset`), yielding the
  equivalence between dense-test (and dense-open-test) genericity and maximal-antichain genericity
  (`TauCeti.Forcing.genericFor_isCoinitial_iff_isMaxAntichain`,
  `TauCeti.Forcing.genericFor_denseOpen_iff_isMaxAntichain`) via the general refinement criterion
  `TauCeti.Forcing.genericFor_iff_of_refinement`.

## References

* K. Kunen, *Set Theory*, 2011, Chapter VII: poset forcing, dense sets, antichains, and generic
  filters.
* Poset-first compatibility, predensity, and family-relative genericity interface inspired by
  C. Freer's `cameronfreer/forcing` (Apache-2.0).
-/

public section

open Set

/-! ### Coinitiality and forcing-filter adapters on Mathlib types -/

/-- The empty set is coinitial if and only if the ambient type is empty. -/
theorem isCoinitial_empty_iff {P : Type*} [LE P] : IsCoinitial (∅ : Set P) ↔ IsEmpty P :=
  isCofinal_empty_iff (α := Pᵒᵈ)

namespace IsCoinitial

section LE

variable {P : Type*} [LE P] {s t : Set P}

/-- A superset of a coinitial set is coinitial. -/
theorem mono (hs : IsCoinitial s) (hst : s ⊆ t) : IsCoinitial t :=
  IsCofinal.mono (α := Pᵒᵈ) hst hs

/-- A coinitial set in a nonempty type is nonempty. -/
theorem nonempty [Nonempty P] (hs : IsCoinitial s) : s.Nonempty :=
  IsCofinal.nonempty (α := Pᵒᵈ) hs

end LE

section Preorder

variable {P : Type*} [Preorder P] {s t : Set P}

/-- Every coinitial set is coinitial below any element. -/
theorem isCoinitialFor_Iic (hs : IsCoinitial s) (p : P) : IsCoinitialFor (Set.Iic p) s :=
  fun q _ ↦ hs q

/-- The intersection of a coinitial lower set and a coinitial set is coinitial. -/
theorem inter_of_isLowerSet_left (hs : IsCoinitial s) (hsL : IsLowerSet s) (ht : IsCoinitial t) :
    IsCoinitial (s ∩ t) := by
  intro p
  obtain ⟨q, hq, hqp⟩ := hs p
  obtain ⟨r, hr, hrq⟩ := ht q
  exact ⟨r, ⟨hsL hrq hq, hr⟩, hrq.trans hqp⟩

/-- The intersection of a coinitial set and a coinitial lower set is coinitial. -/
theorem inter_of_isLowerSet_right (hs : IsCoinitial s) (ht : IsCoinitial t) (htL : IsLowerSet t) :
    IsCoinitial (s ∩ t) :=
  inter_comm t s ▸ ht.inter_of_isLowerSet_left htL hs

/-- A finite intersection of coinitial lower sets is coinitial. -/
theorem iInter_of_finite {ι : Type*} {u : Set ι} (hu : u.Finite) {D : ι → Set P}
    (hd : ∀ i ∈ u, IsCoinitial (D i)) (hl : ∀ i ∈ u, IsLowerSet (D i)) :
    IsCoinitial (⋂ i ∈ u, D i) := by
  induction u, hu using Set.Finite.induction_on with
  | empty =>
    simp only [mem_empty_iff_false, iInter_of_empty, iInter_univ]
    exact fun p ↦ ⟨p, mem_univ p, le_rfl⟩
  | @insert a s _ _ ih =>
    simp only [mem_insert_iff, forall_eq_or_imp] at hd hl
    simp only [biInter_insert]
    exact (hd.1).inter_of_isLowerSet_left hl.1 (ih hd.2 hl.2)

/-- A finite intersection of a family of coinitial lower sets is coinitial. -/
theorem sInter_of_finite {𝒟 : Set (Set P)} (h𝒟 : 𝒟.Finite)
    (hd : ∀ D ∈ 𝒟, IsCoinitial D) (hl : ∀ D ∈ 𝒟, IsLowerSet D) :
    IsCoinitial (⋂₀ 𝒟) := by
  rw [sInter_eq_biInter]
  exact iInter_of_finite h𝒟 hd hl

end Preorder

end IsCoinitial

namespace IsCoinitialFor

variable {P : Type*} [Preorder P] {p : P} {s t : Set P}

/-- Local density below `p` is preserved under intersecting a locally dense lower set with another
locally dense set. -/
theorem inter_of_isLowerSet_left_Iic (hs : IsCoinitialFor (Set.Iic p) s) (hsL : IsLowerSet s)
    (ht : IsCoinitialFor (Set.Iic p) t) : IsCoinitialFor (Set.Iic p) (s ∩ t) := by
  intro q hqp
  obtain ⟨r, hr, hrq⟩ := hs hqp
  obtain ⟨w, hw, hwr⟩ := ht (hrq.trans hqp)
  exact ⟨w, ⟨hsL hwr hr, hw⟩, hwr.trans hrq⟩

end IsCoinitialFor

namespace Order.PFilter

variable {P : Type*} [Preorder P]

/-- A filter meets a set `A` if and only if it meets the downward closure `lowerClosure A`. -/
theorem exists_mem_lowerClosure_iff (G : Order.PFilter P) (A : Set P) :
    (∃ p ∈ G, p ∈ (lowerClosure A : Set P)) ↔ ∃ q ∈ G, q ∈ A := by
  refine ⟨fun ⟨p, hpG, q, hqA, hpq⟩ ↦ ⟨q, G.mem_of_le hpq hpG, hqA⟩,
    fun ⟨q, hqG, hqA⟩ ↦ ⟨q, hqG, subset_lowerClosure hqA⟩⟩

/-- If a filter `G` meets a lower set `D`, it meets `D` below any condition `p ∈ G`. -/
theorem exists_mem_le_of_isLowerSet (G : Order.PFilter P) {D : Set P} (hD : IsLowerSet D)
    {p : P} (hp : p ∈ G) : (∃ q ∈ G, q ∈ D) ↔ ∃ r ∈ G, r ≤ p ∧ r ∈ D := by
  refine ⟨fun ⟨q, hqG, hqD⟩ ↦ ?_, fun ⟨r, hrG, _, hrD⟩ ↦ ⟨r, hrG, hrD⟩⟩
  obtain ⟨r, hrG, hrp, hrq⟩ := G.directed p hp q hqG
  exact ⟨r, hrG, hrp, hD hrq hqD⟩

end Order.PFilter

/-! ### Compatibility, predensity, genericity, and antichains -/

namespace TauCeti.Forcing

section Compatibility

variable {P : Type*}

/-- Two conditions `p` and `q` are **compatible** if they admit a common strengthening. -/
def Compatible [LE P] (p q : P) : Prop :=
  ∃ r, r ≤ p ∧ r ≤ q

/-- Unfolding lemma for `Compatible`. -/
theorem compatible_iff [LE P] {p q : P} : Compatible p q ↔ ∃ r, r ≤ p ∧ r ≤ q :=
  Iff.rfl

/-- Compatibility in terms of principal lower sets. -/
theorem compatible_iff_inter_Iic_nonempty [Preorder P] {p q : P} :
    Compatible p q ↔ (Set.Iic p ∩ Set.Iic q).Nonempty :=
  Iff.rfl

@[symm]
theorem Compatible.symm [LE P] {p q : P} (h : Compatible p q) : Compatible q p :=
  let ⟨r, hrp, hrq⟩ := h
  ⟨r, hrq, hrp⟩

theorem compatible_comm [LE P] {p q : P} : Compatible p q ↔ Compatible q p :=
  ⟨Compatible.symm, Compatible.symm⟩

instance [LE P] : Std.Symm (Compatible (P := P)) where
  symm _ _ := Compatible.symm

@[refl]
theorem Compatible.refl [Preorder P] (p : P) : Compatible p p :=
  ⟨p, le_rfl, le_rfl⟩

@[simp]
theorem compatible_self [Preorder P] (p : P) : Compatible p p :=
  Compatible.refl p

theorem compatible_of_le [Preorder P] {p q : P} (h : p ≤ q) : Compatible p q :=
  ⟨p, le_rfl, h⟩

theorem compatible_of_ge [Preorder P] {p q : P} (h : q ≤ p) : Compatible p q :=
  ⟨q, h, le_rfl⟩

theorem Compatible.mono [Preorder P] {p₁ p₂ q₁ q₂ : P} (h : Compatible p₁ q₁)
    (hp : p₁ ≤ p₂) (hq : q₁ ≤ q₂) : Compatible p₂ q₂ :=
  let ⟨r, hrp, hrq⟩ := h
  ⟨r, hrp.trans hp, hrq.trans hq⟩

theorem Compatible.mono_left [Preorder P] {p₁ p₂ q : P} (h : Compatible p₁ q)
    (hp : p₁ ≤ p₂) : Compatible p₂ q :=
  h.mono hp le_rfl

theorem Compatible.mono_right [Preorder P] {p q₁ q₂ : P} (h : Compatible p q₁)
    (hq : q₁ ≤ q₂) : Compatible p q₂ :=
  h.mono le_rfl hq

theorem Compatible.of_mem_filter [Preorder P] {G : Order.PFilter P} {p q : P}
    (hp : p ∈ G) (hq : q ∈ G) : Compatible p q :=
  let ⟨r, _, hrp, hrq⟩ := G.directed p hp q hq
  ⟨r, hrp, hrq⟩

end Compatibility

section Predensity

variable {P : Type*}

/-- A set `A` is **predense** if every condition is compatible with some member of `A`. -/
def IsPredense [LE P] (A : Set P) : Prop :=
  ∀ p, ∃ q ∈ A, Compatible p q

/-- Unfolding lemma for `IsPredense`. -/
theorem isPredense_iff [LE P] {A : Set P} :
    IsPredense A ↔ ∀ p, ∃ q ∈ A, Compatible p q :=
  Iff.rfl

/-- Local predensity on a set `s`: every condition in `s` is compatible with some member of `A`. -/
def IsPredenseFor [LE P] (s A : Set P) : Prop :=
  ∀ ⦃p⦄, p ∈ s → ∃ q ∈ A, Compatible p q

/-- Unfolding lemma for `IsPredenseFor`. -/
theorem isPredenseFor_iff [LE P] {s A : Set P} :
    IsPredenseFor s A ↔ ∀ ⦃p⦄, p ∈ s → ∃ q ∈ A, Compatible p q :=
  Iff.rfl

theorem isPredenseFor_univ_iff [LE P] {A : Set P} :
    IsPredenseFor Set.univ A ↔ IsPredense A :=
  ⟨fun h p ↦ h (mem_univ p), fun h p _ ↦ h p⟩

theorem IsPredense.isPredenseFor [LE P] {A : Set P} (hA : IsPredense A) (s : Set P) :
    IsPredenseFor s A :=
  fun p _ ↦ hA p

theorem IsPredense.mono [LE P] {A B : Set P} (hA : IsPredense A) (hAB : A ⊆ B) :
    IsPredense B := fun p ↦
  let ⟨q, hq, hpq⟩ := hA p
  ⟨q, hAB hq, hpq⟩

theorem IsPredense.nonempty [LE P] [Nonempty P] {A : Set P} (hA : IsPredense A) :
    A.Nonempty :=
  let p := Classical.arbitrary P
  let ⟨q, hq, _⟩ := hA p
  ⟨q, hq⟩

theorem isPredense_empty_iff [LE P] : IsPredense (∅ : Set P) ↔ IsEmpty P :=
  ⟨fun h ↦ ⟨fun p ↦ by simpa [IsPredense] using h p⟩, fun _ p ↦ isEmptyElim p⟩

theorem IsPredense.of_isCoinitial [Preorder P] {A : Set P} (h : IsCoinitial A) :
    IsPredense A := fun p ↦
  let ⟨q, hq, hqp⟩ := h p
  ⟨q, hq, compatible_of_ge hqp⟩

theorem IsPredense.isCoinitial_of_isLowerSet [LE P] {A : Set P} (hA : IsPredense A)
    (hL : IsLowerSet A) : IsCoinitial A := by
  intro p
  obtain ⟨q, hq, r, hrp, hrq⟩ := hA p
  exact ⟨r, hL hrq hq, hrp⟩

theorem isPredense_iff_isCoinitial_of_isLowerSet [Preorder P] {A : Set P} (hL : IsLowerSet A) :
    IsPredense A ↔ IsCoinitial A :=
  ⟨fun h ↦ h.isCoinitial_of_isLowerSet hL, IsPredense.of_isCoinitial⟩

/-- A set is predense if and only if its downward closure is dense. -/
theorem isPredense_iff_isCoinitial_lowerClosure [Preorder P] {A : Set P} :
    IsPredense A ↔ IsCoinitial (lowerClosure A : Set P) := by
  refine ⟨fun h p ↦ ?_, fun h p ↦ ?_⟩
  · obtain ⟨q, hq, r, hrp, hrq⟩ := h p
    exact ⟨r, ⟨q, hq, hrq⟩, hrp⟩
  · obtain ⟨r, ⟨q, hq, hrq⟩, hrp⟩ := h p
    exact ⟨q, hq, r, hrp, hrq⟩

/-- A set `A` is locally predense on `s` if and only if `lowerClosure A` is coinitial for `s`. -/
theorem isPredenseFor_iff_isCoinitialFor_lowerClosure [Preorder P] {s A : Set P} :
    IsPredenseFor s A ↔ IsCoinitialFor s (lowerClosure A : Set P) := by
  refine ⟨fun h p hp ↦ ?_, fun h p hp ↦ ?_⟩
  · obtain ⟨q, hq, r, hrp, hrq⟩ := h hp
    exact ⟨r, ⟨q, hq, hrq⟩, hrp⟩
  · obtain ⟨r, ⟨q, hq, hrq⟩, hrp⟩ := h hp
    exact ⟨q, hq, r, hrp, hrq⟩

end Predensity

section Genericity

variable {P : Type*} [Preorder P]

/-- A filter `G` is **generic for** a family of tests `𝒟` when `G` meets every member of `𝒟`. -/
def GenericFor (𝒟 : Set (Set P)) (G : Order.PFilter P) : Prop :=
  ∀ D ∈ 𝒟, ∃ p ∈ G, p ∈ D

/-- Unfolding lemma for `GenericFor`. -/
theorem genericFor_iff {𝒟 : Set (Set P)} {G : Order.PFilter P} :
    GenericFor 𝒟 G ↔ ∀ D ∈ 𝒟, ∃ p ∈ G, p ∈ D :=
  Iff.rfl

@[simp]
theorem genericFor_empty {G : Order.PFilter P} : GenericFor ∅ G :=
  fun _ h ↦ h.elim

theorem GenericFor.mono {𝒟₁ 𝒟₂ : Set (Set P)} {G : Order.PFilter P}
    (hG : GenericFor 𝒟₂ G) (h : 𝒟₁ ⊆ 𝒟₂) : GenericFor 𝒟₁ G :=
  fun D hD ↦ hG D (h hD)

/-- Transport of genericity under test refinements: if every test in `𝒟₁` contains a test in
`𝒟₂`, then any `𝒟₂`-generic filter is `𝒟₁`-generic. -/
theorem GenericFor.of_forall_exists_subset {𝒟₁ 𝒟₂ : Set (Set P)} {G : Order.PFilter P}
    (hG : GenericFor 𝒟₂ G) (h : ∀ D ∈ 𝒟₁, ∃ D' ∈ 𝒟₂, D' ⊆ D) : GenericFor 𝒟₁ G := by
  intro D hD
  obtain ⟨D', hD', hsub⟩ := h D hD
  obtain ⟨p, hpG, hpD'⟩ := hG D' hD'
  exact ⟨p, hpG, hsub hpD'⟩

/-- A filter is generic for a family of tests iff it is generic for their downward closures. -/
theorem genericFor_lowerClosure_iff {𝒟 : Set (Set P)} {G : Order.PFilter P} :
    GenericFor ((fun D : Set P ↦ (lowerClosure D : Set P)) '' 𝒟) G ↔ GenericFor 𝒟 G := by
  simp only [GenericFor, mem_image, forall_exists_index, and_imp, forall_apply_eq_imp_iff₂]
  exact forall₂_congr fun D _ ↦ G.exists_mem_lowerClosure_iff D

/-- A filter meeting a dense lower-set test meets it below any condition in the filter. -/
theorem GenericFor.exists_mem_le_of_isLowerSet {𝒟 : Set (Set P)} {G : Order.PFilter P}
    (hG : GenericFor 𝒟 G) {D : Set P} (hD : D ∈ 𝒟) (hL : IsLowerSet D) {p : P} (hp : p ∈ G) :
    ∃ r ∈ G, r ≤ p ∧ r ∈ D :=
  (G.exists_mem_le_of_isLowerSet hL hp).1 (hG D hD)

private noncomputable def genericCofinalFamily {ι : Type*} (D : ι → Set P)
    (hdense : ∀ i, IsCoinitial (D i)) (i : ι) : Order.Cofinal Pᵒᵈ where
  carrier := OrderDual.ofDual ⁻¹' D i
  isCofinal x := by
    obtain ⟨q, hq, hqx⟩ := hdense i (OrderDual.ofDual x)
    exact ⟨OrderDual.toDual q, hq, hqx⟩

/-- Countable Rasiowa–Sikorski construction for an indexed family of dense sets, built from
Mathlib's `Order.idealOfCofinals` on `Pᵒᵈ`. -/
noncomputable def genericFilterOfCountable {ι : Type*} [Countable ι]
    (D : ι → Set P) (hdense : ∀ i, IsCoinitial (D i)) (p : P) : Order.PFilter P :=
  letI := Encodable.ofCountable ι
  ⟨Order.idealOfCofinals (OrderDual.toDual p) (genericCofinalFamily D hdense)⟩

theorem mem_genericFilterOfCountable {ι : Type*} [Countable ι]
    (D : ι → Set P) (hdense : ∀ i, IsCoinitial (D i)) (p : P) :
    p ∈ genericFilterOfCountable D hdense p := by
  let := Encodable.ofCountable ι
  exact Order.mem_idealOfCofinals (OrderDual.toDual p) (genericCofinalFamily D hdense)

theorem exists_mem_genericFilterOfCountable {ι : Type*} [Countable ι]
    (D : ι → Set P) (hdense : ∀ i, IsCoinitial (D i)) (p : P) (i : ι) :
    ∃ q ∈ genericFilterOfCountable D hdense p, q ∈ D i := by
  let := Encodable.ofCountable ι
  obtain ⟨x, hxD, hx⟩ :=
    Order.cofinal_meets_idealOfCofinals (OrderDual.toDual p) (genericCofinalFamily D hdense) i
  exact ⟨OrderDual.ofDual x, hx, hxD⟩

theorem genericFor_range_genericFilterOfCountable {ι : Type*} [Countable ι]
    (D : ι → Set P) (hdense : ∀ i, IsCoinitial (D i)) (p : P) :
    GenericFor (Set.range D) (genericFilterOfCountable D hdense p) := by
  rintro _ ⟨i, rfl⟩
  exact exists_mem_genericFilterOfCountable D hdense p i

/-- The countable Rasiowa–Sikorski theorem for a countable set of dense tests through an
arbitrary condition `p`. -/
theorem exists_genericFor (𝒟 : Set (Set P)) (hcount : 𝒟.Countable)
    (hdense : ∀ D ∈ 𝒟, IsCoinitial D) (p : P) :
    ∃ G : Order.PFilter P, p ∈ G ∧ GenericFor 𝒟 G := by
  have : Countable 𝒟 := hcount.to_subtype
  refine ⟨genericFilterOfCountable (Subtype.val : 𝒟 → Set P) (fun D ↦ hdense D.val D.property) p,
    mem_genericFilterOfCountable _ _ p, fun D hD ↦ ?_⟩
  exact exists_mem_genericFilterOfCountable (Subtype.val : 𝒟 → Set P)
    (fun D ↦ hdense D.val D.property) p ⟨D, hD⟩

end Genericity

section Antichains

variable {P : Type*} [Preorder P]

/-- A `Compatible`-antichain is a maximal `Compatible`-antichain if and only if it is a
predense `Compatible`-antichain. -/
theorem maximalAntichain_iff (A : Set P) :
    IsMaxAntichain Compatible A ↔ IsAntichain Compatible A ∧ IsPredense A := by
  refine ⟨fun ⟨hA, hmax⟩ ↦ ⟨hA, fun p ↦ ?_⟩, fun ⟨hA, hpred⟩ ↦ ⟨hA, fun B hB hAB ↦ ?_⟩⟩
  · by_cases hp : p ∈ A
    · exact ⟨p, hp, Compatible.refl p⟩
    · by_contra! hincomp
      have hins : IsAntichain Compatible (insert p A) :=
        hA.insert_of_symm fun q hq _ ↦ hincomp q hq
      have hEq : A = insert p A := hmax hins (subset_insert p A)
      exact hp (hEq ▸ mem_insert p A)
  · refine Subset.antisymm hAB fun p hpB ↦ ?_
    obtain ⟨q, hqA, hpq⟩ := hpred p
    obtain rfl : p = q := hB.eq hpB (hAB hqA) hpq
    exact hqA

/-- Any `Compatible`-antichain contained in `D` extends to a maximal `Compatible`-antichain
contained in `D`. -/
theorem exists_maximal_isAntichain_subset_of_subset {D A₀ : Set P} (hA₀sub : A₀ ⊆ D)
    (hA₀ : IsAntichain Compatible A₀) :
    ∃ A, A₀ ⊆ A ∧ A ⊆ D ∧ IsAntichain Compatible A ∧
      ∀ ⦃B⦄, B ⊆ D → IsAntichain Compatible B → A ⊆ B → A = B := by
  let S : Set (Set P) := {A | A₀ ⊆ A ∧ A ⊆ D ∧ IsAntichain Compatible A}
  have hzorn : ∀ c ⊆ S, IsChain (· ⊆ ·) c → c.Nonempty → ∃ ub ∈ S, ∀ s ∈ c, s ⊆ ub := by
    intro c hcS hc ⟨s₀, hs₀⟩
    refine ⟨⋃₀ c, ⟨fun x hx ↦ mem_sUnion_of_mem ((hcS hs₀).1 hx) hs₀,
      sUnion_subset fun s hs ↦ (hcS hs).2.1, ?_⟩, fun s hs ↦ subset_sUnion_of_mem hs⟩
    rintro x ⟨s₁, hs₁, hxs₁⟩ y ⟨s₂, hs₂, hys₂⟩ hne
    rcases hc.total hs₁ hs₂ with h₁₂ | h₂₁
    · exact (hcS hs₂).2.2 (h₁₂ hxs₁) hys₂ hne
    · exact (hcS hs₁).2.2 hxs₁ (h₂₁ hys₂) hne
  obtain ⟨A, hA₀A, hAmax⟩ := zorn_subset_nonempty S hzorn A₀ ⟨Subset.rfl, hA₀sub, hA₀⟩
  exact ⟨A, hA₀A, hAmax.prop.2.1, hAmax.prop.2.2,
    fun B hBD hB hAB ↦ hAmax.eq_of_subset ⟨hA₀A.trans hAB, hBD, hB⟩ hAB⟩

/-- Every `Compatible`-antichain extends to a maximal `Compatible`-antichain. -/
theorem exists_isMaxAntichain_superset {A₀ : Set P} (hA₀ : IsAntichain Compatible A₀) :
    ∃ A, A₀ ⊆ A ∧ IsMaxAntichain Compatible A := by
  obtain ⟨A, hA₀A, _, hA, hmax⟩ := exists_maximal_isAntichain_subset_of_subset (subset_univ A₀) hA₀
  exact ⟨A, hA₀A, hA, fun B hB hAB ↦ hmax (subset_univ B) hB hAB⟩

/-- Every dense set `D` contains a maximal `Compatible`-antichain. -/
theorem exists_isMaxAntichain_subset {D : Set P} (hD : IsCoinitial D) :
    ∃ A ⊆ D, IsMaxAntichain Compatible A := by
  obtain ⟨A, _, hAD, hA, hmax⟩ :=
    exists_maximal_isAntichain_subset_of_subset (empty_subset D) IsAntichain.empty
  refine ⟨A, hAD, (maximalAntichain_iff A).2 ⟨hA, fun p ↦ ?_⟩⟩
  obtain ⟨d, hdD, hdp⟩ := hD p
  by_contra! hincomp
  have hins : IsAntichain Compatible (insert d A) :=
    hA.insert_of_symm fun q hq _ ⟨r, hrd, hrq⟩ ↦ hincomp q hq ⟨r, hrd.trans hdp, hrq⟩
  have hEq : A = insert d A := hmax (insert_subset hdD hAD) hins (subset_insert d A)
  have hdA : d ∈ A := hEq ▸ mem_insert d A
  exact hincomp d hdA (compatible_of_ge hdp)

/-- General refinement criterion for `GenericFor`: if every test in `𝒟` contains a member of `𝒜`
and every member of `𝒜` has its downward closure refined by a test in `𝒟`, then a filter is
`𝒟`-generic if and only if it is `𝒜`-generic. -/
theorem genericFor_iff_of_refinement {𝒟 𝒜 : Set (Set P)} {G : Order.PFilter P}
    (href : ∀ D ∈ 𝒟, ∃ A ∈ 𝒜, A ⊆ D)
    (hdown : ∀ A ∈ 𝒜, ∃ D ∈ 𝒟, D ⊆ (lowerClosure A : Set P)) :
    GenericFor 𝒟 G ↔ GenericFor 𝒜 G := by
  refine ⟨fun hG A hA ↦ ?_, fun hG ↦ hG.of_forall_exists_subset href⟩
  obtain ⟨D, hD, hsub⟩ := hdown A hA
  obtain ⟨p, hpG, hpD⟩ := hG D hD
  exact (G.exists_mem_lowerClosure_iff A).1 ⟨p, hpG, hsub hpD⟩

/-- A filter is generic for all dense sets if and only if it is generic for all maximal
`Compatible`-antichains. -/
theorem genericFor_isCoinitial_iff_isMaxAntichain {G : Order.PFilter P} :
    GenericFor {D : Set P | IsCoinitial D} G ↔
      GenericFor {A : Set P | IsMaxAntichain Compatible A} G :=
  genericFor_iff_of_refinement
    (fun _ hD ↦ let ⟨A, hAD, hA⟩ := exists_isMaxAntichain_subset hD; ⟨A, hA, hAD⟩)
    (fun A hA ↦ ⟨(lowerClosure A : Set P),
      isPredense_iff_isCoinitial_lowerClosure.1 ((maximalAntichain_iff A).1 hA).2, Subset.rfl⟩)

/-- A filter is generic for all dense open sets if and only if it is generic for all maximal
`Compatible`-antichains. -/
theorem genericFor_denseOpen_iff_isMaxAntichain {G : Order.PFilter P} :
    GenericFor {D : Set P | IsCoinitial D ∧ IsLowerSet D} G ↔
      GenericFor {A : Set P | IsMaxAntichain Compatible A} G :=
  genericFor_iff_of_refinement
    (fun _ hD ↦ let ⟨A, hAD, hA⟩ := exists_isMaxAntichain_subset hD.1; ⟨A, hA, hAD⟩)
    (fun A hA ↦ ⟨(lowerClosure A : Set P),
      ⟨isPredense_iff_isCoinitial_lowerClosure.1 ((maximalAntichain_iff A).1 hA).2,
        (lowerClosure A).lower⟩,
      Subset.rfl⟩)

end Antichains

end TauCeti.Forcing
