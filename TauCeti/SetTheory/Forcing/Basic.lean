/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Data.Set.Countable
public import Mathlib.Order.Antichain
public import TauCeti.Order.Cofinal
public import TauCeti.Order.PFilter

import Mathlib.Logic.Encodable.Basic
import Mathlib.Order.Zorn

/-!
# Conditions, density, genericity, and antichains in forcing preorders

This file develops the order-theoretic foundation for set forcing on a preorder `P` under the
convention that smaller conditions are stronger (`q ≤ p` means `q` extends `p`). No greatest
(weakest) condition is assumed.

* **Density and dense-open sets.** Density is Mathlib's `IsCoinitial`, local density below `p` is
  `IsCoinitialFor (Set.Iic p) D`, and dense-open sets are `IsCoinitial D ∧ IsLowerSet D`.
  Finite intersections of dense-open sets remain dense (coinitial)
  (`IsCoinitial.inter_of_isLowerSet_left`, `Set.Finite.isCoinitial_biInter` in
  `TauCeti/Order/Cofinal.lean`).
* **Compatibility and predensity.** Two conditions `p, q : P` are compatible
  (`TauCeti.Forcing.Compatible p q`) when they have a common strengthening `r ≤ p` and `r ≤ q`.
  A set `A` is predense (`TauCeti.Forcing.IsPredense A`) when every condition is compatible with
  some member of `A`, equivalently when its downward closure `(lowerClosure A : Set P)` is dense
  (`TauCeti.Forcing.isPredense_iff_isCoinitial_lowerClosure`).
* **Filters and genericity.** A forcing filter is `Order.PFilter P`. Genericity relative to a
  family of tests `𝒟 : Set (Set P)` (`TauCeti.Forcing.GenericFor 𝒟 G`) enjoys monotonicity,
  transport under refinements and filter `map`/`comap`, and the countable Rasiowa–Sikorski
  existence theorem through any condition (`TauCeti.Forcing.genericFilterOfCountable`,
  `TauCeti.Forcing.exists_genericFor`), derived from Mathlib's `Order.idealOfCofinals` in `Pᵒᵈ`
  via `IsCoinitial.toCofinal`.
* **Incompatibility antichains.** A maximal `Compatible`-antichain is a predense
  `Compatible`-antichain (`TauCeti.Forcing.isMaxAntichain_compatible_iff`). Every dense set
  contains a maximal `Compatible`-antichain (`TauCeti.Forcing.exists_isMaxAntichain_subset`),
  yielding the equivalence between dense-test (and dense-open-test) genericity and
  maximal-antichain genericity (`TauCeti.Forcing.genericFor_isCoinitial_iff_isMaxAntichain`,
  `TauCeti.Forcing.genericFor_isCoinitial_isLowerSet_iff_isMaxAntichain`) via the general
  refinement criterion `TauCeti.Forcing.genericFor_iff_of_refinement`.

## References

* K. Kunen, *Set Theory: An Introduction to Independence Proofs*, 1980, Chapter VII: poset
  forcing, dense sets, antichains, and generic filters.
* Poset-first compatibility, predensity, and family-relative genericity interface inspired by
  C. Freer's `cameronfreer/forcing` (Apache-2.0).
-/

public section

open Set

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

@[simp, refl]
theorem Compatible.refl [Preorder P] (p : P) : Compatible p p :=
  ⟨p, le_rfl, le_rfl⟩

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

/-- A set `A` is locally predense on `s` if and only if `lowerClosure A` is coinitial for `s`. -/
theorem isPredenseFor_iff_isCoinitialFor_lowerClosure [Preorder P] {s A : Set P} :
    IsPredenseFor s A ↔ IsCoinitialFor s (lowerClosure A : Set P) := by
  refine ⟨fun h p hp ↦ ?_, fun h p hp ↦ ?_⟩
  · obtain ⟨q, hq, r, hrp, hrq⟩ := h hp
    exact ⟨r, ⟨q, hq, hrq⟩, hrp⟩
  · obtain ⟨r, ⟨q, hq, hrq⟩, hrp⟩ := h hp
    exact ⟨q, hq, r, hrp, hrq⟩

/-- A set is predense if and only if its downward closure is dense. -/
theorem isPredense_iff_isCoinitial_lowerClosure [Preorder P] {A : Set P} :
    IsPredense A ↔ IsCoinitial (lowerClosure A : Set P) :=
  isPredenseFor_univ_iff.symm.trans <|
    isPredenseFor_iff_isCoinitialFor_lowerClosure.trans isCoinitialFor_univ_iff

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
  (G.exists_mem_iff_exists_le_mem_of_isLowerSet hL hp).1 (hG D hD)

/-- General transport of `GenericFor` along `Order.PFilter.map`: a pushed-forward filter
`G.map f` is `𝒟`-generic iff `G` meets the preimage under `f` of the downward closure of every
test in `𝒟`. -/
theorem genericFor_map_iff {Q : Type*} [Preorder Q] (f : P →o Q)
    (𝒟 : Set (Set Q)) (G : Order.PFilter P) :
    GenericFor 𝒟 (G.map f) ↔
      GenericFor ((fun D : Set Q ↦ f ⁻¹' (lowerClosure D : Set Q)) '' 𝒟) G := by
  simp only [genericFor_iff, mem_image, forall_exists_index, and_imp, forall_apply_eq_imp_iff₂]
  refine forall₂_congr fun D _ ↦ ⟨fun ⟨q, hq, hqD⟩ ↦ ?_, fun ⟨p, hpG, q, hqD, hpq⟩ ↦ ?_⟩
  · obtain ⟨p, hpG, hpq⟩ := (Order.PFilter.mem_map_iff f G q).1 hq
    exact ⟨p, hpG, q, hqD, hpq⟩
  · exact ⟨q, (Order.PFilter.mem_map_iff f G q).2 ⟨p, hpG, hpq⟩, hqD⟩

/-- Whenever `(G : Set P) = f ⁻¹' (H : Set Q)`, `H` is generic for `Set.image f '' 𝒟` iff `G` is
generic for `𝒟`. -/
theorem genericFor_image_iff_of_coe_eq_preimage {Q : Type*} [Preorder Q]
    {f : P → Q} {𝒟 : Set (Set P)} {G : Order.PFilter P} {H : Order.PFilter Q}
    (h : (G : Set P) = f ⁻¹' (H : Set Q)) :
    GenericFor (Set.image f '' 𝒟) H ↔ GenericFor 𝒟 G := by
  simp only [genericFor_iff, mem_image, forall_exists_index, and_imp, forall_apply_eq_imp_iff₂]
  refine forall₂_congr fun D _ ↦
    ⟨?_, fun ⟨p, hpG, hpD⟩ ↦ ⟨f p, (Set.ext_iff.1 h p).1 hpG, p, hpD, rfl⟩⟩
  rintro ⟨_, hqH, p, hpD, rfl⟩
  exact ⟨p, (Set.ext_iff.1 h p).2 hqH, hpD⟩

/-- Transport of `GenericFor` along `Order.PFilter.comap`: a pulled-back filter `H.comap f` is
`𝒟`-generic iff `H` is generic for `Set.image f '' 𝒟`. -/
theorem genericFor_comap_iff {Q : Type*} [Preorder Q] (f : P →o Q)
    (𝒟 : Set (Set P)) (H : Order.PFilter Q) (hne : ∃ p, f p ∈ H)
    (hdir : H.PreimageDirected f) :
    GenericFor 𝒟 (H.comap f hne hdir) ↔ GenericFor (Set.image f '' 𝒟) H :=
  (genericFor_image_iff_of_coe_eq_preimage (H.coe_comap f hne hdir)).symm

/-- Countable Rasiowa–Sikorski construction for an indexed family of dense sets, built from
Mathlib's `Order.idealOfCofinals` on `Pᵒᵈ`. -/
noncomputable def genericFilterOfCountable {ι : Type*} [Countable ι]
    (D : ι → Set P) (hdense : ∀ i, IsCoinitial (D i)) (p : P) : Order.PFilter P :=
  letI := Encodable.ofCountable ι
  ⟨Order.idealOfCofinals (OrderDual.toDual p) fun i ↦ (hdense i).toCofinal⟩

/-- The countable Rasiowa–Sikorski filter contains the starting condition `p`. -/
theorem mem_genericFilterOfCountable {ι : Type*} [Countable ι]
    (D : ι → Set P) (hdense : ∀ i, IsCoinitial (D i)) (p : P) :
    p ∈ genericFilterOfCountable D hdense p := by
  let := Encodable.ofCountable ι
  rw [genericFilterOfCountable, Order.PFilter.mem_mk]
  exact Order.mem_idealOfCofinals (OrderDual.toDual p) fun i ↦ (hdense i).toCofinal

/-- The countable Rasiowa–Sikorski filter meets every dense set `D i` in the family. -/
theorem exists_mem_genericFilterOfCountable {ι : Type*} [Countable ι]
    (D : ι → Set P) (hdense : ∀ i, IsCoinitial (D i)) (p : P) (i : ι) :
    ∃ q ∈ genericFilterOfCountable D hdense p, q ∈ D i := by
  let := Encodable.ofCountable ι
  obtain ⟨x, hxD, hx⟩ :=
    Order.cofinal_meets_idealOfCofinals (OrderDual.toDual p) (fun j ↦ (hdense j).toCofinal) i
  refine ⟨OrderDual.ofDual x, ?_, (IsCoinitial.mem_toCofinal_iff _ _).1 hxD⟩
  rw [genericFilterOfCountable, Order.PFilter.mem_mk]
  exact hx

/-- The countable Rasiowa–Sikorski filter is generic for `Set.range D`. -/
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

variable {P : Type*}

private theorem mem_of_forall_not_compatible_of_maximal [LE P] {D A : Set P} {d : P}
    (hAD : A ⊆ D) (hA : IsAntichain Compatible A)
    (hmax : ∀ ⦃B⦄, B ⊆ D → IsAntichain Compatible B → A ⊆ B → A = B)
    (hdD : d ∈ D) (hincomp : ∀ q ∈ A, ¬ Compatible d q) : d ∈ A := by
  have hins : IsAntichain Compatible (insert d A) :=
    hA.insert_of_symm fun q hq _ ↦ hincomp q hq
  exact hmax (insert_subset hdD hAD) hins (subset_insert d A) ▸ mem_insert d A

/-- Any `Compatible`-antichain contained in `D` extends to a `Compatible`-antichain contained in
`D` that is maximal among `Compatible`-antichains contained in `D`. -/
theorem exists_maximal_isAntichain_subset_of_subset [LE P] {D A₀ : Set P} (hA₀sub : A₀ ⊆ D)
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
theorem exists_isMaxAntichain_superset [LE P] {A₀ : Set P} (hA₀ : IsAntichain Compatible A₀) :
    ∃ A, A₀ ⊆ A ∧ IsMaxAntichain Compatible A := by
  obtain ⟨A, hA₀A, _, hA, hmax⟩ := exists_maximal_isAntichain_subset_of_subset (subset_univ A₀) hA₀
  exact ⟨A, hA₀A, hA, fun B hB hAB ↦ hmax (subset_univ B) hB hAB⟩

variable [Preorder P]

/-- A `Compatible`-antichain is a maximal `Compatible`-antichain if and only if it is a
predense `Compatible`-antichain. -/
theorem isMaxAntichain_compatible_iff (A : Set P) :
    IsMaxAntichain Compatible A ↔ IsAntichain Compatible A ∧ IsPredense A := by
  refine ⟨fun ⟨hA, hmax⟩ ↦ ⟨hA, fun p ↦ ?_⟩, fun ⟨hA, hpred⟩ ↦ ⟨hA, fun B hB hAB ↦ ?_⟩⟩
  · by_cases hp : p ∈ A
    · exact ⟨p, hp, Compatible.refl p⟩
    · by_contra! hincomp
      exact hp (mem_of_forall_not_compatible_of_maximal (subset_univ A) hA
        (fun _ _ hB hAB ↦ hmax hB hAB) (mem_univ p) hincomp)
  · refine Subset.antisymm hAB fun p hpB ↦ ?_
    obtain ⟨q, hqA, hpq⟩ := hpred p
    obtain rfl : p = q := hB.eq hpB (hAB hqA) hpq
    exact hqA

/-- Every dense set `D` contains a maximal `Compatible`-antichain. -/
theorem exists_isMaxAntichain_subset {D : Set P} (hD : IsCoinitial D) :
    ∃ A ⊆ D, IsMaxAntichain Compatible A := by
  obtain ⟨A, _, hAD, hA, hmax⟩ :=
    exists_maximal_isAntichain_subset_of_subset (empty_subset D) IsAntichain.empty
  refine ⟨A, hAD, (isMaxAntichain_compatible_iff A).2 ⟨hA, fun p ↦ ?_⟩⟩
  obtain ⟨d, hdD, hdp⟩ := hD p
  by_contra! hincomp
  have hdA : d ∈ A := mem_of_forall_not_compatible_of_maximal hAD hA hmax hdD
    fun q hq hcomp ↦ hincomp q hq (hcomp.mono_left hdp)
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
      isPredense_iff_isCoinitial_lowerClosure.1 ((isMaxAntichain_compatible_iff A).1 hA).2,
      Subset.rfl⟩)

/-- A filter is generic for all dense lower sets if and only if it is generic for all maximal
`Compatible`-antichains. -/
theorem genericFor_isCoinitial_isLowerSet_iff_isMaxAntichain {G : Order.PFilter P} :
    GenericFor {D : Set P | IsCoinitial D ∧ IsLowerSet D} G ↔
      GenericFor {A : Set P | IsMaxAntichain Compatible A} G :=
  genericFor_iff_of_refinement
    (fun _ hD ↦ let ⟨A, hAD, hA⟩ := exists_isMaxAntichain_subset hD.1; ⟨A, hA, hAD⟩)
    (fun A hA ↦ ⟨(lowerClosure A : Set P),
      ⟨isPredense_iff_isCoinitial_lowerClosure.1 ((isMaxAntichain_compatible_iff A).1 hA).2,
        (lowerClosure A).lower⟩,
      Subset.rfl⟩)

end Antichains

end TauCeti.Forcing
