/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Order.Antisymmetrization
public import Mathlib.Order.Hom.WithTopBot
public import Mathlib.Order.WithBot
public import TauCeti.SetTheory.Forcing.Basic

/-!
# Dense embeddings, separative quotients, restrictions, and atomlessness

This file develops equivalences and standard constructions on forcing preorders:

* **Dense order embeddings.** A `TauCeti.Forcing.DenseOrderEmbedding P Q` is an order embedding
  `P ↪o Q` with coinitial range. It preserves and reflects compatibility and `SepLE`, transports
  filters forward by upward closure (`DenseOrderEmbedding.mapFilter`, respecting `id` and `comp`),
  pulls dense tests back (`DenseOrderEmbedding.preimageLowerClosure`), and pulls filters back under
  the local range condition `DenseOrderEmbedding.InterRangeCoinitialInFilter`
  (`DenseOrderEmbedding.comapFilter`). Meeting the range once is insufficient in general;
  `DenseOrderEmbedding.InterRangeCoinitialInFilter` follows from being generic for the dense
  decision tests `DenseOrderEmbedding.rangeTests` (with `withTopCoeDenseOrderEmbedding` as a special
  case where containing any non-top condition suffices).
* **Separative preorder and antisymmetric quotient.** The separative preorder
  `TauCeti.Forcing.SepLE p q` holds when every strengthening of `p` is compatible with `q`,
  equivalently when every condition compatible with `p` is compatible with `q`
  (`TauCeti.Forcing.sepLE_iff_forall_compatible`). Its antisymmetric quotient
  `TauCeti.Forcing.SepQuot P` is a separative partial order preserving and reflecting
  compatibility, and admits a filter correspondence (`Order.PFilter.mapToSepQuot`,
  `Order.PFilter.comapToSepQuot`) with `P` (unconditional when `P` is separative, via
  `Order.PFilter.preimageDirected_toSepQuotOrderHom_of_isSeparative`, and in general mediated by
  the explicit dense separation tests `TauCeti.Forcing.sepTests` and pair-witness tests
  `TauCeti.Forcing.sepQuotPairTests`).
* **Restrictions, weakest condition, order isomorphisms, and atomlessness.** Compatibility,
  `SepLE`, local coinitiality below `p₀` (via
  `IsLowerSet.isCoinitial_preimage_val_iff_isCoinitialFor` in `TauCeti/Order/Cofinal.lean`,
  together with lifting local tests to global `TauCeti.Forcing.decisionTest`s), and filters
  (`Order.PFilter.restrictIic`, `Order.PFilter.extendIic` in `TauCeti/Order/PFilter.lean`) transfer
  between `P`, principal lower intervals `Set.Iic p₀` (restricting `G` to `Set.Iic p₀` requires
  `p₀ ∈ G`), the addition of a weakest condition `WithTop P` (pulling a filter back from
  `WithTop P` along `withTopCoeDenseOrderEmbedding` requires it to contain a condition from `P`),
  and order-isomorphic preorders. Atomlessness (`TauCeti.Forcing.IsAtomless`) means every
  condition has two incompatible strengthenings; it forces the complement of every filter to be
  dense and lower (`IsAtomless.isCoinitial_compl_and_isLowerSet`), is invariant under dense order
  embeddings, order isomorphisms, separative quotients, and adding a weakest condition (on
  nonempty preorders), and holds globally iff it holds for every principal restriction `Set.Iic p₀`
  (`isAtomless_iff_forall_Iic`).

## References

* K. Kunen, *Set Theory: An Introduction to Independence Proofs*, 1980, Chapter VII: separative
  quotients, dense embeddings, and atomlessness.
* Dense embedding and separative quotient interface inspired in part by C. Freer's
  `cameronfreer/forcing` (Apache-2.0).
-/

public section

open Set

universe u v w

namespace TauCeti.Forcing

/-- The decision test for `S` below `q`: conditions strengthening `q` that lie in `S`, together
with conditions incompatible with `q`. -/
def decisionTest {P : Type u} [LE P] (S : Set P) (q : P) : Set P :=
  {r : P | (r ∈ S ∧ r ≤ q) ∨ ¬ Compatible r q}

/-- Membership in `decisionTest S q`. -/
@[simp] theorem mem_decisionTest_iff {P : Type u} [LE P] (S : Set P) (q r : P) :
    r ∈ decisionTest S q ↔ (r ∈ S ∧ r ≤ q) ∨ ¬ Compatible r q := Iff.rfl

/-- If `S` is locally coinitial below `q`, then `decisionTest S q` is globally coinitial. -/
theorem isCoinitial_decisionTest {P : Type u} [Preorder P] {S : Set P} {q : P}
    (hS : IsCoinitialFor (Set.Iic q) S) : IsCoinitial (decisionTest S q) := by
  intro x
  by_cases hcomp : Compatible x q
  · obtain ⟨y, hyx, hyq⟩ := compatible_iff.1 hcomp
    obtain ⟨r, hrS, hry⟩ := hS hyq
    exact ⟨r, Or.inl ⟨hrS, hry.trans hyq⟩, hry.trans hyx⟩
  · exact ⟨x, Or.inr hcomp, le_rfl⟩

/-- If a filter `G` meets `decisionTest S q` and every member of `G` is compatible with `q`, then
`G` meets `S` below `q`. -/
theorem exists_mem_le_of_decisionTest {P : Type u} [Preorder P] {G : Order.PFilter P}
    {S : Set P} {q : P} (hmem : ∃ r ∈ G, r ∈ decisionTest S q)
    (hcomp : ∀ r ∈ G, Compatible r q) : ∃ r ∈ G, r ∈ S ∧ r ≤ q := by
  obtain ⟨r, hrG, ⟨hrS, hrq⟩ | hincomp⟩ := hmem
  · exact ⟨r, hrG, hrS, hrq⟩
  · exact absurd (hcomp r hrG) hincomp

/-- When `p₀ ∈ G`, `G` meets `decisionTest S p₀` if and only if `G` meets `S` below `p₀`. -/
theorem exists_mem_decisionTest_iff_of_mem {P : Type u} [Preorder P] {G : Order.PFilter P}
    {S : Set P} {p₀ : P} (hp₀ : p₀ ∈ G) :
    (∃ r ∈ G, r ∈ decisionTest S p₀) ↔ ∃ r ∈ G, r ∈ S ∧ r ≤ p₀ :=
  ⟨fun hmem ↦ exists_mem_le_of_decisionTest hmem fun _ hrG ↦ Compatible.of_mem_filter hrG hp₀,
    fun ⟨r, hrG, hrS, hrp₀⟩ ↦ ⟨r, hrG, Or.inl ⟨hrS, hrp₀⟩⟩⟩

section DenseOrderEmbedding

variable {P : Type u} {Q : Type v} [Preorder P] [Preorder Q]

/-- An order embedding between forcing preorders with coinitial (dense) range. -/
structure DenseOrderEmbedding (P : Type u) (Q : Type v) [Preorder P] [Preorder Q] where
  /-- The underlying order embedding. -/
  embedding : P ↪o Q
  /-- Every condition in `Q` has a strengthening in the range of `embedding`. -/
  dense_range : IsCoinitial (Set.range embedding)

namespace DenseOrderEmbedding

section

variable (e : DenseOrderEmbedding P Q)

@[ext] theorem ext {e₁ e₂ : DenseOrderEmbedding P Q} (h : ∀ p, e₁.embedding p = e₂.embedding p) :
    e₁ = e₂ := by
  cases e₁; cases e₂; congr 1; exact RelEmbedding.ext h

/-- The identity dense order embedding on a preorder. -/
def id (P : Type u) [Preorder P] : DenseOrderEmbedding P P where
  embedding := RelEmbedding.refl (· ≤ ·)
  dense_range q := ⟨q, ⟨q, rfl⟩, le_rfl⟩

@[simp]
theorem id_embedding : (DenseOrderEmbedding.id P).embedding = RelEmbedding.refl (· ≤ ·) := by rfl

theorem id_embedding_apply (p : P) : (DenseOrderEmbedding.id P).embedding p = p := by rfl

/-- Composition of dense order embeddings. -/
def comp {R : Type w} [Preorder R] (f : DenseOrderEmbedding Q R)
    (e : DenseOrderEmbedding P Q) : DenseOrderEmbedding P R where
  embedding := e.embedding.trans f.embedding
  dense_range r :=
    let ⟨_, ⟨q, rfl⟩, hqr⟩ := f.dense_range r
    let ⟨_, ⟨p, rfl⟩, hpq⟩ := e.dense_range q
    ⟨f.embedding (e.embedding p), ⟨p, rfl⟩, (f.embedding.monotone hpq).trans hqr⟩

@[simp] theorem comp_embedding {R : Type w} [Preorder R] (f : DenseOrderEmbedding Q R)
    (e : DenseOrderEmbedding P Q) :
    (f.comp e).embedding = e.embedding.trans f.embedding := by rfl

theorem comp_embedding_apply {R : Type w} [Preorder R] (f : DenseOrderEmbedding Q R)
    (e : DenseOrderEmbedding P Q) (p : P) :
    (f.comp e).embedding p = f.embedding (e.embedding p) := by rfl

@[simp] theorem comp_id (e : DenseOrderEmbedding P Q) : e.comp (DenseOrderEmbedding.id P) = e :=
  ext fun _ ↦ rfl

@[simp] theorem id_comp (e : DenseOrderEmbedding P Q) : (DenseOrderEmbedding.id Q).comp e = e :=
  ext fun _ ↦ rfl

/-- A dense order embedding preserves and reflects compatibility. -/
@[simp] theorem compatible_embedding_iff (p q : P) :
    Compatible (e.embedding p) (e.embedding q) ↔ Compatible p q := by
  rw [compatible_iff, compatible_iff]
  refine ⟨fun ⟨s, hsp, hsq⟩ ↦ ?_, fun ⟨r, hrp, hrq⟩ ↦ ?_⟩
  · obtain ⟨_, ⟨r, rfl⟩, hrs⟩ := e.dense_range s
    exact ⟨r, e.embedding.map_rel_iff.1 (hrs.trans hsp),
      e.embedding.map_rel_iff.1 (hrs.trans hsq)⟩
  · exact ⟨e.embedding r, e.embedding.monotone hrp, e.embedding.monotone hrq⟩

/-- Forward filter transport along a dense order embedding, defined as the upward closure of the
image. -/
def mapFilter (G : Order.PFilter P) : Order.PFilter Q := G.map e.embedding.toOrderHom

/-- The underlying set of `e.mapFilter G` is the upward closure of `e.embedding '' G`. -/
theorem coe_mapFilter (G : Order.PFilter P) :
    (e.mapFilter G : Set Q) = upperClosure (e.embedding '' (G : Set P)) :=
  Order.PFilter.coe_map e.embedding.toOrderHom G

@[simp] theorem mem_mapFilter_iff (G : Order.PFilter P) (q : Q) :
    q ∈ e.mapFilter G ↔ ∃ p ∈ G, e.embedding p ≤ q := Order.PFilter.mem_map_iff _ _ _

@[simp 1100] theorem embedding_mem_mapFilter_iff (G : Order.PFilter P) (p : P) :
    e.embedding p ∈ e.mapFilter G ↔ p ∈ G := Order.PFilter.apply_mem_map_iff _ _ _

/-- Pull a test set in `Q` back to `P` after closing it under strengthening. -/
def preimageLowerClosure (D : Set Q) : Set P := e.embedding ⁻¹' (lowerClosure D : Set Q)

@[simp] theorem mem_preimageLowerClosure_iff (D : Set Q) (p : P) :
    p ∈ e.preimageLowerClosure D ↔ ∃ q ∈ D, e.embedding p ≤ q := by
  rw [preimageLowerClosure, mem_preimage, SetLike.mem_coe, mem_lowerClosure]

theorem isLowerSet_preimageLowerClosure (D : Set Q) : IsLowerSet (e.preimageLowerClosure D) :=
  (lowerClosure D).lower.preimage e.embedding.monotone

/-- **Transport of dense tests:** the pullback of a dense test along a dense order embedding is
dense. -/
theorem isCoinitial_preimageLowerClosure {D : Set Q} (hD : IsCoinitial D) :
    IsCoinitial (e.preimageLowerClosure D) := by
  intro p
  obtain ⟨q, hqD, hqp⟩ := hD (e.embedding p)
  obtain ⟨_, ⟨r, rfl⟩, hrq⟩ := e.dense_range q
  exact ⟨r, (e.mem_preimageLowerClosure_iff D r).2 ⟨q, hqD, hrq⟩,
    e.embedding.map_rel_iff.1 (hrq.trans hqp)⟩

/-- Forward filter transport along `e` preserves and reflects genericity relative to
`preimageLowerClosure`. -/
theorem genericFor_mapFilter_iff (𝒟 : Set (Set Q)) (G : Order.PFilter P) :
    GenericFor 𝒟 (e.mapFilter G) ↔ GenericFor (e.preimageLowerClosure '' 𝒟) G :=
  genericFor_map_iff e.embedding.toOrderHom 𝒟 G

/-- The range decision test at `q : Q`: conditions strengthening `q` from the range of
`e.embedding`, or incompatible with `q`. -/
def rangeTest (q : Q) : Set Q := decisionTest (Set.range e.embedding) q

@[simp] theorem mem_rangeTest_iff (q r : Q) :
    r ∈ e.rangeTest q ↔ (∃ p, e.embedding p = r ∧ r ≤ q) ∨ ¬ Compatible r q := by
  simp [rangeTest, mem_decisionTest_iff]

/-- The family of all range decision tests for `e`. -/
def rangeTests : Set (Set Q) := Set.range e.rangeTest

/-- Membership characterization for `e.rangeTests`. -/
@[simp] theorem mem_rangeTests_iff (D : Set Q) : D ∈ e.rangeTests ↔ ∃ q, e.rangeTest q = D :=
  Iff.rfl

/-- Every condition `q : Q` defines a dense range decision test. -/
theorem isCoinitial_rangeTest (q : Q) : IsCoinitial (e.rangeTest q) :=
  isCoinitial_decisionTest (e.dense_range.isCoinitialFor _)

/-- A filter `H` on `Q` has **intersection with the range coinitial in `H`** if every condition in
`H` has a strengthening in `H` from the range of `e.embedding`. -/
def InterRangeCoinitialInFilter (H : Order.PFilter Q) : Prop :=
  ∀ q ∈ H, ∃ p, e.embedding p ∈ H ∧ e.embedding p ≤ q

theorem interRangeCoinitialInFilter_iff (H : Order.PFilter Q) :
    e.InterRangeCoinitialInFilter H ↔ ∀ q ∈ H, ∃ p, e.embedding p ∈ H ∧ e.embedding p ≤ q :=
  Iff.rfl

/-- Meeting all range decision tests implies `InterRangeCoinitialInFilter H`. -/
theorem interRangeCoinitialInFilter_of_genericFor {H : Order.PFilter Q}
    (hgen : GenericFor e.rangeTests H) : e.InterRangeCoinitialInFilter H := by
  rw [interRangeCoinitialInFilter_iff]
  intro q hqH
  obtain ⟨r, hrH, hmem⟩ :=
    (genericFor_iff.1 hgen) (e.rangeTest q) ((e.mem_rangeTests_iff _).2 ⟨q, rfl⟩)
  obtain ⟨_, hr'H, ⟨p, rfl⟩, hr'q⟩ := exists_mem_le_of_decisionTest ⟨r, hrH, hmem⟩
    fun s hsH ↦ Compatible.of_mem_filter hsH hqH
  exact ⟨p, hr'H, hr'q⟩

/-- A forward-transported filter automatically satisfies `InterRangeCoinitialInFilter`. -/
theorem interRangeCoinitialInFilter_mapFilter (G : Order.PFilter P) :
    e.InterRangeCoinitialInFilter (e.mapFilter G) :=
  (e.interRangeCoinitialInFilter_iff _).2 fun q hq ↦
    let ⟨p, hpG, hpq⟩ := (e.mem_mapFilter_iff G q).1 hq
    ⟨p, (e.embedding_mem_mapFilter_iff G p).2 hpG, hpq⟩

/-- Reverse filter transport along `e` under `InterRangeCoinitialInFilter`. -/
def comapFilter (H : Order.PFilter Q) (hloc : e.InterRangeCoinitialInFilter H) : Order.PFilter P :=
  H.comap e.embedding.toOrderHom
    (let ⟨q, hqH⟩ := H.nonempty
      let ⟨p, hpH, _⟩ := (e.interRangeCoinitialInFilter_iff H).1 hloc q hqH
      ⟨p, hpH⟩)
    ((Order.PFilter.preimageDirected_iff H e.embedding.toOrderHom).2 fun p₁ p₂ hp₁ hp₂ ↦ by
      obtain ⟨q, hqH, hq₁, hq₂⟩ := H.directed _ hp₁ _ hp₂
      obtain ⟨r, hrH, hrq⟩ := (e.interRangeCoinitialInFilter_iff H).1 hloc q hqH
      exact ⟨r, hrH, e.embedding.map_rel_iff.1 (hrq.trans hq₁),
        e.embedding.map_rel_iff.1 (hrq.trans hq₂)⟩)

@[simp] theorem coe_comapFilter (H : Order.PFilter Q) (hloc : e.InterRangeCoinitialInFilter H) :
    (e.comapFilter H hloc : Set P) = e.embedding ⁻¹' (H : Set Q) :=
  Order.PFilter.coe_comap e.embedding.toOrderHom H _ _

@[simp] theorem mem_comapFilter_iff (H : Order.PFilter Q) (hloc : e.InterRangeCoinitialInFilter H)
    (p : P) : p ∈ e.comapFilter H hloc ↔ e.embedding p ∈ H :=
  Order.PFilter.mem_comap_iff e.embedding.toOrderHom H _ _ p

/-- Pulling back a filter `H` along `e` under `InterRangeCoinitialInFilter` and then mapping forward
recovers `H`. -/
@[simp] theorem mapFilter_comapFilter (H : Order.PFilter Q)
    (hloc : e.InterRangeCoinitialInFilter H) :
    e.mapFilter (e.comapFilter H hloc) = H :=
  Order.PFilter.map_comap e.embedding.toOrderHom H _ _ hloc

/-- Mapping a filter `G` forward along `e` and then pulling back recovers `G`. -/
@[simp] theorem comapFilter_mapFilter (G : Order.PFilter P) :
    e.comapFilter (e.mapFilter G) (e.interRangeCoinitialInFilter_mapFilter G) = G :=
  Order.PFilter.comap_map e.embedding.toOrderHom G _ _
    (fun p hp ↦ (e.embedding_mem_mapFilter_iff G p).1 hp)

/-- Reverse filter transport along `e` under `InterRangeCoinitialInFilter` preserves and reflects
genericity relative to `preimageLowerClosure`. -/
theorem genericFor_comapFilter_iff (𝒟 : Set (Set Q)) (H : Order.PFilter Q)
    (hloc : e.InterRangeCoinitialInFilter H) :
    GenericFor 𝒟 H ↔ GenericFor (e.preimageLowerClosure '' 𝒟) (e.comapFilter H hloc) := by
  rw [← e.genericFor_mapFilter_iff, e.mapFilter_comapFilter]

/-- The image of a dense set under a dense order embedding is dense. -/
theorem isCoinitial_image {A : Set P} (hA : IsCoinitial A) : IsCoinitial (e.embedding '' A) :=
  IsCofinal.image (α := Pᵒᵈ) (β := Qᵒᵈ) hA e.embedding.monotone.dual e.dense_range

/-- A set is predense in `P` iff its image under `e` is predense in `Q`. -/
theorem isPredense_image_iff {A : Set P} : IsPredense (e.embedding '' A) ↔ IsPredense A := by
  simp only [isPredense_iff]
  refine ⟨fun h p ↦ ?_, fun h q ↦ ?_⟩
  · obtain ⟨_, ⟨a, haA, rfl⟩, hcomp⟩ := h (e.embedding p)
    exact ⟨a, haA, (e.compatible_embedding_iff p a).1 hcomp⟩
  · obtain ⟨_, ⟨p, rfl⟩, hpq⟩ := e.dense_range q
    obtain ⟨a, haA, hcomp⟩ := h p
    exact ⟨e.embedding a, mem_image_of_mem _ haA,
      ((e.compatible_embedding_iff p a).2 hcomp).mono_left hpq⟩

/-- A set is a maximal `Compatible`-antichain in `P` iff its image under `e` is one in `Q`. -/
theorem isMaxAntichain_compatible_image_iff {A : Set P} :
    IsMaxAntichain Compatible (e.embedding '' A) ↔ IsMaxAntichain Compatible A := by
  rw [isMaxAntichain_compatible_iff, isMaxAntichain_compatible_iff, e.isPredense_image_iff]
  refine and_congr ?_ Iff.rfl
  refine ⟨fun h a₁ ha₁ a₂ ha₂ hne hcomp ↦ ?_, fun h ↦ ?_⟩
  · exact h (mem_image_of_mem _ ha₁) (mem_image_of_mem _ ha₂)
      (fun hEq ↦ hne (e.embedding.injective hEq)) ((e.compatible_embedding_iff a₁ a₂).2 hcomp)
  · rintro _ ⟨a₁, ha₁, rfl⟩ _ ⟨a₂, ha₂, rfl⟩ hne hcomp
    exact h ha₁ ha₂ (fun hEq ↦ hne (congrArg e.embedding hEq))
      ((e.compatible_embedding_iff a₁ a₂).1 hcomp)

end

omit P Q

/-- Composition of dense order embeddings is associative. -/
theorem comp_assoc {P : Type u} {Q : Type v} {R : Type w} {S : Type*}
    [Preorder P] [Preorder Q] [Preorder R] [Preorder S]
    (g : DenseOrderEmbedding R S) (f : DenseOrderEmbedding Q R) (e : DenseOrderEmbedding P Q) :
    (g.comp f).comp e = g.comp (f.comp e) :=
  ext fun _ ↦ rfl

/-- Pushing a filter forward along the identity dense order embedding leaves it unchanged. -/
@[simp] theorem mapFilter_id {P : Type u} [Preorder P] (G : Order.PFilter P) :
    (DenseOrderEmbedding.id P).mapFilter G = G := by
  have hhom : (DenseOrderEmbedding.id P).embedding.toOrderHom = OrderHom.id :=
    OrderHom.ext _ _ (funext id_embedding_apply)
  rw [mapFilter, hhom, Order.PFilter.map_id]

/-- Pushing a filter forward along a composition of dense order embeddings agrees with iterating
`mapFilter`. -/
@[simp] theorem mapFilter_comp {P : Type u} {Q : Type v} {R : Type w} [Preorder P] [Preorder Q]
    [Preorder R] (f : DenseOrderEmbedding Q R) (e : DenseOrderEmbedding P Q)
    (G : Order.PFilter P) :
    (f.comp e).mapFilter G = f.mapFilter (e.mapFilter G) := by
  have hhom : (f.comp e).embedding.toOrderHom =
      f.embedding.toOrderHom.comp e.embedding.toOrderHom :=
    OrderHom.ext _ _ (funext (comp_embedding_apply f e))
  rw [mapFilter, mapFilter, mapFilter, hhom, Order.PFilter.map_map]

/-- Pulling a test back along the identity dense order embedding yields its downward closure. -/
@[simp] theorem preimageLowerClosure_id {P : Type u} [Preorder P] (D : Set P) :
    (DenseOrderEmbedding.id P).preimageLowerClosure D = (lowerClosure D : Set P) := by
  ext p; simp [mem_preimageLowerClosure_iff]

/-- Pulling a test back along a composition of dense order embeddings agrees with iterating
`preimageLowerClosure`. -/
@[simp] theorem preimageLowerClosure_comp {P : Type u} {Q : Type v} {R : Type w} [Preorder P]
    [Preorder Q] [Preorder R] (f : DenseOrderEmbedding Q R) (e : DenseOrderEmbedding P Q)
    (D : Set R) :
    (f.comp e).preimageLowerClosure D = e.preimageLowerClosure (f.preimageLowerClosure D) := by
  ext p
  simp only [mem_preimageLowerClosure_iff, comp_embedding_apply]
  exact ⟨fun ⟨r, hrD, hfe⟩ ↦ ⟨e.embedding p, ⟨r, hrD, hfe⟩, le_rfl⟩,
    fun ⟨_, ⟨r, hrD, hfq⟩, hep⟩ ↦ ⟨r, hrD, (f.embedding.monotone hep).trans hfq⟩⟩

end DenseOrderEmbedding

end DenseOrderEmbedding

/-! ### Separative preorder and antisymmetric quotient -/

section Separative

variable {P : Type u}

/-- The **separative preorder** `SepLE p q`: every strengthening of `p` is compatible with `q`. -/
def SepLE [LE P] (p q : P) : Prop := ∀ r ≤ p, Compatible r q

theorem sepLE_iff [LE P] {p q : P} : SepLE p q ↔ ∀ r ≤ p, Compatible r q := Iff.rfl

/-- `SepLE`-weakening the left compatible condition preserves compatibility. -/
theorem Compatible.of_sepLE_left [Preorder P] {p₁ p₂ q : P} (h : Compatible p₁ q)
    (hp : SepLE p₁ p₂) : Compatible p₂ q := by
  obtain ⟨r, hrp₁, hrq⟩ := compatible_iff.1 h
  obtain ⟨s, hsr, hsp₂⟩ := compatible_iff.1 (sepLE_iff.1 hp r hrp₁)
  exact compatible_iff.2 ⟨s, hsp₂, hsr.trans hrq⟩

/-- `SepLE`-weakening the right compatible condition preserves compatibility. -/
theorem Compatible.of_sepLE_right [Preorder P] {p q₁ q₂ : P} (h : Compatible p q₁)
    (hq : SepLE q₁ q₂) : Compatible p q₂ := (h.symm.of_sepLE_left hq).symm

/-- Universal characterization of `SepLE` by compatibility tests: `SepLE p q` if and only if every
condition compatible with `p` is compatible with `q`. -/
theorem sepLE_iff_forall_compatible [Preorder P] {p q : P} :
    SepLE p q ↔ ∀ r, Compatible r p → Compatible r q :=
  ⟨fun h _ hc ↦ hc.of_sepLE_right h, fun h r hrp ↦ h r (compatible_of_le hrp)⟩

/-- A dense order embedding preserves and reflects `SepLE`. -/
@[simp] theorem DenseOrderEmbedding.sepLE_embedding_iff {Q : Type v} [Preorder P] [Preorder Q]
    (e : DenseOrderEmbedding P Q) (p q : P) :
    SepLE (e.embedding p) (e.embedding q) ↔ SepLE p q := by
  simp only [sepLE_iff_forall_compatible]
  refine ⟨fun h r hrp ↦ (e.compatible_embedding_iff r q).1
    (h (e.embedding r) ((e.compatible_embedding_iff r p).2 hrp)), fun h s hsp ↦ ?_⟩
  obtain ⟨y, hys, hyp⟩ := compatible_iff.1 hsp
  obtain ⟨_, ⟨r, rfl⟩, hry⟩ := e.dense_range y
  have hrp : r ≤ p := e.embedding.map_rel_iff.1 (hry.trans hyp)
  exact ((e.compatible_embedding_iff r q).2 (h r (compatible_of_le hrp))).mono_left
    (hry.trans hys)

theorem SepLE.refl [Preorder P] (p : P) : SepLE p p := fun _ hrp ↦ compatible_of_le hrp

theorem SepLE.trans [Preorder P] {p q r : P} (hpq : SepLE p q) (hqr : SepLE q r) : SepLE p r :=
  sepLE_iff_forall_compatible.2 fun s hs ↦
    sepLE_iff_forall_compatible.1 hqr s (sepLE_iff_forall_compatible.1 hpq s hs)

theorem sepLE_of_le [Preorder P] {p q : P} (h : p ≤ q) : SepLE p q :=
  fun _ hrp ↦ compatible_of_le (hrp.trans h)

/-- Two conditions above a common `SepLE`-strengthening are compatible. -/
theorem SepLE.compatible [Preorder P] {w a b : P} (ha : SepLE w a) (hb : SepLE w b) :
    Compatible a b := (sepLE_iff.1 hb w le_rfl).of_sepLE_left ha

/-- Two conditions `SepLE`-above `x` admit a common strengthening below `x`. -/
theorem SepLE.exists_le_le_le [Preorder P] {x a b : P} (ha : SepLE x a) (hb : SepLE x b) :
    ∃ r ≤ x, r ≤ a ∧ r ≤ b := by
  obtain ⟨s, hsx, hsa⟩ := compatible_iff.1 (sepLE_iff.1 ha x le_rfl)
  obtain ⟨r, hrs, hrb⟩ := compatible_iff.1 (sepLE_iff.1 hb s hsx)
  exact ⟨r, hrs.trans hsx, hrs.trans hsa, hrb⟩

/-- A preorder is **separative** when `SepLE p q` implies `p ≤ q`. -/
def IsSeparative (P : Type u) [LE P] : Prop := ∀ p q : P, SepLE p q → p ≤ q

theorem isSeparative_iff [LE P] : IsSeparative P ↔ ∀ p q : P, SepLE p q → p ≤ q := Iff.rfl

theorem isSeparative_iff_sepLE_iff_le [Preorder P] :
    IsSeparative P ↔ ∀ p q : P, SepLE p q ↔ p ≤ q :=
  ⟨fun h p q ↦ ⟨h p q, sepLE_of_le⟩, fun h p q ↦ (h p q).1⟩

/-- Wrapper equipping `P` with its separative preorder `SepLE`. -/
@[ext] structure SepPreorder (P : Type u) where
  /-- Unpack a condition from `SepPreorder P`. -/
  val : P

namespace SepPreorder

@[simp] theorem val_mk (p : P) : (SepPreorder.mk p).val = p := rfl

@[simp] theorem mk_val (a : SepPreorder P) : SepPreorder.mk a.val = a := rfl

instance [Preorder P] : Preorder (SepPreorder P) where
  le a b := SepLE a.val b.val
  le_refl a := SepLE.refl a.val
  le_trans _ _ _ := SepLE.trans

theorem le_iff [Preorder P] {a b : SepPreorder P} : a ≤ b ↔ SepLE a.val b.val := Iff.rfl

@[simp] theorem mk_le_mk_iff [Preorder P] {p q : P} :
    SepPreorder.mk p ≤ SepPreorder.mk q ↔ SepLE p q := Iff.rfl

/-- Canonical monotone map from `P` to `SepPreorder P`. -/
def toSepPreorder (P : Type u) [Preorder P] : P →o SepPreorder P where
  toFun := SepPreorder.mk
  monotone' _ _ h := sepLE_of_le h

@[simp] theorem toSepPreorder_apply [Preorder P] (p : P) :
    toSepPreorder P p = SepPreorder.mk p := by rfl

/-- Compatibility in `SepPreorder P` agrees with compatibility in `P`. -/
@[simp] theorem compatible_mk_iff [Preorder P] (p q : P) :
    Compatible (SepPreorder.mk p) (SepPreorder.mk q) ↔ Compatible p q := by
  rw [compatible_iff, compatible_iff]
  refine ⟨fun ⟨⟨_⟩, hrp, hrq⟩ ↦ ?_, fun ⟨r, hrp, hrq⟩ ↦
    ⟨⟨r⟩, mk_le_mk_iff.2 (sepLE_of_le hrp), mk_le_mk_iff.2 (sepLE_of_le hrq)⟩⟩
  exact compatible_iff.1 (SepLE.compatible (mk_le_mk_iff.1 hrp) (mk_le_mk_iff.1 hrq))

/-- `SepPreorder P` is separative. -/
theorem isSeparative [Preorder P] : IsSeparative (SepPreorder P) := fun ⟨_⟩ ⟨q⟩ hpq r hrp ↦
  (compatible_mk_iff r q).1 ((le_iff.1 hpq) ⟨r⟩ (mk_le_mk_iff.2 (sepLE_of_le hrp)))

end SepPreorder

/-- The separation decision test at `q : P`: conditions strengthening `q` or incompatible with
`q`. -/
def sepTest [LE P] (q : P) : Set P := decisionTest Set.univ q

@[simp]
theorem mem_sepTest_iff [LE P] (q r : P) : r ∈ sepTest q ↔ r ≤ q ∨ ¬ Compatible r q := by
  simp [sepTest, mem_decisionTest_iff]

/-- The family of all separation decision tests on `P`. -/
def sepTests (P : Type u) [LE P] : Set (Set P) := Set.range (sepTest (P := P))

/-- Membership characterization for `sepTests P`. -/
@[simp] theorem mem_sepTests_iff [LE P] (D : Set P) : D ∈ sepTests P ↔ ∃ q, sepTest q = D :=
  Iff.rfl

/-- The antisymmetric separative quotient of a preorder `P`. -/
abbrev SepQuot (P : Type u) [Preorder P] := Antisymmetrization (SepPreorder P) (· ≤ ·)

section SepQuot

variable [Preorder P]

/-- Canonical quotient map from `P` to its separative quotient `SepQuot P`. -/
def toSepQuot (p : P) : SepQuot P := toAntisymmetrization (· ≤ ·) (SepPreorder.mk p)

/-- Induction principle on `SepQuot P` via representatives in `P`. -/
@[elab_as_elim] theorem SepQuot.induction {motive : SepQuot P → Prop}
    (h : ∀ p, motive (toSepQuot p)) (x : SepQuot P) : motive x :=
  Antisymmetrization.ind (· ≤ ·) (fun ⟨p⟩ ↦ h p) x

/-- `toSepQuot` is surjective onto `SepQuot P`. -/
theorem toSepQuot_surjective : Function.Surjective (toSepQuot (P := P)) :=
  SepQuot.induction fun p ↦ ⟨p, rfl⟩

/-- Applying `toSepQuot` to the representative `(ofAntisymmetrization _ x).val` recovers `x`. -/
@[simp] theorem toSepQuot_ofAntisymmetrization_val (x : SepQuot P) :
    toSepQuot (ofAntisymmetrization (· ≤ ·) x).val = x := by
  rw [toSepQuot, SepPreorder.mk_val, toAntisymmetrization_ofAntisymmetrization]

/-- Ordering in `SepQuot P` is `SepLE` on representatives. -/
@[simp, grind =] theorem toSepQuot_le_toSepQuot_iff {p q : P} :
    toSepQuot p ≤ toSepQuot q ↔ SepLE p q :=
  toAntisymmetrization_le_toAntisymmetrization_iff

/-- Equality in `SepQuot P` is mutual `SepLE` on representatives. -/
@[simp, grind =] theorem toSepQuot_eq_iff {p q : P} :
    toSepQuot p = toSepQuot q ↔ SepLE p q ∧ SepLE q p := by
  simp [le_antisymm_iff]

theorem toSepQuot_monotone : Monotone (toSepQuot (P := P)) :=
  fun _ _ h ↦ toSepQuot_le_toSepQuot_iff.2 (sepLE_of_le h)

/-- Canonical monotone quotient map from `P` to `SepQuot P`. -/
def toSepQuotOrderHom (P : Type u) [Preorder P] : P →o SepQuot P where
  toFun := toSepQuot
  monotone' := toSepQuot_monotone

@[simp] theorem toSepQuotOrderHom_apply (p : P) : toSepQuotOrderHom P p = toSepQuot p := by rfl

/-- The quotient map `toSepQuot` sends dense sets in `P` to dense sets in `SepQuot P`. -/
theorem isCoinitial_image_toSepQuot {D : Set P} (hD : IsCoinitial D) :
    IsCoinitial (toSepQuot '' D) :=
  IsCofinal.image (α := Pᵒᵈ) (β := (SepQuot P)ᵒᵈ) hD toSepQuot_monotone.dual
    (fun x ↦ let ⟨p, hp⟩ := toSepQuot_surjective x; ⟨toSepQuot p, ⟨p, rfl⟩, hp.le⟩)

/-- Pulling back the downward closure of a dense set in `SepQuot P` along `toSepQuot` yields a
dense set in `P`. -/
theorem isCoinitial_preimage_toSepQuot_lowerClosure {D : Set (SepQuot P)} (hD : IsCoinitial D) :
    IsCoinitial (toSepQuot ⁻¹' (lowerClosure D : Set (SepQuot P))) := by
  intro p
  obtain ⟨y, hyD, hyp⟩ := hD (toSepQuot p)
  obtain ⟨q, rfl⟩ := toSepQuot_surjective y
  obtain ⟨r, hrq, hrp⟩ := compatible_iff.1 (sepLE_iff.1 (toSepQuot_le_toSepQuot_iff.1 hyp) q le_rfl)
  exact ⟨r, mem_lowerClosure.2 ⟨toSepQuot q, hyD, toSepQuot_monotone hrq⟩, hrp⟩

/-- `toSepQuot` preserves and reflects compatibility. -/
@[simp, grind =] theorem compatible_toSepQuot_iff (p q : P) :
    Compatible (toSepQuot p) (toSepQuot q) ↔ Compatible p q := by
  rw [compatible_iff, ← SepPreorder.compatible_mk_iff p q, compatible_iff]
  refine ⟨fun ⟨x, hxp, hxq⟩ ↦ ?_, fun ⟨⟨r⟩, hrp, hrq⟩ ↦
    ⟨toSepQuot r, toSepQuot_le_toSepQuot_iff.2 hrp, toSepQuot_le_toSepQuot_iff.2 hrq⟩⟩
  induction x using SepQuot.induction with | h r =>
  exact ⟨⟨r⟩, toSepQuot_le_toSepQuot_iff.1 hxp, toSepQuot_le_toSepQuot_iff.1 hxq⟩

/-- The separative quotient is separative. -/
theorem isSeparative_sepQuot : IsSeparative (SepQuot P) :=
  SepQuot.induction fun _ ↦ SepQuot.induction fun q hpq ↦ toSepQuot_le_toSepQuot_iff.2 fun r hrp ↦
    (compatible_toSepQuot_iff r q).1 (hpq (toSepQuot r) (toSepQuot_monotone hrp))

/-- Every condition `q : P` defines a dense separation decision test. -/
theorem isCoinitial_sepTest (q : P) : IsCoinitial (sepTest q) :=
  isCoinitial_decisionTest fun p _ ↦ ⟨p, mem_univ p, le_rfl⟩

/-- The pair-witness decision test at `(p₁, p₂)` in `SepQuot P`: a member `y` either has a
representative `r ≤ p₁` and `r ≤ p₂` in `P`, or has no quotient strengthening below both
`toSepQuot p₁` and `toSepQuot p₂`. -/
def sepQuotPairTest (p₁ p₂ : P) : Set (SepQuot P) :=
  {y : SepQuot P | (∃ r, toSepQuot r = y ∧ r ≤ p₁ ∧ r ≤ p₂) ∨
    ∀ z ≤ y, ¬ (z ≤ toSepQuot p₁ ∧ z ≤ toSepQuot p₂)}

@[simp] theorem mem_sepQuotPairTest_iff (p₁ p₂ : P) (y : SepQuot P) :
    y ∈ sepQuotPairTest p₁ p₂ ↔ (∃ r, toSepQuot r = y ∧ r ≤ p₁ ∧ r ≤ p₂) ∨
      ∀ z ≤ y, ¬ (z ≤ toSepQuot p₁ ∧ z ≤ toSepQuot p₂) := Iff.rfl

private theorem not_compatible_of_le_toSepQuot {r q : P} (h : ¬ Compatible r q)
    {z : SepQuot P} (hzr : z ≤ toSepQuot r) (hzq : z ≤ toSepQuot q) : False :=
  h ((compatible_toSepQuot_iff r q).1 (compatible_iff.2 ⟨z, hzr, hzq⟩))

/-- Incompatibility with `p₁` places `toSepQuot r` in the pair test `sepQuotPairTest p₁ p₂`. -/
theorem toSepQuot_mem_sepQuotPairTest_of_not_compatible_left {r p₁ p₂ : P}
    (h : ¬ Compatible r p₁) : toSepQuot r ∈ sepQuotPairTest p₁ p₂ :=
  Or.inr fun _ hzr ⟨hzp₁, _⟩ ↦ not_compatible_of_le_toSepQuot h hzr hzp₁

/-- Incompatibility with `p₂` places `toSepQuot r` in the pair test `sepQuotPairTest p₁ p₂`. -/
theorem toSepQuot_mem_sepQuotPairTest_of_not_compatible_right {r p₁ p₂ : P}
    (h : ¬ Compatible r p₂) : toSepQuot r ∈ sepQuotPairTest p₁ p₂ :=
  Or.inr fun _ hzr ⟨_, hzp₂⟩ ↦ not_compatible_of_le_toSepQuot h hzr hzp₂

/-- The family of all pair-witness decision tests on `SepQuot P`. -/
def sepQuotPairTests (P : Type u) [Preorder P] : Set (Set (SepQuot P)) :=
  Set.range fun p : P × P ↦ sepQuotPairTest p.1 p.2

/-- Membership characterization for `sepQuotPairTests P`. -/
@[simp] theorem mem_sepQuotPairTests_iff (D : Set (SepQuot P)) :
    D ∈ sepQuotPairTests P ↔ ∃ p₁ p₂, sepQuotPairTest p₁ p₂ = D :=
  ⟨fun ⟨⟨p₁, p₂⟩, h⟩ ↦ ⟨p₁, p₂, h⟩, fun ⟨p₁, p₂, h⟩ ↦ ⟨(p₁, p₂), h⟩⟩

/-- Every pair `(p₁, p₂)` defines a dense pair-witness test in `SepQuot P`. -/
theorem isCoinitial_sepQuotPairTest (p₁ p₂ : P) : IsCoinitial (sepQuotPairTest p₁ p₂) := by
  intro y
  by_cases h : ∀ z ≤ y, ¬ (z ≤ toSepQuot p₁ ∧ z ≤ toSepQuot p₂)
  · exact ⟨y, Or.inr h, le_rfl⟩
  · push Not at h
    obtain ⟨z, hzy, hz₁, hz₂⟩ := h
    induction z using SepQuot.induction with | h x =>
    obtain ⟨r, hrx, hr₁, hr₂⟩ := SepLE.exists_le_le_le
      (toSepQuot_le_toSepQuot_iff.1 hz₁) (toSepQuot_le_toSepQuot_iff.1 hz₂)
    exact ⟨toSepQuot r, Or.inl ⟨r, rfl, hr₁, hr₂⟩, (toSepQuot_monotone hrx).trans hzy⟩

end SepQuot

end Separative

end TauCeti.Forcing

namespace Order.PFilter

open TauCeti.Forcing

variable {P : Type u} [Preorder P]

/-- Forward filter transport from `P` to `SepQuot P` via upward closure under `SepLE`. -/
def mapToSepQuot (G : PFilter P) : PFilter (SepQuot P) := G.map (toSepQuotOrderHom P)

@[simp] theorem mem_mapToSepQuot_iff (G : PFilter P) (x : SepQuot P) :
    x ∈ G.mapToSepQuot ↔ ∃ p ∈ G, toSepQuot p ≤ x := mem_map_iff _ _ _

/-- The quotient class of any member of `G` belongs to `G.mapToSepQuot`. -/
theorem toSepQuot_mem_mapToSepQuot {G : PFilter P} {p : P} (hp : p ∈ G) :
    toSepQuot p ∈ G.mapToSepQuot := (mem_mapToSepQuot_iff G (toSepQuot p)).2 ⟨p, hp, le_rfl⟩

private theorem preimage_mapToSepQuot_eq {G : PFilter P}
    (hclosed : ∀ ⦃p q : P⦄, p ∈ G → SepLE p q → q ∈ G) :
    toSepQuot ⁻¹' (G.mapToSepQuot : Set (SepQuot P)) = G := by
  ext q
  refine ⟨fun hq ↦ ?_, fun hqG ↦ toSepQuot_mem_mapToSepQuot hqG⟩
  obtain ⟨p, hpG, hpq⟩ := (mem_mapToSepQuot_iff G (toSepQuot q)).1 hq
  exact hclosed hpG (toSepQuot_le_toSepQuot_iff.1 hpq)

/-- If `P` is separative, the preimage of `G.mapToSepQuot` is `G` itself. -/
theorem preimage_mapToSepQuot_eq_of_isSeparative (G : PFilter P) (hsep : IsSeparative P) :
    toSepQuot ⁻¹' (G.mapToSepQuot : Set (SepQuot P)) = G :=
  preimage_mapToSepQuot_eq fun _ _ hpG hpq ↦ G.mem_of_le (hsep _ _ hpq) hpG

/-- In general, if `G` is generic for the separation tests `sepTests P`, then the preimage of
`G.mapToSepQuot` equals `G`. -/
theorem preimage_mapToSepQuot_eq_of_genericFor (G : PFilter P) (hgen : GenericFor (sepTests P) G) :
    toSepQuot ⁻¹' (G.mapToSepQuot : Set (SepQuot P)) = G :=
  preimage_mapToSepQuot_eq fun p q hpG hpq ↦ by
    obtain ⟨r, hrG, hmem⟩ :=
      (genericFor_iff.1 hgen) (sepTest q) ((mem_sepTests_iff _).2 ⟨q, rfl⟩)
    obtain ⟨r', hr'G, -, hr'q⟩ := exists_mem_le_of_decisionTest ⟨r, hrG, hmem⟩
      fun s hsG ↦ ((Compatible.of_mem_filter hpG hsG).of_sepLE_left hpq).symm
    exact G.mem_of_le hr'q hr'G

/-- Unfolding lemma for `H.PreimageDirected (toSepQuotOrderHom P)` in terms of `toSepQuot`. -/
theorem preimageDirected_toSepQuotOrderHom_iff (H : PFilter (SepQuot P)) :
    H.PreimageDirected (toSepQuotOrderHom P) ↔
      ∀ p₁ p₂, toSepQuot p₁ ∈ H → toSepQuot p₂ ∈ H →
        ∃ r, toSepQuot r ∈ H ∧ r ≤ p₁ ∧ r ≤ p₂ := H.preimageDirected_iff (toSepQuotOrderHom P)

/-- Pull a filter `H` on `SepQuot P` back along `toSepQuot` when its preimage is downward
directed. -/
def comapToSepQuot (H : PFilter (SepQuot P))
    (hpair : H.PreimageDirected (toSepQuotOrderHom P)) : PFilter P :=
  H.comap (toSepQuotOrderHom P)
    (let ⟨x, hxH⟩ := H.nonempty
      let ⟨p, hp⟩ := toSepQuot_surjective x; ⟨p, by rw [toSepQuotOrderHom_apply, hp]; exact hxH⟩)
    hpair

@[simp] theorem coe_comapToSepQuot (H : PFilter (SepQuot P))
    (hpair : H.PreimageDirected (toSepQuotOrderHom P)) :
    (H.comapToSepQuot hpair : Set P) = toSepQuot ⁻¹' (H : Set (SepQuot P)) :=
  coe_comap (toSepQuotOrderHom P) H _ _

@[simp] theorem mem_comapToSepQuot_iff (H : PFilter (SepQuot P))
    (hpair : H.PreimageDirected (toSepQuotOrderHom P)) (p : P) :
    p ∈ H.comapToSepQuot hpair ↔ toSepQuot p ∈ H :=
  mem_comap_iff (toSepQuotOrderHom P) H _ _ p

/-- When `P` is separative, every filter on `SepQuot P` has downward-directed
`toSepQuotOrderHom P`-preimage. -/
theorem preimageDirected_toSepQuotOrderHom_of_isSeparative (H : PFilter (SepQuot P))
    (hsep : IsSeparative P) : H.PreimageDirected (toSepQuotOrderHom P) :=
  (preimageDirected_toSepQuotOrderHom_iff H).2 fun p₁ p₂ hp₁ hp₂ ↦ by
    obtain ⟨x, hxH, hx₁, hx₂⟩ := H.directed _ hp₁ _ hp₂
    obtain ⟨r, rfl⟩ := toSepQuot_surjective x
    exact ⟨r, hxH, hsep _ _ (toSepQuot_le_toSepQuot_iff.1 hx₁),
      hsep _ _ (toSepQuot_le_toSepQuot_iff.1 hx₂)⟩

/-- Pulling back a filter `H` on `SepQuot P` with downward-directed preimage and then mapping
forward recovers `H`. -/
@[simp] theorem mapToSepQuot_comapToSepQuot (H : PFilter (SepQuot P))
    (hpair : H.PreimageDirected (toSepQuotOrderHom P)) :
    (H.comapToSepQuot hpair).mapToSepQuot = H :=
  map_comap (toSepQuotOrderHom P) H _ hpair fun x hxH ↦
    let ⟨p, hp⟩ := toSepQuot_surjective x
    ⟨p, by rw [toSepQuotOrderHom_apply, hp]; exact hxH, hp.le⟩

/-- When `P` is separative, mapping `G` to `SepQuot P` and pulling back recovers `G`. -/
@[simp] theorem comapToSepQuot_mapToSepQuot_of_isSeparative (G : PFilter P)
    (hsep : IsSeparative P) :
    G.mapToSepQuot.comapToSepQuot
      (preimageDirected_toSepQuotOrderHom_of_isSeparative G.mapToSepQuot hsep) = G :=
  SetLike.coe_injective <|
    (coe_comapToSepQuot _ _).trans (G.preimage_mapToSepQuot_eq_of_isSeparative hsep)

end Order.PFilter

namespace TauCeti.Forcing

section Separative

variable {P : Type u} [Preorder P]

/-- Being generic for `sepQuotPairTests P` guarantees `H.PreimageDirected (toSepQuotOrderHom P)`. -/
theorem preimageDirected_toSepQuotOrderHom_of_genericFor {H : Order.PFilter (SepQuot P)}
    (hgen : GenericFor (sepQuotPairTests P) H) : H.PreimageDirected (toSepQuotOrderHom P) := by
  rw [Order.PFilter.preimageDirected_toSepQuotOrderHom_iff]
  intro p₁ p₂ hp₁ hp₂
  obtain ⟨y, hyH, ⟨r, rfl, hr₁, hr₂⟩ | hno⟩ :=
    (genericFor_iff.1 hgen) (sepQuotPairTest p₁ p₂) ((mem_sepQuotPairTests_iff _).2 ⟨p₁, p₂, rfl⟩)
  · exact ⟨r, hyH, hr₁, hr₂⟩
  · obtain ⟨z, hzH, hzy, hz₁⟩ := H.directed _ hyH _ hp₁
    obtain ⟨w, _hwH, hwz, hw₂⟩ := H.directed _ hzH _ hp₂
    exact absurd ⟨hwz.trans hz₁, hw₂⟩ (hno w (hwz.trans hzy))

/-- Mapping a separation-generic filter `G` to `SepQuot P` yields a filter with
`toSepQuotOrderHom P`-preimage directed. -/
theorem preimageDirected_toSepQuotOrderHom_mapToSepQuot_of_genericFor {G : Order.PFilter P}
    (hgen : GenericFor (sepTests P) G) : G.mapToSepQuot.PreimageDirected (toSepQuotOrderHom P) := by
  rw [Order.PFilter.preimageDirected_toSepQuotOrderHom_iff]
  intro p₁ p₂ hp₁ hp₂
  have hpre := Set.ext_iff.1 (Order.PFilter.preimage_mapToSepQuot_eq_of_genericFor G hgen)
  obtain ⟨r, hrG, hr₁, hr₂⟩ := G.directed p₁ ((hpre p₁).1 hp₁) p₂ ((hpre p₂).1 hp₂)
  exact ⟨r, Order.PFilter.toSepQuot_mem_mapToSepQuot hrG, hr₁, hr₂⟩

/-- Pulling back a filter `H` on `SepQuot P` with downward-directed preimage preserves and
reflects genericity for images under `toSepQuot`. -/
theorem genericFor_comapToSepQuot_iff {𝒟 : Set (Set P)} (H : Order.PFilter (SepQuot P))
    (hpair : H.PreimageDirected (toSepQuotOrderHom P)) :
    GenericFor 𝒟 (H.comapToSepQuot hpair) ↔ GenericFor (Set.image toSepQuot '' 𝒟) H :=
  genericFor_comap_iff (toSepQuotOrderHom P) 𝒟 H _ hpair

/-- Transport of `GenericFor` along `Order.PFilter.mapToSepQuot` for quotient test families:
`G.mapToSepQuot` is `𝒟`-generic iff `G` meets the `toSepQuot`-preimage of the downward closure
of every test in `𝒟`. -/
theorem genericFor_mapToSepQuot_preimage_lowerClosure_iff {𝒟 : Set (Set (SepQuot P))}
    {G : Order.PFilter P} :
    GenericFor 𝒟 G.mapToSepQuot ↔
      GenericFor ((fun D : Set (SepQuot P) ↦
        toSepQuot ⁻¹' (lowerClosure D : Set (SepQuot P))) '' 𝒟) G :=
  genericFor_map_iff (toSepQuotOrderHom P) 𝒟 G

/-- Mapping a separation-test-generic filter on `P` to `SepQuot P` yields a filter generic for
`sepQuotPairTests P`. -/
theorem genericFor_sepQuotPairTests_mapToSepQuot {G : Order.PFilter P}
    (hgen : GenericFor (sepTests P) G) : GenericFor (sepQuotPairTests P) G.mapToSepQuot := by
  rw [genericFor_iff]
  rintro _ ⟨⟨p₁, p₂⟩, rfl⟩
  obtain ⟨r₁, hr₁G, hr₁⟩ :=
    (genericFor_iff.1 hgen) (sepTest p₁) ((mem_sepTests_iff _).2 ⟨p₁, rfl⟩)
  rcases (mem_sepTest_iff p₁ r₁).1 hr₁ with hr₁p₁ | hincomp₁
  · obtain ⟨r₂, hr₂G, hr₂⟩ :=
      (genericFor_iff.1 hgen) (sepTest p₂) ((mem_sepTests_iff _).2 ⟨p₂, rfl⟩)
    rcases (mem_sepTest_iff p₂ r₂).1 hr₂ with hr₂p₂ | hincomp₂
    · obtain ⟨r, hrG, hrr₁, hrr₂⟩ := G.directed r₁ hr₁G r₂ hr₂G
      exact ⟨toSepQuot r, Order.PFilter.toSepQuot_mem_mapToSepQuot hrG,
        Or.inl ⟨r, rfl, hrr₁.trans hr₁p₁, hrr₂.trans hr₂p₂⟩⟩
    · exact ⟨toSepQuot r₂, Order.PFilter.toSepQuot_mem_mapToSepQuot hr₂G,
        toSepQuot_mem_sepQuotPairTest_of_not_compatible_right hincomp₂⟩
  · exact ⟨toSepQuot r₁, Order.PFilter.toSepQuot_mem_mapToSepQuot hr₁G,
      toSepQuot_mem_sepQuotPairTest_of_not_compatible_left hincomp₁⟩

/-- Pulling back a pair-witness-test-generic filter on `SepQuot P` to `P` yields a filter generic
for `sepTests P`. -/
theorem genericFor_sepTests_comapToSepQuot {H : Order.PFilter (SepQuot P)}
    (hgen : GenericFor (sepQuotPairTests P) H) :
    GenericFor (sepTests P)
      (H.comapToSepQuot (preimageDirected_toSepQuotOrderHom_of_genericFor hgen)) := by
  rw [genericFor_iff]
  rintro _ ⟨q, rfl⟩
  obtain ⟨x, hxH⟩ := H.nonempty
  obtain ⟨p₁, rfl⟩ := toSepQuot_surjective x
  obtain ⟨y, hyH, ⟨r, rfl, _, hrq⟩ | hno⟩ :=
    (genericFor_iff.1 hgen) (sepQuotPairTest p₁ q) ((mem_sepQuotPairTests_iff _).2 ⟨p₁, q, rfl⟩)
  · exact ⟨r, (Order.PFilter.mem_comapToSepQuot_iff H _ r).2 hyH,
      (mem_sepTest_iff q r).2 (Or.inl hrq)⟩
  · obtain ⟨z, hzH, hzy, hzp₁⟩ := H.directed _ hyH _ hxH
    obtain ⟨r, rfl⟩ := toSepQuot_surjective z
    refine ⟨r, (Order.PFilter.mem_comapToSepQuot_iff H _ r).2 hzH,
      (mem_sepTest_iff q r).2 (Or.inr fun hcomp ↦ ?_)⟩
    obtain ⟨w, hwr, hwq⟩ := compatible_iff.1 ((compatible_toSepQuot_iff r q).2 hcomp)
    exact hno w (hwr.trans hzy) ⟨hwr.trans hzp₁, hwq⟩

/-- Mapping a separation-generic filter `G` to `SepQuot P` and then pulling back recovers `G`. -/
theorem _root_.Order.PFilter.comapToSepQuot_mapToSepQuot_of_genericFor
    (G : Order.PFilter P) (hgen : GenericFor (sepTests P) G) :
    G.mapToSepQuot.comapToSepQuot
      (preimageDirected_toSepQuotOrderHom_mapToSepQuot_of_genericFor hgen) = G :=
  SetLike.coe_injective <| (Order.PFilter.coe_comapToSepQuot _ _).trans
    (Order.PFilter.preimage_mapToSepQuot_eq_of_genericFor G hgen)

/-- Forward filter transport to `SepQuot P` preserves and reflects `GenericFor` for separation-test
generic filters, replacing each test `D ∈ 𝒟` by its image `toSepQuot '' D`. -/
theorem genericFor_mapToSepQuot_iff {𝒟 : Set (Set P)} {G : Order.PFilter P}
    (hgen : GenericFor (sepTests P) G) :
    GenericFor (Set.image toSepQuot '' 𝒟) G.mapToSepQuot ↔ GenericFor 𝒟 G := by
  have h := genericFor_comapToSepQuot_iff (𝒟 := 𝒟) G.mapToSepQuot
    (preimageDirected_toSepQuotOrderHom_mapToSepQuot_of_genericFor hgen)
  rw [Order.PFilter.comapToSepQuot_mapToSepQuot_of_genericFor G hgen] at h
  exact h.symm

end Separative

section

variable {P : Type u}

/-- When `P` is a separative partial order, `toSepQuot` is an order isomorphism `P ≃o SepQuot P`. -/
noncomputable def sepQuotOrderIso [PartialOrder P] (hsep : IsSeparative P) : P ≃o SepQuot P where
  toFun := toSepQuot
  invFun x := (ofAntisymmetrization (· ≤ ·) x).val
  left_inv p := by
    have hSep := toSepQuot_eq_iff.1 (toSepQuot_ofAntisymmetrization_val (toSepQuot p))
    exact le_antisymm (hsep _ _ hSep.1) (hsep _ _ hSep.2)
  right_inv x := toSepQuot_ofAntisymmetrization_val x
  map_rel_iff' {p q} := toSepQuot_le_toSepQuot_iff.trans ⟨hsep p q, sepLE_of_le⟩

@[simp] theorem sepQuotOrderIso_apply [PartialOrder P] (hsep : IsSeparative P) (p : P) :
    sepQuotOrderIso hsep p = toSepQuot p := by rfl

@[simp]
theorem sepQuotOrderIso_symm_apply_toSepQuot [PartialOrder P] (hsep : IsSeparative P) (p : P) :
    (sepQuotOrderIso hsep).symm (toSepQuot p) = p := by
  rw [← sepQuotOrderIso_apply hsep p, (sepQuotOrderIso hsep).symm_apply_apply p]

end

/-! ### Restriction below a condition, weakest condition, and order isomorphisms -/

section Restriction

variable {P : Type u} [Preorder P]

/-- Compatibility inside the principal down-set `Set.Iic p₀` agrees with compatibility in `P`. -/
@[simp] theorem compatible_Iic_iff {p₀ : P} {a b : Set.Iic p₀} :
    Compatible a b ↔ Compatible a.val b.val := by
  simp only [compatible_iff]
  exact ⟨fun ⟨r, hra, hrb⟩ ↦ ⟨r.val, Subtype.coe_le_coe.2 hra, Subtype.coe_le_coe.2 hrb⟩,
    fun ⟨r, hra, hrb⟩ ↦
      ⟨⟨r, hra.trans a.property⟩, Subtype.coe_le_coe.1 hra, Subtype.coe_le_coe.1 hrb⟩⟩

/-- `SepLE` inside the principal down-set `Set.Iic p₀` agrees with `SepLE` in `P`. -/
@[simp] theorem sepLE_Iic_iff {p₀ : P} {a b : Set.Iic p₀} :
    SepLE a b ↔ SepLE a.val b.val := by
  simp only [sepLE_iff]
  exact ⟨fun h r hr ↦ compatible_Iic_iff.1 (h ⟨r, hr.trans a.property⟩ (Subtype.coe_le_coe.1 hr)),
    fun h r hr ↦ compatible_Iic_iff.2 (h r.val (Subtype.coe_le_coe.2 hr))⟩

/-- Lifting a dense test `D` in `Set.Iic p₀` to `decisionTest (Subtype.val '' D) p₀` yields a
globally dense test in `P`. -/
theorem isCoinitial_decisionTest_image_val {p₀ : P} {D : Set (Set.Iic p₀)} (hD : IsCoinitial D) :
    IsCoinitial (decisionTest (Subtype.val '' D) p₀) :=
  isCoinitial_decisionTest (TauCeti.isCoinitial_iff_isCoinitialFor_image_val.1 hD)

/-- Restricting a filter `G` containing `p₀` to `Set.Iic p₀` preserves and reflects genericity
relative to `Set.image Subtype.val`. -/
theorem genericFor_restrictIic_iff {p₀ : P} (𝒟 : Set (Set (Set.Iic p₀)))
    (G : Order.PFilter P) (hp₀ : p₀ ∈ G) :
    GenericFor 𝒟 (G.restrictIic hp₀) ↔ GenericFor (Set.image Subtype.val '' 𝒟) G :=
  (genericFor_image_iff_of_coe_eq_preimage (f := (Subtype.val : Set.Iic p₀ → P))
    (Set.ext fun a ↦ G.mem_restrictIic_iff hp₀ a)).symm

/-- When `p₀ ∈ G`, `G.restrictIic hp₀` is generic for `𝒟` if and only if `G` is generic for the
lifted global decision tests `decisionTest (Subtype.val '' D) p₀`. -/
theorem genericFor_decisionTest_image_val_iff {p₀ : P} (𝒟 : Set (Set (Set.Iic p₀)))
    (G : Order.PFilter P) (hp₀ : p₀ ∈ G) :
    GenericFor ((fun D : Set (Set.Iic p₀) ↦ decisionTest (Subtype.val '' D) p₀) '' 𝒟) G ↔
      GenericFor 𝒟 (G.restrictIic hp₀) := by
  rw [genericFor_restrictIic_iff, genericFor_iff, genericFor_iff]
  simp only [Set.forall_mem_image]
  refine forall₂_congr fun D _ ↦ (exists_mem_decisionTest_iff_of_mem hp₀).trans ?_
  exact ⟨fun ⟨r, hrG, hrD, _⟩ ↦ ⟨r, hrG, hrD⟩,
    fun ⟨r, hrG, a, haD, har⟩ ↦ ⟨r, hrG, ⟨a, haD, har⟩, har ▸ a.property⟩⟩

/-- Extending a filter `H` on `Set.Iic p₀` to `P` preserves and reflects genericity relative to
preimages of downward closures under `Subtype.val`. -/
theorem genericFor_extendIic_iff {p₀ : P} (𝒟 : Set (Set P)) (H : Order.PFilter (Set.Iic p₀)) :
    GenericFor 𝒟 H.extendIic ↔
      GenericFor ((fun D : Set P ↦ (Subtype.val : Set.Iic p₀ → P) ⁻¹'
        (lowerClosure D : Set P)) '' 𝒟) H := by
  rw [Order.PFilter.extendIic_eq_map]
  exact genericFor_map_iff (OrderHom.Subtype.val (· ≤ p₀)) 𝒟 H

end Restriction

section WeakestCondition

variable {P : Type u} [Preorder P]

/-- For nonempty `P`, adjoining a weakest condition gives a dense order embedding
`P → WithTop P`. -/
def withTopCoeDenseOrderEmbedding (P : Type u) [Preorder P] [Nonempty P] :
    DenseOrderEmbedding P (WithTop P) where
  embedding := WithTop.coeOrderHom
  dense_range x := by
    cases x with
    | top => let ⟨p⟩ := ‹Nonempty P›; exact ⟨(p : WithTop P), ⟨p, rfl⟩, le_top⟩
    | coe p => exact ⟨(p : WithTop P), ⟨p, rfl⟩, le_rfl⟩

@[simp] theorem withTopCoeDenseOrderEmbedding_embedding [Nonempty P] :
    (withTopCoeDenseOrderEmbedding P).embedding = WithTop.coeOrderHom := by rfl

@[simp] theorem compatible_withTop_coe_iff {p q : P} :
    Compatible (p : WithTop P) (q : WithTop P) ↔ Compatible p q :=
  letI : Nonempty P := ⟨p⟩
  (withTopCoeDenseOrderEmbedding P).compatible_embedding_iff p q

@[simp] theorem sepLE_withTop_coe_iff {p q : P} :
    SepLE (p : WithTop P) (q : WithTop P) ↔ SepLE p q :=
  letI : Nonempty P := ⟨p⟩
  (withTopCoeDenseOrderEmbedding P).sepLE_embedding_iff p q

@[simp] theorem compatible_withTop_top_left {x : WithTop P} : Compatible (⊤ : WithTop P) x :=
  compatible_iff.2 ⟨x, le_top, le_rfl⟩

@[simp] theorem compatible_withTop_top_right {x : WithTop P} : Compatible x (⊤ : WithTop P) :=
  compatible_iff.2 ⟨x, le_rfl, le_top⟩

/-- A filter on `WithTop P` that contains at least one non-top condition satisfies
`InterRangeCoinitialInFilter` for `withTopCoeDenseOrderEmbedding P`. -/
theorem interRangeCoinitialInFilter_withTopCoeDenseOrderEmbedding {H : Order.PFilter (WithTop P)}
    (hH : ∃ p : P, (p : WithTop P) ∈ H) :
    haveI : Nonempty P := ⟨hH.choose⟩
    (withTopCoeDenseOrderEmbedding P).InterRangeCoinitialInFilter H := by
  have : Nonempty P := ⟨hH.choose⟩
  rw [DenseOrderEmbedding.interRangeCoinitialInFilter_iff]
  intro q hqH
  cases q with
  | top => let ⟨p, hpH⟩ := hH; exact ⟨p, hpH, le_top⟩
  | coe p => exact ⟨p, hqH, le_rfl⟩

end WeakestCondition

section Atomlessness

variable {P : Type u} {Q : Type v}

/-- A forcing preorder is **atomless** when every condition has two incompatible
strengthenings. -/
def IsAtomless (P : Type u) [LE P] : Prop := ∀ p : P, ∃ q ≤ p, ∃ r ≤ p, ¬ Compatible q r

theorem isAtomless_iff [LE P] :
    IsAtomless P ↔ ∀ p : P, ∃ q ≤ p, ∃ r ≤ p, ¬ Compatible q r := Iff.rfl

/-- In an atomless forcing preorder, the complement of every filter is dense and lower. -/
theorem IsAtomless.isCoinitial_compl_and_isLowerSet [Preorder P] (h : IsAtomless P)
    (G : Order.PFilter P) : IsCoinitial ((G : Set P)ᶜ) ∧ IsLowerSet ((G : Set P)ᶜ) := by
  refine ⟨fun p ↦ ?_, fun _ _ hle hnotmem hmem ↦ hnotmem (G.mem_of_le hle hmem)⟩
  obtain ⟨q, hqp, r, hrp, hincomp⟩ := isAtomless_iff.1 h p
  by_cases hqG : q ∈ G
  · exact ⟨r, fun hrG ↦ hincomp (Compatible.of_mem_filter hqG hrG), hrp⟩
  · exact ⟨q, hqG, hqp⟩

/-- Atomlessness is invariant under dense order embeddings. -/
theorem DenseOrderEmbedding.isAtomless_iff [Preorder P] [Preorder Q]
    (e : DenseOrderEmbedding P Q) : IsAtomless P ↔ IsAtomless Q := by
  simp only [TauCeti.Forcing.isAtomless_iff]
  refine ⟨fun h x ↦ ?_, fun h p ↦ ?_⟩
  · obtain ⟨_, ⟨p, rfl⟩, hpx⟩ := e.dense_range x
    obtain ⟨q, hqp, r, hrp, hincomp⟩ := h p
    exact ⟨e.embedding q, (e.embedding.monotone hqp).trans hpx,
      e.embedding r, (e.embedding.monotone hrp).trans hpx,
      fun hc ↦ hincomp ((e.compatible_embedding_iff q r).1 hc)⟩
  · obtain ⟨y, hyp, z, hzp, hincomp⟩ := h (e.embedding p)
    obtain ⟨_, ⟨q, rfl⟩, hqy⟩ := e.dense_range y
    obtain ⟨_, ⟨r, rfl⟩, hrz⟩ := e.dense_range z
    refine ⟨q, e.embedding.map_rel_iff.1 (hqy.trans hyp),
      r, e.embedding.map_rel_iff.1 (hrz.trans hzp), fun hc ↦ ?_⟩
    exact hincomp (((e.compatible_embedding_iff q r).2 hc).mono hqy hrz)

/-- Atomlessness is invariant under passing to the separative preorder. -/
theorem isAtomless_sepPreorder_iff [Preorder P] :
    IsAtomless (SepPreorder P) ↔ IsAtomless P := by
  simp only [isAtomless_iff]
  refine ⟨fun h p ↦ ?_, fun h ⟨p⟩ ↦ ?_⟩
  · obtain ⟨⟨q⟩, hqp, ⟨r⟩, hrp, hincomp⟩ := h (SepPreorder.mk p)
    obtain ⟨q', hq'q, hq'p⟩ := compatible_iff.1
      (sepLE_iff.1 (SepPreorder.mk_le_mk_iff.1 hqp) q le_rfl)
    obtain ⟨r', hr'r, hr'p⟩ := compatible_iff.1
      (sepLE_iff.1 (SepPreorder.mk_le_mk_iff.1 hrp) r le_rfl)
    exact ⟨q', hq'p, r', hr'p, fun hc ↦ hincomp ((SepPreorder.compatible_mk_iff q r).2
      (hc.mono hq'q hr'r))⟩
  · obtain ⟨q, hqp, r, hrp, hincomp⟩ := h p
    exact ⟨SepPreorder.mk q, SepPreorder.mk_le_mk_iff.2 (sepLE_of_le hqp),
      SepPreorder.mk r, SepPreorder.mk_le_mk_iff.2 (sepLE_of_le hrp),
      fun hc ↦ hincomp ((SepPreorder.compatible_mk_iff q r).1 hc)⟩

/-- Atomlessness is invariant under passing to the separative quotient. -/
theorem isAtomless_sepQuot_iff [Preorder P] : IsAtomless (SepQuot P) ↔ IsAtomless P := by
  rw [← isAtomless_sepPreorder_iff (P := P)]
  simp only [isAtomless_iff]
  refine ⟨fun h ⟨p⟩ ↦ ?_, fun h ↦ SepQuot.induction fun p ↦ ?_⟩
  · obtain ⟨y, hyp, z, hzp, hincomp⟩ := h (toSepQuot p)
    induction y using SepQuot.induction with | h q =>
    induction z using SepQuot.induction with | h r =>
    exact ⟨SepPreorder.mk q, toSepQuot_le_toSepQuot_iff.1 hyp, SepPreorder.mk r,
      toSepQuot_le_toSepQuot_iff.1 hzp, fun hc ↦ hincomp
        ((compatible_toSepQuot_iff q r).2 ((SepPreorder.compatible_mk_iff q r).1 hc))⟩
  · obtain ⟨⟨q⟩, hqp, ⟨r⟩, hrp, hincomp⟩ := h (SepPreorder.mk p)
    exact ⟨toSepQuot q, toSepQuot_le_toSepQuot_iff.2 hqp, toSepQuot r,
      toSepQuot_le_toSepQuot_iff.2 hrp, fun hc ↦ hincomp
        ((SepPreorder.compatible_mk_iff q r).2 ((compatible_toSepQuot_iff q r).1 hc))⟩

/-- Adjoining a weakest condition preserves and reflects atomlessness on nonempty preorders. -/
theorem isAtomless_withTop_iff [Preorder P] [Nonempty P] :
    IsAtomless (WithTop P) ↔ IsAtomless P := (withTopCoeDenseOrderEmbedding P).isAtomless_iff.symm

/-- Atomlessness passes to restrictions below any condition. -/
theorem IsAtomless.Iic [Preorder P] (h : IsAtomless P) (p₀ : P) : IsAtomless (Set.Iic p₀) := by
  intro a
  obtain ⟨q, hqa, r, hra, hincomp⟩ := isAtomless_iff.1 h a.val
  exact ⟨⟨q, hqa.trans a.property⟩, Subtype.coe_le_coe.1 hqa,
    ⟨r, hra.trans a.property⟩, Subtype.coe_le_coe.1 hra, fun hc ↦ hincomp (compatible_Iic_iff.1 hc)⟩

/-- A forcing preorder is atomless if and only if every principal restriction `Set.Iic p₀` is
atomless. -/
theorem isAtomless_iff_forall_Iic [Preorder P] :
    IsAtomless P ↔ ∀ p₀ : P, IsAtomless (Set.Iic p₀) := by
  refine ⟨fun h p₀ ↦ h.Iic p₀, fun h p ↦ ?_⟩
  obtain ⟨q, hqp, r, hrp, hincomp⟩ := isAtomless_iff.1 (h p) ⟨p, le_rfl⟩
  exact ⟨q.val, Subtype.coe_le_coe.2 hqp, r.val, Subtype.coe_le_coe.2 hrp,
    fun hc ↦ hincomp (compatible_Iic_iff.2 hc)⟩

end Atomlessness

end TauCeti.Forcing

namespace OrderIso

open TauCeti.Forcing

variable {P : Type u} {Q : Type v} [Preorder P] [Preorder Q]

/-- Every order isomorphism induces a dense order embedding. -/
def toDenseOrderEmbedding (e : P ≃o Q) : DenseOrderEmbedding P Q where
  embedding := e.toOrderEmbedding
  dense_range q := ⟨q, ⟨e.symm q, by simp⟩, le_rfl⟩

@[simp] theorem toDenseOrderEmbedding_embedding (e : P ≃o Q) :
    e.toDenseOrderEmbedding.embedding = e.toOrderEmbedding := by rfl

/-- Mapping a filter forward along `e.toDenseOrderEmbedding` agrees with `e.mapPFilter`. -/
@[simp] theorem toDenseOrderEmbedding_mapFilter (e : P ≃o Q) (G : Order.PFilter P) :
    e.toDenseOrderEmbedding.mapFilter G = e.mapPFilter G := by
  rw [DenseOrderEmbedding.mapFilter, toDenseOrderEmbedding_embedding, mapPFilter_apply]

/-- An order isomorphism preserves and reflects compatibility. -/
@[simp]
theorem compatible_map_iff (e : P ≃o Q) (p q : P) : Compatible (e p) (e q) ↔ Compatible p q :=
  e.toDenseOrderEmbedding.compatible_embedding_iff p q

/-- An order isomorphism preserves and reflects `SepLE`. -/
@[simp] theorem sepLE_map_iff (e : P ≃o Q) (p q : P) : SepLE (e p) (e q) ↔ SepLE p q :=
  e.toDenseOrderEmbedding.sepLE_embedding_iff p q

/-- A set is predense in `P` if and only if its image under `e` is predense in `Q`. -/
theorem isPredense_image_iff (e : P ≃o Q) {A : Set P} : IsPredense (e '' A) ↔ IsPredense A :=
  e.toDenseOrderEmbedding.isPredense_image_iff

/-- A set is a maximal `Compatible`-antichain in `P` if and only if its image under `e` is one
in `Q`. -/
theorem isMaxAntichain_compatible_image_iff (e : P ≃o Q) {A : Set P} :
    IsMaxAntichain Compatible (e '' A) ↔ IsMaxAntichain Compatible A :=
  e.toDenseOrderEmbedding.isMaxAntichain_compatible_image_iff

/-- Separativity is invariant under order isomorphisms. -/
theorem isSeparative_iff (e : P ≃o Q) : IsSeparative P ↔ IsSeparative Q := by
  simp only [TauCeti.Forcing.isSeparative_iff]
  refine ⟨fun h q₁ q₂ hq ↦ ?_, fun h p₁ p₂ hp ↦ ?_⟩
  · rw [← e.apply_symm_apply q₁, ← e.apply_symm_apply q₂, e.sepLE_map_iff] at hq
    exact e.symm.map_rel_iff.1 (h (e.symm q₁) (e.symm q₂) hq)
  · rw [← e.sepLE_map_iff] at hp
    exact e.map_rel_iff.1 (h (e p₁) (e p₂) hp)

/-- Transporting a filter along an order isomorphism `e` preserves and reflects `GenericFor`,
replacing each test `D ∈ 𝒟` by its image `e '' D`. -/
theorem genericFor_mapPFilter_iff (e : P ≃o Q) {𝒟 : Set (Set P)} {G : Order.PFilter P} :
    GenericFor (Set.image e '' 𝒟) (e.mapPFilter G) ↔ GenericFor 𝒟 G :=
  genericFor_image_iff_of_coe_eq_preimage (Set.ext fun p ↦ by simp)

/-- Atomlessness is invariant under order isomorphisms. -/
theorem isAtomless_iff (e : P ≃o Q) : IsAtomless P ↔ IsAtomless Q :=
  e.toDenseOrderEmbedding.isAtomless_iff

end OrderIso
