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
  `P ↪o Q` with coinitial range. It preserves and reflects compatibility, transports filters
  forward by upward closure (`DenseOrderEmbedding.mapFilter`), pulls dense tests back
  (`DenseOrderEmbedding.pullTest`), and pulls filters back under the local range condition
  `∀ q ∈ H, ∃ p, e.embedding p ∈ H ∧ e.embedding p ≤ q` (`DenseOrderEmbedding.pullFilter`).
  Meeting the range once is insufficient; the local range condition follows from being generic
  for the dense decision tests `DenseOrderEmbedding.localRangeTests`.
* **Separative preorder and antisymmetric quotient.** The separative preorder
  `TauCeti.Forcing.SepLE p q` holds when every strengthening of `p` is compatible with `q`,
  equivalently when every condition compatible with `p` is compatible with `q`
  (`TauCeti.Forcing.sepLE_iff_forall_compatible`). Its antisymmetric quotient
  `TauCeti.Forcing.SepQuot P` is a separative partial order preserving and reflecting
  compatibility, and admits a filter correspondence with `P` (unconditional when `P` is
  separative, and in general mediated by the explicit dense separation tests
  `TauCeti.Forcing.sepTests` and pair-witness tests `TauCeti.Forcing.sepQuotPairTests`).
* **Restrictions, weakest condition, order isomorphisms, and atomlessness.** Compatibility,
  coinitiality, and filters transfer between `P`, principal lower intervals `Set.Iic p₀`, the
  addition of a weakest condition `WithTop P`, and order-isomorphic preorders. Atomlessness
  (`TauCeti.Forcing.IsAtomless`) means every condition has two incompatible extensions; it forces
  the complement of every filter to be dense and lower
  (`IsAtomless.isCoinitial_compl_and_isLowerSet`) and is invariant under dense order embeddings,
  order isomorphisms, separative quotients, and adding a weakest condition (on nonempty
  preorders).

## References

* K. Kunen, *Set Theory*, 2011, Chapter VII: separative quotients, dense embeddings, and
  atomlessness.
* Dense embedding and separative quotient interface inspired in part by C. Freer's
  `cameronfreer/forcing` (Apache-2.0).
-/

public section

open Set

universe u v w

namespace TauCeti.Forcing

section DenseOrderEmbedding

variable {P : Type u} {Q : Type v} [Preorder P] [Preorder Q]

/-- An order embedding between forcing preorders with coinitial (dense) range. -/
structure DenseOrderEmbedding (P : Type u) (Q : Type v) [Preorder P] [Preorder Q] where
  /-- The underlying order embedding. -/
  embedding : P ↪o Q
  /-- Every condition in `Q` has a strengthening in the range of `embedding`. -/
  dense_range : IsCoinitial (Set.range embedding)

namespace DenseOrderEmbedding

@[ext]
theorem ext {e₁ e₂ : DenseOrderEmbedding P Q} (h : ∀ p, e₁.embedding p = e₂.embedding p) :
    e₁ = e₂ := by
  cases e₁
  cases e₂
  congr 1
  exact RelEmbedding.ext h

/-- The identity dense order embedding on a preorder. -/
def id (P : Type u) [Preorder P] : DenseOrderEmbedding P P where
  embedding := RelEmbedding.refl (· ≤ ·)
  dense_range q := ⟨q, ⟨q, rfl⟩, le_rfl⟩

@[simp]
theorem id_embedding : (DenseOrderEmbedding.id P).embedding = RelEmbedding.refl (· ≤ ·) :=
  (rfl)

theorem id_apply (p : P) : (DenseOrderEmbedding.id P).embedding p = p :=
  (rfl)

/-- Composition of dense order embeddings. -/
def comp {R : Type w} [Preorder R] (f : DenseOrderEmbedding Q R)
    (e : DenseOrderEmbedding P Q) : DenseOrderEmbedding P R where
  embedding := e.embedding.trans f.embedding
  dense_range r := by
    obtain ⟨_, ⟨q, rfl⟩, hqr⟩ := f.dense_range r
    obtain ⟨_, ⟨p, rfl⟩, hpq⟩ := e.dense_range q
    exact ⟨f.embedding (e.embedding p), ⟨p, rfl⟩, (f.embedding.monotone hpq).trans hqr⟩

@[simp]
theorem comp_embedding {R : Type w} [Preorder R] (f : DenseOrderEmbedding Q R)
    (e : DenseOrderEmbedding P Q) :
    (f.comp e).embedding = e.embedding.trans f.embedding :=
  (rfl)

theorem comp_apply {R : Type w} [Preorder R] (f : DenseOrderEmbedding Q R)
    (e : DenseOrderEmbedding P Q) (p : P) :
    (f.comp e).embedding p = f.embedding (e.embedding p) :=
  (rfl)

@[simp]
theorem comp_id (e : DenseOrderEmbedding P Q) : e.comp (DenseOrderEmbedding.id P) = e :=
  ext fun _ ↦ rfl

@[simp]
theorem id_comp (e : DenseOrderEmbedding P Q) : (DenseOrderEmbedding.id Q).comp e = e :=
  ext fun _ ↦ rfl

variable (e : DenseOrderEmbedding P Q)

/-- A dense order embedding preserves and reflects compatibility. -/
@[simp]
theorem compatible_embedding_iff (p q : P) :
    Compatible (e.embedding p) (e.embedding q) ↔ Compatible p q := by
  rw [compatible_iff, compatible_iff]
  refine ⟨fun ⟨s, hsp, hsq⟩ ↦ ?_, fun ⟨r, hrp, hrq⟩ ↦ ?_⟩
  · obtain ⟨_, ⟨r, rfl⟩, hrs⟩ := e.dense_range s
    exact ⟨r, e.embedding.map_rel_iff.1 (hrs.trans hsp),
      e.embedding.map_rel_iff.1 (hrs.trans hsq)⟩
  · exact ⟨e.embedding r, e.embedding.monotone hrp, e.embedding.monotone hrq⟩

/-- Forward filter transport along a dense order embedding, defined as the upward closure of the
image. -/
def mapFilter (G : Order.PFilter P) : Order.PFilter Q :=
  G.map e.embedding.toOrderHom

/-- The underlying set of `e.mapFilter G` is the upward closure of `e.embedding '' G`. -/
theorem coe_mapFilter (G : Order.PFilter P) :
    (e.mapFilter G : Set Q) = upperClosure (e.embedding '' (G : Set P)) :=
  Order.PFilter.coe_map e.embedding.toOrderHom G

@[simp]
theorem mem_mapFilter_iff (G : Order.PFilter P) (q : Q) :
    q ∈ e.mapFilter G ↔ ∃ p ∈ G, e.embedding p ≤ q :=
  Order.PFilter.mem_map_iff _ _ _

theorem embedding_mem_mapFilter_iff (G : Order.PFilter P) (p : P) :
    e.embedding p ∈ e.mapFilter G ↔ p ∈ G :=
  Order.PFilter.apply_mem_map_iff _ _ _

/-- Pull a test set in `Q` back to `P` after closing it under strengthening. -/
def pullTest (D : Set Q) : Set P :=
  e.embedding ⁻¹' (lowerClosure D : Set Q)

@[simp]
theorem mem_pullTest_iff (D : Set Q) (p : P) :
    p ∈ e.pullTest D ↔ ∃ q ∈ D, e.embedding p ≤ q :=
  Iff.rfl

theorem pullTest_isLowerSet (D : Set Q) : IsLowerSet (e.pullTest D) :=
  (lowerClosure D).lower.preimage e.embedding.monotone

/-- **Transport of dense tests:** the pullback of a dense test along a dense order embedding is
dense. -/
theorem pullTest_isCoinitial {D : Set Q} (hD : IsCoinitial D) : IsCoinitial (e.pullTest D) := by
  intro p
  obtain ⟨q, hqD, hqp⟩ := hD (e.embedding p)
  obtain ⟨_, ⟨r, rfl⟩, hrq⟩ := e.dense_range q
  exact ⟨r, ⟨q, hqD, hrq⟩, e.embedding.map_rel_iff.1 (hrq.trans hqp)⟩

/-- Forward filter transport along `e` preserves and reflects genericity relative to `pullTest`. -/
theorem genericFor_mapFilter_iff (𝒟 : Set (Set Q)) (G : Order.PFilter P) :
    GenericFor 𝒟 (e.mapFilter G) ↔ GenericFor (e.pullTest '' 𝒟) G :=
  genericFor_map_iff e.embedding.toOrderHom 𝒟 G

/-- The local-range decision test at `q : Q`: conditions strengthening `q` from the range of
`e.embedding`, or incompatible with `q`. -/
def localRangeTest (q : Q) : Set Q :=
  {r : Q | (∃ p, e.embedding p = r ∧ r ≤ q) ∨ ¬ Compatible r q}

@[simp]
theorem mem_localRangeTest_iff (q r : Q) :
    r ∈ e.localRangeTest q ↔ (∃ p, e.embedding p = r ∧ r ≤ q) ∨ ¬ Compatible r q :=
  Iff.rfl

/-- The family of all local-range decision tests for `e`. -/
def localRangeTests : Set (Set Q) :=
  Set.range e.localRangeTest

/-- Every condition `q : Q` defines a dense local-range decision test. -/
theorem isCoinitial_localRangeTest (q : Q) :
    IsCoinitial (e.localRangeTest q) := by
  intro x
  by_cases hcomp : Compatible x q
  · obtain ⟨y, hyx, hyq⟩ := compatible_iff.1 hcomp
    obtain ⟨_, ⟨p, rfl⟩, hpy⟩ := e.dense_range y
    exact ⟨e.embedding p, Or.inl ⟨p, rfl, hpy.trans hyq⟩, hpy.trans hyx⟩
  · exact ⟨x, Or.inr hcomp, le_rfl⟩

/-- Meeting all local-range decision tests implies the local range condition on `H`. -/
theorem exists_embedding_mem_le_of_genericFor {H : Order.PFilter Q}
    (hgen : GenericFor e.localRangeTests H) :
    ∀ q ∈ H, ∃ p, e.embedding p ∈ H ∧ e.embedding p ≤ q := by
  intro q hqH
  obtain ⟨r, hrH, ⟨p, rfl, hrq⟩ | hincomp⟩ :=
    (genericFor_iff.1 hgen) (e.localRangeTest q) ⟨q, rfl⟩
  · exact ⟨p, hrH, hrq⟩
  · exact absurd (Compatible.of_mem_filter hrH hqH) hincomp

/-- A forward-transported filter automatically satisfies the local range condition. -/
theorem exists_embedding_mem_le_mapFilter (G : Order.PFilter P) :
    ∀ q ∈ e.mapFilter G, ∃ p, e.embedding p ∈ e.mapFilter G ∧ e.embedding p ≤ q := by
  intro q hq
  obtain ⟨p, hpG, hpq⟩ := (e.mem_mapFilter_iff G q).1 hq
  exact ⟨p, (e.embedding_mem_mapFilter_iff G p).2 hpG, hpq⟩

/-- Reverse filter transport along `e` under the local range condition. -/
def pullFilter (H : Order.PFilter Q)
    (hloc : ∀ q ∈ H, ∃ p, e.embedding p ∈ H ∧ e.embedding p ≤ q) : Order.PFilter P :=
  H.comap e.embedding.toOrderHom
    (let ⟨q, hqH⟩ := H.nonempty; let ⟨p, hpH, _⟩ := hloc q hqH; ⟨p, hpH⟩)
    (fun p₁ hp₁ p₂ hp₂ ↦ by
      obtain ⟨q, hqH, hq₁, hq₂⟩ := H.directed _ hp₁ _ hp₂
      obtain ⟨r, hrH, hrq⟩ := hloc q hqH
      exact ⟨r, hrH, e.embedding.map_rel_iff.1 (hrq.trans hq₁),
        e.embedding.map_rel_iff.1 (hrq.trans hq₂)⟩)

@[simp]
theorem coe_pullFilter (H : Order.PFilter Q)
    (hloc : ∀ q ∈ H, ∃ p, e.embedding p ∈ H ∧ e.embedding p ≤ q) :
    (e.pullFilter H hloc : Set P) = e.embedding ⁻¹' (H : Set Q) :=
  Order.PFilter.coe_comap e.embedding.toOrderHom H _ _

@[simp]
theorem mem_pullFilter_iff (H : Order.PFilter Q)
    (hloc : ∀ q ∈ H, ∃ p, e.embedding p ∈ H ∧ e.embedding p ≤ q) (p : P) :
    p ∈ e.pullFilter H hloc ↔ e.embedding p ∈ H :=
  Order.PFilter.mem_comap_iff e.embedding.toOrderHom H _ _ p

/-- Pulling back a filter `H` along `e` under the local range condition and then mapping forward
recovers `H`. -/
theorem mapFilter_pullFilter (H : Order.PFilter Q)
    (hloc : ∀ q ∈ H, ∃ p, e.embedding p ∈ H ∧ e.embedding p ≤ q) :
    e.mapFilter (e.pullFilter H hloc) = H :=
  Order.PFilter.map_comap e.embedding.toOrderHom H _ _ hloc

/-- Mapping a filter `G` forward along `e` and then pulling back recovers `G`. -/
theorem pullFilter_mapFilter (G : Order.PFilter P) :
    e.pullFilter (e.mapFilter G) (e.exists_embedding_mem_le_mapFilter G) = G :=
  Order.PFilter.comap_map e.embedding.toOrderHom G _ _
    (fun p hp ↦ (e.embedding_mem_mapFilter_iff G p).1 hp)

/-- Reverse filter transport along `e` under the local range condition preserves and reflects
genericity relative to `pullTest`. -/
theorem genericFor_pullFilter_iff (𝒟 : Set (Set Q)) (H : Order.PFilter Q)
    (hloc : ∀ q ∈ H, ∃ p, e.embedding p ∈ H ∧ e.embedding p ≤ q) :
    GenericFor 𝒟 H ↔ GenericFor (e.pullTest '' 𝒟) (e.pullFilter H hloc) := by
  rw [← e.genericFor_mapFilter_iff, e.mapFilter_pullFilter]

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

end DenseOrderEmbedding

end DenseOrderEmbedding

/-! ### Separative preorder and antisymmetric quotient -/

section Separative

variable {P : Type u}

/-- The **separative preorder** `p ≤* q`: every strengthening of `p` is compatible with `q`. -/
def SepLE [LE P] (p q : P) : Prop :=
  ∀ r ≤ p, Compatible r q

theorem sepLE_iff [LE P] {p q : P} : SepLE p q ↔ ∀ r ≤ p, Compatible r q :=
  Iff.rfl

theorem Compatible.of_sepLE_left [Preorder P] {p₁ p₂ q : P} (h : Compatible p₁ q)
    (hp : SepLE p₁ p₂) : Compatible p₂ q := by
  obtain ⟨r, hrp₁, hrq⟩ := compatible_iff.1 h
  obtain ⟨s, hsr, hsp₂⟩ := compatible_iff.1 (sepLE_iff.1 hp r hrp₁)
  exact compatible_iff.2 ⟨s, hsp₂, hsr.trans hrq⟩

theorem Compatible.of_sepLE_right [Preorder P] {p q₁ q₂ : P} (h : Compatible p q₁)
    (hq : SepLE q₁ q₂) : Compatible p q₂ :=
  (h.symm.of_sepLE_left hq).symm

/-- Universal characterization of `SepLE` by compatibility tests: `p ≤* q` if and only if every
condition compatible with `p` is compatible with `q`. -/
theorem sepLE_iff_forall_compatible [Preorder P] {p q : P} :
    SepLE p q ↔ ∀ r, Compatible r p → Compatible r q :=
  ⟨fun h _ hc ↦ hc.of_sepLE_right h, fun h r hrp ↦ h r (compatible_of_le hrp)⟩

theorem sepLE_refl [Preorder P] (p : P) : SepLE p p :=
  fun _ hrp ↦ compatible_of_le hrp

theorem sepLE_trans [Preorder P] {p q r : P} (hpq : SepLE p q) (hqr : SepLE q r) :
    SepLE p r :=
  sepLE_iff_forall_compatible.2 fun s hs ↦
    sepLE_iff_forall_compatible.1 hqr s (sepLE_iff_forall_compatible.1 hpq s hs)

theorem sepLE_of_le [Preorder P] {p q : P} (h : p ≤ q) : SepLE p q :=
  fun _ hrp ↦ compatible_of_le (hrp.trans h)

/-- Two conditions above a common `SepLE`-strengthening are compatible. -/
theorem SepLE.compatible [Preorder P] {w a b : P} (ha : SepLE w a) (hb : SepLE w b) :
    Compatible a b :=
  (sepLE_iff.1 hb w le_rfl).of_sepLE_left ha

/-- Two conditions `SepLE`-above `x` admit a common strengthening below `x`. -/
theorem SepLE.exists_le_le_le [Preorder P] {x a b : P} (ha : SepLE x a) (hb : SepLE x b) :
    ∃ r ≤ x, r ≤ a ∧ r ≤ b := by
  obtain ⟨s, hsx, hsa⟩ := compatible_iff.1 (sepLE_iff.1 ha x le_rfl)
  obtain ⟨r, hrs, hrb⟩ := compatible_iff.1 (sepLE_iff.1 hb s hsx)
  exact ⟨r, hrs.trans hsx, hrs.trans hsa, hrb⟩

/-- A preorder is **separative** when `SepLE p q` implies `p ≤ q`. -/
def IsSeparative (P : Type u) [LE P] : Prop :=
  ∀ p q : P, SepLE p q → p ≤ q

theorem isSeparative_iff [LE P] : IsSeparative P ↔ ∀ p q : P, SepLE p q → p ≤ q :=
  Iff.rfl

theorem isSeparative_iff_sepLE_iff_le [Preorder P] :
    IsSeparative P ↔ ∀ p q : P, SepLE p q ↔ p ≤ q :=
  ⟨fun h p q ↦ ⟨h p q, sepLE_of_le⟩, fun h p q ↦ (h p q).1⟩

/-- Wrapper equipping `P` with its separative preorder `SepLE`. -/
@[ext]
structure SepPreorder (P : Type u) where
  /-- Unpack a condition from `SepPreorder P`. -/
  val : P

namespace SepPreorder

@[simp]
theorem val_mk (p : P) : (SepPreorder.mk p).val = p :=
  rfl

@[simp]
theorem mk_val (a : SepPreorder P) : SepPreorder.mk a.val = a :=
  rfl

instance [Preorder P] : Preorder (SepPreorder P) where
  le a b := SepLE a.val b.val
  le_refl a := sepLE_refl a.val
  le_trans _ _ _ := sepLE_trans

theorem le_iff [Preorder P] {a b : SepPreorder P} : a ≤ b ↔ SepLE a.val b.val :=
  Iff.rfl

@[simp]
theorem mk_le_mk_iff [Preorder P] {p q : P} :
    SepPreorder.mk p ≤ SepPreorder.mk q ↔ SepLE p q :=
  Iff.rfl

/-- Canonical monotone map from `P` to `SepPreorder P`. -/
def toSepPreorder (P : Type u) [Preorder P] : P →o SepPreorder P where
  toFun := SepPreorder.mk
  monotone' _ _ h := sepLE_of_le h

@[simp]
theorem toSepPreorder_apply [Preorder P] (p : P) :
    toSepPreorder P p = SepPreorder.mk p := by
  rfl

/-- Compatibility in `SepPreorder P` agrees with compatibility in `P`. -/
@[simp]
theorem compatible_mk_iff [Preorder P] (p q : P) :
    Compatible (SepPreorder.mk p) (SepPreorder.mk q) ↔ Compatible p q := by
  rw [compatible_iff, compatible_iff]
  refine ⟨fun ⟨⟨_⟩, hrp, hrq⟩ ↦ ?_, fun ⟨r, hrp, hrq⟩ ↦
    ⟨⟨r⟩, sepLE_of_le hrp, sepLE_of_le hrq⟩⟩
  exact compatible_iff.1 (SepLE.compatible (mk_le_mk_iff.1 hrp) (mk_le_mk_iff.1 hrq))

theorem isSeparative [Preorder P] : IsSeparative (SepPreorder P) := fun ⟨_⟩ ⟨q⟩ hpq r hrp ↦
  (compatible_mk_iff r q).1 ((le_iff.1 hpq) ⟨r⟩ (mk_le_mk_iff.2 (sepLE_of_le hrp)))

end SepPreorder

/-- The separation decision test at `q : P`: conditions strengthening `q` or incompatible with
`q`. -/
def sepTest [LE P] (q : P) : Set P :=
  {r : P | r ≤ q ∨ ¬ Compatible r q}

@[simp]
theorem mem_sepTest_iff [LE P] (q r : P) : r ∈ sepTest q ↔ r ≤ q ∨ ¬ Compatible r q :=
  Iff.rfl

/-- The family of all separation decision tests on `P`. -/
def sepTests (P : Type u) [LE P] : Set (Set P) :=
  Set.range (sepTest (P := P))

/-- The antisymmetric separative quotient of a preorder `P`. -/
abbrev SepQuot (P : Type u) [Preorder P] :=
  Antisymmetrization (SepPreorder P) (· ≤ ·)

section SepQuot

variable [Preorder P]

/-- Canonical quotient map from `P` to its separative quotient `SepQuot P`. -/
def toSepQuot (p : P) : SepQuot P :=
  toAntisymmetrization (· ≤ ·) (SepPreorder.mk p)

theorem toSepQuot_surjective : Function.Surjective (toSepQuot (P := P)) :=
  fun x ↦ Quot.inductionOn x fun ⟨p⟩ ↦ ⟨p, rfl⟩

@[elab_as_elim]
theorem sepQuot_ind {motive : SepQuot P → Prop} (h : ∀ p, motive (toSepQuot p))
    (x : SepQuot P) : motive x :=
  Antisymmetrization.ind (· ≤ ·) (fun ⟨p⟩ ↦ h p) x

@[simp]
theorem toSepQuot_le_toSepQuot_iff {p q : P} : toSepQuot p ≤ toSepQuot q ↔ SepLE p q :=
  toAntisymmetrization_le_toAntisymmetrization_iff

theorem toSepQuot_eq_iff {p q : P} : toSepQuot p = toSepQuot q ↔ SepLE p q ∧ SepLE q p := by
  simp [le_antisymm_iff]

theorem toSepQuot_monotone : Monotone (toSepQuot (P := P)) :=
  fun _ _ h ↦ toSepQuot_le_toSepQuot_iff.2 (sepLE_of_le h)

/-- Canonical monotone quotient map from `P` to `SepQuot P`. -/
def toSepQuotOrderHom (P : Type u) [Preorder P] : P →o SepQuot P where
  toFun := toSepQuot
  monotone' := toSepQuot_monotone

@[simp]
theorem toSepQuotOrderHom_apply (p : P) : toSepQuotOrderHom P p = toSepQuot p := by
  rfl

theorem isCoinitial_image_toSepQuot {D : Set P} (hD : IsCoinitial D) :
    IsCoinitial (toSepQuot '' D) :=
  IsCofinal.image (α := Pᵒᵈ) (β := (SepQuot P)ᵒᵈ) hD toSepQuot_monotone.dual
    (fun x ↦ let ⟨p, hp⟩ := toSepQuot_surjective x; ⟨toSepQuot p, ⟨p, rfl⟩, hp.le⟩)

/-- `toSepQuot` preserves and reflects compatibility. -/
@[simp]
theorem compatible_toSepQuot_iff (p q : P) :
    Compatible (toSepQuot p) (toSepQuot q) ↔ Compatible p q := by
  rw [compatible_iff, ← SepPreorder.compatible_mk_iff p q, compatible_iff]
  refine ⟨fun ⟨x, hxp, hxq⟩ ↦ ?_, fun ⟨⟨r⟩, hrp, hrq⟩ ↦
    ⟨toSepQuot r, toSepQuot_le_toSepQuot_iff.2 hrp, toSepQuot_le_toSepQuot_iff.2 hrq⟩⟩
  induction x using sepQuot_ind with | h r =>
  exact ⟨⟨r⟩, toSepQuot_le_toSepQuot_iff.1 hxp, toSepQuot_le_toSepQuot_iff.1 hxq⟩

/-- The separative quotient is separative. -/
theorem isSeparative_sepQuot : IsSeparative (SepQuot P) := by
  intro x y hxy
  induction x using sepQuot_ind with | h p =>
  induction y using sepQuot_ind with | h q =>
  rw [toSepQuot_le_toSepQuot_iff]
  intro r hrp
  exact (compatible_toSepQuot_iff r q).1 (hxy (toSepQuot r) (toSepQuot_monotone hrp))

/-- Forward filter transport from `P` to `SepQuot P` via upward closure under `≤*`. -/
def mapFilterToSepQuot (G : Order.PFilter P) : Order.PFilter (SepQuot P) :=
  G.map (toSepQuotOrderHom P)

@[simp]
theorem mem_mapFilterToSepQuot_iff (G : Order.PFilter P) (x : SepQuot P) :
    x ∈ mapFilterToSepQuot G ↔ ∃ p ∈ G, toSepQuot p ≤ x :=
  Order.PFilter.mem_map_iff _ _ _

/-- Every condition `q : P` defines a dense separation decision test. -/
theorem isCoinitial_sepTest (q : P) : IsCoinitial (sepTest q) := by
  intro x
  by_cases hcomp : Compatible x q
  · obtain ⟨r, hrx, hrq⟩ := compatible_iff.1 hcomp
    exact ⟨r, Or.inl hrq, hrx⟩
  · exact ⟨x, Or.inr hcomp, le_rfl⟩

private theorem preimage_mapFilterToSepQuot_eq {G : Order.PFilter P}
    (hclosed : ∀ ⦃p q : P⦄, p ∈ G → SepLE p q → q ∈ G) :
    toSepQuot ⁻¹' (mapFilterToSepQuot G : Set (SepQuot P)) = G := by
  ext q
  refine ⟨fun hq ↦ ?_, fun hqG ↦ (mem_mapFilterToSepQuot_iff G (toSepQuot q)).2 ⟨q, hqG, le_rfl⟩⟩
  obtain ⟨p, hpG, hpq⟩ := (mem_mapFilterToSepQuot_iff G (toSepQuot q)).1 hq
  exact hclosed hpG (toSepQuot_le_toSepQuot_iff.1 hpq)

/-- If `P` is separative, the preimage of `mapFilterToSepQuot G` is `G` itself. -/
theorem preimage_mapFilterToSepQuot_eq_of_isSeparative (hsep : IsSeparative P)
    (G : Order.PFilter P) :
    toSepQuot ⁻¹' (mapFilterToSepQuot G : Set (SepQuot P)) = G :=
  preimage_mapFilterToSepQuot_eq fun _ _ hpG hpq ↦ G.mem_of_le (hsep _ _ hpq) hpG

/-- In general, if `G` is generic for the separation tests `sepTests P`, then the preimage of
`mapFilterToSepQuot G` equals `G`. -/
theorem preimage_mapFilterToSepQuot_eq_of_genericFor {G : Order.PFilter P}
    (hgen : GenericFor (sepTests P) G) :
    toSepQuot ⁻¹' (mapFilterToSepQuot G : Set (SepQuot P)) = G :=
  preimage_mapFilterToSepQuot_eq fun p q hpG hpq ↦ by
    obtain ⟨r, hrG, hrq | hincomp⟩ := (genericFor_iff.1 hgen) (sepTest q) ⟨q, rfl⟩
    · exact G.mem_of_le hrq hrG
    · exact absurd ((Compatible.of_mem_filter hpG hrG).of_sepLE_left hpq).symm hincomp

/-- The pair-witness decision test at `(p₁, p₂)` in `SepQuot P`. -/
def sepQuotPairTest (p₁ p₂ : P) : Set (SepQuot P) :=
  {y : SepQuot P |
    (∃ r, toSepQuot r = y ∧ r ≤ p₁ ∧ r ≤ p₂) ∨
      ∀ z ≤ y, ¬ (z ≤ toSepQuot p₁ ∧ z ≤ toSepQuot p₂)}

@[simp]
theorem mem_sepQuotPairTest_iff (p₁ p₂ : P) (y : SepQuot P) :
    y ∈ sepQuotPairTest p₁ p₂ ↔
      (∃ r, toSepQuot r = y ∧ r ≤ p₁ ∧ r ≤ p₂) ∨
        ∀ z ≤ y, ¬ (z ≤ toSepQuot p₁ ∧ z ≤ toSepQuot p₂) :=
  Iff.rfl

/-- The family of all pair-witness decision tests on `SepQuot P`. -/
def sepQuotPairTests (P : Type u) [Preorder P] : Set (Set (SepQuot P)) :=
  Set.range fun p : P × P ↦ sepQuotPairTest p.1 p.2

/-- Every pair `(p₁, p₂)` defines a dense pair-witness test in `SepQuot P`. -/
theorem isCoinitial_sepQuotPairTest (p₁ p₂ : P) :
    IsCoinitial (sepQuotPairTest p₁ p₂) := by
  intro y
  by_cases h : ∀ z ≤ y, ¬ (z ≤ toSepQuot p₁ ∧ z ≤ toSepQuot p₂)
  · exact ⟨y, Or.inr h, le_rfl⟩
  · push Not at h
    obtain ⟨z, hzy, hz₁, hz₂⟩ := h
    induction z using sepQuot_ind with | h x =>
    obtain ⟨r, hrx, hr₁, hr₂⟩ := SepLE.exists_le_le_le
      (toSepQuot_le_toSepQuot_iff.1 hz₁) (toSepQuot_le_toSepQuot_iff.1 hz₂)
    exact ⟨toSepQuot r, Or.inl ⟨r, rfl, hr₁, hr₂⟩, (toSepQuot_monotone hrx).trans hzy⟩

/-- Being generic for `sepQuotPairTests P` guarantees that `toSepQuot ⁻¹' H` is downward
directed in `P`. -/
theorem exists_toSepQuot_mem_le_of_genericFor {H : Order.PFilter (SepQuot P)}
    (hgen : GenericFor (sepQuotPairTests P) H) :
    ∀ p₁ p₂, toSepQuot p₁ ∈ H → toSepQuot p₂ ∈ H →
      ∃ r, toSepQuot r ∈ H ∧ r ≤ p₁ ∧ r ≤ p₂ := by
  intro p₁ p₂ hp₁ hp₂
  obtain ⟨y, hyH, ⟨r, rfl, hr₁, hr₂⟩ | hno⟩ :=
    (genericFor_iff.1 hgen) (sepQuotPairTest p₁ p₂) ⟨(p₁, p₂), rfl⟩
  · exact ⟨r, hyH, hr₁, hr₂⟩
  · obtain ⟨z, hzH, hzy, hz₁⟩ := H.directed _ hyH _ hp₁
    obtain ⟨w, _hwH, hwz, hw₂⟩ := H.directed _ hzH _ hp₂
    exact absurd ⟨hwz.trans hz₁, hw₂⟩ (hno w (hwz.trans hzy))

/-- Pull a filter `H` on `SepQuot P` back along `toSepQuot` under the pair-witness condition. -/
def pullFilterSepQuot (H : Order.PFilter (SepQuot P))
    (hpair : ∀ p₁ p₂, toSepQuot p₁ ∈ H → toSepQuot p₂ ∈ H →
      ∃ r, toSepQuot r ∈ H ∧ r ≤ p₁ ∧ r ≤ p₂) : Order.PFilter P :=
  H.comap (toSepQuotOrderHom P)
    (let ⟨x, hxH⟩ := H.nonempty
      let ⟨p, hp⟩ := toSepQuot_surjective x; ⟨p, by rw [toSepQuotOrderHom_apply, hp]; exact hxH⟩)
    (fun p₁ hp₁ p₂ hp₂ ↦ hpair p₁ p₂ hp₁ hp₂)

@[simp]
theorem coe_pullFilterSepQuot (H : Order.PFilter (SepQuot P))
    (hpair : ∀ p₁ p₂, toSepQuot p₁ ∈ H → toSepQuot p₂ ∈ H →
      ∃ r, toSepQuot r ∈ H ∧ r ≤ p₁ ∧ r ≤ p₂) :
    (pullFilterSepQuot H hpair : Set P) = toSepQuot ⁻¹' (H : Set (SepQuot P)) :=
  Order.PFilter.coe_comap (toSepQuotOrderHom P) H _ _

@[simp]
theorem mem_pullFilterSepQuot_iff (H : Order.PFilter (SepQuot P))
    (hpair : ∀ p₁ p₂, toSepQuot p₁ ∈ H → toSepQuot p₂ ∈ H →
      ∃ r, toSepQuot r ∈ H ∧ r ≤ p₁ ∧ r ≤ p₂) (p : P) :
    p ∈ pullFilterSepQuot H hpair ↔ toSepQuot p ∈ H :=
  Order.PFilter.mem_comap_iff (toSepQuotOrderHom P) H _ _ p

/-- Pull a filter `H` on `SepQuot P` back unconditionally when `P` is separative. -/
def pullFilterSepQuotOfSeparative (hsep : IsSeparative P) (H : Order.PFilter (SepQuot P)) :
    Order.PFilter P :=
  pullFilterSepQuot H fun p₁ p₂ hp₁ hp₂ ↦ by
    obtain ⟨x, hxH, hx₁, hx₂⟩ := H.directed _ hp₁ _ hp₂
    obtain ⟨r, rfl⟩ := toSepQuot_surjective x
    exact ⟨r, hxH, hsep _ _ (toSepQuot_le_toSepQuot_iff.1 hx₁),
      hsep _ _ (toSepQuot_le_toSepQuot_iff.1 hx₂)⟩

@[simp]
theorem mem_pullFilterSepQuotOfSeparative_iff (hsep : IsSeparative P)
    (H : Order.PFilter (SepQuot P)) (p : P) :
    p ∈ pullFilterSepQuotOfSeparative hsep H ↔ toSepQuot p ∈ H :=
  mem_pullFilterSepQuot_iff H _ p

/-- Pulling back a filter `H` on `SepQuot P` under the pair-witness condition and then mapping
forward recovers `H`. -/
theorem mapFilterToSepQuot_pullFilterSepQuot (H : Order.PFilter (SepQuot P))
    (hpair : ∀ p₁ p₂, toSepQuot p₁ ∈ H → toSepQuot p₂ ∈ H →
      ∃ r, toSepQuot r ∈ H ∧ r ≤ p₁ ∧ r ≤ p₂) :
    mapFilterToSepQuot (pullFilterSepQuot H hpair) = H :=
  Order.PFilter.map_comap (toSepQuotOrderHom P) H _
    (fun p₁ hp₁ p₂ hp₂ ↦ hpair p₁ p₂ hp₁ hp₂) fun x hxH ↦
    let ⟨p, hp⟩ := toSepQuot_surjective x
    ⟨p, by rw [toSepQuotOrderHom_apply, hp]; exact hxH, hp.le⟩

/-- Mapping a separation-generic filter `G` to `SepQuot P` yields a filter whose preimage
satisfies the pair-witness directedness condition. -/
theorem exists_toSepQuot_mem_le_mapFilterToSepQuot_of_genericFor {G : Order.PFilter P}
    (hgen : GenericFor (sepTests P) G) :
    ∀ p₁ p₂, toSepQuot p₁ ∈ mapFilterToSepQuot G → toSepQuot p₂ ∈ mapFilterToSepQuot G →
      ∃ r, toSepQuot r ∈ mapFilterToSepQuot G ∧ r ≤ p₁ ∧ r ≤ p₂ := by
  intro p₁ p₂ hp₁ hp₂
  have hpre := Set.ext_iff.1 (preimage_mapFilterToSepQuot_eq_of_genericFor hgen)
  obtain ⟨r, hrG, hr₁, hr₂⟩ := G.directed p₁ ((hpre p₁).1 hp₁) p₂ ((hpre p₂).1 hp₂)
  exact ⟨r, (mem_mapFilterToSepQuot_iff G (toSepQuot r)).2 ⟨r, hrG, le_rfl⟩, hr₁, hr₂⟩

/-- Mapping a separation-generic filter `G` to `SepQuot P` and then pulling back recovers `G`. -/
theorem pullFilterSepQuot_mapFilterToSepQuot_of_genericFor {G : Order.PFilter P}
    (hgen : GenericFor (sepTests P) G) :
    pullFilterSepQuot (mapFilterToSepQuot G)
      (exists_toSepQuot_mem_le_mapFilterToSepQuot_of_genericFor hgen) = G :=
  SetLike.coe_injective <|
    (coe_pullFilterSepQuot _ _).trans (preimage_mapFilterToSepQuot_eq_of_genericFor hgen)

/-- When `P` is separative, mapping `G` to `SepQuot P` and pulling back recovers `G`. -/
theorem pullFilterSepQuotOfSeparative_mapFilterToSepQuot (hsep : IsSeparative P)
    (G : Order.PFilter P) :
    pullFilterSepQuotOfSeparative hsep (mapFilterToSepQuot G) = G :=
  SetLike.coe_injective <|
    (coe_pullFilterSepQuot _ _).trans (preimage_mapFilterToSepQuot_eq_of_isSeparative hsep G)

/-- Pulling back a filter `H` on `SepQuot P` under the pair-witness condition preserves and
reflects genericity for images under `toSepQuot`. -/
theorem genericFor_pullFilterSepQuot_iff {𝒟 : Set (Set P)} (H : Order.PFilter (SepQuot P))
    (hpair : ∀ p₁ p₂, toSepQuot p₁ ∈ H → toSepQuot p₂ ∈ H →
      ∃ r, toSepQuot r ∈ H ∧ r ≤ p₁ ∧ r ≤ p₂) :
    GenericFor 𝒟 (pullFilterSepQuot H hpair) ↔ GenericFor (Set.image toSepQuot '' 𝒟) H :=
  genericFor_comap_iff (toSepQuotOrderHom P) 𝒟 H _
    (fun p₁ hp₁ p₂ hp₂ ↦ hpair p₁ p₂ hp₁ hp₂)

/-- Mapping a separation-test-generic filter on `P` to `SepQuot P` yields a filter generic for
`sepQuotPairTests P`. -/
theorem genericFor_sepQuotPairTests_mapFilterToSepQuot {G : Order.PFilter P}
    (hgen : GenericFor (sepTests P) G) :
    GenericFor (sepQuotPairTests P) (mapFilterToSepQuot G) := by
  rw [genericFor_iff]
  rintro _ ⟨⟨p₁, p₂⟩, rfl⟩
  obtain ⟨r₁, hr₁G, hr₁p₁ | hincomp₁⟩ := (genericFor_iff.1 hgen) (sepTest p₁) ⟨p₁, rfl⟩
  · obtain ⟨r₂, hr₂G, hr₂p₂ | hincomp₂⟩ := (genericFor_iff.1 hgen) (sepTest p₂) ⟨p₂, rfl⟩
    · obtain ⟨r, hrG, hrr₁, hrr₂⟩ := G.directed r₁ hr₁G r₂ hr₂G
      exact ⟨toSepQuot r, (mem_mapFilterToSepQuot_iff G (toSepQuot r)).2 ⟨r, hrG, le_rfl⟩,
        Or.inl ⟨r, rfl, hrr₁.trans hr₁p₁, hrr₂.trans hr₂p₂⟩⟩
    · refine ⟨toSepQuot r₂, (mem_mapFilterToSepQuot_iff G (toSepQuot r₂)).2 ⟨r₂, hr₂G, le_rfl⟩,
        Or.inr fun z hzr₂ ⟨_, hzp₂⟩ ↦ ?_⟩
      induction z using sepQuot_ind with | h w =>
      exact hincomp₂ (SepLE.compatible
        (toSepQuot_le_toSepQuot_iff.1 hzr₂) (toSepQuot_le_toSepQuot_iff.1 hzp₂))
  · refine ⟨toSepQuot r₁, (mem_mapFilterToSepQuot_iff G (toSepQuot r₁)).2 ⟨r₁, hr₁G, le_rfl⟩,
      Or.inr fun z hzr₁ ⟨hzp₁, _⟩ ↦ ?_⟩
    induction z using sepQuot_ind with | h w =>
    exact hincomp₁ (SepLE.compatible
      (toSepQuot_le_toSepQuot_iff.1 hzr₁) (toSepQuot_le_toSepQuot_iff.1 hzp₁))

/-- Pulling back a pair-witness-test-generic filter on `SepQuot P` to `P` yields a filter generic
for `sepTests P`. -/
theorem genericFor_sepTests_pullFilterSepQuot {H : Order.PFilter (SepQuot P)}
    (hgen : GenericFor (sepQuotPairTests P) H) :
    GenericFor (sepTests P)
      (pullFilterSepQuot H (exists_toSepQuot_mem_le_of_genericFor hgen)) := by
  rw [genericFor_iff]
  rintro _ ⟨q, rfl⟩
  obtain ⟨x, hxH⟩ := H.nonempty
  obtain ⟨p₁, rfl⟩ := toSepQuot_surjective x
  obtain ⟨y, hyH, ⟨r, rfl, _, hrq⟩ | hno⟩ :=
    (genericFor_iff.1 hgen) (sepQuotPairTest p₁ q) ⟨(p₁, q), rfl⟩
  · exact ⟨r, (mem_pullFilterSepQuot_iff H _ r).2 hyH, Or.inl hrq⟩
  · obtain ⟨z, hzH, hzy, hzp₁⟩ := H.directed _ hyH _ hxH
    obtain ⟨r, rfl⟩ := toSepQuot_surjective z
    refine ⟨r, (mem_pullFilterSepQuot_iff H _ r).2 hzH, Or.inr fun hcomp ↦ ?_⟩
    obtain ⟨s, hsr, hsq⟩ := compatible_iff.1 hcomp
    have hsr' : toSepQuot s ≤ toSepQuot r := toSepQuot_monotone hsr
    exact hno (toSepQuot s) (hsr'.trans hzy) ⟨hsr'.trans hzp₁, toSepQuot_monotone hsq⟩

/-- Forward filter transport to `SepQuot P` preserves and reflects `GenericFor` for separation-test
generic filters. -/
theorem genericFor_mapFilterToSepQuot_iff {𝒟 : Set (Set P)} {G : Order.PFilter P}
    (hgen : GenericFor (sepTests P) G) :
    GenericFor (Set.image toSepQuot '' 𝒟) (mapFilterToSepQuot G) ↔ GenericFor 𝒟 G := by
  have h := genericFor_pullFilterSepQuot_iff (𝒟 := 𝒟) (mapFilterToSepQuot G)
    (exists_toSepQuot_mem_le_mapFilterToSepQuot_of_genericFor hgen)
  rw [pullFilterSepQuot_mapFilterToSepQuot_of_genericFor hgen] at h
  exact h.symm

end SepQuot

/-- When `P` is a separative partial order, `toSepQuot` is an order isomorphism `P ≃o SepQuot P`. -/
noncomputable def sepQuotOrderIso [PartialOrder P] (hsep : IsSeparative P) :
    P ≃o SepQuot P where
  toFun := toSepQuot
  invFun x := (ofAntisymmetrization (· ≤ ·) x).val
  left_inv p := by
    have hEq := toAntisymmetrization_ofAntisymmetrization (· ≤ ·) (toSepQuot p)
    rw [← SepPreorder.mk_val (ofAntisymmetrization (· ≤ ·) (toSepQuot p))] at hEq
    have hSep := toSepQuot_eq_iff.1 hEq
    exact le_antisymm (hsep _ _ hSep.1) (hsep _ _ hSep.2)
  right_inv x := toAntisymmetrization_ofAntisymmetrization _ x
  map_rel_iff' {p q} := toSepQuot_le_toSepQuot_iff.trans ⟨hsep p q, sepLE_of_le⟩

@[simp]
theorem sepQuotOrderIso_apply [PartialOrder P] (hsep : IsSeparative P) (p : P) :
    sepQuotOrderIso hsep p = toSepQuot p := by
  rfl

@[simp]
theorem sepQuotOrderIso_symm_apply_toSepQuot [PartialOrder P] (hsep : IsSeparative P) (p : P) :
    (sepQuotOrderIso hsep).symm (toSepQuot p) = p :=
  (sepQuotOrderIso hsep).symm_apply_apply p

end Separative

/-! ### Restriction below a condition, weakest condition, and order isomorphisms -/

section Restriction

variable {P : Type u} [Preorder P]

/-- Compatibility inside the principal down-set `Set.Iic p₀` agrees with compatibility in `P`. -/
@[simp]
theorem compatible_Iic_iff {p₀ : P} {a b : Set.Iic p₀} :
    Compatible a b ↔ Compatible a.val b.val := by
  simp only [compatible_iff]
  exact ⟨fun ⟨r, hra, hrb⟩ ↦ ⟨r.val, hra, hrb⟩,
    fun ⟨r, hra, hrb⟩ ↦ ⟨⟨r, hra.trans a.property⟩, hra, hrb⟩⟩

/-- Coinitiality in `Set.Iic p₀` corresponds to coinitiality of the image for `Set.Iic p₀`. -/
theorem isCoinitial_iff_isCoinitialFor_image_val {p₀ : P} {D : Set (Set.Iic p₀)} :
    IsCoinitial D ↔ IsCoinitialFor (Set.Iic p₀) (Subtype.val '' D) := by
  refine ⟨fun h q hq ↦ ?_, fun h q ↦ ?_⟩
  · obtain ⟨r, hrD, hrq⟩ := h ⟨q, hq⟩
    exact ⟨r.val, mem_image_of_mem _ hrD, hrq⟩
  · obtain ⟨_, ⟨r, hrD, rfl⟩, hrq⟩ := h q.property
    exact ⟨r, hrD, hrq⟩

/-- Local density of `D : Set P` below `p₀` is coinitiality of its preimage in `Set.Iic p₀`. -/
theorem isCoinitial_preimage_Iic_iff {p₀ : P} {D : Set P} :
    IsCoinitial ((Subtype.val : Set.Iic p₀ → P) ⁻¹' D) ↔ IsCoinitialFor (Set.Iic p₀) D := by
  rw [isCoinitial_iff_isCoinitialFor_image_val, Subtype.image_preimage_val]
  exact ⟨fun h q hq ↦ let ⟨r, ⟨_, hrD⟩, hrq⟩ := h hq; ⟨r, hrD, hrq⟩,
    fun h q hq ↦ let ⟨r, hrD, hrq⟩ := h hq; ⟨r, ⟨hrq.trans hq, hrD⟩, hrq⟩⟩

/-- Restrict a filter `G` containing `p₀` to the sub-preorder `Set.Iic p₀`. -/
def restrictFilter {p₀ : P} (G : Order.PFilter P) (hp₀ : p₀ ∈ G) :
    Order.PFilter (Set.Iic p₀) :=
  G.comap (OrderHom.Subtype.val (· ≤ p₀)) ⟨⟨p₀, le_rfl⟩, hp₀⟩ fun a ha b hb ↦ by
    obtain ⟨r, hrG, hra, hrb⟩ := G.directed a.val ha b.val hb
    exact ⟨⟨r, hra.trans a.property⟩, hrG, hra, hrb⟩

@[simp]
theorem mem_restrictFilter_iff {p₀ : P} (G : Order.PFilter P) (hp₀ : p₀ ∈ G) (a : Set.Iic p₀) :
    a ∈ restrictFilter G hp₀ ↔ a.val ∈ G :=
  Order.PFilter.mem_comap_iff (OrderHom.Subtype.val (· ≤ p₀)) G _ _ a

/-- Extend a filter on `Set.Iic p₀` to a filter on `P` containing `p₀`. -/
def extendFilter {p₀ : P} (H : Order.PFilter (Set.Iic p₀)) : Order.PFilter P :=
  H.map (OrderHom.Subtype.val (· ≤ p₀))

@[simp]
theorem mem_extendFilter_iff {p₀ : P} (H : Order.PFilter (Set.Iic p₀)) (q : P) :
    q ∈ extendFilter H ↔ ∃ a ∈ H, a.val ≤ q :=
  Order.PFilter.mem_map_iff _ _ _

theorem mem_extendFilter_self {p₀ : P} (H : Order.PFilter (Set.Iic p₀)) :
    p₀ ∈ extendFilter H :=
  let ⟨a, haH⟩ := H.nonempty
  (mem_extendFilter_iff H p₀).2 ⟨a, haH, a.property⟩

/-- Extending a filter on `Set.Iic p₀` to `P` and restricting back below `p₀` recovers `H`. -/
theorem restrictFilter_extendFilter {p₀ : P} (H : Order.PFilter (Set.Iic p₀)) :
    restrictFilter (extendFilter H) (mem_extendFilter_self H) = H :=
  Order.PFilter.comap_map (OrderHom.Subtype.val (· ≤ p₀)) H _ _ fun a ha ↦ by
    obtain ⟨b, hbH, hba⟩ := (mem_extendFilter_iff H a.val).1 ha
    exact H.mem_of_le hba hbH

/-- Restricting a filter `G` containing `p₀` to `Set.Iic p₀` and extending back to `P` recovers
`G`. -/
theorem extendFilter_restrictFilter {p₀ : P} (G : Order.PFilter P) (hp₀ : p₀ ∈ G) :
    extendFilter (restrictFilter G hp₀) = G :=
  Order.PFilter.map_comap (OrderHom.Subtype.val (· ≤ p₀)) G _ _ fun q hqG ↦
    let ⟨r, hrG, hrp₀, hrq⟩ := G.directed p₀ hp₀ q hqG
    ⟨⟨r, hrp₀⟩, hrG, hrq⟩

/-- Restricting a filter `G` containing `p₀` to `Set.Iic p₀` preserves and reflects genericity
relative to `Set.image Subtype.val`. -/
theorem genericFor_restrictFilter_iff {p₀ : P} (𝒟 : Set (Set (Set.Iic p₀)))
    (G : Order.PFilter P) (hp₀ : p₀ ∈ G) :
    GenericFor 𝒟 (restrictFilter G hp₀) ↔ GenericFor (Set.image Subtype.val '' 𝒟) G :=
  genericFor_comap_iff (OrderHom.Subtype.val (· ≤ p₀)) 𝒟 G _ _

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
    | top =>
      obtain ⟨p⟩ := ‹Nonempty P›
      exact ⟨(p : WithTop P), ⟨p, rfl⟩, le_top⟩
    | coe p =>
      exact ⟨(p : WithTop P), ⟨p, rfl⟩, le_rfl⟩

@[simp]
theorem withTopCoeDenseOrderEmbedding_embedding [Nonempty P] :
    (withTopCoeDenseOrderEmbedding P).embedding = WithTop.coeOrderHom := by
  rfl

@[simp]
theorem compatible_withTop_coe_iff {p q : P} :
    Compatible (p : WithTop P) (q : WithTop P) ↔ Compatible p q := by
  have : Nonempty P := ⟨p⟩
  exact (withTopCoeDenseOrderEmbedding P).compatible_embedding_iff p q

@[simp]
theorem compatible_withTop_top_left {x : WithTop P} : Compatible (⊤ : WithTop P) x :=
  compatible_iff.2 ⟨x, le_top, le_rfl⟩

@[simp]
theorem compatible_withTop_top_right {x : WithTop P} : Compatible x (⊤ : WithTop P) :=
  compatible_iff.2 ⟨x, le_rfl, le_top⟩

/-- A filter on `WithTop P` that contains at least one non-top condition satisfies the local
range condition for `withTopCoeDenseOrderEmbedding P`. -/
theorem exists_coe_mem_le_of_exists_coe {H : Order.PFilter (WithTop P)}
    (hH : ∃ p : P, (p : WithTop P) ∈ H) :
    ∀ q ∈ H, ∃ p : P, (p : WithTop P) ∈ H ∧ (p : WithTop P) ≤ q := by
  intro q hqH
  cases q with
  | top =>
    obtain ⟨p, hpH⟩ := hH
    exact ⟨p, hpH, le_top⟩
  | coe p =>
    exact ⟨p, hqH, le_rfl⟩

end WeakestCondition

section Atomlessness

variable {P : Type u} {Q : Type v}

/-- A forcing preorder is **atomless** when every condition has two incompatible
strengthenings. -/
def IsAtomless (P : Type u) [LE P] : Prop :=
  ∀ p : P, ∃ q ≤ p, ∃ r ≤ p, ¬ Compatible q r

theorem isAtomless_iff [LE P] : IsAtomless P ↔ ∀ p : P, ∃ q ≤ p, ∃ r ≤ p, ¬ Compatible q r :=
  Iff.rfl

/-- In an atomless forcing preorder, the complement of every filter is dense and lower. -/
theorem IsAtomless.isCoinitial_compl_and_isLowerSet [Preorder P] (h : IsAtomless P)
    (G : Order.PFilter P) :
    IsCoinitial ((G : Set P)ᶜ) ∧ IsLowerSet ((G : Set P)ᶜ) := by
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
    refine ⟨q', hq'p, r', hr'p, fun hc ↦ hincomp ?_⟩
    exact (SepPreorder.compatible_mk_iff q r).2 (hc.mono hq'q hr'r)
  · obtain ⟨q, hqp, r, hrp, hincomp⟩ := h p
    exact ⟨SepPreorder.mk q, sepLE_of_le hqp, SepPreorder.mk r, sepLE_of_le hrp,
      fun hc ↦ hincomp ((SepPreorder.compatible_mk_iff q r).1 hc)⟩

/-- Atomlessness is invariant under passing to the separative quotient. -/
theorem isAtomless_sepQuot_iff [Preorder P] :
    IsAtomless (SepQuot P) ↔ IsAtomless P := by
  rw [← isAtomless_sepPreorder_iff (P := P)]
  simp only [isAtomless_iff]
  refine ⟨fun h ⟨p⟩ ↦ ?_, fun h x ↦ ?_⟩
  · obtain ⟨y, hyp, z, hzp, hincomp⟩ := h (toSepQuot p)
    induction y using sepQuot_ind with | h q =>
    induction z using sepQuot_ind with | h r =>
    exact ⟨SepPreorder.mk q, toSepQuot_le_toSepQuot_iff.1 hyp, SepPreorder.mk r,
      toSepQuot_le_toSepQuot_iff.1 hzp,
      fun hc ↦ hincomp
        ((compatible_toSepQuot_iff q r).2 ((SepPreorder.compatible_mk_iff q r).1 hc))⟩
  · induction x using sepQuot_ind with | h p =>
    obtain ⟨⟨q⟩, hqp, ⟨r⟩, hrp, hincomp⟩ := h (SepPreorder.mk p)
    exact ⟨toSepQuot q, toSepQuot_le_toSepQuot_iff.2 hqp, toSepQuot r,
      toSepQuot_le_toSepQuot_iff.2 hrp,
      fun hc ↦ hincomp
        ((SepPreorder.compatible_mk_iff q r).2 ((compatible_toSepQuot_iff q r).1 hc))⟩

/-- Adjoining a weakest condition preserves and reflects atomlessness on nonempty preorders. -/
theorem isAtomless_withTop_iff [Preorder P] [Nonempty P] :
    IsAtomless (WithTop P) ↔ IsAtomless P :=
  (withTopCoeDenseOrderEmbedding P).isAtomless_iff.symm

/-- Atomlessness passes to restrictions below any condition. -/
theorem IsAtomless.Iic [Preorder P] (h : IsAtomless P) (p₀ : P) : IsAtomless (Set.Iic p₀) := by
  intro a
  obtain ⟨q, hqa, r, hra, hincomp⟩ := isAtomless_iff.1 h a.val
  exact ⟨⟨q, hqa.trans a.property⟩, hqa, ⟨r, hra.trans a.property⟩, hra,
    fun hc ↦ hincomp (compatible_Iic_iff.1 hc)⟩

/-- A forcing preorder is atomless if and only if every principal restriction `Set.Iic p₀` is
atomless. -/
theorem isAtomless_iff_forall_Iic [Preorder P] :
    IsAtomless P ↔ ∀ p₀ : P, IsAtomless (Set.Iic p₀) := by
  refine ⟨fun h p₀ ↦ h.Iic p₀, fun h p ↦ ?_⟩
  obtain ⟨q, hqp, r, hrp, hincomp⟩ := isAtomless_iff.1 (h p) ⟨p, le_rfl⟩
  exact ⟨q.val, hqp, r.val, hrp, fun hc ↦ hincomp (compatible_Iic_iff.2 hc)⟩

end Atomlessness

end TauCeti.Forcing

namespace OrderIso

open TauCeti.Forcing

variable {P : Type u} {Q : Type v} [Preorder P] [Preorder Q]

/-- Every order isomorphism induces a dense order embedding. -/
def toDenseOrderEmbedding (e : P ≃o Q) : DenseOrderEmbedding P Q where
  embedding := e.toOrderEmbedding
  dense_range q := ⟨q, ⟨e.symm q, by simp⟩, le_rfl⟩

@[simp]
theorem toDenseOrderEmbedding_embedding (e : P ≃o Q) :
    e.toDenseOrderEmbedding.embedding = e.toOrderEmbedding := by
  rfl

/-- Mapping a filter forward along `e.toDenseOrderEmbedding` agrees with `e.mapPFilter`. -/
@[simp]
theorem toDenseOrderEmbedding_mapFilter (e : P ≃o Q) (G : Order.PFilter P) :
    e.toDenseOrderEmbedding.mapFilter G = e.mapPFilter G := by
  rw [SetLike.ext_iff]
  intro q
  rw [DenseOrderEmbedding.mem_mapFilter_iff, OrderIso.mem_mapPFilter_iff]
  exact ⟨fun ⟨p, hpG, hpq⟩ ↦ G.mem_of_le (e.le_symm_apply.2 hpq) hpG,
    fun hqG ↦ ⟨e.symm q, hqG, (e.apply_symm_apply q).le⟩⟩

/-- An order isomorphism preserves and reflects compatibility. -/
@[simp]
theorem compatible_map_iff (e : P ≃o Q) (p q : P) :
    Compatible (e p) (e q) ↔ Compatible p q :=
  e.toDenseOrderEmbedding.compatible_embedding_iff p q

/-- A set is predense in `P` if and only if its image under `e` is predense in `Q`. -/
theorem isPredense_image_iff (e : P ≃o Q) {A : Set P} :
    IsPredense (e '' A) ↔ IsPredense A :=
  e.toDenseOrderEmbedding.isPredense_image_iff

/-- A set is a maximal `Compatible`-antichain in `P` if and only if its image under `e` is one
in `Q`. -/
theorem isMaxAntichain_compatible_image_iff (e : P ≃o Q) {A : Set P} :
    IsMaxAntichain Compatible (e '' A) ↔ IsMaxAntichain Compatible A :=
  e.toDenseOrderEmbedding.isMaxAntichain_compatible_image_iff

/-- Separativity is invariant under order isomorphisms. -/
theorem isSeparative_iff (e : P ≃o Q) : IsSeparative P ↔ IsSeparative Q := by
  simp only [TauCeti.Forcing.isSeparative_iff, sepLE_iff]
  refine ⟨fun h q₁ q₂ hq ↦ ?_, fun h p₁ p₂ hp ↦ ?_⟩
  · have h' : ∀ s ≤ e.symm q₁, Compatible s (e.symm q₂) := fun s hs ↦
      (e.compatible_map_iff s (e.symm q₂)).1 <| by simpa using hq (e s) (e.le_symm_apply.1 hs)
    exact e.symm.map_rel_iff.1 (h (e.symm q₁) (e.symm q₂) h')
  · have h' : ∀ s ≤ e p₁, Compatible s (e p₂) := fun s hs ↦ by
      simpa using (e.compatible_map_iff (e.symm s) p₂).2 (hp (e.symm s) (e.symm_apply_le.2 hs))
    exact e.map_rel_iff.1 (h (e p₁) (e p₂) h')

/-- Transporting a filter along an order isomorphism `e` preserves and reflects `GenericFor`. -/
theorem genericFor_mapPFilter_iff (e : P ≃o Q) {𝒟 : Set (Set P)} {G : Order.PFilter P} :
    GenericFor (Set.image e '' 𝒟) (e.mapPFilter G) ↔ GenericFor 𝒟 G :=
  genericFor_image_iff_of_coe_eq_preimage (Set.ext fun p ↦ by simp)

/-- Atomlessness is invariant under order isomorphisms. -/
theorem isAtomless_iff (e : P ≃o Q) : IsAtomless P ↔ IsAtomless Q :=
  e.toDenseOrderEmbedding.isAtomless_iff

end OrderIso
