/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Order.Antisymmetrization
public import TauCeti.Order.Cofinal
public import TauCeti.Order.PFilter
public import TauCeti.Order.PFilter.Generic
public import TauCeti.SetTheory.Forcing.Projection

/-!
# The separative quotient of a preorder of conditions

Let `P` be a preorder of forcing conditions, smaller conditions being stronger. Two conditions are
*compatible* when they have a common strengthening, `∃ r, r ≤ p ∧ r ≤ q`. The condition `p` lies
below `q` in the *separative preorder*, `TauCeti.Forcing.SepLE p q`, when every strengthening of
`p` is compatible with `q`; equivalently, every condition compatible with `p` is compatible with
`q`. It extends the order of `P`, and `P` is *separative* when the two agree. Forcing only sees
compatibility, so it cannot tell apart conditions that are equivalent in the separative preorder.

The *separative quotient* `TauCeti.Forcing.SeparativeQuotient P` is the antisymmetrization of the
separative preorder: the partial order of conditions up to separative equivalence. The quotient map
`SeparativeQuotient.mk` is monotone and surjective, it preserves and reflects compatibility, and
the quotient is separative. It is characterised by a universal property: a dense map of `P` into a
separative partial order `Q`, that is a monotone map which reflects compatibility and whose range
is dense, factors uniquely through the quotient, and the factorisation is an order embedding
(`TauCeti.Forcing.SeparativeQuotient.lift`). The key fact is that dense maps preserve and reflect
the separative preorder (`TauCeti.Forcing.sepLE_apply_apply_iff`). For a separative partial order,
the quotient map is an order isomorphism.

Filters of conditions correspond to filters of the quotient, but only up to explicit dense tests.
A filter `G` of `P` generates the filter of classes lying above the class of a member of `G`. To
recover `G` from it, `G` has to meet, for every condition `q`, the *single test* of the conditions
that strengthen `q` or are incompatible with `q`: if `p < q` are the only conditions, both have
the same class, and the filter `{q}` generates the filter containing the class of `p`. In the other
direction, the conditions whose class lies in a filter `H` of the quotient form a filter as soon as
`H` contains, for all conditions `p` and `q`, the class of a member of the *pair test* of `p` and
`q`, the conditions that strengthen both or are incompatible with one of them. This test is needed:
if the only conditions are two incomparable conditions `p` and `q` and two incompatible conditions
`r₀` and `r₁` below both, then `p` and `q` have the same class, and the filter of the quotient
consisting of this class alone has the preimage `{p, q}`, which is not directed. Both kinds of
tests are dense, so filters meeting every dense set of `P` correspond exactly to filters meeting
every dense set of the quotient.

## Main declarations

* `TauCeti.Forcing.SepLE`: the separative preorder, characterised by compatibility tests in
  `TauCeti.Forcing.sepLE_iff_forall_exists_le_le`.
* `TauCeti.Forcing.sepLE_apply_apply_iff`: a dense map preserves and reflects the separative
  preorder.
* `TauCeti.Forcing.SeparativeQuotient`: the separative quotient, with the quotient map
  `TauCeti.Forcing.SeparativeQuotient.mk`.
* `TauCeti.Forcing.SeparativeQuotient.mk_le_mk`, `TauCeti.Forcing.SeparativeQuotient.mk_eq_mk`:
  the order and equality of classes.
* `TauCeti.Forcing.SeparativeQuotient.exists_le_mk_and_le_mk_iff`: the quotient map preserves and
  reflects compatibility.
* `TauCeti.Forcing.SeparativeQuotient.isProjection_mk`: the quotient map is a projection.
* `TauCeti.Forcing.SeparativeQuotient.le_of_forall_le_exists_le_and_le`: the quotient is
  separative.
* `TauCeti.Forcing.SeparativeQuotient.lift`: the universal property, with uniqueness
  `TauCeti.Forcing.SeparativeQuotient.eq_lift`.
* `TauCeti.Forcing.SeparativeQuotient.mkOrderIso`: for a separative partial order, the quotient map
  is an order isomorphism.
* `TauCeti.Forcing.SeparativeQuotient.generatedFilter`,
  `TauCeti.Forcing.SeparativeQuotient.preimageFilter`: the two transports of filters, and
  `TauCeti.Forcing.SeparativeQuotient.generatedFilterOrderIso`, the order isomorphism between the
  filters of `P` meeting the single tests and the filters of the quotient meeting the images of the
  pair tests.
* `TauCeti.Forcing.SeparativeQuotient.isGeneric_generatedFilter_iff`,
  `TauCeti.Forcing.SeparativeQuotient.isGeneric_preimageFilter_iff`: transport of genericity for
  arbitrary families of tests.
* `TauCeti.Forcing.SeparativeQuotient.genericFilterOrderIso`: the filters meeting every dense set
  of `P` correspond to the filters meeting every dense set of the quotient.

## References

* Thomas Jech, *Set Theory*, third millennium edition, Springer (2003), Chapter 14: separative
  partial orders, the separative quotient, and dense embeddings.
* Kenneth Kunen, *Set Theory: An Introduction to Independence Proofs*, North-Holland (1980),
  Chapter VII: dense embeddings and generic filters.
-/

public section

namespace TauCeti.Forcing

open Order Set

variable {P Q : Type*} [Preorder P] {p q r : P}

/-! ### The separative preorder -/

/-- The *separative preorder*: `p` lies below `q` when every strengthening of `p` is compatible
with `q`. -/
def SepLE (p q : P) : Prop :=
  ∀ r ≤ p, ∃ s, s ≤ r ∧ s ≤ q

theorem sepLE_iff : SepLE p q ↔ ∀ r ≤ p, ∃ s, s ≤ r ∧ s ≤ q :=
  (Iff.rfl)

/-- The separative preorder extends the order of conditions. -/
theorem sepLE_of_le (h : p ≤ q) : SepLE p q :=
  fun r hr ↦ ⟨r, le_rfl, hr.trans h⟩

@[refl, simp]
theorem SepLE.refl (p : P) : SepLE p p :=
  sepLE_of_le le_rfl

theorem SepLE.rfl : SepLE p p :=
  .refl p

/-- A condition compatible with `p` is compatible with every `q` separatively above `p`. -/
theorem SepLE.exists_le_le (h : SepLE p q) (hr : ∃ s, s ≤ r ∧ s ≤ p) : ∃ s, s ≤ r ∧ s ≤ q := by
  obtain ⟨s, hsr, hsp⟩ := hr
  obtain ⟨t, hts, htq⟩ := h s hsp
  exact ⟨t, hts.trans hsr, htq⟩

@[trans]
theorem SepLE.trans (hpq : SepLE p q) (hqr : SepLE q r) : SepLE p r :=
  fun _ hs ↦ hqr.exists_le_le (hpq _ hs)

/-- **The separative preorder by compatibility tests.** `p` lies below `q` in the separative
preorder exactly when every condition compatible with `p` is compatible with `q`. -/
theorem sepLE_iff_forall_exists_le_le :
    SepLE p q ↔ ∀ r, (∃ s, s ≤ r ∧ s ≤ p) → ∃ s, s ≤ r ∧ s ≤ q :=
  ⟨fun h _ ↦ h.exists_le_le, fun h r hr ↦ h r ⟨r, le_rfl, hr⟩⟩

instance : IsPreorder P SepLE where
  refl := SepLE.refl
  trans _ _ _ := SepLE.trans

section Dense

variable [Preorder Q] {f : P →o Q}

/-- A monotone map reflecting compatibility reflects the separative preorder. -/
theorem sepLE_of_sepLE_apply_apply (hf : ∀ p p', (∃ s, s ≤ f p ∧ s ≤ f p') → ∃ r, r ≤ p ∧ r ≤ p')
    (h : SepLE (f p) (f q)) : SepLE p q :=
  fun r hr ↦ hf r q (h.exists_le_le ⟨f r, le_rfl, f.mono hr⟩)

/-- A dense map, that is a monotone map reflecting compatibility and with dense range, preserves
the separative preorder. -/
theorem SepLE.apply_apply (hf : ∀ p p', (∃ s, s ≤ f p ∧ s ≤ f p') → ∃ r, r ≤ p ∧ r ≤ p')
    (hd : ∀ q, ∃ p, f p ≤ q) (h : SepLE p q) : SepLE (f p) (f q) := by
  intro c hc
  -- Strengthen `c` to the image of a condition `r`; then `r` is compatible with `p`.
  obtain ⟨r, hr⟩ := hd c
  obtain ⟨t, htr, htp⟩ := hf r p ⟨f r, le_rfl, hr.trans hc⟩
  obtain ⟨u, hut, huq⟩ := h t htp
  exact ⟨f u, (f.mono (hut.trans htr)).trans hr, f.mono huq⟩

/-- A dense map, that is a monotone map reflecting compatibility and with dense range, preserves
and reflects the separative preorder. -/
theorem sepLE_apply_apply_iff (hf : ∀ p p', (∃ s, s ≤ f p ∧ s ≤ f p') → ∃ r, r ≤ p ∧ r ≤ p')
    (hd : ∀ q, ∃ p, f p ≤ q) : SepLE (f p) (f q) ↔ SepLE p q :=
  ⟨sepLE_of_sepLE_apply_apply hf, SepLE.apply_apply hf hd⟩

end Dense

/-! ### The separative quotient -/

variable (P) in
/-- The *separative quotient* of a preorder of conditions: the antisymmetrization of the separative
preorder `TauCeti.Forcing.SepLE`, a separative partial order. Its definition is exposed so that
it can carry Mathlib's order on the antisymmetrization. -/
@[expose]
def SeparativeQuotient : Type _ :=
  Antisymmetrization P SepLE

namespace SeparativeQuotient

/-- The class of a condition in the separative quotient. -/
def mk (p : P) : SeparativeQuotient P :=
  toAntisymmetrization SepLE p

@[elab_as_elim]
protected theorem ind {motive : SeparativeQuotient P → Prop} (h : ∀ p, motive (mk p))
    (a : SeparativeQuotient P) : motive a :=
  Antisymmetrization.ind SepLE h a

theorem mk_surjective : Function.Surjective (mk : P → SeparativeQuotient P) :=
  SeparativeQuotient.ind fun p ↦ ⟨p, rfl⟩

/-- Two conditions have the same class exactly when they are equivalent in the separative
preorder. -/
@[simp]
theorem mk_eq_mk : mk p = mk q ↔ SepLE p q ∧ SepLE q p :=
  toAntisymmetrization_eq (r := SepLE) p q

/-- The order of the separative quotient is Mathlib's order on the antisymmetrization, for the
separative preorder taken as the order of `P`. -/
instance : PartialOrder (SeparativeQuotient P) :=
  letI : Preorder P :=
    { le := SepLE, lt p q := SepLE p q ∧ ¬SepLE q p, le_refl := SepLE.refl,
      le_trans _ _ _ := SepLE.trans, lt_iff_le_not_ge _ _ := Iff.rfl }
  instPartialOrderAntisymmetrization

/-- The class of `p` lies below the class of `q` exactly when `p` lies below `q` in the separative
preorder. -/
@[simp]
theorem mk_le_mk : mk p ≤ mk q ↔ SepLE p q :=
  (Iff.rfl)

theorem mk_mono : Monotone (mk : P → SeparativeQuotient P) :=
  fun _ _ h ↦ mk_le_mk.2 (sepLE_of_le h)

/-- The quotient map preserves and reflects compatibility: the classes of `p` and `q` have a
common lower bound exactly when `p` and `q` are compatible. -/
theorem exists_le_mk_and_le_mk_iff : (∃ c, c ≤ mk p ∧ c ≤ mk q) ↔ ∃ r, r ≤ p ∧ r ≤ q := by
  refine ⟨fun ⟨c, hcp, hcq⟩ ↦ ?_, fun ⟨r, hrp, hrq⟩ ↦ ⟨mk r, mk_mono hrp, mk_mono hrq⟩⟩
  obtain ⟨r, rfl⟩ := mk_surjective c
  obtain ⟨s, hsr, hsp⟩ := mk_le_mk.1 hcp r le_rfl
  obtain ⟨t, hts, htq⟩ := mk_le_mk.1 hcq s hsr
  exact ⟨t, hts.trans hsp, htq⟩

/-- The separative quotient is separative: `a ≤ b` as soon as every lower bound of `a` is
compatible with `b`. -/
theorem le_of_forall_le_exists_le_and_le {a b : SeparativeQuotient P}
    (h : ∀ c ≤ a, ∃ d, d ≤ c ∧ d ≤ b) : a ≤ b := by
  obtain ⟨p, rfl⟩ := mk_surjective a
  obtain ⟨q, rfl⟩ := mk_surjective b
  exact mk_le_mk.2 fun r hr ↦ exists_le_mk_and_le_mk_iff.1 (h (mk r) (mk_mono hr))

/-! ### The universal property -/

section Lift

variable [PartialOrder Q] (f : P →o Q)
  (hf : ∀ p p', (∃ s, s ≤ f p ∧ s ≤ f p') → ∃ r, r ≤ p ∧ r ≤ p') (hd : ∀ q, ∃ p, f p ≤ q)
  (hsep : ∀ a b : Q, (∀ c ≤ a, ∃ d, d ≤ c ∧ d ≤ b) → a ≤ b)

/-- **The universal property of the separative quotient.** A dense map `f` of `P` into a
separative partial order `Q`, that is a monotone map reflecting compatibility and with dense range,
factors through the separative quotient, and the factorisation is an order embedding. -/
def lift : SeparativeQuotient P ↪o Q :=
  OrderEmbedding.ofMapLEIff
    (Quotient.lift f fun _ _ h ↦ le_antisymm (hsep _ _ ((sepLE_apply_apply_iff hf hd).2 h.1))
      (hsep _ _ ((sepLE_apply_apply_iff hf hd).2 h.2)))
    fun a b ↦ by
      obtain ⟨p, rfl⟩ := mk_surjective a
      obtain ⟨q, rfl⟩ := mk_surjective b
      -- On classes, the lift computes `Quotient.lift f _ (mk p) = f p` by reduction.
      exact ⟨fun h ↦ mk_le_mk.2 ((sepLE_apply_apply_iff hf hd).1 (sepLE_of_le h)),
        fun h ↦ hsep _ _ ((sepLE_apply_apply_iff hf hd).2 (mk_le_mk.1 h))⟩

@[simp]
theorem lift_mk (p : P) : lift f hf hd hsep (mk p) = f p :=
  (rfl)

/-- The factorisation has dense range. -/
theorem exists_lift_le (b : Q) : ∃ a, lift f hf hd hsep a ≤ b :=
  let ⟨p, hp⟩ := hd b
  ⟨mk p, (lift_mk f hf hd hsep p).trans_le hp⟩

/-- Uniqueness in the universal property: `TauCeti.Forcing.SeparativeQuotient.lift` is the only map
on the separative quotient agreeing with `f` on classes. -/
theorem eq_lift {φ : SeparativeQuotient P → Q} (hφ : ∀ p, φ (mk p) = f p) :
    φ = lift f hf hd hsep :=
  funext fun a ↦ by
    obtain ⟨p, rfl⟩ := mk_surjective a
    exact hφ p

end Lift

section PartialOrder

variable {P : Type*} [PartialOrder P] (hsep : ∀ p q : P, (∀ r ≤ p, ∃ s, s ≤ r ∧ s ≤ q) → p ≤ q)

/-- For a separative partial order, the quotient map is an order isomorphism. -/
noncomputable def mkOrderIso : P ≃o SeparativeQuotient P :=
  OrderIso.ofSurjective
    (OrderEmbedding.ofMapLEIff mk fun _ _ ↦ mk_le_mk.trans ⟨hsep _ _, sepLE_of_le⟩) mk_surjective

@[simp]
theorem mkOrderIso_apply (p : P) : mkOrderIso hsep p = mk p :=
  (rfl)

end PartialOrder

/-! ### Dense sets -/

/-- The image of a dense set of conditions is dense in the separative quotient. -/
theorem isCoinitial_image_mk {D : Set P} (hD : IsCoinitial D) : IsCoinitial (mk '' D) := fun a ↦ by
  obtain ⟨p, rfl⟩ := mk_surjective a
  obtain ⟨d, hd, hdp⟩ := hD p
  exact ⟨mk d, mem_image_of_mem mk hd, mk_mono hdp⟩

/-- The quotient map is a projection: every class below the class of `p` lies above the class of a
strengthening of `p`. So the conditions whose class lies below a member of a dense subset of the
quotient are dense (`TauCeti.Forcing.IsProjection.isCoinitial_preimage_lowerClosure`). -/
theorem isProjection_mk : IsProjection (mk : P → SeparativeQuotient P) := by
  refine ⟨mk_mono, fun p a hap ↦ ?_⟩
  obtain ⟨r, rfl⟩ := mk_surjective a
  obtain ⟨s, hsr, hsp⟩ := mk_le_mk.1 hap r le_rfl
  exact ⟨s, hsp, mk_mono hsr⟩

/-! ### Filters -/

variable {G H : PFilter P} {F : PFilter (SeparativeQuotient P)} {a : SeparativeQuotient P}

/-- The filter of the separative quotient generated by a filter `G` of conditions: the classes
lying above the class of a member of `G`. -/
def generatedFilter (G : PFilter P) : PFilter (SeparativeQuotient P) :=
  IsPFilter.toPFilter (F := {a | ∃ p ∈ G, mk p ≤ a}) <| .of_def
    (G.nonempty.elim fun p hp ↦ ⟨mk p, p, hp, le_rfl⟩)
    (fun _ ⟨p, hp, hpa⟩ _ ⟨q, hq, hqb⟩ ↦
      let ⟨r, hr, hrp, hrq⟩ := G.directed p hp q hq
      ⟨mk r, ⟨r, hr, le_rfl⟩, (mk_mono hrp).trans hpa, (mk_mono hrq).trans hqb⟩)
    fun hab ⟨p, hp, hpa⟩ ↦ ⟨p, hp, hpa.trans hab⟩

@[simp]
theorem mem_generatedFilter : a ∈ generatedFilter G ↔ ∃ p ∈ G, mk p ≤ a :=
  (Iff.rfl)

theorem mk_mem_generatedFilter (hp : p ∈ G) : mk p ∈ generatedFilter G :=
  mem_generatedFilter.2 ⟨p, hp, le_rfl⟩

/-- The universal property of the generated filter: it is the least filter of the quotient
containing the classes of the members of `G`. -/
theorem generatedFilter_le_iff : generatedFilter G ≤ F ↔ ∀ p ∈ G, mk p ∈ F := by
  refine ⟨fun h p hp ↦ h (mk_mem_generatedFilter hp), fun h a ha ↦ ?_⟩
  obtain ⟨p, hp, hpa⟩ := mem_generatedFilter.1 ha
  exact F.mem_of_le hpa (h p hp)

theorem generatedFilter_mono : Monotone (generatedFilter : PFilter P → _) := fun _ _ hGH ↦
  generatedFilter_le_iff.2 fun _ hp ↦ mk_mem_generatedFilter (hGH hp)

/-- If `G` meets, for every condition `q`, the single test of the conditions that strengthen `q`
or are incompatible with `q`, then the filter generated by `G` contains the class of exactly the
members of `G`. Some such hypothesis is needed: if `p < q` are the only conditions, they have the
same class, and the filter `{q}` generates a filter containing the class of `p`. -/
theorem mk_mem_generatedFilter_iff (hG : ∀ q, ∃ r ∈ G, r ≤ q ∨ ¬∃ s, s ≤ r ∧ s ≤ q) :
    mk p ∈ generatedFilter G ↔ p ∈ G := by
  refine ⟨fun h ↦ ?_, mk_mem_generatedFilter⟩
  obtain ⟨q, hq, hqp⟩ := mem_generatedFilter.1 h
  obtain ⟨r, hr, hrp | hrp⟩ := hG p
  · exact G.mem_of_le hrp hr
  · -- A common strengthening of `q` and `r` in `G` is compatible with `p`, as `q` is separatively
    -- below `p`; so `r` is compatible with `p`.
    obtain ⟨t, -, htq, htr⟩ := G.directed q hq r hr
    obtain ⟨u, hut, hup⟩ := mk_le_mk.1 hqp t htq
    exact absurd ⟨u, hut.trans htr, hup⟩ hrp

/-- If the filter generated by `H` contains the class of exactly the members of `H`, then the
filter generated by `G` lies below it exactly when `G ≤ H`. -/
theorem generatedFilter_le_generatedFilter_iff_of_forall_mk_mem_iff
    (hH : ∀ p, mk p ∈ generatedFilter H ↔ p ∈ H) :
    generatedFilter G ≤ generatedFilter H ↔ G ≤ H := by
  rw [generatedFilter_le_iff]
  exact forall₂_congr fun p _ ↦ hH p

/-- If a filter `F` of the separative quotient contains, for all conditions `p` and `q`, the class
of a member of their pair test (a condition that strengthens both or is incompatible with one of
them), then the conditions whose class lies in `F` form a filter. The images of the pair tests are
dense (`TauCeti.Forcing.SeparativeQuotient.isCoinitial_image_mk` and
`isCoinitial_setOf_le_and_le_or_not_compatible`). Some such hypothesis is needed: if `r₀` and `r₁`
are incompatible conditions below both of the incomparable conditions `p` and `q`, and there are no
other conditions, then `p` and `q` have the same class, and the filter consisting of this class
alone has the preimage `{p, q}`, which is not directed. -/
theorem isPFilter_preimage_mk (hF : ∀ p q, ∃ r, mk r ∈ F ∧
    ((r ≤ p ∧ r ≤ q) ∨ (¬∃ s, s ≤ r ∧ s ≤ p) ∨ ¬∃ s, s ≤ r ∧ s ≤ q)) :
    IsPFilter (mk ⁻¹' (F : Set (SeparativeQuotient P))) := by
  -- Two conditions whose classes lie in `F` are compatible, as their classes meet in `F`.
  have hcomp {p q : P} (hp : mk p ∈ F) (hq : mk q ∈ F) : ∃ s, s ≤ p ∧ s ≤ q :=
    let ⟨c, _, hcp, hcq⟩ := F.directed _ hp _ hq
    exists_le_mk_and_le_mk_iff.1 ⟨c, hcp, hcq⟩
  obtain ⟨a, ha⟩ := F.nonempty
  obtain ⟨p₀, rfl⟩ := mk_surjective a
  refine .of_def ⟨p₀, ha⟩ (fun p hp q hq ↦ ?_) fun hpq hp ↦ F.mem_of_le (mk_mono hpq) hp
  obtain ⟨r, hr, ⟨hrp, hrq⟩ | hrp | hrq⟩ := hF p q
  · exact ⟨r, hr, hrp, hrq⟩
  · exact absurd (hcomp hr hp) hrp
  · exact absurd (hcomp hr hq) hrq

/-- The filter of conditions whose class lies in a filter `F` of the separative quotient meeting
the images of the pair tests. -/
def preimageFilter (F : PFilter (SeparativeQuotient P)) (hF : ∀ p q, ∃ r, mk r ∈ F ∧
    ((r ≤ p ∧ r ≤ q) ∨ (¬∃ s, s ≤ r ∧ s ≤ p) ∨ ¬∃ s, s ≤ r ∧ s ≤ q)) : PFilter P :=
  (isPFilter_preimage_mk hF).toPFilter

@[simp]
theorem mem_preimageFilter {hF : ∀ p q, ∃ r, mk r ∈ F ∧
    ((r ≤ p ∧ r ≤ q) ∨ (¬∃ s, s ≤ r ∧ s ≤ p) ∨ ¬∃ s, s ≤ r ∧ s ≤ q)} :
    p ∈ preimageFilter F hF ↔ mk p ∈ F :=
  IsPFilter.mem_toPFilter _

/-- A filter of the separative quotient is generated by the filter of the conditions whose class
lies in it. -/
@[simp]
theorem generatedFilter_preimageFilter (hF : ∀ p q, ∃ r, mk r ∈ F ∧
    ((r ≤ p ∧ r ≤ q) ∨ (¬∃ s, s ≤ r ∧ s ≤ p) ∨ ¬∃ s, s ≤ r ∧ s ≤ q)) :
    generatedFilter (preimageFilter F hF) = F := by
  refine le_antisymm (generatedFilter_le_iff.2 fun _ hp ↦ mem_preimageFilter.1 hp) fun a ha ↦ ?_
  obtain ⟨p, rfl⟩ := mk_surjective a
  exact mk_mem_generatedFilter (mem_preimageFilter.2 ha)

/-- **The filter correspondence for the separative quotient.** Generating filters is an order
isomorphism from the filters of conditions meeting, for every condition `q`, the single test of the
conditions that strengthen `q` or are incompatible with `q`, onto the filters of the separative
quotient containing, for all conditions `p` and `q`, the class of a member of their pair test. The
inverse is `TauCeti.Forcing.SeparativeQuotient.preimageFilter`. Every filter meeting every dense
set of conditions belongs to the domain, and both kinds of tests are needed for the correspondence
to be invertible. -/
def generatedFilterOrderIso :
    {G : PFilter P // ∀ q, ∃ r ∈ G, r ≤ q ∨ ¬∃ s, s ≤ r ∧ s ≤ q} ≃o
      {F : PFilter (SeparativeQuotient P) // ∀ p q, ∃ r, mk r ∈ F ∧
        ((r ≤ p ∧ r ≤ q) ∨ (¬∃ s, s ≤ r ∧ s ≤ p) ∨ ¬∃ s, s ≤ r ∧ s ≤ q)} where
  toFun G := ⟨generatedFilter G, fun p q ↦
    let ⟨r, hr, h⟩ := PFilter.exists_mem_le_and_le_or_not_compatible G.property p q
    ⟨r, mk_mem_generatedFilter hr, h⟩⟩
  invFun F := ⟨preimageFilter F F.property, fun q ↦
    -- The pair test of `q` and `q` is the single test of `q`.
    let ⟨r, hr, h⟩ := F.property q q
    ⟨r, mem_preimageFilter.2 hr, by simpa only [and_self, or_self] using h⟩⟩
  left_inv G := Subtype.ext <| SetLike.ext fun _ ↦ by
    rw [mem_preimageFilter]
    exact mk_mem_generatedFilter_iff G.property
  right_inv F := Subtype.ext <| generatedFilter_preimageFilter F.property
  map_rel_iff' {_ H} := generatedFilter_le_generatedFilter_iff_of_forall_mk_mem_iff fun _ ↦
    mk_mem_generatedFilter_iff H.property

@[simp]
theorem coe_generatedFilterOrderIso_apply
    (G : {G : PFilter P // ∀ q, ∃ r ∈ G, r ≤ q ∨ ¬∃ s, s ≤ r ∧ s ≤ q}) :
    (generatedFilterOrderIso G : PFilter (SeparativeQuotient P)) = generatedFilter G :=
  (rfl)

@[simp]
theorem coe_generatedFilterOrderIso_symm_apply
    (F : {F : PFilter (SeparativeQuotient P) // ∀ p q, ∃ r, mk r ∈ F ∧
      ((r ≤ p ∧ r ≤ q) ∨ (¬∃ s, s ≤ r ∧ s ≤ p) ∨ ¬∃ s, s ≤ r ∧ s ≤ q)}) :
    (generatedFilterOrderIso.symm F : PFilter P) = preimageFilter F F.property :=
  (rfl)

/-! ### Genericity -/

/-- The filter generated by `G` is generic for a family `𝒟` of sets of classes exactly when `G`
meets, for each `D ∈ 𝒟`, the conditions whose class lies below a member of `D`. -/
theorem isGeneric_generatedFilter_iff {𝒟 : Set (Set (SeparativeQuotient P))} :
    (generatedFilter G).IsGeneric 𝒟 ↔
      G.IsGeneric ((fun D ↦ mk ⁻¹' (lowerClosure D : Set (SeparativeQuotient P))) '' 𝒟) := by
  simp only [PFilter.isGeneric_iff, forall_mem_image, mem_generatedFilter, mem_preimage,
    SetLike.mem_coe, mem_lowerClosure]
  exact forall₂_congr fun D _ ↦ ⟨fun ⟨a, ⟨p, hp, hpa⟩, ha⟩ ↦ ⟨p, hp, a, ha, hpa⟩,
    fun ⟨p, hp, a, ha, hpa⟩ ↦ ⟨a, ⟨p, hp, hpa⟩, ha⟩⟩

/-- The filter of conditions whose class lies in `F` is generic for a family `𝒟` of sets of
conditions exactly when `F` is generic for their images. -/
theorem isGeneric_preimageFilter_iff {hF : ∀ p q, ∃ r, mk r ∈ F ∧
    ((r ≤ p ∧ r ≤ q) ∨ (¬∃ s, s ≤ r ∧ s ≤ p) ∨ ¬∃ s, s ≤ r ∧ s ≤ q)} {𝒟 : Set (Set P)} :
    (preimageFilter F hF).IsGeneric 𝒟 ↔ F.IsGeneric (image mk '' 𝒟) := by
  simp only [PFilter.isGeneric_iff, forall_mem_image, mem_preimageFilter]
  exact forall₂_congr fun D _ ↦ ⟨fun ⟨p, hp, hpD⟩ ↦ ⟨mk p, hp, p, hpD, rfl⟩,
    fun ⟨_, ha, p, hpD, hpa⟩ ↦ ⟨p, hpa ▸ ha, hpD⟩⟩

/-- A filter meeting every dense set of conditions meets every single test. -/
theorem exists_mem_le_or_not_compatible_of_isGeneric (hG : G.IsGeneric {D | IsCoinitial D})
    (q : P) : ∃ r ∈ G, r ≤ q ∨ ¬∃ s, s ≤ r ∧ s ≤ q := by
  obtain ⟨r, hr, h⟩ := hG.exists_mem (isCoinitial_setOf_le_and_le_or_not_compatible q q)
  exact ⟨r, hr, by simpa only [mem_ofPred_eq, and_self, or_self] using h⟩

/-- A filter of the separative quotient meeting every dense set contains, for all conditions `p`
and `q`, the class of a member of their pair test. -/
theorem exists_mk_mem_of_isGeneric (hF : F.IsGeneric {D | IsCoinitial D}) (p q : P) :
    ∃ r, mk r ∈ F ∧ ((r ≤ p ∧ r ≤ q) ∨ (¬∃ s, s ≤ r ∧ s ≤ p) ∨ ¬∃ s, s ≤ r ∧ s ≤ q) := by
  obtain ⟨_, hr, r, hr', rfl⟩ :=
    hF.exists_mem (isCoinitial_image_mk (isCoinitial_setOf_le_and_le_or_not_compatible p q))
  exact ⟨r, hr, hr'⟩

/-- **Generic filters and the separative quotient.** Generating filters is an order isomorphism
from the filters meeting every dense set of conditions onto the filters meeting every dense subset
of the separative quotient. The inverse takes a filter to the conditions whose class lies in it
(`TauCeti.Forcing.SeparativeQuotient.mem_genericFilterOrderIso_symm_apply`). -/
def genericFilterOrderIso :
    {G : PFilter P // G.IsGeneric {D | IsCoinitial D}} ≃o
      {F : PFilter (SeparativeQuotient P) // F.IsGeneric {D | IsCoinitial D}} where
  toFun G := ⟨generatedFilter G, isGeneric_generatedFilter_iff.2 <| PFilter.isGeneric_iff.2 <|
    forall_mem_image.2 fun _ hD ↦
      G.property.exists_mem (isProjection_mk.isCoinitial_preimage_lowerClosure hD)⟩
  invFun F := ⟨preimageFilter F (exists_mk_mem_of_isGeneric F.property),
    isGeneric_preimageFilter_iff.2 <| PFilter.isGeneric_iff.2 <|
      forall_mem_image.2 fun _ hD ↦ F.property.exists_mem (isCoinitial_image_mk hD)⟩
  -- The rest is `TauCeti.Forcing.SeparativeQuotient.generatedFilterOrderIso`, whose domain and
  -- codomain contain the generic filters.
  left_inv G := Subtype.ext (congrArg Subtype.val <| generatedFilterOrderIso.symm_apply_apply
    ⟨G.val, exists_mem_le_or_not_compatible_of_isGeneric G.property⟩ :)
  right_inv F := Subtype.ext (congrArg Subtype.val <| generatedFilterOrderIso.apply_symm_apply
    ⟨F.val, exists_mk_mem_of_isGeneric F.property⟩ :)
  map_rel_iff' {G H} := generatedFilterOrderIso.le_iff_le
    (x := ⟨G.val, exists_mem_le_or_not_compatible_of_isGeneric G.property⟩)
    (y := ⟨H.val, exists_mem_le_or_not_compatible_of_isGeneric H.property⟩)

@[simp]
theorem coe_genericFilterOrderIso_apply (G : {G : PFilter P // G.IsGeneric {D | IsCoinitial D}}) :
    (genericFilterOrderIso G : PFilter (SeparativeQuotient P)) = generatedFilter G :=
  (rfl)

@[simp]
theorem mem_genericFilterOrderIso_symm_apply
    (F : {F : PFilter (SeparativeQuotient P) // F.IsGeneric {D | IsCoinitial D}}) :
    p ∈ (genericFilterOrderIso.symm F : PFilter P) ↔ mk p ∈ (F : PFilter (SeparativeQuotient P)) :=
  mem_preimageFilter (hF := exists_mk_mem_of_isGeneric F.property)

end SeparativeQuotient

end TauCeti.Forcing
