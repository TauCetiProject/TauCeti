/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Order.Antisymmetrization
public import Mathlib.Order.Atoms
public import TauCeti.SetTheory.Forcing.RegularCompletion
public import TauCeti.SetTheory.Forcing.SeparativeQuotient

/-!
# Forcing equivalence

Two preorders of forcing conditions are *forcing equivalent* when their regular-open completions
are isomorphic. This holds as soon as both preorders have completion maps into one Boolean algebra,
complete or not.

Completion maps are stable under precomposition with a *dense map*: a monotone map `f : P → Q`
whose range is dense (every condition of `Q` is strengthened by some `f p`) and which reflects
compatibility (if `f p` and `f p'` are compatible, so are `p` and `p'`). They are also stable
under postcomposition with an order isomorphism of Boolean algebras. Consequently a dense map
induces a forcing equivalence, and so do the following constructions:

* an order isomorphism;
* passing to the antisymmetrization of a preorder;
* passing to the separative quotient of a preorder;
* adjoining a weakest condition to a nonempty preorder, `P ↦ WithTop P`;
* passing from `P` to the nonzero elements of a Boolean algebra into which `P` has a completion
  map, in particular to the nonzero elements of `RO(P)`: forcing with `P` is forcing
  with these nonzero elements, ordered as in the Boolean algebra.

The nonzero elements of a Boolean algebra form a separative partial order, so a completion map
`e : P → B` factors through the separative quotient of `P` as an order embedding into the nonzero
elements of `B` with dense range. For `B = RO(P)`, this embeds the separative quotient densely into
the positive cone of the completion.

An order isomorphism of preorders extends uniquely to an order isomorphism of their completions
compatible with given completion maps into complete Boolean algebras. In particular every
automorphism of a preorder extends to an automorphism of its completion.

Finally, a preorder is forcing equivalent to the one-condition order, whose completion is the
two-element algebra `Prop`, exactly when it is nonempty and any two of its conditions are
compatible.

## Main declarations

* `TauCeti.Forcing.CompletionMap.comp`: precomposition of a completion map with a dense map.
* `TauCeti.Forcing.CompletionMap.compOrderIso`: precomposition of a completion map with an order
  isomorphism.
* `TauCeti.Forcing.CompletionMap.trans`: postcomposition of a completion map with an order
  isomorphism.
* `TauCeti.Forcing.CompletionMap.subtypeNeBot`: the inclusion of the nonzero elements of a Boolean
  algebra is a completion map.
* `TauCeti.Forcing.CompletionMap.toSubtypeNeBot`: a completion map as a dense map into the nonzero
  elements of the Boolean algebra.
* `TauCeti.Forcing.CompletionMap.toProp`: the completion map into the two-element algebra `Prop`
  of a nonempty preorder whose conditions are pairwise compatible.
* `TauCeti.Forcing.CompletionMap.separativeQuotientEmbedding`: the order embedding of the
  separative quotient into the nonzero elements of `B` induced by a completion map, with dense range
  (`TauCeti.Forcing.CompletionMap.exists_separativeQuotientEmbedding_le`).
* `TauCeti.Forcing.CompletionMap.orderIsoOfOrderIso`,
  `TauCeti.Forcing.CompletionMap.eq_orderIsoOfOrderIso`: the order isomorphism of completions
  induced by an order isomorphism of preorders, and its uniqueness.
* `TauCeti.Forcing.ForcingEquivalent`: isomorphism of regular-open completions.
* `TauCeti.Forcing.nonempty_regularCompletion_orderIso_iff`: `RO(P)` is isomorphic to a complete
  Boolean algebra exactly when `P` has a completion map into it.
* `TauCeti.Forcing.forcingEquivalent_iff_nonempty_completionMap`: `P` is forcing equivalent to `Q`
  exactly when `P` has a completion map into `RO(Q)`.
* `TauCeti.Forcing.forcingEquivalent_of_dense`: a dense map induces a forcing equivalence.
* `TauCeti.Forcing.forcingEquivalent_separativeQuotient`: a preorder is forcing equivalent to its
  separative quotient.
* `TauCeti.Forcing.forcingEquivalent_withTop_iff`: adjoining a weakest condition is a forcing
  equivalence exactly for nonempty preorders.
* `TauCeti.Forcing.nonempty_regularCompletion_orderIso_prop_iff`: the preorders whose completion
  is the two-element algebra.
* `TauCeti.Forcing.forcingEquivalent_punit_iff`: forcing equivalence to the one-condition order.

## References

* Thomas Jech, *Set Theory*, third millennium edition, Springer (2003), Chapter 14.
* Kenneth Kunen, *Set Theory: An Introduction to Independence Proofs*, North-Holland (1980),
  Chapter VII.
-/

public section

universe u v w

namespace TauCeti.Forcing

namespace CompletionMap

variable {P : Type u} {Q : Type v} {B C : Type*} [Preorder P] [Preorder Q]

section BooleanAlgebra

variable [BooleanAlgebra B] [BooleanAlgebra C]

/-- Precomposition of a completion map `e` of `Q` with a dense map `f : P →o Q`, that is, a
monotone map reflecting compatibility and with dense range. -/
def comp (e : CompletionMap Q B) (f : P →o Q)
    (hf : ∀ p p', (∃ s, s ≤ f p ∧ s ≤ f p') → ∃ r, r ≤ p ∧ r ≤ p')
    (hd : ∀ q, ∃ p, f p ≤ q) : CompletionMap P B where
  toOrderHom := e.toOrderHom.comp f
  ne_bot' p := e.ne_bot (f p)
  exists_le_le_of_inf_ne_bot' p p' h := hf p p' (e.inf_ne_bot_iff.1 h)
  exists_le' b hb := by
    obtain ⟨q, hq⟩ := e.exists_le hb
    obtain ⟨p, hp⟩ := hd q
    exact ⟨p, (OrderHomClass.mono e hp).trans hq⟩

@[simp]
theorem coe_comp (e : CompletionMap Q B) (f : P →o Q)
    (hf : ∀ p p', (∃ s, s ≤ f p ∧ s ≤ f p') → ∃ r, r ≤ p ∧ r ≤ p') (hd : ∀ q, ∃ p, f p ≤ q) :
    ⇑(e.comp f hf hd) = e ∘ f :=
  (rfl)

/-- Precomposition of a completion map of `Q` with an order isomorphism `φ : P ≃o Q`. -/
def compOrderIso (e : CompletionMap Q B) (φ : P ≃o Q) : CompletionMap P B :=
  e.comp φ.toOrderHom
    (fun _ _ ⟨s, hsp, hsp'⟩ ↦ ⟨φ.symm s, φ.symm_apply_le.2 hsp, φ.symm_apply_le.2 hsp'⟩)
    fun q ↦ ⟨φ.symm q, (φ.apply_symm_apply q).le⟩

@[simp]
theorem coe_compOrderIso (e : CompletionMap Q B) (φ : P ≃o Q) : ⇑(e.compOrderIso φ) = e ∘ φ :=
  (rfl)

/-- Postcomposition of a completion map with an order isomorphism of Boolean algebras. -/
def trans (e : CompletionMap P B) (φ : B ≃o C) : CompletionMap P C where
  toFun p := φ (e p)
  monotone' := φ.monotone.comp (OrderHomClass.mono e)
  ne_bot' p := by simpa only [ne_eq, map_eq_bot_iff] using e.ne_bot p
  exists_le_le_of_inf_ne_bot' p q h := e.inf_ne_bot_iff.1 fun h' ↦ h <| by
    simp only [← φ.map_inf, h', map_bot]
  exists_le' c hc := by
    obtain ⟨p, hp⟩ := e.exists_le (b := φ.symm c) (by simpa only [ne_eq, map_eq_bot_iff])
    exact ⟨p, φ.le_symm_apply.1 hp⟩

@[simp]
theorem coe_trans (e : CompletionMap P B) (φ : B ≃o C) : ⇑(e.trans φ) = φ ∘ e :=
  (rfl)

variable (B) in
/-- The inclusion of the nonzero elements of a Boolean algebra, ordered as in the algebra, is a
completion map. For a complete Boolean algebra `B`, its
`TauCeti.Forcing.CompletionMap.regularCompletionOrderIso` identifies the regular-open completion of
the nonzero elements of `B` with `B`. -/
def subtypeNeBot : CompletionMap {b : B // b ≠ ⊥} B where
  toFun := Subtype.val
  monotone' _ _ h := h
  ne_bot' b := b.property
  exists_le_le_of_inf_ne_bot' b c h := ⟨⟨b.val ⊓ c.val, h⟩, inf_le_left, inf_le_right⟩
  exists_le' b hb := ⟨⟨b, hb⟩, le_rfl⟩

@[simp]
theorem coe_subtypeNeBot : ⇑(subtypeNeBot B) = Subtype.val :=
  (rfl)

/-- A completion map `e : P → B`, viewed as a map into the nonzero elements of `B`. It is a dense
map: monotone, reflecting compatibility
(`TauCeti.Forcing.CompletionMap.exists_le_le_of_toSubtypeNeBot`) and with dense range
(`TauCeti.Forcing.CompletionMap.exists_toSubtypeNeBot_le`). -/
def toSubtypeNeBot (e : CompletionMap P B) : P →o {b : B // b ≠ ⊥} where
  toFun p := ⟨e p, e.ne_bot p⟩
  monotone' _ _ h := OrderHomClass.mono e h

@[simp]
theorem coe_toSubtypeNeBot (e : CompletionMap P B) (p : P) : (e.toSubtypeNeBot p : B) = e p :=
  (rfl)

@[simp]
theorem toSubtypeNeBot_le_toSubtypeNeBot_iff (e : CompletionMap P B) {p q : P} :
    e.toSubtypeNeBot p ≤ e.toSubtypeNeBot q ↔ e p ≤ e q :=
  Subtype.coe_le_coe

/-- Conditions whose images in the nonzero elements of `B` are compatible are compatible. -/
theorem exists_le_le_of_toSubtypeNeBot (e : CompletionMap P B) {p p' : P}
    (h : ∃ s, s ≤ e.toSubtypeNeBot p ∧ s ≤ e.toSubtypeNeBot p') : ∃ r, r ≤ p ∧ r ≤ p' :=
  let ⟨s, hsp, hsp'⟩ := h
  e.inf_ne_bot_iff.1 (ne_bot_of_le_ne_bot s.property (le_inf hsp hsp'))

/-- Every nonzero element of `B` lies above the image of a condition. -/
theorem exists_toSubtypeNeBot_le (e : CompletionMap P B) (b : {b : B // b ≠ ⊥}) :
    ∃ p, e.toSubtypeNeBot p ≤ b :=
  e.exists_le b.property

/-- The range of `TauCeti.Forcing.CompletionMap.toSubtypeNeBot` is dense. -/
theorem isCoinitial_range_toSubtypeNeBot (e : CompletionMap P B) :
    IsCoinitial (Set.range e.toSubtypeNeBot) := fun b ↦
  let ⟨p, hp⟩ := e.exists_toSubtypeNeBot_le b
  ⟨_, Set.mem_range_self p, hp⟩

/-- The local range condition: every nonzero element below the image of `p` lies above the image
of a strengthening of `p`. -/
theorem exists_le_toSubtypeNeBot_le (e : CompletionMap P B) (p : P) (b : {b : B // b ≠ ⊥})
    (hb : b ≤ e.toSubtypeNeBot p) : ∃ r ≤ p, e.toSubtypeNeBot r ≤ b :=
  e.exists_le_apply_le_of_inf_ne_bot <| by
    rw [← coe_toSubtypeNeBot, inf_eq_right.2 (Subtype.coe_le_coe.2 hb)]
    exact b.property

/-- A completion map `e : P → B` factors through the separative quotient of `P` as an order
embedding into the nonzero elements of `B`; its range is dense
(`TauCeti.Forcing.CompletionMap.exists_separativeQuotientEmbedding_le`). For the canonical map
into `RO(P)`, this is the dense embedding of the separative quotient into the positive cone of the
completion. -/
def separativeQuotientEmbedding (e : CompletionMap P B) :
    SeparativeQuotient P ↪o {b : B // b ≠ ⊥} :=
  SeparativeQuotient.lift e.toSubtypeNeBot (fun _ _ ↦ e.exists_le_le_of_toSubtypeNeBot)
    e.exists_toSubtypeNeBot_le fun _ _ h ↦
      -- The nonzero elements of `B` form a separative partial order.
      (subtypeNeBot B).le_iff.2 (sepLE_iff.2 h)

@[simp]
theorem coe_separativeQuotientEmbedding_mk (e : CompletionMap P B) (p : P) :
    (e.separativeQuotientEmbedding (SeparativeQuotient.mk p) : B) = e p :=
  congrArg Subtype.val (SeparativeQuotient.lift_mk _ _ _ _ p)

/-- The embedding of the separative quotient into the nonzero elements of `B` has dense range. -/
theorem exists_separativeQuotientEmbedding_le (e : CompletionMap P B) {b : B} (hb : b ≠ ⊥) :
    ∃ a, (e.separativeQuotientEmbedding a : B) ≤ b :=
  let ⟨p, hp⟩ := e.exists_le hb
  ⟨SeparativeQuotient.mk p, (e.coe_separativeQuotientEmbedding_mk p).trans_le hp⟩

end BooleanAlgebra

section CompleteBooleanAlgebra

variable {R : Type*} {E : Type*} [Preorder R] [CompleteBooleanAlgebra B] [CompleteBooleanAlgebra C]
  [CompleteBooleanAlgebra E]

/-- The order isomorphism of completions induced by an order isomorphism of conditions: for
completion maps `e : P → B` and `f : Q → C` into complete Boolean algebras, an order isomorphism
`π : P ≃o Q` extends to the unique order isomorphism `B ≃o C` sending `e p` to `f (π p)`
(`TauCeti.Forcing.CompletionMap.eq_orderIsoOfOrderIso`). For an automorphism of `P`, this is the
automorphism of its completion through which it acts on Boolean-valued names. Being an order
isomorphism, it preserves arbitrary suprema and infima and the Boolean operations. -/
def orderIsoOfOrderIso (e : CompletionMap P B) (f : CompletionMap Q C) (π : P ≃o Q) : B ≃o C :=
  e.regularCompletionOrderIso.symm.trans (f.compOrderIso π).regularCompletionOrderIso

/-- The induced isomorphism sends the image of `p` to the image of `π p`. -/
@[simp]
theorem orderIsoOfOrderIso_apply (e : CompletionMap P B) (f : CompletionMap Q C) (π : P ≃o Q)
    (p : P) : e.orderIsoOfOrderIso f π (e p) = f (π p) := by
  rw [orderIsoOfOrderIso, OrderIso.trans_apply, ← e.regularCompletionOrderIso_regularCondition,
    OrderIso.symm_apply_apply, regularCompletionOrderIso_regularCondition, coe_compOrderIso,
    Function.comp_apply]

/-- Uniqueness of the induced isomorphism: it is the only order isomorphism `B ≃o C` sending
`e p` to `f (π p)` for every condition `p`. -/
theorem eq_orderIsoOfOrderIso {e : CompletionMap P B} {f : CompletionMap Q C} {π : P ≃o Q}
    {ψ : B ≃o C} (hψ : ∀ p, ψ (e p) = f (π p)) : ψ = e.orderIsoOfOrderIso f π := by
  have h : e.regularCompletionOrderIso.trans ψ = (f.compOrderIso π).regularCompletionOrderIso :=
    eq_regularCompletionOrderIso _ fun p ↦ by
      rw [OrderIso.trans_apply, regularCompletionOrderIso_regularCondition, hψ, coe_compOrderIso,
        Function.comp_apply]
  rw [orderIsoOfOrderIso, ← h, ← OrderIso.trans_assoc, OrderIso.symm_trans_self,
    OrderIso.refl_trans]

@[simp]
theorem orderIsoOfOrderIso_refl (e : CompletionMap P B) :
    e.orderIsoOfOrderIso e (OrderIso.refl P) = OrderIso.refl B :=
  (eq_orderIsoOfOrderIso fun _ ↦ rfl).symm

@[simp]
theorem orderIsoOfOrderIso_symm (e : CompletionMap P B) (f : CompletionMap Q C) (π : P ≃o Q) :
    (e.orderIsoOfOrderIso f π).symm = f.orderIsoOfOrderIso e π.symm :=
  eq_orderIsoOfOrderIso fun q ↦ by
    rw [OrderIso.symm_apply_eq, orderIsoOfOrderIso_apply, OrderIso.apply_symm_apply]

@[simp]
theorem orderIsoOfOrderIso_trans (e : CompletionMap P B) (f : CompletionMap Q C)
    (g : CompletionMap R E) (π : P ≃o Q) (σ : Q ≃o R) :
    (e.orderIsoOfOrderIso f π).trans (f.orderIsoOfOrderIso g σ) =
      e.orderIsoOfOrderIso g (π.trans σ) :=
  eq_orderIsoOfOrderIso fun p ↦ by
    rw [OrderIso.trans_apply, orderIsoOfOrderIso_apply, orderIsoOfOrderIso_apply,
      OrderIso.trans_apply]

end CompleteBooleanAlgebra

/-- The constant map with value `⊤` from a nonempty preorder in which any two conditions are
compatible into the two-element algebra `Prop` is a completion map. -/
def toProp [Nonempty P] (h : ∀ p q : P, ∃ r, r ≤ p ∧ r ≤ q) : CompletionMap P Prop where
  toFun _ := ⊤
  monotone' _ _ _ := le_rfl
  ne_bot' _ := top_ne_bot
  exists_le_le_of_inf_ne_bot' p q _ := h p q
  exists_le' b hb := ⟨Classical.arbitrary P, ((eq_bot_or_eq_top b).resolve_left hb).ge⟩

@[simp]
theorem coe_toProp [Nonempty P] (h : ∀ p q : P, ∃ r, r ≤ p ∧ r ≤ q) : ⇑(toProp h) = fun _ ↦ ⊤ :=
  (rfl)

end CompletionMap

/-- Two preorders of forcing conditions are forcing equivalent when their regular-open completions
are isomorphic. -/
def ForcingEquivalent (P : Type u) (Q : Type v) [Preorder P] [Preorder Q] : Prop :=
  Nonempty (RegularCompletion P ≃o RegularCompletion Q)

variable {P : Type u} {Q : Type v} {R : Type w} [Preorder P] [Preorder Q] [Preorder R]

theorem forcingEquivalent_iff :
    ForcingEquivalent P Q ↔ Nonempty (RegularCompletion P ≃o RegularCompletion Q) :=
  (Iff.rfl)

namespace ForcingEquivalent

@[refl]
protected theorem refl (P : Type u) [Preorder P] : ForcingEquivalent P P :=
  ⟨OrderIso.refl _⟩

@[symm]
protected theorem symm (h : ForcingEquivalent P Q) : ForcingEquivalent Q P :=
  h.map OrderIso.symm

@[trans]
protected theorem trans (h : ForcingEquivalent P Q) (h' : ForcingEquivalent Q R) :
    ForcingEquivalent P R :=
  h.elim fun φ ↦ h'.map φ.trans

end ForcingEquivalent

theorem forcingEquivalent_comm : ForcingEquivalent P Q ↔ ForcingEquivalent Q P :=
  ⟨ForcingEquivalent.symm, ForcingEquivalent.symm⟩

/-- A dense map, that is, a monotone map reflecting compatibility and with dense range, induces a
forcing equivalence. -/
theorem forcingEquivalent_of_dense (f : P →o Q)
    (hf : ∀ p p', (∃ s, s ≤ f p ∧ s ≤ f p') → ∃ r, r ≤ p ∧ r ≤ p')
    (hd : ∀ q, ∃ p, f p ≤ q) : ForcingEquivalent P Q :=
  ⟨(regularCompletionMap.comp f hf hd).regularCompletionOrderIso⟩

/-- Order-isomorphic preorders are forcing equivalent. -/
theorem _root_.OrderIso.forcingEquivalent (φ : P ≃o Q) : ForcingEquivalent P Q :=
  ⟨(regularCompletionMap.compOrderIso φ).regularCompletionOrderIso⟩

/-- A preorder is forcing equivalent to its antisymmetrization. -/
theorem forcingEquivalent_antisymmetrization :
    ForcingEquivalent P (Antisymmetrization P (· ≤ ·)) :=
  forcingEquivalent_of_dense ⟨toAntisymmetrization (· ≤ ·), toAntisymmetrization_mono⟩
    (fun _ _ ⟨s, hsp, hsp'⟩ ↦ by
      induction s using Antisymmetrization.ind with
      | _ s =>
        exact ⟨s, toAntisymmetrization_le_toAntisymmetrization_iff.1 hsp,
          toAntisymmetrization_le_toAntisymmetrization_iff.1 hsp'⟩)
    fun q ↦ by
      induction q using Antisymmetrization.ind with
      | _ q => exact ⟨q, le_rfl⟩

/-- A preorder is forcing equivalent to its separative quotient. -/
theorem forcingEquivalent_separativeQuotient : ForcingEquivalent P (SeparativeQuotient P) :=
  forcingEquivalent_of_dense ⟨SeparativeQuotient.mk, SeparativeQuotient.mk_mono⟩
    (fun _ _ ↦ SeparativeQuotient.exists_le_mk_and_le_mk_iff.1) fun a ↦
      let ⟨p, hp⟩ := SeparativeQuotient.mk_surjective a
      ⟨p, hp.le⟩

/-- Adjoining a weakest condition to a preorder is a forcing equivalence exactly when the preorder
is nonempty. For empty `P`, the completion of `P` is trivial while that of `WithTop P` is not. -/
theorem forcingEquivalent_withTop_iff : ForcingEquivalent P (WithTop P) ↔ Nonempty P := by
  refine ⟨fun ⟨φ⟩ ↦ ?_, fun ⟨p₀⟩ ↦ ?_⟩
  · rw [← nontrivial_regularCompletion_iff]
    exact φ.symm.injective.nontrivial
  · refine forcingEquivalent_of_dense ⟨WithTop.some, WithTop.coe_mono⟩
      (fun _ _ ⟨s, hsp, hsp'⟩ ↦ ?_) fun q ↦ ?_
    · induction s with
      | top => simp at hsp
      | coe s => exact ⟨s, WithTop.coe_le_coe.1 hsp, WithTop.coe_le_coe.1 hsp'⟩
    · induction q with
      | top => exact ⟨p₀, le_top⟩
      | coe q => exact ⟨q, le_rfl⟩

/-- A preorder with a completion map into a Boolean algebra `B` is forcing equivalent to the nonzero
elements of `B`, ordered as in `B`: the completion map is a dense map into them. In particular,
a preorder is forcing equivalent to the nonzero elements of its regular-open completion. -/
theorem CompletionMap.forcingEquivalent_subtypeNeBot {B : Type*} [BooleanAlgebra B]
    (e : CompletionMap P B) : ForcingEquivalent P {b : B // b ≠ ⊥} :=
  forcingEquivalent_of_dense e.toSubtypeNeBot (fun _ _ ↦ e.exists_le_le_of_toSubtypeNeBot)
    e.exists_toSubtypeNeBot_le

/-- Two preorders with completion maps into the same Boolean algebra are forcing equivalent. The
Boolean algebra need not be complete. -/
theorem CompletionMap.forcingEquivalent {B : Type*} [BooleanAlgebra B]
    (e : CompletionMap P B) (e' : CompletionMap Q B) : ForcingEquivalent P Q :=
  e.forcingEquivalent_subtypeNeBot.trans e'.forcingEquivalent_subtypeNeBot.symm

/-- The regular-open completion of `P` is isomorphic to a complete Boolean algebra `B` exactly when
`P` has a completion map into `B`. -/
theorem nonempty_regularCompletion_orderIso_iff {B : Type*} [CompleteBooleanAlgebra B] :
    Nonempty (RegularCompletion P ≃o B) ↔ Nonempty (CompletionMap P B) :=
  ⟨fun ⟨φ⟩ ↦ ⟨regularCompletionMap.trans φ⟩, fun ⟨e⟩ ↦ ⟨e.regularCompletionOrderIso⟩⟩

/-- `P` is forcing equivalent to `Q` exactly when `P` has a completion map into `RO(Q)`. -/
theorem forcingEquivalent_iff_nonempty_completionMap :
    ForcingEquivalent P Q ↔ Nonempty (CompletionMap P (RegularCompletion Q)) :=
  nonempty_regularCompletion_orderIso_iff

/-- A preorder has a completion map into the two-element algebra `Prop` exactly when it is nonempty
and any two of its conditions are compatible. -/
theorem nonempty_completionMap_prop_iff :
    Nonempty (CompletionMap P Prop) ↔ Nonempty P ∧ ∀ p q : P, ∃ r, r ≤ p ∧ r ≤ q := by
  refine ⟨fun ⟨e⟩ ↦ ⟨?_, fun p q ↦ e.inf_ne_bot_iff.1 ?_⟩, fun ⟨_, h⟩ ↦ ⟨CompletionMap.toProp h⟩⟩
  · obtain ⟨p, -⟩ := e.exists_le (b := ⊤) top_ne_bot
    exact ⟨p⟩
  · rw [(eq_bot_or_eq_top (e p)).resolve_left (e.ne_bot p),
      (eq_bot_or_eq_top (e q)).resolve_left (e.ne_bot q), inf_top_eq]
    exact top_ne_bot

/-- The regular-open completion of a preorder is the two-element algebra `Prop` exactly when the
preorder is nonempty and any two of its conditions are compatible. In particular, the completion of
the one-condition order is `Prop`. -/
theorem nonempty_regularCompletion_orderIso_prop_iff :
    Nonempty (RegularCompletion P ≃o Prop) ↔ Nonempty P ∧ ∀ p q : P, ∃ r, r ≤ p ∧ r ≤ q := by
  rw [nonempty_regularCompletion_orderIso_iff, nonempty_completionMap_prop_iff]

/-- A preorder is forcing equivalent to the one-condition order exactly when it is nonempty and any
two of its conditions are compatible. -/
theorem forcingEquivalent_punit_iff :
    ForcingEquivalent P PUnit.{w + 1} ↔ Nonempty P ∧ ∀ p q : P, ∃ r, r ≤ p ∧ r ≤ q := by
  obtain ⟨φ₀⟩ := nonempty_regularCompletion_orderIso_prop_iff (P := PUnit.{w + 1}).2
    ⟨inferInstance, fun _ _ ↦ ⟨PUnit.unit, le_rfl, le_rfl⟩⟩
  rw [← nonempty_regularCompletion_orderIso_prop_iff]
  exact ⟨fun ⟨φ⟩ ↦ ⟨φ.trans φ₀⟩, fun ⟨ψ⟩ ↦ ⟨ψ.trans φ₀.symm⟩⟩

end TauCeti.Forcing
