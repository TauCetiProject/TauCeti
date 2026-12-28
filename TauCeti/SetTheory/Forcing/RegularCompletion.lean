/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Order.Hom.CompleteLattice
public import TauCeti.Order.Heyting.Regular
public import TauCeti.Order.Monotone.Basic
public import TauCeti.Order.UpperLower
public import TauCeti.SetTheory.Forcing.SeparativeQuotient

/-!
# The regular-open Boolean completion of a preorder of conditions

For a preorder `P` of forcing conditions (smaller conditions are stronger), the regular-open
completion `RO(P)` is the complete Boolean algebra `Heyting.Regular (LowerSet P)` of regular
elements of the frame of lower sets of `P`. Each condition `p` is sent to the regularization of
its principal lower set. This map lands in the nonzero elements, is monotone, reflects and
preserves compatibility, and has dense range, and these properties characterise `RO(P)` up to a
unique order isomorphism among complete Boolean algebras.

Two conditions `p` and `q` are compatible when they have a common strengthening,
`∃ r, r ≤ p ∧ r ≤ q`, and `p` is below `q` in the separative preorder when every strengthening of
`p` is compatible with `q`. Both notions are written out explicitly in the statements below.

## Main declarations

* `TauCeti.Forcing.RegularCompletion P`: the regular-open completion `RO(P)`.
* `TauCeti.Forcing.regularCondition`: the canonical map `P → RO(P)`.
* `TauCeti.Forcing.regularCondition_inf_regularCondition_ne_bot_iff`: two conditions are
  compatible if and only if their images meet.
* `TauCeti.Forcing.regularCondition_le_regularCondition_iff`: the canonical map reflects exactly
  the separative preorder.
* `TauCeti.Forcing.exists_regularCondition_le`: the image of the canonical map is dense.
* `TauCeti.Forcing.regularConditionEmbedding`: for a separative partial order, the canonical map
  is an order embedding.
* `TauCeti.Forcing.nontrivial_regularCompletion_iff`: `RO(P)` is nontrivial exactly when `P` is
  nonempty, and `TauCeti.Forcing.subsingleton_regularCompletion_iff`: it is the one-element
  algebra exactly when `P` is empty.
* `TauCeti.Forcing.CompletionMap`: a dense, compatibility-reflecting map into the nonzero elements
  of a Boolean algebra.
* `TauCeti.Forcing.CompletionMap.apply_le_apply_iff_of_separative`: for a separative preorder, a
  completion map preserves and reflects the order; it is an order embedding when `P` is a partial
  order.
* `TauCeti.Forcing.CompletionMap.apply_le_himp_iff`,
  `TauCeti.Forcing.CompletionMap.apply_le_iSup_apply_inf_iff`: the image of `p` lies below an
  implication, or below a supremum of images weighted by elements of `B`, exactly when the
  corresponding condition holds for (densely many) strengthenings of `p`.
* `TauCeti.Forcing.CompletionMap.apply_le_iSup_iff`: the image of `p` lies below the supremum of a
  family exactly when the conditions whose image lies below a member of the family are dense
  below `p`.
* `TauCeti.Forcing.CompletionMap.map_le_map_iff_of_forall_ne_bot`,
  `TauCeti.Forcing.CompletionMap.injective_of_forall_ne_bot`: a homomorphism of Boolean algebras
  out of `B` that sends no image of a condition to `⊥` is an order embedding.
* `TauCeti.Forcing.CompletionMap.le_iSup₂_iff`: a set of conditions is predense below `p` exactly
  when the image of `p` lies below the supremum of its images.
* `TauCeti.Forcing.CompletionMap.regularCompletionOrderIso`: a completion map into a complete
  Boolean algebra induces an order isomorphism from `RO(P)` agreeing with it on conditions; it is
  the unique such isomorphism (`TauCeti.Forcing.CompletionMap.eq_regularCompletionOrderIso`).

## References

* Thomas Jech, *Set Theory*, third millennium edition, Springer (2003), Chapter 14.
* Kenneth Kunen, *Set Theory: An Introduction to Independence Proofs*, North-Holland (1980),
  Chapter VII.
-/

public section

namespace TauCeti.Forcing

open Heyting

variable {P : Type*}

/-- The regular-open Boolean completion `RO(P)` of a preorder `P` of forcing conditions: the
regular elements of the frame of lower sets of `P`. It is a complete Boolean algebra
(`Heyting.Regular.instCompleteBooleanAlgebra`). -/
abbrev RegularCompletion (P : Type*) [LE P] : Type _ :=
  Regular (LowerSet P)

section Preorder

variable [Preorder P] {p q r : P} {b : RegularCompletion P}

/-- The canonical map `P → RO(P)`: the regularization of the principal lower set of a
condition. -/
def regularCondition (p : P) : RegularCompletion P :=
  Regular.toRegular (LowerSet.Iic p)

theorem regularCondition_def (p : P) :
    regularCondition p = Regular.toRegular (LowerSet.Iic p) :=
  (rfl)

/-- As a lower set, the image of `p` is the double pseudocomplement of its principal lower set. -/
theorem coe_regularCondition (p : P) :
    (regularCondition p : LowerSet P) = (LowerSet.Iic p)ᶜᶜ :=
  Regular.coe_toRegular _

/-- A condition `r` lies in the image of `p` exactly when every strengthening of `r` is compatible
with `p`, that is, when `r` is below `p` in the separative preorder. -/
theorem mem_regularCondition_iff :
    r ∈ (regularCondition p : LowerSet P) ↔ ∀ s ≤ r, ∃ t, t ≤ s ∧ t ≤ p := by
  simp only [coe_regularCondition, LowerSet.mem_compl_compl_iff_forall_le_exists_le_mem,
    LowerSet.mem_Iic_iff]

/-- Every strengthening of `p` lies in the image of `p`. -/
theorem mem_regularCondition_of_le (h : r ≤ p) : r ∈ (regularCondition p : LowerSet P) :=
  mem_regularCondition_iff.2 fun s hs ↦ ⟨s, le_rfl, hs.trans h⟩

@[simp]
theorem mem_regularCondition_self (p : P) : p ∈ (regularCondition p : LowerSet P) :=
  mem_regularCondition_of_le le_rfl

/-- The image of `p` is below a regular lower set `b` exactly when `p ∈ b`. -/
theorem regularCondition_le_iff : regularCondition p ≤ b ↔ p ∈ (b : LowerSet P) := by
  rw [regularCondition_def, Regular.gi.gc.le_iff_le, LowerSet.Iic_le]

/-- The canonical map is monotone: stronger conditions have smaller images. -/
theorem regularCondition_mono : Monotone (regularCondition : P → RegularCompletion P) :=
  fun _ _ h ↦ Regular.toRegular.monotone (LowerSet.Iic_le.2 h)

/-- Conditions are sent to nonzero elements: zero is not a forcing condition. -/
@[simp]
theorem regularCondition_ne_bot (p : P) : regularCondition p ≠ ⊥ := by
  intro h
  simpa [h] using mem_regularCondition_self p

/-- The canonical map reflects exactly the separative preorder: the image of `p` is below the
image of `q` if and only if every strengthening of `p` is compatible with `q`. -/
theorem regularCondition_le_regularCondition_iff :
    regularCondition p ≤ regularCondition q ↔ SepLE p q := by
  rw [regularCondition_le_iff, mem_regularCondition_iff, sepLE_iff]

/-- The image of the canonical map is dense: every nonzero element of `RO(P)` lies above the image
of some condition. -/
theorem exists_regularCondition_le (hb : b ≠ ⊥) : ∃ p, regularCondition p ≤ b := by
  obtain ⟨p, hp⟩ := LowerSet.coe_nonempty.2 fun h ↦ hb (Regular.coe_injective h)
  exact ⟨p, regularCondition_le_iff.2 hp⟩

/-- Two conditions are compatible if and only if their images in `RO(P)` meet. -/
theorem regularCondition_inf_regularCondition_ne_bot_iff :
    regularCondition p ⊓ regularCondition q ≠ ⊥ ↔ ∃ r, r ≤ p ∧ r ≤ q := by
  refine ⟨fun h ↦ ?_, regularCondition_mono.inf_ne_bot_of_exists_le_le regularCondition_ne_bot⟩
  obtain ⟨r, hr⟩ := exists_regularCondition_le h
  rw [le_inf_iff, regularCondition_le_iff, regularCondition_le_iff] at hr
  obtain ⟨t, htr, htp⟩ := mem_regularCondition_iff.1 hr.1 r le_rfl
  obtain ⟨u, hut, huq⟩ := mem_regularCondition_iff.1 ((regularCondition q : LowerSet P).lower
    htr hr.2) t le_rfl
  exact ⟨u, hut.trans htp, huq⟩

/-- Every element of `RO(P)` is the supremum of the images of the conditions it contains. -/
theorem iSup₂_regularCondition (b : RegularCompletion P) :
    ⨆ p ∈ (b : LowerSet P), regularCondition p = b := by
  refine le_antisymm (iSup₂_le fun p hp ↦ regularCondition_le_iff.2 hp) ?_
  refine Regular.coe_le_coe.1 (LowerSet.coe_subset_coe.1 fun p hp ↦ ?_)
  exact regularCondition_le_iff.1
    (le_iSup₂ (f := fun p (_ : p ∈ (b : LowerSet P)) ↦ regularCondition p) p hp)

/-- `RO(P)` is nontrivial exactly when `P` is nonempty. For empty `P` it is the one-element
algebra. -/
theorem nontrivial_regularCompletion_iff : Nontrivial (RegularCompletion P) ↔ Nonempty P := by
  refine ⟨fun h ↦ ?_, fun ⟨p⟩ ↦ ⟨⟨regularCondition p, ⊥, regularCondition_ne_bot p⟩⟩⟩
  obtain ⟨b, hb⟩ := exists_ne (⊥ : RegularCompletion P)
  exact ⟨(exists_regularCondition_le hb).choose⟩

instance [Nonempty P] : Nontrivial (RegularCompletion P) :=
  nontrivial_regularCompletion_iff.2 ‹_›

/-- `RO(P)` is the one-element algebra exactly when `P` is empty. -/
theorem subsingleton_regularCompletion_iff : Subsingleton (RegularCompletion P) ↔ IsEmpty P := by
  rw [← not_nontrivial_iff_subsingleton, nontrivial_regularCompletion_iff, not_nonempty_iff]

instance [IsEmpty P] : Subsingleton (RegularCompletion P) :=
  subsingleton_regularCompletion_iff.2 ‹_›

/-- An element of `RO(P)` contains a condition `p` if and only if every strengthening of `p` can be
strengthened into it. -/
theorem RegularCompletion.mem_iff_forall_le_exists_le_mem (b : RegularCompletion P) :
    p ∈ (b : LowerSet P) ↔ ∀ r ≤ p, ∃ s, s ≤ r ∧ s ∈ (b : LowerSet P) := by
  rw [← LowerSet.mem_compl_compl_iff_forall_le_exists_le_mem, b.prop.eq]

end Preorder

section PartialOrder

variable [PartialOrder P]

/-- For a separative partial order, in which `p ≤ q` as soon as every strengthening of `p` is
compatible with `q`, the canonical map `P → RO(P)` is an order embedding. -/
def regularConditionEmbedding (hsep : ∀ p q : P, (∀ r ≤ p, ∃ s, s ≤ r ∧ s ≤ q) → p ≤ q) :
    P ↪o RegularCompletion P :=
  OrderEmbedding.ofMapLEIff regularCondition fun _ _ ↦
    regularCondition_le_regularCondition_iff.trans ⟨fun h ↦ hsep _ _ (sepLE_iff.1 h), sepLE_of_le⟩

@[simp]
theorem regularConditionEmbedding_apply
    (hsep : ∀ p q : P, (∀ r ≤ p, ∃ s, s ≤ r ∧ s ≤ q) → p ≤ q) (p : P) :
    regularConditionEmbedding hsep p = regularCondition p :=
  (rfl)

end PartialOrder

/-- A completion map of a preorder `P` of conditions into a Boolean algebra `B`: a monotone map
into the nonzero elements of `B` whose range is dense, and such that two conditions are
compatible as soon as their images meet. The canonical map `P → RO(P)` is one
(`TauCeti.Forcing.regularCompletionMap`), and a completion map into a complete Boolean algebra
identifies it with `RO(P)` (`TauCeti.Forcing.CompletionMap.regularCompletionOrderIso`). -/
structure CompletionMap (P B : Type*) [Preorder P] [BooleanAlgebra B] extends P →o B where
  /-- Every condition is sent to a nonzero element. -/
  ne_bot' (p : P) : toFun p ≠ ⊥
  /-- Two conditions whose images meet are compatible. -/
  exists_le_le_of_inf_ne_bot' (p q : P) : toFun p ⊓ toFun q ≠ ⊥ → ∃ r, r ≤ p ∧ r ≤ q
  /-- The range is dense: every nonzero element lies above the image of a condition. -/
  exists_le' (b : B) : b ≠ ⊥ → ∃ p, toFun p ≤ b

namespace CompletionMap

variable {B : Type*} [Preorder P]

section BooleanAlgebra

variable [BooleanAlgebra B]

instance : FunLike (CompletionMap P B) P B where
  coe e := e.toFun
  coe_injective e f h := by
    obtain ⟨⟨_, _⟩, _⟩ := e
    obtain ⟨⟨_, _⟩, _⟩ := f
    congr

instance : OrderHomClass (CompletionMap P B) P B where
  map_rel e _ _ h := e.monotone' h

@[ext]
theorem ext {e f : CompletionMap P B} (h : ∀ p, e p = f p) : e = f :=
  DFunLike.ext _ _ h

@[simp]
theorem coe_mk (f : P →o B) (h₁ h₂ h₃) : ⇑(CompletionMap.mk f h₁ h₂ h₃) = f :=
  (rfl)

variable (e : CompletionMap P B) {p q : P} {b c : B}

@[simp]
theorem coe_toOrderHom : ⇑e.toOrderHom = e :=
  (rfl)

@[simp]
theorem ne_bot (p : P) : e p ≠ ⊥ :=
  e.ne_bot' p

/-- An image lying below `b` meets `b`. -/
theorem inf_ne_bot_of_le (h : e p ≤ b) : e p ⊓ b ≠ ⊥ := by
  rw [inf_eq_left.2 h]
  exact e.ne_bot p

/-- An image lying below `b` does not lie below `bᶜ`. -/
theorem not_le_compl_of_le (h : e p ≤ b) : ¬e p ≤ bᶜ :=
  fun h' ↦ e.ne_bot p ((disjoint_compl_right.mono_left h).eq_bot_of_le h')

/-- Density of the range: every nonzero element lies above the image of a condition. -/
theorem exists_le (hb : b ≠ ⊥) : ∃ p, e p ≤ b :=
  e.exists_le' b hb

/-- Two conditions are compatible if and only if their images meet. -/
theorem inf_ne_bot_iff : e p ⊓ e q ≠ ⊥ ↔ ∃ r, r ≤ p ∧ r ≤ q :=
  ⟨e.exists_le_le_of_inf_ne_bot' p q, (OrderHomClass.mono e).inf_ne_bot_of_exists_le_le e.ne_bot⟩

/-- Two conditions are incompatible if and only if their images are disjoint. -/
theorem disjoint_iff : Disjoint (e p) (e q) ↔ ¬∃ r, r ≤ p ∧ r ≤ q := by
  rw [← e.inf_ne_bot_iff, _root_.disjoint_iff, not_not]

/-- If `c` does not lie below `b`, some condition has its image below `c` and disjoint from `b`. -/
theorem exists_le_le_compl_of_not_le (h : ¬c ≤ b) : ∃ p, e p ≤ c ∧ e p ≤ bᶜ := by
  obtain ⟨p, hp⟩ := e.exists_le (b := c ⊓ bᶜ) fun h' ↦
    h (disjoint_compl_right_iff.1 (_root_.disjoint_iff.2 h'))
  exact ⟨p, le_inf_iff.1 hp⟩

/-- An element `c` lies below `b` as soon as every condition whose image lies below `c` has its
image below `b`. -/
theorem le_of_forall_le_imp_le (h : ∀ p, e p ≤ c → e p ≤ b) : c ≤ b := by
  by_contra hcb
  obtain ⟨p, hpc, hpb⟩ := e.exists_le_le_compl_of_not_le hcb
  exact e.not_le_compl_of_le (h p hpc) hpb

/-- The image of `p` lies below `b` as soon as every strengthening of `p` can be strengthened to a
condition whose image lies below `b`. -/
theorem le_of_forall_le_exists_le (h : ∀ r ≤ p, ∃ s, s ≤ r ∧ e s ≤ b) : e p ≤ b := by
  by_contra hpb
  obtain ⟨r, hrp, hrb⟩ := e.exists_le_le_compl_of_not_le hpb
  obtain ⟨r', hr'r, hr'p⟩ := e.inf_ne_bot_iff.1 (e.inf_ne_bot_of_le hrp)
  obtain ⟨s, hsr', hsb⟩ := h r' hr'p
  exact e.not_le_compl_of_le hsb ((OrderHomClass.mono e (hsr'.trans hr'r)).trans hrb)

/-- A completion map reflects exactly the separative preorder: the image of `p` lies below the
image of `q` if and only if every strengthening of `p` is compatible with `q`. -/
theorem le_iff : e p ≤ e q ↔ SepLE p q := by
  rw [sepLE_iff]
  refine ⟨fun h r hr ↦ e.inf_ne_bot_iff.1 (e.inf_ne_bot_of_le ((OrderHomClass.mono e hr).trans h)),
    fun h ↦ e.le_of_forall_le_exists_le fun r hr ↦
      (h r hr).imp fun s hs ↦ ⟨hs.1, OrderHomClass.mono e hs.2⟩⟩

/-- For a separative preorder, a completion map preserves and reflects the order: the image of `p`
lies below the image of `q` if and only if `p ≤ q`. It is an order embedding when `P` is a partial
order. -/
theorem apply_le_apply_iff_of_separative
    (hsep : ∀ p q : P, (∀ r ≤ p, ∃ s, s ≤ r ∧ s ≤ q) → p ≤ q) : e p ≤ e q ↔ p ≤ q :=
  ⟨fun h ↦ hsep p q (sepLE_iff.1 (e.le_iff.1 h)), fun h ↦ OrderHomClass.mono e h⟩

/-- If the image of `p` meets `b`, some strengthening of `p` has its image below `b`. -/
theorem exists_le_apply_le_of_inf_ne_bot (h : e p ⊓ b ≠ ⊥) : ∃ q ≤ p, e q ≤ b := by
  obtain ⟨r, hr⟩ := e.exists_le h
  obtain ⟨q, hqr, hqp⟩ := sepLE_iff.1 (e.le_iff.1 (hr.trans inf_le_left)) r le_rfl
  exact ⟨q, hqp, (OrderHomClass.mono e hqr).trans (hr.trans inf_le_right)⟩

/-- A nonzero element below the image of `p` lies above the image of a strengthening of `p`. -/
theorem exists_le_apply_le_of_le (hb : b ≠ ⊥) (h : b ≤ e p) : ∃ q ≤ p, e q ≤ b :=
  e.exists_le_apply_le_of_inf_ne_bot (by rwa [inf_eq_right.2 h])

/-- The image of `p` lies below `b ⇨ c` if and only if every strengthening of `p` whose image lies
below `b` has its image below `c`. -/
theorem apply_le_himp_iff : e p ≤ b ⇨ c ↔ ∀ q ≤ p, e q ≤ b → e q ≤ c := by
  refine ⟨fun h q hq hb ↦ (le_inf hb ((OrderHomClass.mono e hq).trans h)).trans inf_himp_le,
    fun h ↦ le_himp_iff.2 <| e.le_of_forall_le_imp_le fun r hr ↦
      e.le_of_forall_le_exists_le fun s hs ↦ ?_⟩
  -- A strengthening `s` of `r` is compatible with `p`, as the image of `r` lies below that of `p`.
  obtain ⟨t, hts, htp⟩ := sepLE_iff.1 (e.le_iff.1 (hr.trans inf_le_left)) s hs
  exact ⟨t, hts, h t htp (((OrderHomClass.mono e (hts.trans hs)).trans hr).trans inf_le_right)⟩

/-- The image of `p` lies below `e q ⇨ b` if and only if every common strengthening of `p` and `q`
has its image below `b`. -/
theorem apply_le_apply_himp_iff : e p ≤ e q ⇨ b ↔ ∀ r ≤ p, r ≤ q → e r ≤ b := by
  rw [apply_le_himp_iff]
  refine ⟨fun h r hrp hrq ↦ h r hrp (OrderHomClass.mono e hrq),
    fun h r hrp hrq ↦ e.le_of_forall_le_exists_le fun s hs ↦ ?_⟩
  obtain ⟨t, hts, htq⟩ := sepLE_iff.1 (e.le_iff.1 hrq) s hs
  exact ⟨t, hts, h t ((hts.trans hs).trans hrp) htq⟩

section Hom

variable {C F : Type*} [BooleanAlgebra C] [FunLike F B C] [BoundedLatticeHomClass F B C] {φ : F}

/-- A homomorphism of Boolean algebras `φ : B → C` sending the image of every condition to a
nonzero element reflects the order. -/
theorem map_le_map_iff_of_forall_ne_bot (h : ∀ p, φ (e p) ≠ ⊥) : φ b ≤ φ c ↔ b ≤ c := by
  refine ⟨fun hbc ↦ by_contra fun hcb ↦ ?_, fun hbc ↦ OrderHomClass.mono φ hbc⟩
  obtain ⟨p, hpb, hpc⟩ := e.exists_le_le_compl_of_not_le hcb
  refine h p (le_bot_iff.1 ?_)
  calc φ (e p) ≤ φ c ⊓ (φ c)ᶜ := le_inf ((OrderHomClass.mono φ hpb).trans hbc)
        ((OrderHomClass.mono φ hpc).trans_eq (map_compl' φ c))
    _ = ⊥ := inf_compl_eq_bot

/-- A homomorphism of Boolean algebras `φ : B → C` sending the image of every condition to a
nonzero element is injective. -/
theorem injective_of_forall_ne_bot (h : ∀ p, φ (e p) ≠ ⊥) : Function.Injective φ :=
  fun _ _ hbc ↦ le_antisymm ((e.map_le_map_iff_of_forall_ne_bot h).1 hbc.le)
    ((e.map_le_map_iff_of_forall_ne_bot h).1 hbc.ge)

end Hom

/-- The regular lower set of conditions whose image lies below `b`. -/
def regularLowerSet (b : B) : RegularCompletion P :=
  ⟨⟨{p | e p ≤ b}, fun _ _ h hp ↦ (OrderHomClass.mono e h).trans hp⟩, le_antisymm
    (fun _ hp ↦ e.le_of_forall_le_exists_le
      (LowerSet.mem_compl_compl_iff_forall_le_exists_le_mem.1 hp)) le_compl_compl⟩

@[simp]
theorem mem_regularLowerSet : p ∈ (e.regularLowerSet b : LowerSet P) ↔ e p ≤ b :=
  (Iff.rfl)

theorem regularLowerSet_mono : Monotone e.regularLowerSet := fun _ _ h ↦
  Regular.coe_le_coe.1 (LowerSet.coe_subset_coe.1 fun _ hp ↦
    e.mem_regularLowerSet.2 ((e.mem_regularLowerSet.1 hp).trans h))

/-- The conditions whose image lies below the image of `p` form the image of `p` in `RO(P)`. -/
@[simp]
theorem regularLowerSet_eq_regularCondition (p : P) :
    e.regularLowerSet (e p) = regularCondition p :=
  Regular.coe_injective <| SetLike.ext fun r ↦ by
    rw [mem_regularLowerSet, mem_regularCondition_iff, e.le_iff, sepLE_iff]

end BooleanAlgebra

section CompleteBooleanAlgebra

variable [CompleteBooleanAlgebra B] (e : CompletionMap P B) {p : P} {A : Set P}

/-- Every element of `B` is the supremum of the images of the conditions below it. -/
theorem iSup₂_regularLowerSet (b : B) :
    ⨆ p ∈ (e.regularLowerSet b : LowerSet P), e p = b :=
  le_antisymm (iSup₂_le fun _ hp ↦ e.mem_regularLowerSet.1 hp)
    (e.le_of_forall_le_imp_le fun p hp ↦ le_iSup₂_of_le p (e.mem_regularLowerSet.2 hp) le_rfl)

/-- The image of `p` lies below the weighted supremum `⨆ k, e (t k) ⊓ c k` if and only if densely
many strengthenings `q` of `p` lie below some `t k` with the image of `q` below `c k`. -/
theorem apply_le_iSup_apply_inf_iff {ι : Sort*} {t : ι → P} {c : ι → B} :
    e p ≤ ⨆ k, e (t k) ⊓ c k ↔ ∀ r ≤ p, ∃ q ≤ r, ∃ k, q ≤ t k ∧ e q ≤ c k := by
  refine ⟨fun h r hr ↦ ?_, fun h ↦ e.le_of_forall_le_exists_le fun r hr ↦ ?_⟩
  · -- The image of `r` is nonzero and below the supremum, so it meets one of its terms.
    obtain ⟨k, hk⟩ : ∃ k, e r ⊓ (e (t k) ⊓ c k) ≠ ⊥ := by
      by_contra! hk
      exact e.inf_ne_bot_of_le ((OrderHomClass.mono e hr).trans h)
        (by rw [inf_iSup_eq, iSup_eq_bot]; exact hk)
    obtain ⟨q, hqr, hq⟩ := e.exists_le_apply_le_of_inf_ne_bot hk
    obtain ⟨q', hq'q, hq't⟩ := sepLE_iff.1 (e.le_iff.1 (hq.trans inf_le_left)) q le_rfl
    exact ⟨q', hq'q.trans hqr, k, hq't, (OrderHomClass.mono e hq'q).trans (hq.trans inf_le_right)⟩
  · obtain ⟨q, hqr, k, hqt, hqc⟩ := h r hr
    exact ⟨q, hqr, le_iSup_of_le k (le_inf (OrderHomClass.mono e hqt) hqc)⟩

/-- The image of `p` lies below `e s ⇨ ⨆ k, e (t k) ⊓ c k` if and only if densely many
strengthenings `q` of `p` satisfy: if `q ≤ s`, then `q` lies below some `t k` with the image of `q`
below `c k`. -/
theorem apply_le_apply_himp_iSup_apply_inf_iff {s : P} {ι : Sort*} {t : ι → P} {c : ι → B} :
    e p ≤ e s ⇨ ⨆ k, e (t k) ⊓ c k ↔ ∀ r ≤ p, ∃ q ≤ r, q ≤ s → ∃ k, q ≤ t k ∧ e q ≤ c k := by
  simp only [e.apply_le_apply_himp_iff, e.apply_le_iSup_apply_inf_iff]
  refine ⟨fun h r hr ↦ ?_, fun h q hq hqs r hrq ↦ ?_⟩
  · -- Strengthen `r` below `s` if possible; otherwise `r` itself satisfies the implication.
    by_cases hrs : ∃ r', r' ≤ r ∧ r' ≤ s
    · obtain ⟨r', hr'r, hr's⟩ := hrs
      obtain ⟨q, hqr', hq⟩ := h r' (hr'r.trans hr) hr's r' le_rfl
      exact ⟨q, hqr'.trans hr'r, fun _ ↦ hq⟩
    · exact ⟨r, le_rfl, fun hrs' ↦ (hrs ⟨r, le_rfl, hrs'⟩).elim⟩
  · obtain ⟨q', hq'r, hq'⟩ := h r (hrq.trans hq)
    exact ⟨q', hq'r, hq' ((hq'r.trans hrq).trans hqs)⟩

/-- The image of `p` lies below the supremum of a family `c` of elements of `B` if and only if the
conditions whose image lies below some member of the family are dense below `p`. -/
theorem apply_le_iSup_iff {ι : Sort*} {c : ι → B} :
    e p ≤ ⨆ i, c i ↔ ∀ q ≤ p, ∃ r ≤ q, ∃ i, e r ≤ c i := by
  refine ⟨fun h q hq ↦ ?_, fun h ↦ e.le_of_forall_le_exists_le fun q hq ↦ ?_⟩
  · have hq' : ¬Disjoint (e q) (⨆ i, c i) := fun hd ↦
      e.inf_ne_bot_of_le ((OrderHomClass.mono e hq).trans h) hd.eq_bot
    rw [disjoint_iSup_iff] at hq'
    push Not at hq'
    obtain ⟨i, hi⟩ := hq'
    obtain ⟨r, hrq, hr⟩ := e.exists_le_apply_le_of_inf_ne_bot (_root_.disjoint_iff.not.1 hi)
    exact ⟨r, hrq, i, hr⟩
  · obtain ⟨r, hrq, i, hr⟩ := h q hq
    exact ⟨r, hrq, hr.trans (le_iSup c i)⟩

/-- A set `A` of conditions is predense below `p`, in the sense that every strengthening of `p` is
compatible with a member of `A`, if and only if the image of `p` lies below the supremum of the
images of the members of `A`. -/
theorem le_iSup₂_iff : e p ≤ ⨆ a ∈ A, e a ↔ ∀ r ≤ p, ∃ a ∈ A, ∃ s, s ≤ r ∧ s ≤ a := by
  have h : ⨆ a ∈ A, e a = ⨆ a : A, e a ⊓ ⊤ := by simp only [inf_top_eq, iSup_subtype']
  rw [h, e.apply_le_iSup_apply_inf_iff]
  simp only [le_top, and_true, Subtype.exists, exists_prop]
  exact forall₂_congr fun r _ ↦ ⟨fun ⟨s, hsr, a, ha, hsa⟩ ↦ ⟨a, ha, s, hsr, hsa⟩,
    fun ⟨a, ha, s, hsr, hsa⟩ ↦ ⟨s, hsr, a, ha, hsa⟩⟩

/-- An element of `RO(P)` consists of the conditions whose image lies below the supremum of the
images of its members. -/
theorem regularLowerSet_iSup₂ (U : RegularCompletion P) :
    e.regularLowerSet (⨆ p ∈ (U : LowerSet P), e p) = U := by
  refine Regular.coe_injective <| SetLike.ext fun p ↦
    ⟨fun h ↦ ?_, fun hp ↦ e.mem_regularLowerSet.2 (le_iSup₂_of_le p hp le_rfl)⟩
  rw [RegularCompletion.mem_iff_forall_le_exists_le_mem]
  intro r hr
  obtain ⟨q, hq, s, hsr, hsq⟩ := e.le_iSup₂_iff.1 (e.mem_regularLowerSet.1 h) r hr
  exact ⟨s, hsr, (U : LowerSet P).lower hsq hq⟩

/-- A completion map into a complete Boolean algebra `B` identifies `RO(P)` with `B`: a regular
lower set goes to the supremum of the images of its members, and an element of `B` to the regular
lower set of conditions whose image lies below it. Being an order isomorphism, it preserves
arbitrary suprema and infima and the Boolean operations. -/
def regularCompletionOrderIso : RegularCompletion P ≃o B :=
  Equiv.toOrderIso
    { toFun U := ⨆ p ∈ (U : LowerSet P), e p
      invFun := e.regularLowerSet
      left_inv := e.regularLowerSet_iSup₂
      right_inv := e.iSup₂_regularLowerSet }
    (fun _ _ h ↦ iSup₂_le fun p hp ↦
      le_iSup₂_of_le p (LowerSet.coe_subset_coe.2 (Regular.coe_le_coe.2 h) hp) le_rfl)
    e.regularLowerSet_mono

theorem regularCompletionOrderIso_apply (U : RegularCompletion P) :
    e.regularCompletionOrderIso U = ⨆ p ∈ (U : LowerSet P), e p :=
  (rfl)

@[simp]
theorem regularCompletionOrderIso_symm_apply (b : B) :
    e.regularCompletionOrderIso.symm b = e.regularLowerSet b :=
  (rfl)

/-- The isomorphism `RO(P) ≃o B` agrees with the completion map on conditions. -/
@[simp]
theorem regularCompletionOrderIso_regularCondition (p : P) :
    e.regularCompletionOrderIso (regularCondition p) = e p := by
  rw [← e.regularLowerSet_eq_regularCondition, ← regularCompletionOrderIso_symm_apply,
    OrderIso.apply_symm_apply]

/-- Uniqueness of the completion: `TauCeti.Forcing.CompletionMap.regularCompletionOrderIso` is the
only order isomorphism `RO(P) ≃o B` agreeing with the completion map on conditions. -/
theorem eq_regularCompletionOrderIso {φ : RegularCompletion P ≃o B}
    (hφ : ∀ p, φ (regularCondition p) = e p) : φ = e.regularCompletionOrderIso := by
  refine OrderIso.ext <| funext fun U ↦ ?_
  conv_lhs => rw [← iSup₂_regularCondition U]
  simp only [map_iSup₂, hφ, regularCompletionOrderIso_apply]

end CompleteBooleanAlgebra

end CompletionMap

/-- The canonical map `P → RO(P)` is a completion map. -/
def regularCompletionMap [Preorder P] : CompletionMap P (RegularCompletion P) where
  toFun := regularCondition
  monotone' := regularCondition_mono
  ne_bot' := regularCondition_ne_bot
  exists_le_le_of_inf_ne_bot' _ _ := regularCondition_inf_regularCondition_ne_bot_iff.1
  exists_le' _ := exists_regularCondition_le

@[simp]
theorem coe_regularCompletionMap [Preorder P] :
    ⇑(regularCompletionMap : CompletionMap P (RegularCompletion P)) = regularCondition :=
  (rfl)

end TauCeti.Forcing
