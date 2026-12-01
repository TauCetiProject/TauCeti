/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Order.Hom.CompleteLattice
public import TauCeti.Order.Heyting.Regular
public import TauCeti.Order.UpperLower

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
  nonempty.
* `TauCeti.Forcing.CompletionMap`: a dense, compatibility-reflecting map into the nonzero elements
  of a Boolean algebra.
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

/-- A condition `r` lies in the image of `p` exactly when every strengthening of `r` is compatible
with `p`, that is, when `r` is below `p` in the separative preorder. -/
theorem mem_regularCondition_iff :
    r ∈ (regularCondition p : LowerSet P) ↔ ∀ s ≤ r, ∃ t, t ≤ s ∧ t ≤ p := by
  simp only [regularCondition, Regular.coe_toRegular, LowerSet.mem_compl_compl_iff,
    LowerSet.mem_Iic_iff]

/-- Every strengthening of `p` lies in the image of `p`. -/
theorem mem_regularCondition_of_le (h : r ≤ p) : r ∈ (regularCondition p : LowerSet P) :=
  mem_regularCondition_iff.2 fun s hs ↦ ⟨s, le_rfl, hs.trans h⟩

theorem mem_regularCondition_self (p : P) : p ∈ (regularCondition p : LowerSet P) :=
  mem_regularCondition_of_le le_rfl

/-- The image of `p` is below a regular lower set `b` exactly when `p ∈ b`. -/
theorem regularCondition_le_iff : regularCondition p ≤ b ↔ p ∈ (b : LowerSet P) := by
  rw [regularCondition, Regular.gi.gc.le_iff_le, LowerSet.Iic_le]

/-- The canonical map is monotone: stronger conditions have smaller images. -/
theorem regularCondition_mono : Monotone (regularCondition : P → RegularCompletion P) :=
  fun _ _ h ↦ Regular.toRegular.monotone (LowerSet.Iic_le.2 h)

/-- Conditions are sent to nonzero elements: zero is not a forcing condition. -/
theorem regularCondition_ne_bot (p : P) : regularCondition p ≠ ⊥ := by
  intro h
  simpa [h] using mem_regularCondition_self p

/-- The canonical map reflects exactly the separative preorder: the image of `p` is below the
image of `q` if and only if every strengthening of `p` is compatible with `q`. -/
theorem regularCondition_le_regularCondition_iff :
    regularCondition p ≤ regularCondition q ↔ ∀ r ≤ p, ∃ s, s ≤ r ∧ s ≤ q := by
  rw [regularCondition_le_iff, mem_regularCondition_iff]

/-- The image of the canonical map is dense: every nonzero element of `RO(P)` lies above the image
of some condition. -/
theorem exists_regularCondition_le (hb : b ≠ ⊥) : ∃ p, regularCondition p ≤ b := by
  obtain ⟨p, hp⟩ : ((b : LowerSet P) : Set P).Nonempty :=
    Set.ne_empty_iff_nonempty.1 fun h ↦ hb (Regular.coe_injective (LowerSet.ext h))
  exact ⟨p, regularCondition_le_iff.2 hp⟩

/-- Two conditions are compatible if and only if their images in `RO(P)` meet. -/
theorem regularCondition_inf_regularCondition_ne_bot_iff :
    regularCondition p ⊓ regularCondition q ≠ ⊥ ↔ ∃ r, r ≤ p ∧ r ≤ q := by
  refine ⟨fun h ↦ ?_, fun ⟨r, hrp, hrq⟩ h ↦ ?_⟩
  · obtain ⟨r, hr⟩ := exists_regularCondition_le h
    rw [le_inf_iff, regularCondition_le_iff, regularCondition_le_iff] at hr
    obtain ⟨t, htr, htp⟩ := mem_regularCondition_iff.1 hr.1 r le_rfl
    obtain ⟨u, hut, huq⟩ := mem_regularCondition_iff.1 ((regularCondition q : LowerSet P).lower
      htr hr.2) t le_rfl
    exact ⟨u, hut.trans htp, huq⟩
  · have : r ∈ ((regularCondition p ⊓ regularCondition q : RegularCompletion P) : LowerSet P) :=
      ⟨mem_regularCondition_of_le hrp, mem_regularCondition_of_le hrq⟩
    simp [h] at this

/-- Every element of `RO(P)` is the supremum of the images of the conditions it contains. -/
theorem iSup₂_regularCondition (b : RegularCompletion P) :
    ⨆ p ∈ (b : LowerSet P), regularCondition p = b := by
  refine le_antisymm (iSup₂_le fun p hp ↦ regularCondition_le_iff.2 hp) fun p hp ↦ ?_
  exact (le_iSup₂ (f := fun p (_ : p ∈ (b : LowerSet P)) ↦ regularCondition p) p hp :)
    (mem_regularCondition_self p)

/-- `RO(P)` is nontrivial exactly when `P` is nonempty. For empty `P` it is the one-element
algebra. -/
theorem nontrivial_regularCompletion_iff : Nontrivial (RegularCompletion P) ↔ Nonempty P := by
  refine ⟨fun h ↦ ?_, fun ⟨p⟩ ↦ ⟨⟨regularCondition p, ⊥, regularCondition_ne_bot p⟩⟩⟩
  obtain ⟨b, hb⟩ := exists_ne (⊥ : RegularCompletion P)
  exact ⟨(exists_regularCondition_le hb).choose⟩

instance [Nonempty P] : Nontrivial (RegularCompletion P) :=
  nontrivial_regularCompletion_iff.2 ‹_›

/-- An element of `RO(P)` contains a condition `p` as soon as every strengthening of `p` can be
strengthened into it. -/
theorem mem_regularCompletion_iff (b : RegularCompletion P) :
    p ∈ (b : LowerSet P) ↔ ∀ r ≤ p, ∃ s, s ≤ r ∧ s ∈ (b : LowerSet P) := by
  rw [← LowerSet.mem_compl_compl_iff, b.prop.eq]

end Preorder

section PartialOrder

variable [PartialOrder P]

/-- For a separative partial order, in which `p ≤ q` as soon as every strengthening of `p` is
compatible with `q`, the canonical map `P → RO(P)` is an order embedding. -/
def regularConditionEmbedding (hsep : ∀ p q : P, (∀ r ≤ p, ∃ s, s ≤ r ∧ s ≤ q) → p ≤ q) :
    P ↪o RegularCompletion P :=
  OrderEmbedding.ofMapLEIff regularCondition fun _ _ ↦
    regularCondition_le_regularCondition_iff.trans ⟨hsep _ _, fun h r hr ↦ ⟨r, le_rfl, hr.trans h⟩⟩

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
structure CompletionMap (P B : Type*) [Preorder P] [BooleanAlgebra B] where
  /-- The underlying map. -/
  toFun : P → B
  /-- Stronger conditions have smaller images. -/
  monotone' : Monotone toFun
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
  coe := toFun
  coe_injective e f h := by cases e; cases f; congr

@[ext]
theorem ext {e f : CompletionMap P B} (h : ∀ p, e p = f p) : e = f :=
  DFunLike.ext _ _ h

variable (e : CompletionMap P B) {p q : P} {b c : B}

@[simp]
theorem toFun_eq_coe : e.toFun = e :=
  (rfl)

theorem monotone : Monotone e :=
  e.monotone'

theorem ne_bot (p : P) : e p ≠ ⊥ :=
  e.ne_bot' p

/-- Density of the range: every nonzero element lies above the image of a condition. -/
theorem exists_le (hb : b ≠ ⊥) : ∃ p, e p ≤ b :=
  e.exists_le' b hb

/-- Two conditions are compatible if and only if their images meet. -/
theorem inf_ne_bot_iff : e p ⊓ e q ≠ ⊥ ↔ ∃ r, r ≤ p ∧ r ≤ q := by
  refine ⟨e.exists_le_le_of_inf_ne_bot' p q, fun ⟨r, hrp, hrq⟩ h ↦ e.ne_bot r ?_⟩
  exact le_bot_iff.1 (h ▸ le_inf (e.monotone hrp) (e.monotone hrq))

/-- If `c` does not lie below `b`, some condition has its image below `c` and disjoint from `b`. -/
theorem exists_le_le_compl_of_not_le (h : ¬c ≤ b) : ∃ p, e p ≤ c ∧ e p ≤ bᶜ := by
  obtain ⟨p, hp⟩ := e.exists_le (b := c ⊓ bᶜ) fun h' ↦
    h (disjoint_compl_right_iff.1 (disjoint_iff.2 h'))
  exact ⟨p, le_inf_iff.1 hp⟩

/-- An element `c` lies below `b` as soon as every condition whose image lies below `c` has its
image below `b`. -/
theorem le_of_forall_le_imp_le (h : ∀ p, e p ≤ c → e p ≤ b) : c ≤ b := by
  by_contra hcb
  obtain ⟨p, hpc, hpb⟩ := e.exists_le_le_compl_of_not_le hcb
  exact e.ne_bot p ((disjoint_compl_right.mono_left (h p hpc)).eq_bot_of_le hpb)

/-- The image of `p` lies below `b` as soon as every strengthening of `p` can be strengthened to a
condition whose image lies below `b`. -/
theorem le_of_forall_le_exists_le (h : ∀ r ≤ p, ∃ s, s ≤ r ∧ e s ≤ b) : e p ≤ b := by
  by_contra hpb
  obtain ⟨r, hrp, hrb⟩ := e.exists_le_le_compl_of_not_le hpb
  obtain ⟨r', hr'r, hr'p⟩ := e.inf_ne_bot_iff.1 (by rw [inf_eq_left.2 hrp]; exact e.ne_bot r)
  obtain ⟨s, hsr', hsb⟩ := h r' hr'p
  exact e.ne_bot s ((disjoint_compl_right.mono_left hsb).eq_bot_of_le
    ((e.monotone (hsr'.trans hr'r)).trans hrb))

/-- A completion map reflects exactly the separative preorder: the image of `p` lies below the
image of `q` if and only if every strengthening of `p` is compatible with `q`. -/
theorem le_iff : e p ≤ e q ↔ ∀ r ≤ p, ∃ s, s ≤ r ∧ s ≤ q := by
  refine ⟨fun h r hr ↦ e.inf_ne_bot_iff.1 ?_, fun h ↦
    e.le_of_forall_le_exists_le fun r hr ↦ (h r hr).imp fun s hs ↦ ⟨hs.1, e.monotone hs.2⟩⟩
  rw [inf_eq_left.2 ((e.monotone hr).trans h)]
  exact e.ne_bot r

/-- The regular lower set of conditions whose image lies below `b`. -/
def regularLowerSet (b : B) : RegularCompletion P :=
  ⟨⟨{p | e p ≤ b}, fun _ _ h hp ↦ (e.monotone h).trans hp⟩, le_antisymm
    (fun _ hp ↦ e.le_of_forall_le_exists_le (LowerSet.mem_compl_compl_iff.1 hp)) le_compl_compl⟩

@[simp]
theorem mem_regularLowerSet : p ∈ (e.regularLowerSet b : LowerSet P) ↔ e p ≤ b :=
  (Iff.rfl)

theorem regularLowerSet_mono : Monotone e.regularLowerSet :=
  fun _ _ h _ hp ↦ (e.mem_regularLowerSet.1 hp).trans h

/-- The conditions whose image lies below the image of `p` form the image of `p` in `RO(P)`. -/
theorem regularLowerSet_eq_regularCondition (p : P) :
    e.regularLowerSet (e p) = regularCondition p :=
  Regular.coe_injective <| SetLike.ext fun r ↦ by
    rw [mem_regularLowerSet, mem_regularCondition_iff, e.le_iff]

end BooleanAlgebra

section CompleteBooleanAlgebra

variable [CompleteBooleanAlgebra B] (e : CompletionMap P B)

/-- Every element of `B` is the supremum of the images of the conditions below it. -/
theorem iSup₂_mem_regularLowerSet (b : B) :
    ⨆ p ∈ (e.regularLowerSet b : LowerSet P), e p = b :=
  le_antisymm (iSup₂_le fun _ hp ↦ e.mem_regularLowerSet.1 hp)
    (e.le_of_forall_le_imp_le fun p hp ↦ le_iSup₂_of_le p (e.mem_regularLowerSet.2 hp) le_rfl)

/-- An element of `RO(P)` consists of the conditions whose image lies below the supremum of the
images of its members. -/
theorem regularLowerSet_iSup₂ (U : RegularCompletion P) :
    e.regularLowerSet (⨆ p ∈ (U : LowerSet P), e p) = U := by
  refine Regular.coe_injective <| SetLike.ext fun p ↦
    ⟨fun h ↦ ?_, fun hp ↦ e.mem_regularLowerSet.2 (le_iSup₂_of_le p hp le_rfl)⟩
  rw [mem_regularCompletion_iff]
  intro r hr
  have hr' : e r ⊓ ⨆ q ∈ (U : LowerSet P), e q ≠ ⊥ := by
    rw [inf_eq_left.2 ((e.monotone hr).trans h)]
    exact e.ne_bot r
  rw [inf_iSup₂_eq] at hr'
  obtain ⟨q, hq, hrq⟩ : ∃ q ∈ (U : LowerSet P), e r ⊓ e q ≠ ⊥ := by
    by_contra! hcon
    exact hr' (iSup₂_eq_bot.2 hcon)
  obtain ⟨s, hsr, hsq⟩ := e.inf_ne_bot_iff.1 hrq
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
      right_inv := e.iSup₂_mem_regularLowerSet }
    (fun _ _ h ↦ iSup₂_le fun p hp ↦ le_iSup₂_of_le p (h hp) le_rfl) e.regularLowerSet_mono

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
