/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Order.RelSeries
public import TauCeti.RingTheory.Jacobson.Semilocal
public import TauCeti.RingTheory.Jacobson.TNilpotent
public import TauCeti.RingTheory.Semisimple.RegularIsotypicComponent
import Mathlib.Data.Set.Card
import TauCeti.RingTheory.Ideal.Idempotent.Reduction

/-!
# Supports of two-sided ideals in the radical quotient

For a semilocal ring, the image of a two-sided ideal modulo the Jacobson radical
is determined by the isotypic components it contains. The correspondence
`OrderIso.setIsotypicComponents` turns strict increases in the quotient into
strict increases of finite supports. Hence the number of simple classes bounds
the length of any series with this property, including strict chains of
idempotent ideals when the radical is left T-nilpotent.
-/

public section

open TauCeti

namespace TwoSidedIdeal

variable {A : Type*} [Ring A] {I J : TwoSidedIdeal A}

local notation "B" => (A ⧸ Ring.jacobson A)

/-- The isotypic components contained in the image of an ideal in the radical quotient. -/
def radicalQuotientSupport (I : TwoSidedIdeal A) : Set (isotypicComponents B B) :=
  {c | c.val ≤ I.asIdeal.map (Ideal.Quotient.mk (Ring.jacobson A))}

/-- The support is the set of components lying under the reduced ideal. -/
theorem radicalQuotientSupport_def (I : TwoSidedIdeal A) :
    I.radicalQuotientSupport =
      {c | c.val ≤ I.asIdeal.map (Ideal.Quotient.mk (Ring.jacobson A))} := (rfl)

/-- Membership in the support amounts to containment in the reduced ideal. -/
@[simp]
theorem mem_radicalQuotientSupport_iff {c : isotypicComponents B B} :
    c ∈ I.radicalQuotientSupport ↔
      c.val ≤ I.asIdeal.map (Ideal.Quotient.mk (Ring.jacobson A)) := by
  rw [radicalQuotientSupport_def, Set.mem_ofPred_eq]

/-- The zero ideal contains no isotypic component in the radical quotient. -/
@[simp]
theorem radicalQuotientSupport_bot :
    (⊥ : TwoSidedIdeal A).radicalQuotientSupport = ∅ := by
  refine Set.eq_empty_iff_forall_notMem.mpr fun c hc ↦ ?_
  rw [mem_radicalQuotientSupport_iff, bot_asIdeal, Ideal.map_bot] at hc
  exact (bot_lt_isotypicComponents c.property).not_ge hc

/-- The image of the whole ring contains every isotypic component. -/
@[simp]
theorem radicalQuotientSupport_top :
    (⊤ : TwoSidedIdeal A).radicalQuotientSupport = Set.univ := by
  refine Set.eq_univ_of_forall fun c ↦ ?_
  rw [mem_radicalQuotientSupport_iff, top_asIdeal, Ideal.map_top]
  exact le_top

/-- Inclusion of ideals implies inclusion of their supports in the radical quotient. -/
theorem radicalQuotientSupport_mono (h : I ≤ J) :
    I.radicalQuotientSupport ≤ J.radicalQuotientSupport := by
  intro c hc
  rw [mem_radicalQuotientSupport_iff] at hc ⊢
  exact hc.trans (Ideal.map_mono (asIdeal_le_asIdeal.mpr h))

variable [IsSemilocalRing A]

/-- Over a semilocal ring, inclusion of supports is equivalent to inclusion of images
in the radical quotient. -/
theorem radicalQuotientSupport_le_iff :
    I.radicalQuotientSupport ≤ J.radicalQuotientSupport ↔
      I.asIdeal.map (Ideal.Quotient.mk (Ring.jacobson A)) ≤
        J.asIdeal.map (Ideal.Quotient.mk (Ring.jacobson A)) := by
  let F (U : TwoSidedIdeal A) : fullyInvariantSubmodule B B :=
    ⟨U.asIdeal.map (Ideal.Quotient.mk (Ring.jacobson A)),
      isFullyInvariant_iff_isTwoSided.mpr inferInstance⟩
  have hs (U : TwoSidedIdeal A) :
      U.radicalQuotientSupport = OrderIso.setIsotypicComponents.symm (F U) := by
    rw [radicalQuotientSupport_def]
    exact (OrderIso.setIsotypicComponents_symm_apply (F U)).symm
  rw [hs, hs, OrderIso.le_iff_le]
  exact Subtype.mk_le_mk

/-- Over a semilocal ring, strict inclusion of supports is equivalent to strict inclusion
of images in the radical quotient. -/
theorem radicalQuotientSupport_lt_iff :
    I.radicalQuotientSupport < J.radicalQuotientSupport ↔
      I.asIdeal.map (Ideal.Quotient.mk (Ring.jacobson A)) <
        J.asIdeal.map (Ideal.Quotient.mk (Ring.jacobson A)) := by
  simp only [lt_iff_le_not_ge, radicalQuotientSupport_le_iff]

/-- Over a semilocal ring, a series of two-sided ideals whose images modulo the Jacobson
radical strictly increase at each step has length at most the number of isomorphism classes
of simple left ideals of the semisimple quotient. These represent all simple modules
since the radical kills them. -/
theorem _root_.RelSeries.length_le_card_simpleSubmoduleClasses_of_map_quotientMk_jacobson_lt
    {r : SetRel (TwoSidedIdeal A) (TwoSidedIdeal A)}
    (s : RelSeries r) (h : ∀ i : Fin s.length,
      (s i.castSucc).asIdeal.map (Ideal.Quotient.mk (Ring.jacobson A)) <
        (s i.succ).asIdeal.map (Ideal.Quotient.mk (Ring.jacobson A))) :
    s.length ≤ Nat.card (SimpleSubmoduleClasses B B) := by
  let t : LTSeries ℕ := {
    length := s.length
    toFun := fun i ↦ (s i).radicalQuotientSupport.ncard
    step := fun i ↦ Set.ncard_lt_ncard (radicalQuotientSupport_lt_iff.mpr (h i)) }
  rw [Nat.card_congr (simpleSubmoduleClassesEquiv B B)]
  exact (Nat.le_add_left s.length t.head).trans
    (t.head_add_length_le_nat.trans (Set.ncard_le_card (s.last.radicalQuotientSupport)))

/-- Over a semilocal ring with left T-nilpotent radical, the simple-class bound holds
for strict chains of ideals whose upper term at each step is idempotent. -/
theorem _root_.LTSeries.length_le_card_simpleSubmoduleClasses_of_isLeftTNilpotent_of_mul_self_eq
    (s : LTSeries (TwoSidedIdeal A)) (hn : IsLeftTNilpotent (Ring.jacobson A : Set A))
    (hi : ∀ i : Fin s.length, (s i.succ).asIdeal * (s i.succ).asIdeal = (s i.succ).asIdeal) :
    s.length ≤ Nat.card (SimpleSubmoduleClasses B B) := by
  apply RelSeries.length_le_card_simpleSubmoduleClasses_of_map_quotientMk_jacobson_lt
  intro i
  have h : s i.castSucc < s i.succ := s.step i
  exact lt_of_le_not_ge (Ideal.map_mono (asIdeal_le_asIdeal.mpr h.le)) fun he ↦
    h.not_ge (asIdeal_le_asIdeal.mp
      ((hn.map_quotientMk_le_map_quotientMk_iff_of_mul_self_eq (hi i)).mp he))

end TwoSidedIdeal
