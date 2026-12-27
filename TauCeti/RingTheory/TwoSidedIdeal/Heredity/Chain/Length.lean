/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RingTheory.Ideal.Idempotent.Reduction
public import TauCeti.RingTheory.Jacobson.Semilocal
public import TauCeti.RingTheory.Semisimple.RegularIsotypicComponent
public import TauCeti.RingTheory.TwoSidedIdeal.Heredity.Chain.Recursion
import TauCeti.RingTheory.TwoSidedIdeal.Idempotent
import Mathlib.Data.Set.Card

/-!
# Length and construction of heredity chains

In the semisimple radical quotient a two-sided ideal is a sum of isotypic components.
Each heredity step adds a component, even if the radical is not nilpotent. When the
radical is nilpotent, the same count bounds arbitrary chains of idempotent ideals.

This gives the termination argument for the construction in V. Dlab and C. M. Ringel,
*Quasi-hereditary algebras*, Illinois J. Math. 33 (1989), Theorem 2. The choice of
a heredity ideal preserving the bound on global dimension is a separate step.
-/

public section

open TauCeti

namespace TwoSidedIdeal

variable {A : Type*} [Ring A] {I J : TwoSidedIdeal A}

/-- A left heredity ideal contained in the radical vanishes. -/
theorem IsLeftHeredity.eq_bot_of_le_jacobson (h : I.IsLeftHeredity)
    (hi : I.asIdeal ≤ Ring.jacobson A) : I = ⊥ := by
  apply bot_unique
  rw [← asIdeal_le_asIdeal]
  calc
    I.asIdeal = I.asIdeal * I.asIdeal * I.asIdeal := by rw [h.idempotent, h.idempotent]
    _ ≤ I.asIdeal * Ring.jacobson A * I.asIdeal :=
      Ideal.mul_mono_left (Ideal.mul_mono_right hi)
    _ = ⊥ := h.radical
    _ ≤ _ := bot_le

/-- A heredity step survives reduction modulo the Jacobson radical. -/
theorem IsHeredityStep.map_jacobson_lt (h : IsHeredityStep I J) :
    I.asIdeal.map (Ideal.Quotient.mk (Ring.jacobson A)) <
      J.asIdeal.map (Ideal.Quotient.mk (Ring.jacobson A)) := by
  refine lt_of_le_not_ge (Ideal.map_mono (asIdeal_le_asIdeal.mpr h.lt.le)) fun hle ↦ ?_
  rw [Ideal.map_le_iff_le_comap, Ideal.comap_map_quotientMk, sup_comm] at hle
  have hz : J.map (Quotient.mk I) = ⊥ := by
    apply h.isLeftHeredity_map_mk.eq_bot_of_le_jacobson
    rw [Quotient.asIdeal_map_mk]
    refine (Ideal.map_mono hle).trans ?_
    rw [Ideal.map_sup, Ideal.map_quotient_self, bot_sup_eq]
    exact Ideal.map_le_iff_le_comap.mpr (Ring.le_comap_jacobson _)
  exact h.lt.not_ge ((map_le_iff_le_comap.mp hz.le).trans_eq
    (Quotient.comap_mk_eq_iff_eq_bot.mpr rfl))

/-- A nonzero heredity ideal of the quotient gives a strict step upstairs. -/
theorem isHeredityStep_comap_mk {U : TwoSidedIdeal (A ⧸ I)}
    (hu : U ≠ ⊥) (hh : U.IsLeftHeredity) :
    IsHeredityStep I (U.comap (Quotient.mk I)) := by
  have e := (isHeredityStep_comap_mk_iff (I := I)).mpr (isHeredityStep_bot_iff.mpr ⟨hu, hh⟩)
  rwa [Quotient.comap_mk_eq_iff_eq_bot.mpr rfl] at e

variable [IsSemilocalRing A]

local notation "B" => (A ⧸ Ring.jacobson A)

/-- The isotypic components in the image of an ideal in the radical quotient. -/
noncomputable def radicalQuotientSupport (I : TwoSidedIdeal A) :
    Set (isotypicComponents B B) :=
  OrderIso.setIsotypicComponents.symm
    ⟨(I.map (Ideal.Quotient.mk (Ring.jacobson A))).asIdeal,
      isFullyInvariant_iff_isTwoSided.mpr inferInstance⟩

/-- Comparing supports is equivalent to comparing images in the radical quotient. -/
theorem radicalQuotientSupport_le_iff :
    I.radicalQuotientSupport ≤ J.radicalQuotientSupport ↔
      I.asIdeal.map (Ideal.Quotient.mk (Ring.jacobson A)) ≤
        J.asIdeal.map (Ideal.Quotient.mk (Ring.jacobson A)) := by
  rw [radicalQuotientSupport, radicalQuotientSupport, OrderIso.le_iff_le]
  -- Forget the fully invariant submodule subtype before comparing the underlying ideals.
  change (I.map (Ideal.Quotient.mk (Ring.jacobson A))).asIdeal ≤
    (J.map (Ideal.Quotient.mk (Ring.jacobson A))).asIdeal ↔ _
  rw [asIdeal_map_of_surjective Ideal.Quotient.mk_surjective,
    asIdeal_map_of_surjective Ideal.Quotient.mk_surjective]
  rfl

/-- Count strict increases by the isomorphism classes of simple left ideals of the
semisimple quotient. These represent all simple modules since the radical kills them. -/
private theorem length_le_of_map_lt {r : SetRel (TwoSidedIdeal A) (TwoSidedIdeal A)}
    (s : RelSeries r) (h : ∀ i : Fin s.length,
      (s i.castSucc).asIdeal.map (Ideal.Quotient.mk (Ring.jacobson A)) <
        (s i.succ).asIdeal.map (Ideal.Quotient.mk (Ring.jacobson A))) :
    s.length ≤ Nat.card (SimpleSubmoduleClasses B B) := by
  let t : LTSeries ℕ := {
    length := s.length
    toFun := fun i ↦ (s i).radicalQuotientSupport.ncard
    step := fun i ↦ Set.ncard_lt_ncard
      ⟨radicalQuotientSupport_le_iff.mpr (h i).le,
        fun he ↦ (h i).not_ge (radicalQuotientSupport_le_iff.mp he)⟩ }
  rw [Nat.card_congr (simpleSubmoduleClassesEquiv B B)]
  exact (Nat.le_add_left s.length t.head).trans
    (t.head_add_length_le_nat.trans (Set.ncard_le_card (s.last.radicalQuotientSupport)))

/-- The number of heredity layers is at most the number of simple classes.
Neither endpoint needs to be prescribed. -/
theorem HereditySeries.length_le_card_simpleSubmoduleClasses (s : HereditySeries A) :
    s.length ≤ Nat.card (SimpleSubmoduleClasses B B) :=
  length_le_of_map_lt s fun i ↦ IsHeredityStep.map_jacobson_lt (s.step i)

/-- The simple-class bound also holds for any strict chain of idempotent ideals
when the radical is nilpotent. Only the upper term of each step needs idempotence. -/
theorem _root_.LTSeries.length_le_card_simpleSubmoduleClasses
    (s : LTSeries (TwoSidedIdeal A)) (hn : IsNilpotent (Ring.jacobson A))
    (hi : ∀ i : Fin s.length, (s i.succ).asIdeal * (s i.succ).asIdeal = (s i.succ).asIdeal) :
    s.length ≤ Nat.card (SimpleSubmoduleClasses B B) := by
  apply length_le_of_map_lt
  intro i
  have h : s i.castSucc < s i.succ := s.step i
  exact lt_of_le_not_ge (Ideal.map_mono (asIdeal_le_asIdeal.mpr h.le)) fun he ↦
    h.not_ge (asIdeal_le_asIdeal.mp
      ((Ideal.map_quotientMk_le_map_quotientMk_iff_of_mul_self_eq (hi i) hn).mp he))

/-- Construct a full chain by choosing a heredity step preserving an invariant of
the current ideal. Only ideals satisfying the invariant need a successor. -/
theorem _root_.TauCeti.hasHeredityChain_of_step {P : TwoSidedIdeal A → Prop} (h₀ : P ⊥)
    (step : ∀ I, P I → I ≠ ⊤ → ∃ J, IsHeredityStep I J ∧ P J) : HasHeredityChain A := by
  suffices ∀ n : ℕ, ∀ p : HereditySeries A, p.head = ⊥ → P p.last →
      Nat.card (SimpleSubmoduleClasses B B) - p.length = n → HasHeredityChain A by
    exact this _ (RelSeries.singleton _ ⊥) (RelSeries.head_singleton _)
      (by rwa [RelSeries.last_singleton]) rfl
  intro n
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    intro p h₁ hp hn
    by_cases ht : p.last = ⊤
    · exact hasHeredityChain_iff.mpr ⟨p, h₁, ht⟩
    obtain ⟨J, h, hj⟩ := step p.last hp ht
    let q := p.snoc J h
    have hlt : Nat.card (SimpleSubmoduleClasses B B) - q.length < n := by
      have hb := HereditySeries.length_le_card_simpleSubmoduleClasses q
      have hq : q.length = p.length + 1 := rfl
      omega
    exact ih _ hlt q ((p.head_snoc J h).trans h₁)
      (by simpa only [q, RelSeries.last_snoc] using hj) rfl

/-- Construction by successive heredity quotients, including the zero ring.
The hypothesis ranges only over quotients by idempotent ideals. -/
theorem _root_.TauCeti.hasHeredityChain_of_forall_quotient
    (step : ∀ I : TwoSidedIdeal A, I.asIdeal * I.asIdeal = I.asIdeal → I ≠ ⊤ →
      ∃ U : TwoSidedIdeal (A ⧸ I), U ≠ ⊥ ∧ U.IsLeftHeredity) :
    HasHeredityChain A := by
  apply hasHeredityChain_of_step (P := fun I ↦ I.asIdeal * I.asIdeal = I.asIdeal)
    isLeftHeredity_bot.idempotent
  intro I hi ht
  obtain ⟨U, hu, hh⟩ := step I hi ht
  have h := isHeredityStep_comap_mk hu hh
  exact ⟨_, h, asIdeal_mul_self_of_map_mk h.lt.le hi h.isLeftHeredity_map_mk.idempotent⟩

end TwoSidedIdeal
