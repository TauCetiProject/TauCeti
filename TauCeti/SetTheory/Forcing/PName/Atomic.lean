/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.SetTheory.Forcing.PName

/-!
# Atomic forcing for poset names

Equality is forced at `p` when each child of either name can be matched by a forced equal child
of the other, densely among the common strengthenings of `p` and its attached condition.
Membership is forced when conditions witnessing equality with a child of the right-hand name
are dense below `p`.

The definitions work over any preorder of conditions, with smaller conditions stronger. Persistence
and density characterize the behavior under strengthening, while the equality and substitution laws
give the interpretation of logical equality for first-order forcing.

## References

* Kenneth Kunen, *Set Theory: An Introduction to Independence Proofs*, North-Holland (1980),
  Chapter VII, §3.
-/

public section

universe u w

namespace TauCeti.Forcing.PName

variable {P : Type u} [Preorder P]

/-- The order-theoretic forcing relation for equality of two poset names. It asserts that,
whenever a child of either name is active, one can strengthen the condition to activate a
matching child of the other with forced equal subnames. -/
def ForcesEq : PName.{u, w} P → PName.{u, w} P → P → Prop
  | mk _ c a, mk _ d b, p =>
      (∀ i, ∀ r ≤ p, r ≤ a i → ∃ q ≤ r, ∃ j, q ≤ b j ∧ ForcesEq (c i) (d j) q) ∧
      (∀ j, ∀ r ≤ p, r ≤ b j → ∃ q ≤ r, ∃ i, q ≤ a i ∧ ForcesEq (c i) (d j) q)

variable {σ τ υ : PName.{u, w} P} {p q : P}

/-- The recursive equality clause in terms of the names' children. -/
theorem forcesEq_iff : σ.ForcesEq τ p ↔
    (∀ i, ∀ r ≤ p, r ≤ σ.cond i →
      ∃ q ≤ r, ∃ j, q ≤ τ.cond j ∧ (σ.child i).ForcesEq (τ.child j) q) ∧
    (∀ j, ∀ r ≤ p, r ≤ τ.cond j →
      ∃ q ≤ r, ∃ i, q ≤ σ.cond i ∧ (σ.child i).ForcesEq (τ.child j) q) := by
  cases σ
  cases τ
  simp only [ForcesEq, Index, child_mk, cond_mk]

/-- The order-theoretic forcing relation for membership. Below `p`, conditions that activate a
child of `τ` and force it equal to `σ` are dense. -/
def ForcesMem (σ τ : PName.{u, w} P) (p : P) : Prop :=
  ∀ r ≤ p, ∃ q ≤ r, ∃ j, q ≤ τ.cond j ∧ σ.ForcesEq (τ.child j) q

/-- The density clause for membership. -/
theorem forcesMem_iff : σ.ForcesMem τ p ↔
    ∀ r ≤ p, ∃ q ≤ r, ∃ j, q ≤ τ.cond j ∧ σ.ForcesEq (τ.child j) q := Iff.rfl

/-- Forcing equality persists under strengthening. -/
theorem ForcesEq.mono (h : σ.ForcesEq τ p) (hq : q ≤ p) : σ.ForcesEq τ q := by
  rw [forcesEq_iff] at h ⊢
  exact ⟨fun i r hr ↦ h.1 i r (hr.trans hq), fun j r hr ↦ h.2 j r (hr.trans hq)⟩

/-- Forcing membership persists under strengthening. -/
theorem ForcesMem.mono (h : σ.ForcesMem τ p) (hq : q ≤ p) : σ.ForcesMem τ q :=
  forcesMem_iff.mpr fun r hr ↦ forcesMem_iff.mp h r (hr.trans hq)

/-- Equality is forced when it is forced densely below a condition. -/
theorem forcesEq_iff_dense : σ.ForcesEq τ p ↔ ∀ r ≤ p, ∃ q ≤ r, σ.ForcesEq τ q := by
  refine ⟨fun h r hr ↦ ⟨r, le_rfl, h.mono hr⟩, fun h ↦ forcesEq_iff.mpr ⟨?_, ?_⟩⟩
  · intro i r hr hi
    obtain ⟨q, hqr, heq⟩ := h r hr
    obtain ⟨s, hsq, j, hj, hij⟩ := (forcesEq_iff.mp heq).1 i q le_rfl (hqr.trans hi)
    exact ⟨s, hsq.trans hqr, j, hj, hij⟩
  · intro j r hr hj
    obtain ⟨q, hqr, heq⟩ := h r hr
    obtain ⟨s, hsq, i, hi, hij⟩ := (forcesEq_iff.mp heq).2 j q le_rfl (hqr.trans hj)
    exact ⟨s, hsq.trans hqr, i, hi, hij⟩

/-- Membership is forced when it is forced densely below a condition. -/
theorem forcesMem_iff_dense : σ.ForcesMem τ p ↔ ∀ r ≤ p, ∃ q ≤ r, σ.ForcesMem τ q := by
  refine ⟨fun h r hr ↦ ⟨r, le_rfl, h.mono hr⟩, fun h ↦ forcesMem_iff.mpr ?_⟩
  intro r hr
  obtain ⟨q, hqr, hmem⟩ := h r hr
  obtain ⟨s, hsq, j, hj, heq⟩ := forcesMem_iff.mp hmem q le_rfl
  exact ⟨s, hsq.trans hqr, j, hj, heq⟩

/-- Below a condition not forcing `σ ∈ τ` lies a condition below which no condition forces it. -/
theorem exists_le_forall_not_forcesMem_of_not_forcesMem (h : ¬σ.ForcesMem τ p) :
    ∃ r ≤ p, ∀ q ≤ r, ¬σ.ForcesMem τ q := by
  rw [forcesMem_iff_dense] at h
  push Not at h
  exact h

/-- Every condition forces a name to equal itself. -/
@[simp]
theorem forcesEq_self (σ : PName.{u, w} P) (p : P) : σ.ForcesEq σ p := by
  induction σ using wellFounded_isChild.induction generalizing p with
  | h σ ih =>
    exact forcesEq_iff.mpr
      ⟨fun i r _ hi ↦ ⟨r, le_rfl, i, hi, ih _ (isChild_child σ i) r⟩,
        fun i r _ hi ↦ ⟨r, le_rfl, i, hi, ih _ (isChild_child σ i) r⟩⟩

/-- Forced equality is symmetric. -/
theorem forcesEq_comm : σ.ForcesEq τ p ↔ τ.ForcesEq σ p := by
  induction σ using wellFounded_isChild.induction generalizing τ p with
  | h σ ih =>
    have hchild (i : σ.Index) (j : τ.Index) (r : P) :
        (σ.child i).ForcesEq (τ.child j) r ↔ (τ.child j).ForcesEq (σ.child i) r :=
      ih _ (isChild_child σ i)
    simp only [forcesEq_iff (σ := σ) (τ := τ), forcesEq_iff (σ := τ) (τ := σ), ← hchild,
      and_comm]

/-- Forced equality is transitive at each condition. -/
theorem ForcesEq.trans (hστ : σ.ForcesEq τ p) (hτυ : τ.ForcesEq υ p) : σ.ForcesEq υ p := by
  induction σ using wellFounded_isChild.induction generalizing τ υ p with
  | h σ ih =>
    obtain ⟨hστ₁, hστ₂⟩ := forcesEq_iff.mp hστ
    obtain ⟨hτυ₁, hτυ₂⟩ := forcesEq_iff.mp hτυ
    refine forcesEq_iff.mpr ⟨?_, ?_⟩
    · intro i r hr hi
      obtain ⟨s, hsr, j, hj, hij⟩ := hστ₁ i r hr hi
      obtain ⟨t, hts, k, hk, hjk⟩ := hτυ₁ j s (hsr.trans hr) hj
      exact ⟨t, hts.trans hsr, k, hk, ih _ (isChild_child σ i) (hij.mono hts) hjk⟩
    · intro k r hr hk
      obtain ⟨s, hsr, j, hj, hjk⟩ := hτυ₂ k r hr hk
      obtain ⟨t, hts, i, hi, hij⟩ := hστ₂ j s (hsr.trans hr) hj
      exact ⟨t, hts.trans hsr, i, hi, ih _ (isChild_child σ i) hij (hjk.mono hts)⟩

/-- Equality is forced exactly when each child of either name is forced to belong to the other
name at every common strengthening of the given condition and the child's attached condition. -/
theorem forcesEq_iff_forcesMem : σ.ForcesEq τ p ↔
    (∀ i, ∀ r ≤ p, r ≤ σ.cond i → (σ.child i).ForcesMem τ r) ∧
    (∀ j, ∀ r ≤ p, r ≤ τ.cond j → (τ.child j).ForcesMem σ r) := by
  rw [forcesEq_iff]
  constructor
  · rintro ⟨hστ, hτσ⟩
    refine ⟨fun i r hr hi ↦ forcesMem_iff.mpr ?_, fun j r hr hj ↦ forcesMem_iff.mpr ?_⟩
    · exact fun s hs ↦ hστ i s (hs.trans hr) (hs.trans hi)
    · intro s hs
      obtain ⟨t, hts, i, hi, hij⟩ := hτσ j s (hs.trans hr) (hs.trans hj)
      exact ⟨t, hts, i, hi, forcesEq_comm.mp hij⟩
  · rintro ⟨hστ, hτσ⟩
    refine ⟨fun i r hr hi ↦ forcesMem_iff.mp (hστ i r hr hi) r le_rfl, ?_⟩
    intro j r hr hj
    obtain ⟨s, hsr, i, hi, hji⟩ := forcesMem_iff.mp (hτσ j r hr hj) r le_rfl
    exact ⟨s, hsr, i, hi, forcesEq_comm.mp hji⟩

/-- Forced equality allows substitution in the element argument of forced membership. -/
theorem ForcesMem.congr_left (h : σ.ForcesMem υ p) (heq : σ.ForcesEq τ p) : τ.ForcesMem υ p := by
  refine forcesMem_iff.mpr fun r hr ↦ ?_
  obtain ⟨s, hsr, j, hj, heq'⟩ := forcesMem_iff.mp h r hr
  exact ⟨s, hsr, j, hj, (forcesEq_comm.mp (heq.mono (hsr.trans hr))).trans heq'⟩

/-- Forced equality allows substitution in the set argument of forced membership. -/
theorem ForcesMem.congr_right (h : σ.ForcesMem τ p) (heq : τ.ForcesEq υ p) : σ.ForcesMem υ p := by
  refine forcesMem_iff.mpr fun r hr ↦ ?_
  obtain ⟨s, hsr, j, hj, hij⟩ := forcesMem_iff.mp h r hr
  obtain ⟨t, hts, k, hk, hjk⟩ := (forcesEq_iff.mp heq).1 j s (hsr.trans hr) hj
  exact ⟨t, hts.trans hsr, k, hk, (hij.mono hts).trans hjk⟩

end TauCeti.Forcing.PName
