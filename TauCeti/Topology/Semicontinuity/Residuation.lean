/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Data.EReal.Quantale
public import TauCeti.Topology.Instances.EReal

/-!
# Semicontinuity of extended real additive residuation

The largest `b` satisfying `a + b ≤ c` is upper semicontinuous in the pair `(a, c)`.
This includes the two corners where both entries are the same infinity. At these corners
the residual is `⊤` but the residual along the finite diagonal is zero, so lower
semicontinuity needs additional hypotheses. Away from the corners the residual is
ordinary extended subtraction.
-/

public section

variable {X : Type*} [TopologicalSpace X] {a c : X → EReal}

/-- A lower semicontinuous summand and an upper semicontinuous bound give an upper
semicontinuous residual, even when both take infinite values. -/
theorem LowerSemicontinuous.upperSemicontinuous_ereal_rightAddResiduation
    (ha : LowerSemicontinuous a)
    (hc : UpperSemicontinuous c) :
    UpperSemicontinuous fun x ↦ AddQuantale.rightAddResiduation (a x) (c x) := by
  intro x b hb
  -- The residual is below b precisely where c is strictly below a + b.
  have hlt (y : X) : AddQuantale.rightAddResiduation (a y) (c y) < b ↔ c y < a y + b :=
    lt_iff_lt_of_le_iff_le AddQuantale.rightAddResiduation_le_iff_add_le
  obtain ⟨r, hr, hr'⟩ := exists_between ((hlt x).mp hb)
  filter_upwards [hc x r hr, (ha.ereal_add (lowerSemicontinuous_const (z := b))) x r hr']
    with y hy hy'
  exact (hlt y).mpr (hy.trans hy')

/-- An upper semicontinuous summand and a lower semicontinuous bound give a lower
semicontinuous residual provided they never take the same infinite value. -/
theorem UpperSemicontinuous.lowerSemicontinuous_ereal_rightAddResiduation
    (ha : UpperSemicontinuous a)
    (hc : LowerSemicontinuous c) (ht : ∀ x, c x = ⊤ → a x ≠ ⊤)
    (hb : ∀ x, a x = ⊥ → c x ≠ ⊥) :
    LowerSemicontinuous fun x ↦ AddQuantale.rightAddResiduation (a x) (c x) := by
  have heq (x : X) : AddQuantale.rightAddResiduation (a x) (c x) = c x - a x := by
    rw [EReal.rightAddResiduation_eq]
    split
    · next h =>
        rcases h with h | h
        · rw [h, EReal.top_sub (ht x h)]
        · rw [h, EReal.sub_bot (hb x h)]
    · rfl
  simp_rw [heq, sub_eq_add_neg]
  exact hc.ereal_add (continuous_neg.comp_upperSemicontinuous_antitone ha
    fun _ _ h ↦ EReal.neg_le_neg_iff.mpr h)
