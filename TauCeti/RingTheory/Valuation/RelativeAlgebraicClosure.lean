/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.FieldTheory.AlgebraicClosure
public import Mathlib.RingTheory.Henselian
public import Mathlib.RingTheory.Valuation.ValuationSubring
import TauCeti.RingTheory.Henselian.Teichmuller.Basic
import TauCeti.RingTheory.Henselization.ValuedField

/-!
# Relatively algebraically closed subfields of henselian fields

If a subfield is relatively algebraically closed in a henselian valued field, the induced
valuation is henselian. When the residue field is finite, the subfield also supplies all
residue classes. These are two steps in the descent of p-adic closedness in Prestel and
Roquette, *Formally p-adic Fields*, Theorem 3.4 and Lemma 3.5.
-/

public section

namespace ValuationSubring

open IsLocalRing Polynomial

variable {K L : Type*} [Field K] [Field L] [Algebra K L] {V : ValuationSubring K}
  {W : ValuationSubring L} [HenselianLocalRing W]

/-- A relatively algebraically closed subfield of a henselian field is henselian for the
induced valuation. -/
theorem henselianLocalRing_of_algebraicClosure_eq_bot (hVW : W.comap (algebraMap K L) = V)
    (halg : algebraicClosure K L = ⊥) : HenselianLocalRing V := by
  refine V.henselianLocalRing_iff_bijective_algebraMap.mpr
    ⟨(algebraMap K _).injective, fun x ↦ ?_⟩
  -- The henselization embeds over K into L, so its image lies in K.
  let f : V.HenselizationField →ₐ[K] L :=
    { henselizationLift (algebraMap K L) hVW with
      commutes' := henselizationLift_algebraMap _ hVW }
  have hx : f x ∈ algebraicClosure K L :=
    mem_algebraicClosure_iff.mpr ((Algebra.IsAlgebraic.isAlgebraic x).algHom f)
  rw [halg, IntermediateField.mem_bot] at hx
  obtain ⟨a, ha⟩ := hx
  exact ⟨a, f.injective ((f.commutes a).trans ha)⟩

/-- If a henselian valued field has finite residue field, every residue class meets any
relatively algebraically closed subfield. -/
theorem exists_valuation_sub_algebraMap_lt_one_of_algebraicClosure_eq_bot
    [Finite (ResidueField W)] (halg : algebraicClosure K L = ⊥)
    (y : L) (hy : W.valuation y ≤ 1) : ∃ x : K, W.valuation (y - algebraMap K L x) < 1 := by
  obtain ⟨t, ht, hty⟩ := (TauCeti.bijOn_residue_setOf_pow_card_residueField_eq_self W).surjOn
    (Set.mem_univ (residue W ⟨y, (W.valuation_le_one_iff _).mp hy⟩))
  have htK : (t : L) ∈ algebraicClosure K L :=
    mem_algebraicClosure_iff.mpr ⟨X ^ Nat.card (ResidueField W) - X,
      X_pow_sub_X_ne_zero Finite.one_lt_card, by simpa [sub_eq_zero] using congrArg Subtype.val ht⟩
  rw [halg, IntermediateField.mem_bot] at htK
  obtain ⟨x, hx⟩ := htK
  have hyt : (⟨y, (W.valuation_le_one_iff _).mp hy⟩ - t : W) ∈ maximalIdeal W := by
    rw [← residue_eq_zero_iff, map_sub, hty, sub_self]
  exact ⟨x, by rw [hx]; exact (W.valuation_lt_one_iff _).mp hyt⟩

end ValuationSubring
