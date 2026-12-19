/-
Copyright (c) 2026 Jin-Cheng Guu. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Jin-Cheng Guu
-/
module

public import Mathlib.Basic.Complex.Basic
public import Mathlib.Data.Matrix.Basic
public import Mathlib.Data.Fin.Basic

/-!
# Raw numerical modular data and simultaneous relabeling

The conventions and relabeling target follow Ng–Rowell–Wen,
Classification of modular data up to rank 12, arXiv:2308.09670v2,
and Jin-Cheng Guu's ModularDataClassificationCertificates roadmap §1.2
at revision c99b37a80bb32b337264546efa9ca48eec2be784.
The complex embedding and dimension signs are retained.
-/

public section

namespace NumericalModularData

/-- Raw numerical input with a distinguished unit label and specified duality. -/
structure NumericalInput (r : ℕ) where
  /-- The S matrix in the fixed complex embedding. -/
  S : Matrix (Fin r) (Fin r) ℂ
  /-- The diagonal twist entries, with their original signs and values. -/
  twists : Fin r → ℂ
  /-- The specified charge-conjugation permutation. -/
  dual : Equiv.Perm (Fin r)

variable {r : ℕ} [NeZero r]

/-- Raw equivalence fixes the unit and relabels both matrices and the duality. -/
def RawEquivalent (a b : NumericalInput r) : Prop :=
  ∃ σ : Equiv.Perm (Fin r), σ 0 = 0 ∧
    (∀ i j, b.S (σ i) (σ j) = a.S i j) ∧
    (∀ i, b.twists (σ i) = a.twists i) ∧
    (∀ i, b.dual (σ i) = σ (a.dual i))

/-- Simultaneous unit-preserving relabeling is reflexive. -/
theorem RawEquivalent.refl (a : NumericalInput r) : RawEquivalent a a :=
  ⟨Equiv.refl _, rfl, fun _ _ ↦ rfl, fun _ ↦ rfl, fun _ ↦ rfl⟩

/-- Inverting the relabeling preserves raw equivalence. -/
theorem RawEquivalent.symm {a b : NumericalInput r}
    (h : RawEquivalent a b) : RawEquivalent b a := by
  obtain ⟨σ, h0, hS, ht, hd⟩ := h
  refine ⟨σ.symm, ?_, ?_, ?_, ?_⟩
  · simpa only [h0] using σ.symm_apply_apply (0 : Fin r)
  · intro i j
    simpa only [σ.apply_symm_apply] using (hS (σ.symm i) (σ.symm j)).symm
  · intro i
    simpa only [σ.apply_symm_apply] using (ht (σ.symm i)).symm
  · intro i
    simpa only [σ.apply_symm_apply, σ.symm_apply_apply] using
      (congrArg σ.symm (hd (σ.symm i))).symm

/-- Composing relabelings preserves raw equivalence. -/
theorem RawEquivalent.trans {a b c : NumericalInput r}
    (hab : RawEquivalent a b) (hbc : RawEquivalent b c) : RawEquivalent a c := by
  obtain ⟨σ, hσ0, hσS, hσt, hσd⟩ := hab
  obtain ⟨τ, hτ0, hτS, hτt, hτd⟩ := hbc
  refine ⟨σ.trans τ, ?_, ?_, ?_, ?_⟩
  · change τ (σ 0) = 0
    rw [hσ0, hτ0]
  · intro i j
    exact (hτS (σ i) (σ j)).trans (hσS i j)
  · intro i
    exact (hτt (σ i)).trans (hσt i)
  · intro i
    exact (hτd (σ i)).trans (congrArg τ (hσd i))

/-- Raw equivalence is an equivalence relation without numerical hypotheses. -/
theorem rawEquivalent_equivalence : Equivalence (RawEquivalent (r := r)) :=
  ⟨RawEquivalent.refl, RawEquivalent.symm, RawEquivalent.trans⟩

/-- Every property of the dimensions and twists is invariant under raw relabeling.
This retains dimension signs and every simultaneous twist-power identity. -/
theorem RawEquivalent.unit_row_twists_property {a b : NumericalInput r}
    (h : RawEquivalent a b) (P : ℂ → ℂ → Prop) :
    (∀ i, P (a.S 0 i) (a.twists i)) ↔ ∀ i, P (b.S 0 i) (b.twists i) := by
  obtain ⟨σ, h0, hS, ht, _⟩ := h
  have hd (i : Fin r) : b.S 0 (σ i) = a.S 0 i := by
    simpa only [h0] using hS 0 i
  constructor
  · intro ha j
    obtain ⟨i, rfl⟩ := σ.surjective j
    rw [hd, ht]
    exact ha i
  · intro hb i
    rw [← hd, ← ht]
    exact hb (σ i)

end NumericalModularData
