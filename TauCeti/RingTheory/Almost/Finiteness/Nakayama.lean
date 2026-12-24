/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RingTheory.Almost.Finiteness.Basic

import Mathlib.RingTheory.Nakayama

/-!
# The almost Nakayama lemma

Let `(R, m)` be a basic setup, `J` an ideal with `m * J` contained in the Jacobson radical of `R`,
and suppose that `J` is *tight*: some power of `J` lies in a finitely generated ideal `m₀ ≤ m`.
This file proves that an almost finitely generated `R`-module `M` is almost zero as soon as
`M ⧸ J • M` is almost zero (`TauCeti.Almost.BasicSetup.AlmostFG.isAlmostZero_of_quotient_smul_top`).
It is the version of Nakayama's lemma that is used for tight ideals in almost ring theory.

## References

* O. Gabber and L. Ramero, *Almost Ring Theory*, Lemma 5.1.6.
-/

public section

open LinearMap Submodule

namespace TauCeti.Almost.BasicSetup

variable {R : Type*} [CommRing R] {S : BasicSetup R} {M : Type*} [AddCommGroup M] [Module R M]

/-- **Almost Nakayama lemma**. Let `(R, m)` be a basic setup and `J` an ideal such that `m * J` lies
in the Jacobson radical of `R` and `J ^ n` lies in a finitely generated ideal `m₀ ≤ m`. If `M` is an
almost finitely generated `R`-module and `M ⧸ J • M` is almost zero, then `M` is almost zero. -/
theorem AlmostFG.isAlmostZero_of_quotient_smul_top (h : S.AlmostFG M) {J m₀ : Ideal R} {n : ℕ}
    (hJ : S.ideal * J ≤ Ring.jacobson R) (hm : m₀ ≤ S.ideal) (hfg : m₀.FG) (hn : J ^ n ≤ m₀)
    (hq : S.IsAlmostZero (M ⧸ J • (⊤ : Submodule R M))) : S.IsAlmostZero M := by
  set P : Submodule R M := S.ideal • ⊤ with hP
  have hidem : S.ideal • P = P := by rw [hP, ← Submodule.mul_smul, S.isIdempotentElem.eq]
  have hPJ : P ≤ J • P := by
    calc P = S.ideal • P := hidem.symm
      _ ≤ S.ideal • J • ⊤ := smul_mono_right _ (hq.smul_top_le le_rfl)
      _ = J • P := by rw [hP, ← Submodule.mul_smul, mul_comm, Submodule.mul_smul]
  have hPpow (k : ℕ) : P ≤ J ^ k • P := by
    induction k with
    | zero => simp
    | succ k ih =>
      rw [pow_succ, Submodule.mul_smul]
      exact ih.trans (smul_mono_right _ hPJ)
  obtain ⟨r, φ, hφ⟩ := almostFG_iff.mp h m₀ hm hfg
  -- `N` is a finitely generated submodule of `m • M` with `N ≤ (m * J) • N`.
  set N : Submodule R M := m₀ • range φ
  have hNP : N ≤ P := smul_mono hm le_top
  have hPN : P ≤ (S.ideal * J) • N := by
    calc P = S.ideal • P := hidem.symm
      _ ≤ S.ideal • J ^ (1 + n + n) • P := smul_mono_right _ (hPpow _)
      _ = (S.ideal * J) • J ^ n • J ^ n • P := by
        simp only [pow_add, pow_one, Submodule.mul_smul]
      _ ≤ (S.ideal * J) • m₀ • m₀ • ⊤ :=
        smul_mono_right _ (smul_mono hn (smul_mono hn le_top))
      _ ≤ (S.ideal * J) • N := smul_mono_right _ (smul_mono_right _ hφ)
  have hNbot : N = ⊥ :=
    eq_bot_of_le_smul_of_le_jacobson _ _
      (Submodule.FG.smul hfg (Module.Finite.iff_fg.mp inferInstance)) (hNP.trans hPN) hJ
  rw [hNbot, Submodule.smul_bot, le_bot_iff] at hPN
  rw [isAlmostZero_iff_le_annihilator, ← annihilator_top]
  exact le_annihilator_iff.mpr hPN

end TauCeti.Almost.BasicSetup
