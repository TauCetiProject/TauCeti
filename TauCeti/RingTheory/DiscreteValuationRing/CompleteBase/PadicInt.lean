/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.NumberTheory.Padics.RingHoms
public import TauCeti.RingTheory.DiscreteValuationRing.CompleteBase.Basic
import Mathlib.Algebra.CharP.Algebra
import TauCeti.RingTheory.Huber.Padic.Basic

/-!
# The ℓ-adic integers as a complete discrete valuation base

With its usual topology, `ℤ_[ℓ]` is a complete discrete valuation ring with residue field `𝔽_ℓ`.
It is therefore a base for residue characteristic `p` exactly when `p = ℓ`; for `ℓ ≠ p` the
residue field has the wrong characteristic. The indiscrete topology on `ℤ_[p]` shows that the
continuity of the inverse cannot be dropped from `TauCeti.IsCompleteDVRBase.of_ringEquiv`.

## References

* P. Scholze, *Étale cohomology of diamonds*, §27, pp. 165–166.
-/

public section

open IsLocalRing

namespace TauCeti

variable {p : ℕ}

/-- The ℓ-adic integers are a complete discrete valuation base exactly for residue
characteristic `ℓ`. -/
@[simp]
theorem isCompleteDVRBase_padicInt_iff {ℓ : ℕ} [Fact ℓ.Prime] :
    IsCompleteDVRBase p ℤ_[ℓ] ↔ p = ℓ := by
  have hchar : CharP (ResidueField ℤ_[ℓ]) p ↔ CharP (ZMod ℓ) p :=
    (PadicInt.residueField : ResidueField ℤ_[ℓ] ≃+* ZMod ℓ).toRingHom.charP_iff
      PadicInt.residueField.injective p
  rw [isCompleteDVRBase_iff, hchar]
  refine ⟨fun ⟨_, _, hc, _⟩ ↦ CharP.eq (ZMod ℓ) hc (ZMod.charP ℓ), ?_⟩
  rintro rfl
  exact ⟨Huber.PadicInt.isAdic_maximalIdeal, inferInstance, ZMod.charP p,
    PerfectField.of_ringEquiv PadicInt.residueField.symm⟩

/-- The `p`-adic integers are a complete discrete valuation base for residue characteristic `p`. -/
theorem isCompleteDVRBase_padicInt [Fact p.Prime] : IsCompleteDVRBase p ℤ_[p] :=
  isCompleteDVRBase_padicInt_iff.mpr rfl

/-- Continuity of a ring isomorphism alone does not transport a complete discrete valuation base:
the identity of `ℤ_[p]` is continuous into the indiscrete topology, which is not adic. Compare
`TauCeti.IsCompleteDVRBase.of_ringEquiv`, which also asks for a continuous inverse. -/
theorem exists_continuous_refl_not_isCompleteDVRBase_padicInt [Fact p.Prime] :
    ∃ t : TopologicalSpace ℤ_[p], @Continuous ℤ_[p] ℤ_[p] _ t (RingEquiv.refl ℤ_[p]) ∧
      ¬ @IsCompleteDVRBase p ℤ_[p] _ _ _ t :=
  ⟨⊤, continuous_top, fun h ↦ @not_isCompleteDVRBase_of_indiscreteTopology p ℤ_[p] _ _ _ ⊤
    (@IndiscreteTopology.mk _ ⊤ rfl) h⟩

end TauCeti
