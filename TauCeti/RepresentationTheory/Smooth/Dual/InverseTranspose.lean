/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.NumberTheory.LocalField.Basic
public import TauCeti.LinearAlgebra.Matrix.GeneralLinearGroup.InverseTranspose
public import TauCeti.RepresentationTheory.Smooth.Admissible
public import TauCeti.RepresentationTheory.Smooth.Dual.Basic
import TauCeti.Algebra.AlgebraicGroup.CongruenceSubgroup.LocalField
import TauCeti.MeasureTheory.Group.HaarMeasureWithValues.Unimodular
import TauCeti.MeasureTheory.Group.ModularCharacter.GeneralLinearGroup
import TauCeti.RepresentationTheory.Smooth.Dual.Annihilator
import TauCeti.RepresentationTheory.Smooth.EquivariantDistribution.Transpose
import TauCeti.RepresentationTheory.Smooth.TraceDistribution.Comp
import TauCeti.RepresentationTheory.Smooth.TraceDistribution.Dual
import TauCeti.RepresentationTheory.Smooth.TraceDistribution.LinearIndependent

/-!
# The smooth dual of an irreducible representation of `GLₙ`

Let `F` be a nonarchimedean local field and `ρ` an irreducible admissible representation of `GLₙ(F)`
over a field of characteristic zero. The theorem of Gelfand and Kazhdan says that the smooth dual of
`ρ` is equivalent to the representation `g ↦ ρ(ᵗg⁻¹)` on the space of `ρ`.

The character of the smooth dual at `f` is that of `ρ` at `x ↦ f(x⁻¹)`, and the character of
`g ↦ ρ(ᵗg⁻¹)` at `f` is that of `ρ` at `x ↦ f(ᵗx⁻¹)`. The two agree, because the character of `ρ` is
a conjugation invariant distribution on `GLₙ(F)`, hence invariant under transpose
(`TauCeti.apply_congrLeftₗ_transposeHomeomorph_eq`). And irreducible admissible representations with
the same character are equivalent (`TauCeti.nonempty_equiv_of_traceDistribution_eq`).

## Main results

* `Representation.IsIrreducible.nonempty_smoothDual_equiv_comp_inverseTranspose`: the theorem.

## References

* I. M. Gelfand and D. A. Kazhdan, *Representations of the group `GL(n,K)` where `K` is a local
  field*, in: Lie groups and their representations (Budapest, 1971), Halsted, 1975, 95–118.
* I. N. Bernstein and A. V. Zelevinsky, *Representations of the group `GL(n,F)`, where `F` is a
  local non-Archimedean field*, Russian Math. Surveys 31 (1976), no. 3, 1–68, §7.
-/

public section

open LocallyConstant Matrix Matrix.GeneralLinearGroup TauCeti TauCeti.HaarMeasureWithValues
open scoped ValuativeRel

namespace Representation

variable {k F n V : Type*} [Field k] [CharZero k] [Field F] [ValuativeRel F]
  [TopologicalSpace F] [IsNonarchimedeanLocalField F] [Fintype n] [DecidableEq n]
  [AddCommGroup V] [Module k V] {ρ : Representation k (GL n F) V}

/-- **The smooth dual of an irreducible representation of `GLₙ(F)`** (Gelfand and Kazhdan). Let `F`
be a nonarchimedean local field, and let `ρ` be an irreducible admissible representation of `GLₙ(F)`
over a field of characteristic zero. Then the smooth dual of `ρ` is equivalent to the representation
`g ↦ ρ(ᵗg⁻¹)`. The coefficient field need not be algebraically closed. -/
theorem IsIrreducible.nonempty_smoothDual_equiv_comp_inverseTranspose [ρ.IsAdmissible]
    (hρ : ρ.IsIrreducible) :
    Nonempty (Equiv (V := ρ.dual.smoothVectors.toSubmodule) ρ.smoothDual
      (ρ.comp (inverseTranspose : GL n F ≃* GL n F).toMonoidHom)) := by
  let θ := inverseTransposeContinuousMulEquiv F n
  have hθe : (inverseTranspose : GL n F ≃* GL n F).toMonoidHom = (θ : GL n F ≃* GL n F) :=
    congrArg MulEquiv.toMonoidHom toMulEquiv_inverseTransposeContinuousMulEquiv.symm
  rw [hθe]
  have hG : HasCofinalUnitProOrder k (GL n F) := GeneralLinear.hasCofinalUnitProOrder F n <|
    (Nat.cast_ne_zero.2 Nat.card_pos.ne').isUnit
  -- the representation `ρ ∘ θ`, for `θ(g) = ᵗg⁻¹`, and the smooth dual are irreducible
  have : IsAdmissible (ρ.comp ((θ : GL n F ≃* GL n F) : GL n F →* GL n F)) :=
    .comp θ.continuous θ.toHomeomorph.isOpenMap
  have hθ' : IsIrreducible (ρ.comp ((θ : GL n F ≃* GL n F) : GL n F →* GL n F)) :=
    (MulEquiv.isIrreducible_comp_equiv_iff (θ : GL n F ≃* GL n F) ρ).2 hρ
  have : ρ.HasFiniteProjectiveInvariants := ⟨fun K hK _ ↦ IsAdmissible.finite_invariants K hK,
    fun _ _ _ ↦ have := Module.Free.of_divisionRing k; inferInstance⟩
  have := HasFiniteProjectiveInvariants.comp_continuousMulEquiv (ρ := ρ) θ
  have := hρ.smoothDual hG
  -- a nonzero Haar measure is invariant under right translation and under `θ`
  obtain ⟨K, hKc, hKu, -⟩ := hG.exists_openSubgroup_subset Filter.univ_mem
  let μ := normalized k K hKc hKu
  have hμ₀ : μ ≠ 0 := fun h ↦ by
    simpa [μ, h] using normalized_apply_self (A := k) (U₀ := K) hKc hKu
  have hμ (g : GL n F) : rightTranslation k k (GL n F) g μ = μ :=
    rightTranslation_apply_eq_self_of_modularCharacter_eq_one modularCharacter_eq_one g μ
  have hθμ : μ.pushforward θ = μ :=
    pushforward_eq_self_of_involutive (fun g ↦ by simp [θ]) μ
  refine nonempty_equiv_of_traceDistribution_eq (V := ρ.dual.smoothVectors.toSubmodule) hG hμ₀
    (σ := ρ.comp ((θ : GL n F ≃* GL n F) : GL n F →* GL n F)) fun f ↦ ?_
  rw [traceDistribution_smoothDual ρ hG hμ, traceDistribution_comp_continuousMulEquiv θ hG hG, hθμ]
  -- the character of `ρ` is conjugation invariant, hence invariant under transpose
  have hT (g : GL n F) (f : compactlySupported k (GL n F) k) :
      (ρ.traceDistribution hG).flip μ
        (compactlySupportedRep k (ConjAct (GL n F)) (GL n F) k (ConjAct.toConjAct g) f) =
          (ρ.traceDistribution hG).flip μ f := by
    simpa only [LinearMap.flip_apply, hμ] using ρ.traceDistribution_conj hG g f μ
  have hf : compactlySupported.congrLeftₗ k k (transposeHomeomorph F n)
      (compactlySupported.congrLeftₗ k k (Homeomorph.inv (GL n F)) f) =
        compactlySupported.congrLeftₗ k k θ.toHomeomorph f :=
    compactlySupported.ext fun x ↦ by simp [θ, transposeHomeomorph_apply]
  simpa only [hf, LinearMap.flip_apply] using (apply_congrLeftₗ_transposeHomeomorph_eq hT
    (compactlySupported.congrLeftₗ k k (Homeomorph.inv (GL n F)) f)).symm

end Representation
