/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RepresentationTheory.Smooth.Dual.Basic
public import TauCeti.RepresentationTheory.Smooth.TraceDistribution
import TauCeti.MeasureTheory.Group.HaarMeasureWithValues.Unimodular
import TauCeti.RepresentationTheory.Smooth.Dual.Invariants

/-!
# Trace distributions of smooth duals

Let `ρ` be a smooth representation with finite projective invariants. This file computes the trace
distribution of its smooth dual: for a right invariant Haar measure `μ`, its value at `f` and `μ` is
that of the trace distribution of `ρ` at `f^∨(x) = f(x⁻¹)` and `μ`. On the invariants under a
compact open subgroup the integrated action of `f` on the smooth dual is the transpose of that of
`f^∨`.

## Main results

* `Representation.HasFiniteProjectiveInvariants.smoothDual`: the smooth dual has finite projective
  invariants.
* `Representation.integratedAction_smoothDual_apply`: the integrated action on the smooth dual.
* `Representation.traceDistribution_smoothDual`: the trace distribution of the smooth dual.

## References

* I. N. Bernstein and A. V. Zelevinsky, *Representations of the group `GL(n,F)`, where `F` is a
  local non-Archimedean field*, Russian Math. Surveys 31 (1976), no. 3, 1–68, §§2 and 7.
-/

public section

open LocallyConstant Module TauCeti TauCeti.HaarMeasureWithValues

namespace Representation

variable {A G V : Type*} [CommRing A] [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [AddCommGroup V] [Module A V] (ρ : Representation A G V) [ρ.IsSmooth]

/-- The smooth dual of a smooth representation with finite projective invariants has finite
projective invariants: the invariants under a compact open subgroup of invertible pro-order are the
dual of those of `ρ`. -/
instance HasFiniteProjectiveInvariants.smoothDual [ρ.HasFiniteProjectiveInvariants] :
    HasFiniteProjectiveInvariants (V := ρ.dual.smoothVectors.toSubmodule) ρ.smoothDual := by
  refine ⟨fun K hK hKA ↦ ?_, fun K hK hKA ↦ ?_⟩ <;>
    have : CompactSpace K := isCompact_iff_compactSpace.1 hK <;>
    have := finite_invariants (ρ := ρ) K hK hKA <;>
    have := projective_invariants (ρ := ρ) K hK hKA
  · exact .equiv (ρ.smoothDualInvariantsEquiv K hKA).symm
  · exact .of_equiv (ρ.smoothDualInvariantsEquiv K hKA).symm

variable [T2Space G]

/-- For a right invariant Haar measure, the integrated action of `f` on the smooth dual is the
transpose of the integrated action of `f^∨(x) = f(x⁻¹)`. -/
theorem integratedAction_smoothDual_apply {U₀ : OpenSubgroup G} (hU₀ : IsCompact (U₀ : Set G))
    (h : HasUnitProOrder A U₀) {μ : HaarMeasureWithValues A G}
    (hμ : ∀ g, rightTranslation A A G g μ = μ) (f : compactlySupported A G A)
    (l : ρ.dual.smoothVectors.toSubmodule) (v : V) :
    (integratedAction (V := ρ.dual.smoothVectors.toSubmodule) μ ρ.smoothDual f l).val v =
      l.val (integratedAction μ ρ (compactlySupported.congrLeftₗ A A (Homeomorph.inv G) f) v) := by
  let ev : ρ.dual.smoothVectors.toSubmodule →ₗ[A] A :=
    LinearMap.applyₗ v ∘ₗ ρ.dual.smoothVectors.toSubmodule.subtype
  have hev (m : ρ.dual.smoothVectors.toSubmodule) : ev m = m.val v := by simp [ev]
  rw [← hev, integratedAction_apply, integratedAction_apply,
    ← CompactOpensAddContent.integral_comp_comm, ← CompactOpensAddContent.integral_comp_comm,
    ← integral_congrLeftₗ_inv hU₀ h hμ]
  congr 1
  ext x
  simp [hev, Dual.transpose_apply]

variable [ρ.HasFiniteProjectiveInvariants]

/-- **The trace distribution of the smooth dual.** For a right invariant Haar measure `μ`, the trace
distribution of `ρ^∨` at `f` is that of `ρ` at `f^∨(x) = f(x⁻¹)`. -/
theorem traceDistribution_smoothDual (hG : HasCofinalUnitProOrder A G)
    {μ : HaarMeasureWithValues A G} (hμ : ∀ g, rightTranslation A A G g μ = μ)
    (f : compactlySupported A G A) :
    traceDistribution (V := ρ.dual.smoothVectors.toSubmodule) ρ.smoothDual hG f μ =
      ρ.traceDistribution hG (compactlySupported.congrLeftₗ A A (Homeomorph.inv G) f) μ := by
  -- a level at which both `f` and `f^∨` are invariant
  obtain ⟨K₁, -, -, -, hf₁⟩ := (compactlySupportedRep A G G A).exists_le_mem_invariants hG ⊤ f
  obtain ⟨K, hKc, hKu, hK, hf⟩ := (compactlySupportedRep A G G A).exists_le_mem_invariants hG K₁
    (compactlySupported.congrLeftₗ A A (Homeomorph.inv G) f)
  replace hf₁ := invariants_comp_subtype_antitone (OpenSubgroup.toSubgroup_le.2 hK) hf₁
  have : CompactSpace K := isCompact_iff_compactSpace.1 hKc
  obtain ⟨_, _, h⟩ := traceDistribution_eq_projectiveTrace_of_isCompact
    (V := ρ.dual.smoothVectors.toSubmodule) ρ.smoothDual hG hKc hKu hf₁ μ
  obtain ⟨_, _, h'⟩ := ρ.traceDistribution_eq_projectiveTrace_of_isCompact hG hKc hKu hf μ
  rw [h, h', ← LinearMap.projectiveTrace_dualMap (ρ.integratedActionInvariants K _ μ),
    ← LinearMap.projectiveTrace_conj _ (ρ.smoothDualInvariantsEquiv K hKu)]
  congr 1
  refine LinearMap.ext fun l ↦ ?_
  obtain ⟨l, rfl⟩ := (ρ.smoothDualInvariantsEquiv K hKu).surjective l
  ext v
  rw [LinearEquiv.conj_apply_apply, LinearEquiv.symm_apply_apply]
  simp [integratedAction_smoothDual_apply ρ hKc hKu hμ]

end Representation
