/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.MeasureTheory.Group.HaarMeasureWithValues.Pushforward
public import TauCeti.RepresentationTheory.Smooth.Dual.Basic
public import TauCeti.RepresentationTheory.Smooth.TraceDistribution
import TauCeti.MeasureTheory.Group.HaarMeasureWithValues.Unimodular
import TauCeti.RepresentationTheory.Smooth.Dual.Invariants

/-!
# Trace distributions of restrictions and of smooth duals

Let `ρ` be a smooth representation with finite projective invariants. This file computes the trace
distribution of the restriction of `ρ` along an isomorphism of topological groups, and that of its
smooth dual.

* For `e : G ≃ₜ* H` and a representation `ρ` of `H`, the trace distribution of `ρ ∘ e` at `f` and
  `μ` is that of `ρ` at `f ∘ e⁻¹` and the pushforward `e_* μ`.
* For a right invariant Haar measure `μ`, the trace distribution of the smooth dual at `f` and `μ`
  is that of `ρ` at `f^∨(x) = f(x⁻¹)` and `μ`. On the invariants under a compact open subgroup the
  integrated action of `f` on the smooth dual is the transpose of that of `f^∨`.

## Main results

* `Representation.traceDistribution_comp_continuousMulEquiv`: the first formula.
* `Representation.traceDistribution_smoothDual`: the second formula.
* `Representation.HasFiniteProjectiveInvariants.comp_continuousMulEquiv`,
  `Representation.HasFiniteProjectiveInvariants.smoothDual`: the representations in question have
  finite projective invariants.

## References

* I. N. Bernstein and A. V. Zelevinsky, *Representations of the group `GL(n,F)`, where `F` is a
  local non-Archimedean field*, Russian Math. Surveys 31 (1976), no. 3, 1–68, §§2 and 7.
-/

public section

open LocallyConstant Module TauCeti TauCeti.HaarMeasureWithValues

namespace Representation

/-! ### Restriction along an isomorphism of topological groups -/

section Comp

variable {A G H V : Type*} [CommRing A] [Group G] [TopologicalSpace G] [Group H]
  [TopologicalSpace H] [AddCommGroup V] [Module A V] {ρ : Representation A H V}

/-- The invariants of `ρ ∘ e` under `K` are those of `ρ` under `e(K)`. -/
private theorem invariants_comp_continuousMulEquiv (e : G ≃ₜ* H) (K : OpenSubgroup G) :
    invariants (MonoidHom.comp (ρ.comp ((e : G ≃* H) : G →* H)) (K : Subgroup G).subtype) =
      invariants (ρ.comp (K.comap (e.symm : H →* G) e.symm.continuous : Subgroup H).subtype) := by
  ext v
  simp only [mem_invariants, Subtype.forall]
  refine ⟨fun h x hx ↦ ?_, fun h x hx ↦ ?_⟩
  · exact (by simpa using h (e.symm x) hx : ρ x v = v)
  · exact h (e x) (by simpa using hx)

/-- The restriction along an isomorphism of topological groups of a representation with finite
projective invariants has finite projective invariants. -/
theorem HasFiniteProjectiveInvariants.comp_continuousMulEquiv [ρ.HasFiniteProjectiveInvariants]
    (e : G ≃ₜ* H) : HasFiniteProjectiveInvariants (ρ.comp ((e : G ≃* H) : G →* H)) := by
  have hK (K : OpenSubgroup G) (hK : IsCompact (K : Set G)) (hKA : HasUnitProOrder A K) :
      IsCompact (K.comap (e.symm : H →* G) e.symm.continuous : Set H) ∧
        HasUnitProOrder A (K.comap (e.symm : H →* G) e.symm.continuous) :=
    ⟨e.symm.toHomeomorph.isCompact_preimage.2 hK, hKA.of_surjective
      ((e : G →* H).restrict fun x hx ↦ by simpa using hx)
      ((e.continuous.comp continuous_subtypeVal).subtype_mk _)
      fun x ↦ ⟨⟨e.symm x, x.property⟩, Subtype.ext (e.apply_symm_apply x)⟩⟩
  refine ⟨fun K hKc hKA ↦ ?_, fun K hKc hKA ↦ ?_⟩ <;>
    rw [invariants_comp_continuousMulEquiv] <;> obtain ⟨h₁, h₂⟩ := hK K hKc hKA
  · exact finite_invariants _ h₁ h₂
  · exact projective_invariants _ h₁ h₂

variable [IsTopologicalGroup G] [IsTopologicalGroup H] [T2Space G] [T2Space H]

/-- **The trace distribution of a restriction** along an isomorphism `e : G ≃ₜ* H` of topological
groups: its value at `f` and `μ` is that of `ρ` at `f ∘ e⁻¹` and `e_* μ`. -/
theorem traceDistribution_comp_continuousMulEquiv [ρ.IsSmooth] [ρ.HasFiniteProjectiveInvariants]
    (e : G ≃ₜ* H) [IsSmooth (ρ.comp ((e : G ≃* H) : G →* H))]
    [HasFiniteProjectiveInvariants (ρ.comp ((e : G ≃* H) : G →* H))]
    (hG : HasCofinalUnitProOrder A G) (hH : HasCofinalUnitProOrder A H)
    (f : compactlySupported A G A) (μ : HaarMeasureWithValues A G) :
    traceDistribution (ρ.comp ((e : G ≃* H) : G →* H)) hG f μ =
      ρ.traceDistribution hH (compactlySupported.congrLeftₗ A A e.toHomeomorph f)
        (μ.pushforward e) := by
  obtain ⟨K, hKc, hKu, -, hf⟩ := (compactlySupportedRep A G G A).exists_le_mem_invariants hG ⊤ f
  obtain ⟨_, _, h⟩ := traceDistribution_eq_projectiveTrace_of_isCompact
    (ρ.comp ((e : G ≃* H) : G →* H)) hG hKc hKu hf μ
  let K' : OpenSubgroup H := K.comap (e.symm : H →* G) e.symm.continuous
  let E := LinearEquiv.ofEq _ _ (invariants_comp_continuousMulEquiv (ρ := ρ) e K)
  have : Module.Finite A (invariants (ρ.comp (K' : Subgroup H).subtype)) := .equiv E
  have : Module.Projective A (invariants (ρ.comp (K' : Subgroup H).subtype)) := .of_equiv E
  have hf' : compactlySupported.congrLeftₗ A A e.toHomeomorph f ∈
      invariants ((compactlySupportedRep A H H A).comp (K' : Subgroup H).subtype) := fun k ↦ by
    ext x
    have := congrArg (fun φ : compactlySupported A G A ↦ φ.val (e.symm x))
      (hf ⟨e.symm k, k.property⟩)
    simpa using this
  rw [h, ρ.traceDistribution_eq_projectiveTrace hH K' hf', ← LinearMap.projectiveTrace_conj _ E]
  congr 1
  ext v
  have hE : ((E.symm v : invariants _) : V) = v := by
    rw [LinearEquiv.ofEq_symm, LinearEquiv.coe_ofEq_apply]
  rw [LinearEquiv.conj_apply_apply, LinearEquiv.coe_ofEq_apply,
    coe_integratedActionInvariants_apply, coe_integratedActionInvariants_apply, hE]
  rw [integratedAction_apply, integratedAction_apply, integral_pushforward]
  congr 1
  ext x
  simp

end Comp

/-! ### The smooth dual -/

section Dual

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
  have hev (m : ρ.dual.smoothVectors.toSubmodule) : ev m = m.val v := rfl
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

end Dual

end Representation
