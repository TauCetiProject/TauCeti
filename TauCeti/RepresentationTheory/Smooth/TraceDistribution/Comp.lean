/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.MeasureTheory.Group.HaarMeasureWithValues.Pushforward
public import TauCeti.RepresentationTheory.Smooth.TraceDistribution
import TauCeti.RepresentationTheory.Invariants
import TauCeti.RepresentationTheory.Smooth.Averaging
import TauCeti.Topology.Algebra.Group.OpenSubgroup.Map

/-!
# Trace distributions of restrictions along isomorphisms

Let `e : G ≃ₜ* H` be an isomorphism of topological groups, and let `ρ` be a smooth representation of
`H` with finite projective invariants. The trace distribution of the restriction `ρ ∘ e` at `f` and
`μ` is that of `ρ` at `f ∘ e⁻¹` and the pushforward `e_* μ`.

## Main results

* `Representation.HasFiniteProjectiveInvariants.comp`: the restriction of `ρ` along a continuous open
  homomorphism, for instance along `e`, has finite projective invariants.
* `Representation.traceDistribution_comp_continuousMulEquiv`: the trace distribution of the
  restriction of `ρ` along `e`.

## References

* I. N. Bernstein and A. V. Zelevinsky, *Representations of the group `GL(n,F)`, where `F` is a
  local non-Archimedean field*, Russian Math. Surveys 31 (1976), no. 3, 1–68, §§2 and 7.
-/

public section

open LocallyConstant TauCeti TauCeti.HaarMeasureWithValues

namespace Representation

variable {A G H V : Type*} [CommRing A] [Group G] [TopologicalSpace G] [Group H]
  [TopologicalSpace H] [AddCommGroup V] [Module A V] {ρ : Representation A H V}

/-- The restriction along a continuous open homomorphism of a representation with finite projective
invariants has finite projective invariants: the image of a compact open subgroup of invertible
pro-order is again such a subgroup. -/
theorem HasFiniteProjectiveInvariants.comp [ρ.HasFiniteProjectiveInvariants] {φ : G →* H}
    (hφ : Continuous φ) (hφo : IsOpenMap φ) : HasFiniteProjectiveInvariants (ρ.comp φ) := by
  have hK (K : OpenSubgroup G) (hK : IsCompact (K : Set G)) (hKA : HasUnitProOrder A K) :
      IsCompact (K.map φ hφo : Set H) ∧
        HasUnitProOrder A (K.map φ hφo : Subgroup H) := by
    rw [OpenSubgroup.coe_map, OpenSubgroup.toSubgroup_map]
    exact ⟨hK.image hφ, hKA.of_surjective (φ.subgroupMap K)
      ((hφ.comp continuous_subtypeVal).subtype_mk _) (φ.subgroupMap_surjective K)⟩
  refine ⟨fun K hKc hKA ↦ ?_, fun K hKc hKA ↦ ?_⟩ <;>
    rw [invariants_comp_comp_subtype, ← OpenSubgroup.toSubgroup_map _ hφo] <;>
    obtain ⟨h₁, h₂⟩ := hK K hKc hKA
  · exact finite_invariants _ h₁ h₂
  · exact projective_invariants _ h₁ h₂

/-- The restriction along an isomorphism of topological groups of a representation with finite
projective invariants has finite projective invariants. -/
instance HasFiniteProjectiveInvariants.comp_continuousMulEquiv [ρ.HasFiniteProjectiveInvariants]
    (e : G ≃ₜ* H) : HasFiniteProjectiveInvariants (ρ.comp ((e : G ≃* H) : G →* H)) :=
  .comp e.continuous e.toHomeomorph.isOpenMap

variable [IsTopologicalGroup G] [IsTopologicalGroup H] [T2Space G] [T2Space H]

/-- **The trace distribution of a restriction** along an isomorphism `e : G ≃ₜ* H` of topological
groups: its value at `f` and `μ` is that of `ρ` at `f ∘ e⁻¹` and `e_* μ`. -/
theorem traceDistribution_comp_continuousMulEquiv [ρ.IsSmooth] [ρ.HasFiniteProjectiveInvariants]
    (e : G ≃ₜ* H) (hG : HasCofinalUnitProOrder A G) (hH : HasCofinalUnitProOrder A H)
    (f : compactlySupported A G A) (μ : HaarMeasureWithValues A G) :
    traceDistribution (ρ.comp ((e : G ≃* H) : G →* H)) hG f μ =
      ρ.traceDistribution hH (compactlySupported.congrLeftₗ A A e.toHomeomorph f)
        (μ.pushforward e) := by
  obtain ⟨K, hKc, hKu, -, hf⟩ := (compactlySupportedRep A G G A).exists_le_mem_invariants hG ⊤ f
  obtain ⟨_, _, h⟩ := traceDistribution_eq_projectiveTrace_of_isCompact
    (ρ.comp ((e : G ≃* H) : G →* H)) hG hKc hKu hf μ
  have he : IsOpenMap ((e : G ≃* H) : G →* H) := by simpa using e.toHomeomorph.isOpenMap
  let K' : OpenSubgroup H := K.map ((e : G ≃* H) : G →* H) he
  have hK' : invariants (MonoidHom.comp (ρ.comp ((e : G ≃* H) : G →* H)) (K : Subgroup G).subtype) =
      invariants (ρ.comp (K' : Subgroup H).subtype) := by
    rw [invariants_comp_comp_subtype, ← OpenSubgroup.toSubgroup_map _ he]
  let E := LinearEquiv.ofEq _ _ hK'
  have : Module.Finite A (invariants (ρ.comp (K' : Subgroup H).subtype)) := .equiv E
  have : Module.Projective A (invariants (ρ.comp (K' : Subgroup H).subtype)) := .of_equiv E
  have hf' : compactlySupported.congrLeftₗ A A e.toHomeomorph f ∈
      invariants ((compactlySupportedRep A H H A).comp (K' : Subgroup H).subtype) := by
    rintro ⟨_, hk⟩
    obtain ⟨g, hg, rfl⟩ := (OpenSubgroup.mem_map _ he).1 hk
    ext x
    have := congrArg (fun φ : compactlySupported A G A ↦ φ.val (e.symm x))
      (hf ⟨g, hg⟩)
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

end Representation
