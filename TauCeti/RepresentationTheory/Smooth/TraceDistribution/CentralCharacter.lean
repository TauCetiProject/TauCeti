/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RepresentationTheory.Smooth.Hecke.CentralCharacter
public import TauCeti.RepresentationTheory.Smooth.TraceDistribution.Exact

/-!
# The trace distribution with a fixed central character

Let `G` be a topological group whose compact open subgroups of pro-order invertible in a commutative
ring `A` form a neighbourhood basis of `1`, let `Z` be a normal subgroup of `G` with Hausdorff
quotient, for instance a closed subgroup of the centre, and let `ρ` be a smooth representation of
`G` with finite projective invariants on which `Z` acts through a character `ω : Z →* Aˣ`. A test
function `f` with central character `ω⁻¹`, of compact support modulo `Z`, and an `A`-valued Haar
measure `μ` on `G ⧸ Z` give the operator

`ρ(f) v = ∫_{G ⧸ Z} f(g) ρ(g) v dμ(g Z)`

(`TauCeti.HaarMeasureWithValues.integratedActionMod`). The function `f` is invariant under left
translation by an open subgroup, so the image of `ρ(f)` lies in the invariants `V^K` of a compact
open subgroup `K`, and `ρ(f)` has a trace, `Representation.smoothTrace`. This file defines this
trace as a bilinear form in `f` and `μ` and proves its formal properties. Over a field of
characteristic zero and for an admissible representation `ρ` it is the trace `tr ρ(f)` which occurs
in the trace formula with fixed central character.

## Main definitions

* `Representation.traceDistributionMod ρ hρ hG`: the trace of `ρ(f)`, an `A`-bilinear form on test
  functions with central character `ω⁻¹` and Haar measures on `G ⧸ Z`.

## Main results

* `Representation.traceDistributionMod_eq_projectiveTrace`: the trace is computed on the invariants
  of any open subgroup that leaves `f` invariant and has finite projective invariants.
* `Representation.traceDistributionMod_eq_projectiveTrace_integratedActionMod`: on a finite
  projective module the trace may be taken on the whole module.
* `Representation.traceDistributionMod_eq_add_of_exact`,
  `Representation.traceDistributionMod_congr`: additivity along short exact sequences and invariance
  under equivalence.
* `Representation.traceDistributionMod_charTwist`: the trace of `f` on the twist of `ρ` by a smooth
  character `ψ` of `G` is the trace of `ψ f` on `ρ`.
* `Representation.traceDistributionMod_ofLinearCharacter`: the trace of `f` on a smooth character
  `η` of `G` is `∫_{G ⧸ Z} f η dμ`.

## References

* C. J. Bushnell and G. Henniart, *The Local Langlands Conjecture for GL(2)*, Grundlehren der
  mathematischen Wissenschaften 335, Springer, 2006, §4.2 for the operators without a central
  character.
* H. Jacquet and R. P. Langlands, *Automorphic Forms on GL(2)*, Lecture Notes in Mathematics 114,
  Springer, 1970, §16.
-/

public section

noncomputable section

open Function LocallyConstant TauCeti TauCeti.HaarMeasureWithValues

namespace Representation

variable {A G V W U : Type*} [CommRing A] [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [AddCommGroup V] [Module A V] [AddCommGroup W] [Module A W] [AddCommGroup U] [Module A U]
  {Z : Subgroup G} [Z.Normal] [T2Space (G ⧸ Z)] {ω : Z →* Aˣ}
  (ρ : Representation A G V) [ρ.IsSmooth] (hρ : ∀ (z : Z) v, ρ z v = ω z • v)
  {σ : Representation A G W} [σ.IsSmooth] (hσ : ∀ (z : Z) w, σ z w = ω z • w)
  {τ : Representation A G U} [τ.IsSmooth] (hτ : ∀ (z : Z) u, τ z u = ω z • u)

/-- The operators `ρ(f)` of the integrated action of test functions with a central character have
image in the invariants of an open subgroup. -/
theorem integratedActionMod_mem_leftSmoothEnd (f : compactlySupportedMod ω⁻¹)
    (μ : HaarMeasureWithValues A (G ⧸ Z)) : μ.integratedActionMod ρ hρ f ∈ ρ.leftSmoothEnd :=
  mem_leftSmoothEnd_iff.2 ⟨⟨(compactlySupportedModRep ω⁻¹).stabilizer f,
    IsSmooth.isOpen_stabilizer f⟩,
      integratedActionMod_mem_invariants μ ρ hρ fun k ↦ mem_stabilizer.1 k.property⟩

section HasFiniteProjectiveInvariants

variable [ρ.HasFiniteProjectiveInvariants] [σ.HasFiniteProjectiveInvariants]
  [τ.HasFiniteProjectiveInvariants] (hG : HasCofinalUnitProOrder A G)

/-- **The trace distribution with fixed central character**: for a smooth representation `ρ` with
finite projective invariants on which `Z` acts through `ω`, the `A`-bilinear form sending a test
function `f` with central character `ω⁻¹` and a Haar measure `μ` on `G ⧸ Z` to the trace of
`ρ(f) v = ∫_{G ⧸ Z} f(g) ρ(g) v dμ(g Z)`. -/
def traceDistributionMod :
    compactlySupportedMod ω⁻¹ →ₗ[A] HaarMeasureWithValues A (G ⧸ Z) →ₗ[A] A :=
  LinearMap.mk₂ A
    (fun f μ ↦ ρ.smoothTrace hG ⟨_, ρ.integratedActionMod_mem_leftSmoothEnd hρ f μ⟩)
    (fun _ _ _ ↦ by rw [← map_add]; congr 1; ext; simp)
    (fun _ _ _ ↦ by rw [← map_smul]; congr 1; ext; simp)
    (fun _ _ _ ↦ by rw [← map_add]; congr 1; ext; simp)
    (fun _ _ _ ↦ by rw [← map_smul]; congr 1; ext; simp)

/-- The trace distribution at `f` and `μ` is the trace of the operator `ρ(f)`. -/
theorem traceDistributionMod_apply (f : compactlySupportedMod ω⁻¹)
    (μ : HaarMeasureWithValues A (G ⧸ Z)) :
    ρ.traceDistributionMod hρ hG f μ = ρ.smoothTrace hG
      ⟨μ.integratedActionMod ρ hρ f, ρ.integratedActionMod_mem_leftSmoothEnd hρ f μ⟩ :=
  (rfl)

/-- **The trace is computed at any level.** If `K` is an open subgroup whose invariants are finitely
generated projective and `f` is invariant under left translation by `K`, then the trace distribution
at `f` and `μ` is the trace of `ρ(f)` on `V^K`. -/
theorem traceDistributionMod_eq_projectiveTrace (K : OpenSubgroup G)
    [Module.Finite A (invariants (ρ.comp (K : Subgroup G).subtype))]
    [Module.Projective A (invariants (ρ.comp (K : Subgroup G).subtype))]
    {f : compactlySupportedMod ω⁻¹}
    (hf : f ∈ invariants ((compactlySupportedModRep ω⁻¹).comp (K : Subgroup G).subtype))
    (μ : HaarMeasureWithValues A (G ⧸ Z)) :
    ρ.traceDistributionMod hρ hG f μ =
      LinearMap.projectiveTrace A (invariants (ρ.comp (K : Subgroup G).subtype))
        ((μ.integratedActionMod ρ hρ f).restrict fun v _ ↦
          integratedActionMod_mem_invariants μ ρ hρ hf v) := by
  rw [traceDistributionMod_apply,
    ρ.smoothTrace_eq_projectiveTrace hG K _ (integratedActionMod_mem_invariants μ ρ hρ hf)]

variable {ρ}

/-- **The trace distribution with fixed central character is additive** along short exact sequences
`0 → W → V → U → 0` of smooth representations with finite projective invariants on which `Z` acts
through `ω`. -/
theorem traceDistributionMod_eq_add_of_exact (f : σ.IntertwiningMap ρ) (g : ρ.IntertwiningMap τ)
    (hf : Injective f) (hg : Surjective g) (hfg : Exact f g) :
    ρ.traceDistributionMod hρ hG = σ.traceDistributionMod hσ hG + τ.traceDistributionMod hτ hG := by
  ext φ μ
  simpa only [LinearMap.add_apply, traceDistributionMod_apply] using
    smoothTrace_eq_add_of_exact hG f g hf hg hfg (map_integratedActionMod μ σ hσ hρ f φ)
      (map_integratedActionMod μ ρ hρ hτ g φ)

/-- Equivalent representations have the same trace distribution. -/
theorem traceDistributionMod_congr (e : ρ.Equiv τ) :
    ρ.traceDistributionMod hρ hG = τ.traceDistributionMod hτ hG := by
  ext φ μ
  simpa only [traceDistributionMod_apply] using
    smoothTrace_congr hG e (map_integratedActionMod μ ρ hρ hτ e.toIntertwiningMap φ)

variable (ρ)

/-- **The trace on a twist.** If `Z` acts on `ρ` through `ω`, and `ω' = ω ψ|_Z` for a smooth
character `ψ` of `G`, then the trace of a test function `f` with central character `ω'⁻¹` on the
twist of `ρ` by `ψ` is the trace of `f ψ` on `ρ`. -/
theorem traceDistributionMod_charTwist {ψ : G →* Aˣ} (hψ : IsSmoothCharacter ψ)
    {ω' : Z →* Aˣ} (h : ∀ z : Z, ω' z = ω z * ψ z) (f : compactlySupportedMod ω'⁻¹)
    (μ : HaarMeasureWithValues A (G ⧸ Z)) :
    haveI := hψ.isSmooth_charTwist ρ
    haveI := HasFiniteProjectiveInvariants.charTwist (ρ := ρ) hψ
    (charTwist ψ ρ).traceDistributionMod (charTwist_apply_eq_smul hρ h) hG f μ =
      ρ.traceDistributionMod hρ hG
        (compactlySupportedMod.mulCharacter hψ (χ' := ω⁻¹) (fun z ↦ by simp [h]) f) μ := by
  have := hψ.isSmooth_charTwist ρ
  have := HasFiniteProjectiveInvariants.charTwist (ρ := ρ) hψ
  simp only [traceDistributionMod_apply, integratedActionMod_charTwist μ ρ hρ hψ h f]
  exact ρ.smoothTrace_charTwist hG hψ ⟨_, ρ.integratedActionMod_mem_leftSmoothEnd hρ _ μ⟩

end HasFiniteProjectiveInvariants

section FiniteProjective

variable (hG : HasCofinalUnitProOrder A G)

/-- On a finitely generated projective module, the trace distribution is the trace of `ρ(f)` on the
whole module. -/
theorem traceDistributionMod_eq_projectiveTrace_integratedActionMod [Module.Finite A V]
    [Module.Projective A V]
    (f : compactlySupportedMod ω⁻¹) (μ : HaarMeasureWithValues A (G ⧸ Z)) :
    ρ.traceDistributionMod hρ hG f μ =
      LinearMap.projectiveTrace A V (μ.integratedActionMod ρ hρ f) := by
  rw [traceDistributionMod_apply, smoothTrace_eq_projectiveTrace_coe]

/-- **The trace on a character.** The trace of `f` on the one-dimensional representation given by a
smooth character `η` of `G` is `∫_{G ⧸ Z} f η dμ`. -/
theorem traceDistributionMod_ofLinearCharacter {η : G →* Aˣ} (hη : IsSmoothCharacter η)
    (h : ∀ z : Z, η z = ω z) (f : compactlySupportedMod ω⁻¹)
    (μ : HaarMeasureWithValues A (G ⧸ Z)) :
    haveI := isSmooth_ofLinearCharacter_iff.2 hη
    (ofLinearCharacter η).traceDistributionMod (fun z a ↦ by simp [h, Units.smul_def]) hG f μ =
      μ.integral (compactlySupportedMod.toQuotient
        (compactlySupportedMod.mulCharacter hη (χ' := 1) (fun z ↦ by simp [h]) f)) := by
  have := isSmooth_ofLinearCharacter_iff.2 hη
  rw [traceDistributionMod_eq_projectiveTrace_integratedActionMod,
    integratedActionMod_ofLinearCharacter μ hη h, LinearMap.projectiveTrace_self_apply]
  simp

end FiniteProjective

end Representation
