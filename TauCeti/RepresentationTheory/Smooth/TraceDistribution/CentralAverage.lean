/-
Copyright (c) 2027 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RepresentationTheory.Smooth.CompactSupport.CentralAverage
public import TauCeti.RepresentationTheory.Smooth.TraceDistribution.CentralCharacter
public import TauCeti.RepresentationTheory.Smooth.TraceDistribution.LinearIndependent

/-!
# Traces with a fixed central character and averages over the centre

Let `Z` be a closed normal subgroup of a locally profinite group `G`, for instance a closed subgroup
of the centre, and let `ρ` be a smooth representation of `G` on which `Z` acts through a character
`ω`. A test function `f` with compact support acts on `ρ` by an integral over `G`. Its average

`f^ω(g) = ∫_Z ω(z) f(g z) dν(z)`

has central character `ω⁻¹` and compact support modulo `Z`, and acts on `ρ` by an integral over
`G ⧸ Z`. The two operators agree if the Haar measures on `Z`, `G ⧸ Z` and `G` satisfy Weil's
formula. So `ρ(f^ω)` and `ρ(f)` have the same trace.

Since the average `f ↦ f^ω` is surjective, this reduces every statement about the traces of test
functions with a fixed central character to functions with compact support. This file draws the
consequences for characters: the trace distributions of irreducible representations with central
character `ω`, restricted to test functions with central character `ω⁻¹`, are linearly independent
and determine the representations. These are the statements needed to separate representations in a
comparison of trace formulas with a fixed central character.

## Main results

* `TauCeti.HaarMeasureWithValues.integratedActionMod_averageMod`: `ρ(f^ω) = ρ(f)`.
* `Representation.traceDistributionMod_averageMod`: `tr ρ(f^ω) = tr ρ(f)`.
* `TauCeti.linearIndependent_traceDistributionMod_flip`: **linear independence of characters** with
  a fixed central character.
* `TauCeti.nonempty_equiv_of_traceDistributionMod_eq`: an irreducible representation is determined
  by the traces of the test functions with the inverse central character.

## References

* H. Jacquet and R. P. Langlands, *Automorphic Forms on GL(2)*, Lecture Notes in Mathematics 114,
  Springer, 1970, Lemma 7.1 and §16.
* C. J. Bushnell and G. Henniart, *The Local Langlands Conjecture for GL(2)*, Grundlehren der
  mathematischen Wissenschaften 335, Springer, 2006, §3.4 and §4.2.
-/

public section

noncomputable section

open Function LocallyConstant Representation TauCeti TauCeti.HaarMeasureWithValues

/-! ### The operator of an average -/

section Operator

variable {A G V : Type*} [CommSemiring A] [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [T2Space G] [AddCommMonoid V] [Module A V] {Z : Subgroup G} [Z.Normal] [IsClosed (Z : Set G)]
  {ω : Z →* Aˣ}

/-- **The average of `f` acts as `f`.** Let `Z` act on `ρ` through `ω`. The average of `f` against
`ω⁻¹` acts on `ρ`, by integration over `G ⧸ Z`, as `f` does by integration over `G`, if the Haar
measure on `G` is the one attached to those on `Z` and `G ⧸ Z`. -/
theorem TauCeti.HaarMeasureWithValues.integratedActionMod_averageMod
    (ν : HaarMeasureWithValues A Z) (μ : HaarMeasureWithValues A (G ⧸ Z))
    (ρ : Representation A G V) [ρ.IsSmooth] (hρ : ∀ (z : Z) v, ρ z v = ω z • v)
    (hω : IsSmoothCharacter ω) (f : compactlySupported A G A) :
    μ.integratedActionMod ρ hρ (averageMod hω.inv ν f) =
      (extension ν μ).integratedAction ρ f := by
  ext v
  rw [integratedActionMod_apply, integratedAction_apply, integral_extension]
  congr 1
  ext q
  induction q using QuotientGroup.induction_on with | H g =>
  rw [orbitIntegrandMod_apply_mk, averageMod_apply, cosetIntegral_apply_mk,
    ← LinearMap.toSpanSingleton_apply A V (ρ g v), ← CompactOpensAddContent.integral_comp_comm]
  congr 1
  ext z
  simp [hρ, Units.smul_def, mul_smul]

end Operator

/-! ### Traces -/

namespace Representation

variable {A G V : Type*} [CommRing A] [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [T2Space G] [AddCommGroup V] [Module A V] {Z : Subgroup G} [Z.Normal] [IsClosed (Z : Set G)]
  {ω : Z →* Aˣ} (ρ : Representation A G V) [ρ.IsSmooth] [ρ.HasFiniteProjectiveInvariants]
  (hρ : ∀ (z : Z) v, ρ z v = ω z • v) (hG : HasCofinalUnitProOrder A G)

/-- **The trace of an average.** If `Z` acts on `ρ` through `ω`, then the trace of the average of
`f` against `ω⁻¹` is the trace of `f`. -/
theorem traceDistributionMod_averageMod (hω : IsSmoothCharacter ω) (f : compactlySupported A G A)
    (ν : HaarMeasureWithValues A Z) (μ : HaarMeasureWithValues A (G ⧸ Z)) :
    ρ.traceDistributionMod hρ hG (averageMod hω.inv ν f) μ =
      ρ.traceDistribution hG f (extension ν μ) := by
  rw [traceDistributionMod_apply, traceDistribution_apply]
  exact congrArg _ (Subtype.ext (integratedActionMod_averageMod ν μ ρ hρ hω f))

end Representation

/-! ### Independence of characters -/

namespace TauCeti

section Extension

variable {k G : Type*} [Field k] [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [T2Space G]
  {Z : Subgroup G} [Z.Normal] [IsClosed (Z : Set G)] (hG : HasCofinalUnitProOrder k G)

include hG in
/-- There is a Haar measure on `Z` for which the measure of the extension is nonzero for every
nonzero Haar measure on `G ⧸ Z`. -/
private theorem exists_forall_extension_ne_zero :
    ∃ ν : HaarMeasureWithValues k Z, ∀ μ : HaarMeasureWithValues k (G ⧸ Z), μ ≠ 0 →
      extension ν μ ≠ 0 := by
  have := hG.nonarchimedeanGroup
  have hZ : IsClosed (Z : Set G) := inferInstance
  obtain ⟨K, hK, hKu, -⟩ := (hG.comap (f := Z.subtype)
    hZ.isClosedEmbedding_subtypeVal).exists_openSubgroup_subset Filter.univ_mem
  refine ⟨normalized k K hK hKu, fun μ hμ h ↦ hμ (extension_injective (U₀ := K) (hU₀ := hK) ?_
    (h.trans (map_zero _).symm))⟩
  simp

end Extension

section LinearIndependent

variable {k G : Type*} [Field k] [IsAlgClosed k] [Group G] [TopologicalSpace G]
  [IsTopologicalGroup G] [T2Space G] {Z : Subgroup G} [Z.Normal] [IsClosed (Z : Set G)]
  (hG : HasCofinalUnitProOrder k G) {ω : Z →* kˣ} {ι : Type*} {V : ι → Type*}
  [∀ i, AddCommGroup (V i)] [∀ i, Module k (V i)] {ρ : ∀ i, Representation k G (V i)}
  [∀ i, (ρ i).IsSmooth] [∀ i, (ρ i).IsIrreducible] [∀ i, (ρ i).HasFiniteProjectiveInvariants]

/-- **Linear independence of characters with a fixed central character.** Let `ρ_i` be pairwise
non-isomorphic irreducible smooth representations over an algebraically closed field, whose
invariants under compact open subgroups of invertible pro-order are finite-dimensional, and on which
`Z` acts through the same character `ω`. Their trace distributions, as linear forms on the test
functions with central character `ω⁻¹`, are linearly independent for every nonzero Haar measure on
`G ⧸ Z`. -/
theorem linearIndependent_traceDistributionMod_flip (hω : ∀ i (z : Z) v, ρ i z v = ω z • v)
    (hρ : Pairwise fun i j ↦ IsEmpty ((ρ i).Equiv (ρ j))) {μ : HaarMeasureWithValues k (G ⧸ Z)}
    (hμ : μ ≠ 0) :
    LinearIndependent k fun i ↦ ((ρ i).traceDistributionMod (hω i) hG).flip μ := by
  cases isEmpty_or_nonempty ι with
  | inl _ => exact linearIndependent_empty_type
  | inr h =>
    obtain ⟨i⟩ := h
    have := IsIrreducible.nontrivial (ρ := ρ i) inferInstance
    have hωs : IsSmoothCharacter ω :=
      isSmoothCharacter_of_forall_apply_eq_smul (ρ := (ρ i).comp Z.subtype) (hω i)
    obtain ⟨ν, hν⟩ := exists_forall_extension_ne_zero (Z := Z) hG
    refine LinearIndependent.of_comp (LinearMap.lcomp k k (averageMod hωs.inv ν)) ?_
    convert linearIndependent_traceDistribution_flip hG hρ (hν μ hμ) using 2 with j
    ext f
    exact (ρ j).traceDistributionMod_averageMod (hω j) hG hωs f ν μ

end LinearIndependent

section Determine

variable {k G V W : Type*} [Field k] [CharZero k] [Group G] [TopologicalSpace G]
  [IsTopologicalGroup G] [T2Space G] {Z : Subgroup G} [Z.Normal] [IsClosed (Z : Set G)]
  {ω : Z →* kˣ} [AddCommGroup V] [Module k V] [AddCommGroup W] [Module k W]
  {ρ : Representation k G V} {σ : Representation k G W} [ρ.IsSmooth] [σ.IsSmooth]
  [ρ.IsIrreducible] [σ.IsIrreducible] [ρ.HasFiniteProjectiveInvariants]
  [σ.HasFiniteProjectiveInvariants]

/-- **An irreducible representation is determined by its traces on test functions with the inverse
central character.** Over a field of characteristic zero, let `ρ` and `σ` be irreducible smooth
representations, whose invariants under compact open subgroups of invertible pro-order are
finite-dimensional, and on which `Z` acts through the same character `ω`. If their trace
distributions agree on all test functions with central character `ω⁻¹`, for one nonzero Haar measure
on `G ⧸ Z`, they are equivalent. -/
theorem nonempty_equiv_of_traceDistributionMod_eq (hG : HasCofinalUnitProOrder k G)
    (hρ : ∀ (z : Z) v, ρ z v = ω z • v) (hσ : ∀ (z : Z) v, σ z v = ω z • v)
    {μ : HaarMeasureWithValues k (G ⧸ Z)} (hμ : μ ≠ 0)
    (h : ∀ f, ρ.traceDistributionMod hρ hG f μ = σ.traceDistributionMod hσ hG f μ) :
    Nonempty (ρ.Equiv σ) := by
  have := IsIrreducible.nontrivial (ρ := ρ) inferInstance
  have hω : IsSmoothCharacter ω :=
    isSmoothCharacter_of_forall_apply_eq_smul (ρ := ρ.comp Z.subtype) hρ
  obtain ⟨ν, hν⟩ := exists_forall_extension_ne_zero (Z := Z) hG
  refine nonempty_equiv_of_traceDistribution_eq hG (hν μ hμ) fun f ↦ ?_
  rw [← ρ.traceDistributionMod_averageMod hρ hG hω, h, σ.traceDistributionMod_averageMod hσ hG hω]

end Determine

end TauCeti
