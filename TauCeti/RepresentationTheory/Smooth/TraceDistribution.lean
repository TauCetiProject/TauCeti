/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.RepresentationTheory.Character
public import TauCeti.LinearAlgebra.Trace.Projective
public import TauCeti.RepresentationTheory.Smooth.Admissible
public import TauCeti.RepresentationTheory.Smooth.Character
public import TauCeti.RepresentationTheory.Smooth.Hecke.Action
public import TauCeti.RepresentationTheory.Stabilizer
public import TauCeti.Topology.Algebra.Group.Profinite.UnitProOrder
import TauCeti.LinearAlgebra.Trace.Basic
import TauCeti.MeasureTheory.Integral.Bochner.LocallyConstant
import TauCeti.RepresentationTheory.Smooth.Averaging
import TauCeti.Topology.Algebra.Group.Subgroup

/-!
# The trace distribution of a smooth representation with finite projective invariants

Let `G` be a topological group in which the compact open subgroups of pro-order invertible in a
commutative ring `A` form a neighbourhood basis of `1` (`TauCeti.HasCofinalUnitProOrder A G`), for
instance a locally pro-`p` group when `p` is invertible in `A`. Let `ρ` be a smooth
representation of `G` on an `A`-module `V` whose invariants `V^K` under every compact open subgroup
`K` of invertible pro-order are finitely generated projective `A`-modules
(`Representation.HasFiniteProjectiveInvariants`). This is a degree `0` form of the admissibility
of Hansen–Kaletha–Weinstein, which asks the invariants of compact open pro-`p` subgroups to be
perfect complexes: over a quasi-Frobenius ring such as `ℤ/ℓⁿ`, a module is perfect exactly when it
is finitely generated projective.

For a test function `f ∈ C_c^∞(G, A)` and an `A`-valued Haar measure `μ`, the operator
`I_{f,μ} v = ∫ f(g) ρ(g) v dμ(g)` (`TauCeti.HaarMeasureWithValues.integratedAction`) maps `V` into
`V^K` as soon as `f` is invariant under left translation by `K`. Its trace on the finite projective
module `V^K` (`LinearMap.projectiveTrace`) does not depend on `K`
(`Representation.projectiveTrace_integratedActionInvariants_of_le`): for `K' ≤ K` the operator on
`V^{K'}` factors through `V^K ⊆ V^{K'}`, and the trace is cyclic. The **trace distribution** of
`ρ` is the resulting `A`-bilinear form

`tr.dist(ρ)(f, μ) = tr(I_{f,μ} | V^K)`

(`Representation.traceDistribution`). It is invariant under the action of `G` by conjugation on
test functions, `(g • f)(x) = f(g⁻¹ x g)`, and by right translation on Haar measures,
`(g • μ)(E) = μ(E g)` (`Representation.traceDistribution_conj`), because `I_{g • f, g • μ}` is
`ρ(g) ∘ I_{f,μ} ∘ ρ(g)⁻¹`. Since right translation acts on Haar measures through the character
`χ_G` (`TauCeti.HaarMeasureWithValues.rightTranslationCharacter`), conjugating the test function
alone multiplies the trace distribution by `χ_G(g)⁻¹`
(`Representation.traceDistribution_conj_left`). For the trivial representation on a finite
projective module `V`, the trace distribution is `∫ f dμ` times the rank function `tr(id_V)`
(`Representation.traceDistribution_trivial`), so for `V = A` it is the integral
(`Representation.traceDistribution_trivial_self`).

## Main definitions

* `Representation.HasFiniteProjectiveInvariants ρ`: the invariants of every compact open subgroup
  of invertible pro-order are finitely generated projective.
* `Representation.integratedActionInvariants ρ K`: the operators `I_{f,μ}` on `V^K`, bilinear in
  the test function `f`, invariant under left translation by `K`, and in `μ`.
* `Representation.traceDistribution ρ hG`: the trace distribution, an `A`-bilinear form on test
  functions and Haar measures.

## Main results

* `Representation.HasFiniteProjectiveInvariants.of_forall_exists_le`: finite projectivity of the
  invariants can be checked on arbitrarily small open subgroups.
* `Representation.HasFiniteProjectiveInvariants.of_isAdmissible`: over a field, admissible
  representations have finite projective invariants.
* `Representation.HasFiniteProjectiveInvariants.charTwist`: twists by smooth characters keep finite
  projective invariants.
* `Representation.projectiveTrace_integratedActionInvariants_of_le`: the trace of `I_{f,μ}` on
  `V^K` does not depend on `K`.
* `Representation.traceDistribution_eq_projectiveTrace`: the trace distribution is computed on
  the invariants of any open subgroup that leaves `f` invariant and has finite projective
  invariants. A compact open subgroup of invertible pro-order has them
  (`Representation.traceDistribution_eq_projectiveTrace_of_isCompact`).
* `Representation.traceDistribution_eq_projectiveTrace_integratedAction`: on a finite projective
  module the trace may be taken on the whole module.
* `Representation.projectiveTrace_integratedAction`: on a finite projective module the trace of the
  integrated action of `f` is the integral of `f` against the character. For a real or complex
  representation and a measure, this is
  `Representation.trace_integratedAction_ofMeasureRCLike`.
* `Representation.traceDistribution_conj`: invariance under conjugation of test functions and
  right translation of Haar measures.
* `Representation.traceDistribution_conj_left`: conjugating the test function multiplies the trace
  distribution by `χ_G(g)⁻¹`.
* `Representation.traceDistribution_trivial`, `Representation.traceDistribution_trivial_self`: the
  trace distribution of a trivial representation.

## References

* D. Hansen, T. Kaletha and J. Weinstein, *On the Kottwitz conjecture for local shtuka spaces*,
  Forum Math. Pi 10 (2022), §4.4, Proposition 4.4.1 and equation (4.4.1), pp. 34–35.
-/

public section

noncomputable section

open Function TopologicalSpace LocallyConstant TauCeti TauCeti.HaarMeasureWithValues

namespace Representation

variable {A G V : Type*} [CommRing A] [Group G] [TopologicalSpace G] [AddCommGroup V] [Module A V]
  (ρ : Representation A G V)

/-! ### Finite projective invariants -/

/-- A representation **has finite projective invariants** when the invariants `V^K` of every
compact open subgroup `K` of pro-order invertible in `A` form a finitely generated projective
`A`-module. For a smooth representation this is the hypothesis under which the trace distribution
is defined. -/
class HasFiniteProjectiveInvariants : Prop where
  finite_invariants (K : OpenSubgroup G) (hK : IsCompact (K : Set G))
    (hKA : HasUnitProOrder A K) : Module.Finite A (invariants (ρ.comp (K : Subgroup G).subtype))
  projective_invariants (K : OpenSubgroup G) (hK : IsCompact (K : Set G))
    (hKA : HasUnitProOrder A K) :
    Module.Projective A (invariants (ρ.comp (K : Subgroup G).subtype))

/-- The trivial representation on a finitely generated projective module has finite projective
invariants: the invariants of every subgroup are the whole module. -/
instance hasFiniteProjectiveInvariants_trivial [Module.Finite A V] [Module.Projective A V] :
    (trivial A G V).HasFiniteProjectiveInvariants :=
  ⟨fun K _ _ ↦ .equiv (invariantsTrivialEquiv (K : Subgroup G)).symm,
    fun K _ _ ↦ .of_equiv (invariantsTrivialEquiv (K : Subgroup G)).symm⟩

namespace HasFiniteProjectiveInvariants

variable {ρ} [SeparatelyContinuousMul G]

/-- **Finite projective invariants can be checked on small subgroups.** A representation has finite
projective invariants as soon as every compact open subgroup of invertible pro-order contains an
open subgroup with finitely generated projective invariants. -/
theorem of_forall_exists_le
    (h : ∀ K : OpenSubgroup G, IsCompact (K : Set G) → HasUnitProOrder A K →
      ∃ K' ≤ K, Module.Finite A (invariants (ρ.comp (K' : Subgroup G).subtype)) ∧
        Module.Projective A (invariants (ρ.comp (K' : Subgroup G).subtype))) :
    ρ.HasFiniteProjectiveInvariants := by
  suffices key : ∀ K : OpenSubgroup G, IsCompact (K : Set G) → HasUnitProOrder A K →
      Module.Finite A (invariants (ρ.comp (K : Subgroup G).subtype)) ∧
        Module.Projective A (invariants (ρ.comp (K : Subgroup G).subtype)) from
    ⟨fun K hK hKA ↦ (key K hK hKA).1, fun K hK hKA ↦ (key K hK hKA).2⟩
  intro K hK hKA
  obtain ⟨K', hK', _, _⟩ := h K hK hKA
  have : CompactSpace (K : Subgroup G) := isCompact_iff_compactSpace.1 hK
  -- The vectors fixed by `K'` are smooth, and averaging the smooth vectors over `K` gives a
  -- retraction of the inclusion `V^K ⊆ V^{K'}`.
  let σ := ρ.smoothVectors.toRepresentation.comp (K : Subgroup G).subtype
  let e := ρ.invariantsSmoothVectorsEquiv K.isOpen
  let r : invariants (ρ.comp (K' : Subgroup G).subtype) →ₗ[A]
      invariants (ρ.comp (K : Subgroup G).subtype) :=
    e.toLinearMap ∘ₗ (isProj_smoothAverage σ hKA).codRestrict ∘ₗ
      Submodule.inclusion (invariants_le_toSubmodule_smoothVectors K'.isOpen)
  have hr : r ∘ₗ Submodule.inclusion (invariants_comp_subtype_antitone hK') = LinearMap.id :=
    LinearMap.ext fun v ↦ by
      have hv : Submodule.inclusion (invariants_le_toSubmodule_smoothVectors K'.isOpen)
          (Submodule.inclusion (invariants_comp_subtype_antitone hK') v) = (e.symm v).val :=
        Subtype.ext (coe_coe_invariantsSmoothVectorsEquiv_symm_apply K.isOpen v).symm
      simp [r, hv]
  exact ⟨.of_surjective r (LinearMap.surjective_of_comp_eq_id _ _ hr), .of_split _ r hr⟩

/-- A smooth representation on a finitely generated projective module has finite projective
invariants: its kernel is open, and small subgroups fix every vector. -/
instance of_finite [ρ.IsSmooth] [Module.Finite A V]
    [Module.Projective A V] : ρ.HasFiniteProjectiveInvariants :=
  .of_forall_exists_le fun K _ _ ↦ by
    refine ⟨K ⊓ ⟨ρ.ker, IsSmooth.isOpen_ker⟩, inf_le_left, ?_⟩
    have h : invariants (ρ.comp ((K ⊓ ⟨ρ.ker, IsSmooth.isOpen_ker⟩ : OpenSubgroup G) :
        Subgroup G).subtype) = ⊤ :=
      eq_top_iff.2 fun v _ k ↦ congrArg (· v) (MonoidHom.mem_ker.1 k.property.2)
    rw [h]
    exact ⟨inferInstance, .of_equiv (LinearEquiv.ofTop _ rfl).symm⟩

/-- An admissible representation over a field has finite projective invariants. -/
instance of_isAdmissible {k V : Type*} [Field k] [AddCommGroup V] [Module k V]
    {ρ : Representation k G V} [IsAdmissible ρ] : ρ.HasFiniteProjectiveInvariants :=
  ⟨fun K hK _ ↦ IsAdmissible.finite_invariants K hK, fun _ _ _ ↦ inferInstance⟩

/-- The twist by a smooth character has finite projective invariants: it has the same invariants
under every subgroup of the kernel of the character. -/
theorem charTwist [ρ.HasFiniteProjectiveInvariants] {χ : G →* Aˣ} (hχ : IsSmoothCharacter χ) :
    (Representation.charTwist χ ρ).HasFiniteProjectiveInvariants := by
  refine .of_forall_exists_le fun K hK hKA ↦ ?_
  let K' : OpenSubgroup G := K ⊓ ⟨χ.ker, isSmoothCharacter_iff.1 hχ⟩
  have hK'χ : (K' : Subgroup G) ≤ χ.ker := fun _ h ↦ h.2
  have hK' : IsCompact (K' : Set G) := hK.inter_right (OpenSubgroup.isClosed _)
  have hKA' : HasUnitProOrder A K' := hKA.mono_openSubgroup hK inf_le_left
  refine ⟨K', inf_le_left, ?_⟩
  rw [charTwist_comp_subtype_of_le_ker χ ρ hK'χ]
  exact ⟨finite_invariants K' hK' hKA', projective_invariants K' hK' hKA'⟩

end HasFiniteProjectiveInvariants

/-! ### The integrated action on invariants -/

section Invariants

variable [ContinuousConstSMul G G] [T2Space G] [ρ.IsSmooth]

/-- The integrated action `I_{f,μ} v = ∫ f(g) ρ(g) v dμ(g)` of a test function `f` invariant under
left translation by a subgroup `K`, restricted to the `K`-invariants `V^K`, which it preserves;
it is bilinear in `f` and in the Haar measure `μ`. -/
def integratedActionInvariants (K : Subgroup G) :
    invariants ((compactlySupportedRep A G G A).comp K.subtype) →ₗ[A]
      HaarMeasureWithValues A G →ₗ[A] Module.End A (invariants (ρ.comp K.subtype)) :=
  LinearMap.mk₂ A
    (fun f μ ↦ (integratedAction μ ρ f).restrict fun v _ ↦
      integratedAction_mem_invariants μ ρ f.property v)
    (fun _ _ _ ↦ by ext; simp)
    (fun _ _ _ ↦ by ext; simp)
    (fun _ _ _ ↦ by ext; simp)
    (fun _ _ _ ↦ by ext; simp)

@[simp]
theorem coe_integratedActionInvariants_apply (K : Subgroup G)
    (f : invariants ((compactlySupportedRep A G G A).comp K.subtype))
    (μ : HaarMeasureWithValues A G) (v : invariants (ρ.comp K.subtype)) :
    (ρ.integratedActionInvariants K f μ v : V) = integratedAction μ ρ f v :=
  (rfl)

/-- **The trace of `I_{f,μ}` does not depend on the level.** For subgroups `K' ≤ K` with finitely
generated projective invariants and a test function `f` invariant under left translation by `K`,
the traces of `I_{f,μ}` on `V^{K'}` and on `V^K` agree. -/
theorem projectiveTrace_integratedActionInvariants_of_le {K K' : Subgroup G} (hK : K' ≤ K)
    [Module.Finite A (invariants (ρ.comp K.subtype))]
    [Module.Projective A (invariants (ρ.comp K.subtype))]
    [Module.Finite A (invariants (ρ.comp K'.subtype))]
    [Module.Projective A (invariants (ρ.comp K'.subtype))] {f : compactlySupported A G A}
    (hf : f ∈ invariants ((compactlySupportedRep A G G A).comp K.subtype))
    (μ : HaarMeasureWithValues A G) :
    LinearMap.projectiveTrace A _
        (ρ.integratedActionInvariants K' ⟨f, invariants_comp_subtype_antitone hK hf⟩ μ) =
      LinearMap.projectiveTrace A _ (ρ.integratedActionInvariants K ⟨f, hf⟩ μ) := by
  -- `I_{f,μ}` on `V^{K'}` is `ι ∘ S` and on `V^K` is `S ∘ ι`, for the inclusion
  -- `ι : V^K → V^{K'}` and the corestriction `S : V^{K'} → V^K`.
  let ι : invariants (ρ.comp K.subtype) →ₗ[A] invariants (ρ.comp K'.subtype) :=
    Submodule.inclusion (invariants_comp_subtype_antitone hK)
  let S : invariants (ρ.comp K'.subtype) →ₗ[A] invariants (ρ.comp K.subtype) :=
    (integratedAction μ ρ f).codRestrict _ (integratedAction_mem_invariants μ ρ hf) ∘ₗ
      Submodule.subtype _
  have h₁ : ρ.integratedActionInvariants K' ⟨f, invariants_comp_subtype_antitone hK hf⟩ μ =
      ι ∘ₗ S := by
    ext; simp [ι, S]
  have h₂ : ρ.integratedActionInvariants K ⟨f, hf⟩ μ = S ∘ₗ ι := by ext; simp [ι, S]
  rw [h₁, h₂, LinearMap.projectiveTrace_cyclic]

end Invariants

/-! ### The trace distribution -/

section TraceDistribution

variable [IsTopologicalGroup G] [T2Space G] [ρ.IsSmooth] [ρ.HasFiniteProjectiveInvariants]
  (hG : HasCofinalUnitProOrder A G)

omit [T2Space G] in
include hG in
/-- Every test function is invariant under left translation by some compact open subgroup of
invertible pro-order. -/
private theorem exists_level (f : compactlySupported A G A) :
    ∃ K : OpenSubgroup G, IsCompact (K : Set G) ∧ HasUnitProOrder A K ∧
      f ∈ invariants ((compactlySupportedRep A G G A).comp (K : Subgroup G).subtype) :=
  let ⟨K, hKc, hKu, _, hK⟩ := (compactlySupportedRep A G G A).exists_le_mem_invariants hG ⊤ f
  ⟨K, hKc, hKu, hK⟩

/-- A chosen compact open subgroup of invertible pro-order leaving `f` invariant. -/
private def level (f : compactlySupported A G A) : OpenSubgroup G :=
  (exists_level hG f).choose

omit [T2Space G] in
private theorem isCompact_level (f : compactlySupported A G A) :
    IsCompact (level hG f : Set G) :=
  (exists_level hG f).choose_spec.1

omit [T2Space G] in
private theorem hasUnitProOrder_level (f : compactlySupported A G A) :
    HasUnitProOrder A (level hG f) :=
  (exists_level hG f).choose_spec.2.1

omit [T2Space G] in
private theorem mem_invariants_level (f : compactlySupported A G A) :
    f ∈ invariants ((compactlySupportedRep A G G A).comp (level hG f : Subgroup G).subtype) :=
  (exists_level hG f).choose_spec.2.2

omit [T2Space G] [ρ.IsSmooth] in
private theorem finite_invariants_level (f : compactlySupported A G A) :
    Module.Finite A (invariants (ρ.comp (level hG f : Subgroup G).subtype)) :=
  HasFiniteProjectiveInvariants.finite_invariants _ (isCompact_level hG f)
    (hasUnitProOrder_level hG f)

omit [T2Space G] [ρ.IsSmooth] in
private theorem projective_invariants_level (f : compactlySupported A G A) :
    Module.Projective A (invariants (ρ.comp (level hG f : Subgroup G).subtype)) :=
  HasFiniteProjectiveInvariants.projective_invariants _ (isCompact_level hG f)
    (hasUnitProOrder_level hG f)

omit [T2Space G] [ρ.IsSmooth] in
private theorem finite_invariants_inf_level (f : compactlySupported A G A) (K : OpenSubgroup G) :
    Module.Finite A
      (invariants (ρ.comp ((level hG f ⊓ K : OpenSubgroup G) : Subgroup G).subtype)) :=
  HasFiniteProjectiveInvariants.finite_invariants _
    ((isCompact_level hG f).inter_right K.isClosed)
    ((hasUnitProOrder_level hG f).mono_openSubgroup (isCompact_level hG f) inf_le_left)

omit [T2Space G] [ρ.IsSmooth] in
private theorem projective_invariants_inf_level (f : compactlySupported A G A)
    (K : OpenSubgroup G) :
    Module.Projective A
      (invariants (ρ.comp ((level hG f ⊓ K : OpenSubgroup G) : Subgroup G).subtype)) :=
  HasFiniteProjectiveInvariants.projective_invariants _
    ((isCompact_level hG f).inter_right K.isClosed)
    ((hasUnitProOrder_level hG f).mono_openSubgroup (isCompact_level hG f) inf_le_left)

/-- The trace of `I_{f,μ}` on the invariants of the chosen level of `f`. -/
private def traceDistributionAux (f : compactlySupported A G A) (μ : HaarMeasureWithValues A G) :
    A :=
  haveI := finite_invariants_level ρ hG f
  haveI := projective_invariants_level ρ hG f
  LinearMap.projectiveTrace A _
    (ρ.integratedActionInvariants (level hG f) ⟨f, mem_invariants_level hG f⟩ μ)

private theorem traceDistributionAux_eq (K : OpenSubgroup G)
    [Module.Finite A (invariants (ρ.comp (K : Subgroup G).subtype))]
    [Module.Projective A (invariants (ρ.comp (K : Subgroup G).subtype))]
    {f : compactlySupported A G A}
    (hf : f ∈ invariants ((compactlySupportedRep A G G A).comp (K : Subgroup G).subtype))
    (μ : HaarMeasureWithValues A G) :
    ρ.traceDistributionAux hG f μ =
      LinearMap.projectiveTrace A _ (ρ.integratedActionInvariants K ⟨f, hf⟩ μ) := by
  -- Compare both levels with their intersection.
  have := finite_invariants_level ρ hG f
  have := projective_invariants_level ρ hG f
  have := finite_invariants_inf_level ρ hG f K
  have := projective_invariants_inf_level ρ hG f K
  rw [traceDistributionAux, ← projectiveTrace_integratedActionInvariants_of_le ρ
      (OpenSubgroup.toSubgroup_le.2 (inf_le_left : level hG f ⊓ K ≤ _)) (mem_invariants_level hG f),
    projectiveTrace_integratedActionInvariants_of_le ρ (OpenSubgroup.toSubgroup_le.2 inf_le_right)]

/-- **The trace distribution** of a smooth representation with finite projective invariants: the
`A`-bilinear form sending a test function `f` and a Haar measure `μ` to the trace of
`I_{f,μ} v = ∫ f(g) ρ(g) v dμ(g)` on the finite projective module `V^K`, for any compact open
subgroup `K` of invertible pro-order leaving `f` invariant under left translation
(`Representation.traceDistribution_eq_projectiveTrace`). -/
def traceDistribution : compactlySupported A G A →ₗ[A] HaarMeasureWithValues A G →ₗ[A] A := by
  refine LinearMap.mk₂ A (ρ.traceDistributionAux hG) (fun f₁ f₂ μ ↦ ?_) (fun c f μ ↦ ?_)
    (fun f μ ν ↦ ?_) (fun c f μ ↦ ?_)
  · let K := level hG f₁ ⊓ level hG f₂
    have := finite_invariants_inf_level ρ hG f₁ (level hG f₂)
    have := projective_invariants_inf_level ρ hG f₁ (level hG f₂)
    have h₁ : f₁ ∈ invariants ((compactlySupportedRep A G G A).comp (K : Subgroup G).subtype) :=
      fun k ↦ mem_invariants_level hG f₁ ⟨k, (inf_le_left : K ≤ _) k.property⟩
    have h₂ : f₂ ∈ invariants ((compactlySupportedRep A G G A).comp (K : Subgroup G).subtype) :=
      fun k ↦ mem_invariants_level hG f₂ ⟨k, (inf_le_right : K ≤ _) k.property⟩
    rw [traceDistributionAux_eq ρ hG K h₁, traceDistributionAux_eq ρ hG K h₂,
      traceDistributionAux_eq ρ hG K (add_mem h₁ h₂), ← AddMemClass.mk_add_mk _ _ _ h₁ h₂, map_add,
      LinearMap.add_apply, map_add]
  · have := finite_invariants_level ρ hG f
    have := projective_invariants_level ρ hG f
    have h := mem_invariants_level hG f
    rw [traceDistributionAux_eq ρ hG _ h, traceDistributionAux_eq ρ hG _ (Submodule.smul_mem _ c h),
      ← SetLike.mk_smul_mk _ c f h, map_smul, LinearMap.smul_apply, map_smul]
  · simp only [traceDistributionAux, map_add]
  · simp only [traceDistributionAux, map_smul, smul_eq_mul]

/-- **The trace distribution is computed at any level.** If `K` is an open subgroup whose
invariants are finitely generated projective and `f` is invariant under left translation by `K`,
then the trace distribution at `f` and `μ` is the trace of `I_{f,μ}` on `V^K`. -/
theorem traceDistribution_eq_projectiveTrace (K : OpenSubgroup G)
    [Module.Finite A (invariants (ρ.comp (K : Subgroup G).subtype))]
    [Module.Projective A (invariants (ρ.comp (K : Subgroup G).subtype))]
    {f : compactlySupported A G A}
    (hf : f ∈ invariants ((compactlySupportedRep A G G A).comp (K : Subgroup G).subtype))
    (μ : HaarMeasureWithValues A G) :
    ρ.traceDistribution hG f μ =
      LinearMap.projectiveTrace A _ (ρ.integratedActionInvariants K ⟨f, hf⟩ μ) :=
  traceDistributionAux_eq ρ hG K hf μ

/-- The trace distribution of `f` at a compact open level `K` of invertible pro-order: the
invariants `V^K` are finitely generated projective, and the trace distribution is the trace of
`I_{f,μ}` on them (`Representation.traceDistribution_eq_projectiveTrace`). -/
theorem traceDistribution_eq_projectiveTrace_of_isCompact {K : OpenSubgroup G}
    (hKc : IsCompact (K : Set G)) (hKu : HasUnitProOrder A K) {f : compactlySupported A G A}
    (hf : f ∈ invariants ((compactlySupportedRep A G G A).comp (K : Subgroup G).subtype))
    (μ : HaarMeasureWithValues A G) :
    ∃ (_ : Module.Finite A (invariants (ρ.comp (K : Subgroup G).subtype)))
      (_ : Module.Projective A (invariants (ρ.comp (K : Subgroup G).subtype))),
      ρ.traceDistribution hG f μ =
        LinearMap.projectiveTrace A _ (ρ.integratedActionInvariants K ⟨f, hf⟩ μ) :=
  have := HasFiniteProjectiveInvariants.finite_invariants (ρ := ρ) K hKc hKu
  have := HasFiniteProjectiveInvariants.projective_invariants (ρ := ρ) K hKc hKu
  ⟨‹_›, ‹_›, ρ.traceDistribution_eq_projectiveTrace hG K hf μ⟩

/-- **Conjugation invariance of the trace distribution.** For the conjugate test function
`(g • f)(x) = f(g⁻¹ x g)` and the right translate `(g • μ)(E) = μ(E g)`,
`tr.dist(ρ)(g • f, g • μ) = tr.dist(ρ)(f, μ)`. -/
theorem traceDistribution_conj (g : G) (f : compactlySupported A G A)
    (μ : HaarMeasureWithValues A G) :
    ρ.traceDistribution hG (compactlySupportedRep A (ConjAct G) G A (ConjAct.toConjAct g) f)
      (rightTranslation A A G g μ) = ρ.traceDistribution hG f μ := by
  set K := level hG f
  have := finite_invariants_level ρ hG f
  have := projective_invariants_level ρ hG f
  -- The conjugate `g K g⁻¹`, as an open subgroup.
  let K' : OpenSubgroup G :=
    ⟨(K : Subgroup G).map (MulAut.conj g), (Subgroup.isOpen_map_conj_iff g).2 K.isOpen⟩
  let e : invariants (ρ.comp (K : Subgroup G).subtype) ≃ₗ[A]
      invariants (ρ.comp (K' : Subgroup G).subtype) :=
    ρ.invariantsConjLinearEquiv (K : Subgroup G) g
  have : Module.Finite A (invariants (ρ.comp (K' : Subgroup G).subtype)) := Module.Finite.equiv e
  have : Module.Projective A (invariants (ρ.comp (K' : Subgroup G).subtype)) :=
    Module.Projective.of_equiv e
  have hf : f ∈ invariants ((compactlySupportedRep A G G A).comp (K : Subgroup G).subtype) :=
    mem_invariants_level hG f
  -- The conjugate of `f` is invariant under left translation by `g K g⁻¹`.
  have hf' : compactlySupportedRep A (ConjAct G) G A (ConjAct.toConjAct g) f ∈
      invariants ((compactlySupportedRep A G G A).comp (K' : Subgroup G).subtype) := by
    rintro ⟨_, k, hk, rfl⟩
    ext x
    have := congrArg (fun φ : compactlySupported A G A ↦ (φ : LocallyConstant G A) (g⁻¹ * x * g))
      (hf ⟨k, hk⟩)
    simpa [compactlySupportedRep_apply_coe, ConjAct.smul_def, mul_assoc] using this
  rw [traceDistribution_eq_projectiveTrace ρ hG K hf,
    traceDistribution_eq_projectiveTrace ρ hG K' hf', ← LinearMap.projectiveTrace_conj _ e]
  congr 1
  ext v
  rw [LinearEquiv.conj_apply_apply]
  simp [e, K', integratedAction_rightTranslation_conjAct]

/-- **Conjugating the test function alone.** If `U₀` is a compact open subgroup of invertible
pro-order, then `tr.dist(ρ)(g • f, μ) = χ_G(g)⁻¹ tr.dist(ρ)(f, μ)` for the conjugate test function
`(g • f)(x) = f(g⁻¹ x g)` and the character `χ_G` of right translation on Haar measures. -/
theorem traceDistribution_conj_left {U₀ : OpenSubgroup G} (hU₀ : IsCompact (U₀ : Set G))
    (h₀ : HasUnitProOrder A U₀) (g : G) (f : compactlySupported A G A)
    (μ : HaarMeasureWithValues A G) :
    ρ.traceDistribution hG (compactlySupportedRep A (ConjAct G) G A (ConjAct.toConjAct g) f) μ =
      ((rightTranslationCharacter A hU₀ h₀ g)⁻¹ : Aˣ) * ρ.traceDistribution hG f μ := by
  rw [← traceDistribution_conj ρ hG g f μ, rightTranslation_apply_eq_smul hU₀ h₀, map_smul,
    smul_eq_mul, ← mul_assoc, Units.inv_mul, one_mul]

end TraceDistribution

section FiniteProjective

variable [IsTopologicalGroup G] [T2Space G] [Module.Finite A V] [Module.Projective A V]
  (hG : HasCofinalUnitProOrder A G)

/-- On a finitely generated projective module the trace distribution is the trace of the integrated
action on the whole module. -/
theorem traceDistribution_eq_projectiveTrace_integratedAction [ρ.IsSmooth]
    (f : compactlySupported A G A) (μ : HaarMeasureWithValues A G) :
    ρ.traceDistribution hG f μ = LinearMap.projectiveTrace A V (μ.integratedAction ρ f) := by
  obtain ⟨K, hKc, hKu, hK, hf⟩ := (compactlySupportedRep A G G A).exists_le_mem_invariants hG
    ⟨ρ.ker, IsSmooth.isOpen_ker⟩ f
  obtain ⟨_, _, htr⟩ := ρ.traceDistribution_eq_projectiveTrace_of_isCompact hG hKc hKu hf μ
  let e : invariants (ρ.comp (K : Subgroup G).subtype) ≃ₗ[A] V :=
    LinearEquiv.ofTop _ (eq_top_iff.2 fun v _ k ↦
      congrArg (· v) (MonoidHom.mem_ker.1 (hK k.property)))
  rw [htr, ← LinearMap.projectiveTrace_conj _ e]
  refine congrArg (LinearMap.projectiveTrace A V) (LinearMap.ext fun v ↦ ?_)
  simp [e, LinearEquiv.conj_apply]

omit [T2Space G] in
/-- **The trace of the integrated action is the integral against the character.** On a finitely
generated projective module, `tr (∫ f(g) ρ(g) dμ(g))` is `∫ f(g) tr ρ(g) dμ(g)`. -/
theorem projectiveTrace_integratedAction [ρ.IsSmooth] (f : compactlySupported A G A)
    (μ : HaarMeasureWithValues A G) :
    LinearMap.projectiveTrace A V (μ.integratedAction ρ f) =
      μ.integral (compactlySupported.smulLocallyConstant f
        ⟨fun g ↦ LinearMap.projectiveTrace A V (ρ g), ρ.isLocallyConstant_of_isSmooth.comp _⟩) := by
  -- The integrated action is an integral of endomorphisms, with which the trace commutes.
  have h : μ.integratedAction ρ f =
      μ.integral (compactlySupported.smulLocallyConstant f ⟨ρ, ρ.isLocallyConstant_of_isSmooth⟩) :=
    LinearMap.ext fun v ↦ by
      rw [integratedAction_apply]
      refine .trans ?_ (CompactOpensAddContent.integral_comp_comm _ (LinearMap.applyₗ v) _)
      congr 1
      ext g
      simp
  rw [h, ← CompactOpensAddContent.integral_comp_comm]
  congr 1
  ext g
  simp

/-- **The trace distribution of a trivial representation.** On a finitely generated projective
module `V` with trivial action, `tr.dist(f, μ) = (∫ f dμ) · tr(id_V)`. -/
theorem traceDistribution_trivial (f : compactlySupported A G A) (μ : HaarMeasureWithValues A G) :
    (trivial A G V).traceDistribution hG f μ =
      μ.integral f * LinearMap.projectiveTrace A V LinearMap.id := by
  have h : μ.integratedAction (trivial A G V) f = μ.integral f • LinearMap.id := by ext; simp
  rw [traceDistribution_eq_projectiveTrace_integratedAction, h, map_smul, smul_eq_mul]

/-- The trace distribution of the trivial representation on `A` is the integral,
`tr.dist(f, μ) = ∫ f dμ`. -/
theorem traceDistribution_trivial_self (f : compactlySupported A G A)
    (μ : HaarMeasureWithValues A G) : (trivial A G A).traceDistribution hG f μ = μ.integral f := by
  rw [traceDistribution_trivial, LinearMap.projectiveTrace_self_apply, LinearMap.id_apply, mul_one]

end FiniteProjective

open MeasureTheory in
/-- **The trace of the integrated action is the integral against the character.** On a smooth real
or complex representation, for a left invariant measure `m` which is finite on compact sets,
`tr (∫ f(g) ρ(g) dm(g))` is `∫ f(g) tr ρ(g) dm(g)`. In infinite dimension `LinearMap.trace` is zero,
and so are both sides. -/
theorem trace_integratedAction_ofMeasureRCLike {𝕜 G V : Type*} [RCLike 𝕜] [Group G]
    [TopologicalSpace G] [IsTopologicalGroup G] [T2Space G] [MeasurableSpace G] [BorelSpace G]
    [AddCommGroup V] [Module 𝕜 V] (m : Measure G) [m.IsMulLeftInvariant]
    [IsFiniteMeasureOnCompacts m] (ρ : Representation 𝕜 G V) [ρ.IsSmooth]
    (f : compactlySupported 𝕜 G 𝕜) :
    LinearMap.trace 𝕜 V ((ofMeasureRCLike 𝕜 m).integratedAction ρ f) =
      ∫ g, (f : LocallyConstant G 𝕜) g * ρ.character g ∂m := by
  by_cases hV : Module.Finite 𝕜 V
  swap
  · simp [character, TauCeti.LinearMap.trace_eq_zero_of_not_finite hV]
  rw [← LinearMap.projectiveTrace_eq_trace, projectiveTrace_integratedAction,
    integral_ofMeasureRCLike]
  simp [character, LinearMap.projectiveTrace_eq_trace]

end Representation
