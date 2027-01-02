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
* `Representation.leftSmoothEnd ρ`: the operators on `V` with image in the invariants of some open
  subgroup, and `Representation.smoothTrace ρ hG`, their trace.
* `Representation.integratedActionInvariants ρ K`: the operators `I_{f,μ}` on `V^K`, bilinear in
  the test function `f`, invariant under left translation by `K`, and in `μ`.
* `Representation.traceDistribution ρ hG`: the trace distribution, an `A`-bilinear form on test
  functions and Haar measures.

## Main results

* `Representation.HasFiniteProjectiveInvariants.of_forall_exists_le`: finite projectivity of the
  invariants can be checked on arbitrarily small open subgroups.
* `Representation.HasFiniteProjectiveInvariants.isAdmissible`: over a `ℚ`-algebra, a smooth
  representation with finite projective invariants is admissible.
* `Representation.HasFiniteProjectiveInvariants.of_isAdmissible`: over a field, an admissible
  representation has finite projective invariants.
* `Representation.HasFiniteProjectiveInvariants.charTwist`: twists by smooth characters keep finite
  projective invariants.
* `Representation.smoothTrace_eq_projectiveTrace`, `Representation.smoothTrace_conj`: the trace of
  an operator with image in `V^K` is its trace on `V^K`, and it is invariant under conjugation by
  the operators of the representation. By `Representation.smoothTrace_charTwist` it does not change
  under a twist by a smooth character.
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

/-- A smooth representation with finite projective invariants over a `ℚ`-algebra is admissible:
every compact open subgroup has invertible pro-order. -/
instance isAdmissible [Algebra ℚ A] [ρ.IsSmooth] [ρ.HasFiniteProjectiveInvariants] :
    IsAdmissible ρ :=
  ⟨fun K hK ↦
    have : CompactSpace K := isCompact_iff_compactSpace.1 hK
    finite_invariants K hK (hasUnitProOrder_of_algebra ℚ)⟩

omit [SeparatelyContinuousMul G] in
/-- An admissible representation over a field has finite projective invariants, since every vector
space is projective. -/
instance of_isAdmissible {𝕜 : Type*} [Field 𝕜] [Module 𝕜 V] {ρ : Representation 𝕜 G V}
    [IsAdmissible ρ] : ρ.HasFiniteProjectiveInvariants :=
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

theorem integratedActionInvariants_apply (K : Subgroup G)
    (f : invariants ((compactlySupportedRep A G G A).comp K.subtype))
    (μ : HaarMeasureWithValues A G) :
    ρ.integratedActionInvariants K f μ = (integratedAction μ ρ f).restrict fun v _ ↦
      integratedAction_mem_invariants μ ρ f.property v :=
  (rfl)

@[simp]
theorem coe_integratedActionInvariants_apply (K : Subgroup G)
    (f : invariants ((compactlySupportedRep A G G A).comp K.subtype))
    (μ : HaarMeasureWithValues A G) (v : invariants (ρ.comp K.subtype)) :
    (ρ.integratedActionInvariants K f μ v : V) = integratedAction μ ρ f v :=
  (rfl)

end Invariants

/-! ### The trace of an operator into the invariants of an open subgroup -/

section LeftSmoothEnd

/-- The operators `T` on `V` that are fixed by an open subgroup for the action
`(g, T) ↦ ρ(g) ∘ T`, that is, the operators whose image lies in the invariants `V^K` of some open
subgroup `K` (`Representation.mem_leftSmoothEnd_iff`). -/
def leftSmoothEnd [SeparatelyContinuousMul G] : Submodule A (Module.End A V) :=
  ((trivial A G V).linHom ρ).smoothVectors.toSubmodule

variable {ρ}

theorem mem_leftSmoothEnd_iff [SeparatelyContinuousMul G] {T : Module.End A V} :
    T ∈ ρ.leftSmoothEnd ↔
      ∃ K : OpenSubgroup G, ∀ v, T v ∈ invariants (ρ.comp (K : Subgroup G).subtype) := by
  rw [leftSmoothEnd, Subrepresentation.mem_toSubmodule, mem_smoothVectors_iff_exists_openSubgroup]
  refine exists_congr fun K ↦ ⟨fun h v k ↦ ?_, fun h k hk ↦ ?_⟩
  · simpa using congr($(mem_stabilizer.1 (h k.property)) v)
  · exact mem_stabilizer.2 (LinearMap.ext fun v ↦ by simpa using h v ⟨k, hk⟩)

/-- Conjugation by the operators of the representation preserves `Representation.leftSmoothEnd`. -/
theorem conj_mem_leftSmoothEnd [SeparatelyContinuousMul G] {T : Module.End A V}
    (hT : T ∈ ρ.leftSmoothEnd) (g : G) : ρ g ∘ₗ T ∘ₗ ρ g⁻¹ ∈ ρ.leftSmoothEnd := by
  obtain ⟨K, hK⟩ := mem_leftSmoothEnd_iff.1 hT
  exact mem_leftSmoothEnd_iff.2 ⟨⟨(K : Subgroup G).map (MulAut.conj g),
    (Subgroup.isOpen_map_conj_iff g).2 K.isOpen⟩, conj_apply_mem_invariants_comp_subtype hK g⟩

variable (ρ) [SeparatelyContinuousMul G] (hG : HasCofinalUnitProOrder A G)

include hG in
/-- The image of an operator in `leftSmoothEnd` lies in the invariants of a compact open subgroup of
invertible pro-order, which can be taken inside a given open subgroup. -/
theorem exists_le_forall_apply_mem_invariants (U : OpenSubgroup G) {T : Module.End A V}
    (hT : T ∈ ρ.leftSmoothEnd) :
    ∃ K : OpenSubgroup G, IsCompact (K : Set G) ∧ HasUnitProOrder A K ∧ K ≤ U ∧
      ∀ v, T v ∈ invariants (ρ.comp (K : Subgroup G).subtype) := by
  obtain ⟨L, hL⟩ := mem_leftSmoothEnd_iff.1 hT
  obtain ⟨K, hKc, hKu, hK⟩ := hG.exists_le (U ⊓ L)
  exact ⟨K, hKc, hKu, hK.trans inf_le_left, fun v ↦
    invariants_comp_subtype_antitone (hK.trans inf_le_right) (hL v)⟩

variable [ρ.HasFiniteProjectiveInvariants]

/-- The trace of an operator in `leftSmoothEnd` at a chosen level. -/
private def smoothTraceAux (T : ρ.leftSmoothEnd) : A :=
  let h := (exists_le_forall_apply_mem_invariants ρ hG ⊤ T.property).choose_spec
  haveI := HasFiniteProjectiveInvariants.finite_invariants (ρ := ρ) _ h.1 h.2.1
  haveI := HasFiniteProjectiveInvariants.projective_invariants (ρ := ρ) _ h.1 h.2.1
  LinearMap.projectiveTrace A _ (T.val.restrict fun v _ ↦ h.2.2.2 v)

private theorem smoothTraceAux_eq (K : OpenSubgroup G)
    [Module.Finite A (invariants (ρ.comp (K : Subgroup G).subtype))]
    [Module.Projective A (invariants (ρ.comp (K : Subgroup G).subtype))] (T : ρ.leftSmoothEnd)
    (hT : ∀ v, T.val v ∈ invariants (ρ.comp (K : Subgroup G).subtype)) :
    ρ.smoothTraceAux hG T = LinearMap.projectiveTrace A _ (T.val.restrict fun v _ ↦ hT v) := by
  -- Compare both levels with their intersection.
  have h := (exists_le_forall_apply_mem_invariants ρ hG ⊤ T.property).choose_spec
  set L := (exists_le_forall_apply_mem_invariants ρ hG ⊤ T.property).choose
  have := HasFiniteProjectiveInvariants.finite_invariants (ρ := ρ) _ h.1 h.2.1
  have := HasFiniteProjectiveInvariants.projective_invariants (ρ := ρ) _ h.1 h.2.1
  have hc : IsCompact ((L ⊓ K : OpenSubgroup G) : Set G) := h.1.inter_right K.isClosed
  have hu : HasUnitProOrder A (L ⊓ K : OpenSubgroup G) := h.2.1.mono_openSubgroup h.1 inf_le_left
  have := HasFiniteProjectiveInvariants.finite_invariants (ρ := ρ) _ hc hu
  have := HasFiniteProjectiveInvariants.projective_invariants (ρ := ρ) _ hc hu
  exact (LinearMap.projectiveTrace_restrict_of_le
      (invariants_comp_subtype_antitone (inf_le_left : L ⊓ K ≤ L)) fun v _ ↦ h.2.2.2 v).symm.trans
    (LinearMap.projectiveTrace_restrict_of_le
      (invariants_comp_subtype_antitone (inf_le_right : L ⊓ K ≤ K)) fun v _ ↦ hT v)

/-- **The trace of an operator into the invariants of an open subgroup**, for a representation with
finite projective invariants: the linear form sending `T` to its trace on the finite projective
module `V^K`, for any compact open subgroup `K` of invertible pro-order with `T(V) ⊆ V^K`
(`Representation.smoothTrace_eq_projectiveTrace`). -/
def smoothTrace : ρ.leftSmoothEnd →ₗ[A] A where
  toFun := ρ.smoothTraceAux hG
  map_add' S T := by
    obtain ⟨U, -, -, -, hU⟩ := exists_le_forall_apply_mem_invariants ρ hG ⊤ S.property
    obtain ⟨K, hc, hu, hKU, hK⟩ := exists_le_forall_apply_mem_invariants ρ hG U T.property
    have := HasFiniteProjectiveInvariants.finite_invariants (ρ := ρ) K hc hu
    have := HasFiniteProjectiveInvariants.projective_invariants (ρ := ρ) K hc hu
    have hS (v) := invariants_comp_subtype_antitone hKU (hU v)
    rw [smoothTraceAux_eq ρ hG K S hS, smoothTraceAux_eq ρ hG K T hK,
      smoothTraceAux_eq ρ hG K (S + T) fun v ↦ add_mem (hS v) (hK v), ← map_add]
    exact congrArg _ (LinearMap.ext fun v ↦ Subtype.ext (by simp))
  map_smul' c T := by
    obtain ⟨K, hc, hu, -, hK⟩ := exists_le_forall_apply_mem_invariants ρ hG ⊤ T.property
    have := HasFiniteProjectiveInvariants.finite_invariants (ρ := ρ) K hc hu
    have := HasFiniteProjectiveInvariants.projective_invariants (ρ := ρ) K hc hu
    rw [smoothTraceAux_eq ρ hG K T hK,
      smoothTraceAux_eq ρ hG K (c • T) fun v ↦ Submodule.smul_mem _ c (hK v), ← map_smul]
    exact congrArg _ (LinearMap.ext fun v ↦ Subtype.ext (by simp))

/-- **The trace is computed at any level.** If `K` is an open subgroup whose invariants are
finitely generated projective and `T(V) ⊆ V^K`, then the trace of `T` is its trace on `V^K`. -/
theorem smoothTrace_eq_projectiveTrace (K : OpenSubgroup G)
    [Module.Finite A (invariants (ρ.comp (K : Subgroup G).subtype))]
    [Module.Projective A (invariants (ρ.comp (K : Subgroup G).subtype))] (T : ρ.leftSmoothEnd)
    (hT : ∀ v, T.val v ∈ invariants (ρ.comp (K : Subgroup G).subtype)) :
    ρ.smoothTrace hG T = LinearMap.projectiveTrace A _ (T.val.restrict fun v _ ↦ hT v) :=
  smoothTraceAux_eq ρ hG K T hT

/-- On a finitely generated projective module, the trace of an operator into the invariants of an
open subgroup is its trace on the whole module. -/
theorem smoothTrace_eq_projectiveTrace_coe [Module.Finite A V] [Module.Projective A V]
    (T : ρ.leftSmoothEnd) :
    ρ.smoothTrace hG T = LinearMap.projectiveTrace A V T := by
  obtain ⟨K, hc, hu, -, hT⟩ := exists_le_forall_apply_mem_invariants ρ hG ⊤ T.property
  have := HasFiniteProjectiveInvariants.finite_invariants (ρ := ρ) K hc hu
  have := HasFiniteProjectiveInvariants.projective_invariants (ρ := ρ) K hc hu
  rw [smoothTrace_eq_projectiveTrace ρ hG K T hT,
    LinearMap.projectiveTrace_restrict_eq_of_forall_mem]

end LeftSmoothEnd

/-- **The trace is invariant under conjugation** by the operators of the representation. -/
theorem smoothTrace_conj [SeparatelyContinuousMul G] [ρ.HasFiniteProjectiveInvariants]
    (hG : HasCofinalUnitProOrder A G) (g : G) (T : ρ.leftSmoothEnd) :
    ρ.smoothTrace hG ⟨ρ g ∘ₗ T.val ∘ₗ ρ g⁻¹, conj_mem_leftSmoothEnd T.property g⟩ =
      ρ.smoothTrace hG T := by
  obtain ⟨K, hc, hu, -, hT⟩ := exists_le_forall_apply_mem_invariants ρ hG ⊤ T.property
  have := HasFiniteProjectiveInvariants.finite_invariants (ρ := ρ) K hc hu
  have := HasFiniteProjectiveInvariants.projective_invariants (ρ := ρ) K hc hu
  -- The conjugate `g K g⁻¹`, as an open subgroup.
  let K' : OpenSubgroup G :=
    ⟨(K : Subgroup G).map (MulAut.conj g), (Subgroup.isOpen_map_conj_iff g).2 K.isOpen⟩
  let e : invariants (ρ.comp (K : Subgroup G).subtype) ≃ₗ[A]
      invariants (ρ.comp (K' : Subgroup G).subtype) :=
    ρ.invariantsConjLinearEquiv (K : Subgroup G) g
  have : Module.Finite A (invariants (ρ.comp (K' : Subgroup G).subtype)) := Module.Finite.equiv e
  have : Module.Projective A (invariants (ρ.comp (K' : Subgroup G).subtype)) :=
    Module.Projective.of_equiv e
  rw [smoothTrace_eq_projectiveTrace ρ hG K T hT,
    smoothTrace_eq_projectiveTrace ρ hG K' _ (conj_apply_mem_invariants_comp_subtype hT g),
    ← LinearMap.projectiveTrace_conj _ e]
  congr 1
  ext v
  rw [LinearEquiv.conj_apply_apply]
  simp [e, K']

/-- A twist by a smooth character does not change `Representation.leftSmoothEnd`. -/
theorem leftSmoothEnd_charTwist [SeparatelyContinuousMul G] {ψ : G →* Aˣ}
    (hψ : IsSmoothCharacter ψ) : (charTwist ψ ρ).leftSmoothEnd = ρ.leftSmoothEnd := by
  have h : (trivial A G V).linHom (charTwist ψ ρ) = charTwist ψ ((trivial A G V).linHom ρ) := by
    ext
    simp
  rw [leftSmoothEnd, h, hψ.toSubmodule_smoothVectors_charTwist, leftSmoothEnd]

/-- **The trace does not change under a twist by a smooth character `ψ`.** -/
theorem smoothTrace_charTwist [SeparatelyContinuousMul G] [ρ.HasFiniteProjectiveInvariants]
    (hG : HasCofinalUnitProOrder A G) {ψ : G →* Aˣ} (hψ : IsSmoothCharacter ψ)
    (T : ρ.leftSmoothEnd) :
    haveI := HasFiniteProjectiveInvariants.charTwist (ρ := ρ) hψ
    (charTwist ψ ρ).smoothTrace hG ⟨T, (ρ.leftSmoothEnd_charTwist hψ).symm ▸ T.property⟩ =
      ρ.smoothTrace hG T := by
  have := HasFiniteProjectiveInvariants.charTwist (ρ := ρ) hψ
  -- On a small subgroup `K`, on which `ψ` is trivial, `ρ` and its twist have the same invariants.
  obtain ⟨K, hc, hu, hK, hKT⟩ := exists_le_forall_apply_mem_invariants ρ hG
    ⟨ψ.ker, isSmoothCharacter_iff.1 hψ⟩ T.property
  have := HasFiniteProjectiveInvariants.finite_invariants (ρ := ρ) K hc hu
  have := HasFiniteProjectiveInvariants.projective_invariants (ρ := ρ) K hc hu
  have := HasFiniteProjectiveInvariants.finite_invariants (ρ := charTwist ψ ρ) K hc hu
  have := HasFiniteProjectiveInvariants.projective_invariants (ρ := charTwist ψ ρ) K hc hu
  have h : invariants ((charTwist ψ ρ).comp (K : Subgroup G).subtype) =
      invariants (ρ.comp (K : Subgroup G).subtype) := by
    rw [charTwist_comp_subtype_of_le_ker ψ ρ fun _ hk ↦ hK hk]
  rw [smoothTrace_eq_projectiveTrace ρ hG K _ hKT,
    smoothTrace_eq_projectiveTrace (charTwist ψ ρ) hG K _ fun v ↦ h ▸ hKT v,
    ← LinearMap.projectiveTrace_conj _ (LinearEquiv.ofEq _ _ h)]
  exact congrArg _ (LinearMap.ext fun v ↦ Subtype.ext (by simp [LinearEquiv.conj_apply]))

/-! ### The trace distribution -/

/-- **The trace of `I_{f,μ}` does not depend on the level.** For subgroups `K' ≤ K` with finitely
generated projective invariants and a test function `f` invariant under left translation by `K`,
the traces of `I_{f,μ}` on `V^{K'}` and on `V^K` agree. -/
theorem projectiveTrace_integratedActionInvariants_of_le [ContinuousConstSMul G G] [T2Space G]
    [ρ.IsSmooth] {K K' : Subgroup G} (hK : K' ≤ K)
    [Module.Finite A (invariants (ρ.comp K.subtype))]
    [Module.Projective A (invariants (ρ.comp K.subtype))]
    [Module.Finite A (invariants (ρ.comp K'.subtype))]
    [Module.Projective A (invariants (ρ.comp K'.subtype))] {f : compactlySupported A G A}
    (hf : f ∈ invariants ((compactlySupportedRep A G G A).comp K.subtype))
    (μ : HaarMeasureWithValues A G) :
    LinearMap.projectiveTrace A _
        (ρ.integratedActionInvariants K' ⟨f, invariants_comp_subtype_antitone hK hf⟩ μ) =
      LinearMap.projectiveTrace A _ (ρ.integratedActionInvariants K ⟨f, hf⟩ μ) := by
  rw [integratedActionInvariants_apply, integratedActionInvariants_apply]
  exact LinearMap.projectiveTrace_restrict_of_le (invariants_comp_subtype_antitone hK)
    fun v _ ↦ integratedAction_mem_invariants μ ρ hf v

section TraceDistribution

variable [IsTopologicalGroup G] [T2Space G] [ρ.IsSmooth]

/-- The operators `I_{f,μ}` of the integrated action have image in the invariants of an open
subgroup. -/
theorem integratedAction_mem_leftSmoothEnd (f : compactlySupported A G A)
    (μ : HaarMeasureWithValues A G) : μ.integratedAction ρ f ∈ ρ.leftSmoothEnd :=
  mem_leftSmoothEnd_iff.2 ⟨⟨(compactlySupportedRep A G G A).stabilizer f,
    IsSmooth.isOpen_stabilizer f⟩,
      integratedAction_mem_invariants μ ρ fun k ↦ mem_stabilizer.1 k.property⟩

variable [ρ.HasFiniteProjectiveInvariants] (hG : HasCofinalUnitProOrder A G)

/-- **The trace distribution** of a smooth representation with finite projective invariants: the
`A`-bilinear form sending a test function `f` and a Haar measure `μ` to the trace of
`I_{f,μ} v = ∫ f(g) ρ(g) v dμ(g)` on the finite projective module `V^K`, for any compact open
subgroup `K` of invertible pro-order leaving `f` invariant under left translation
(`Representation.traceDistribution_eq_projectiveTrace`). -/
def traceDistribution : compactlySupported A G A →ₗ[A] HaarMeasureWithValues A G →ₗ[A] A :=
  LinearMap.mk₂ A (fun f μ ↦ ρ.smoothTrace hG ⟨_, ρ.integratedAction_mem_leftSmoothEnd f μ⟩)
    (fun _ _ _ ↦ by rw [← map_add]; congr 1; ext; simp)
    (fun _ _ _ ↦ by rw [← map_smul]; congr 1; ext; simp)
    (fun _ _ _ ↦ by rw [← map_add]; congr 1; ext; simp)
    (fun _ _ _ ↦ by rw [← map_smul]; congr 1; ext; simp)

/-- The trace distribution is the trace of the operator `I_{f,μ}`. -/
theorem traceDistribution_apply (f : compactlySupported A G A) (μ : HaarMeasureWithValues A G) :
    ρ.traceDistribution hG f μ =
      ρ.smoothTrace hG ⟨μ.integratedAction ρ f, ρ.integratedAction_mem_leftSmoothEnd f μ⟩ :=
  (rfl)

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
      LinearMap.projectiveTrace A _ (ρ.integratedActionInvariants K ⟨f, hf⟩ μ) := by
  rw [traceDistribution_apply, integratedActionInvariants_apply,
    ρ.smoothTrace_eq_projectiveTrace hG K _ (integratedAction_mem_invariants μ ρ hf)]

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
  rw [traceDistribution_apply, traceDistribution_apply,
    ← ρ.smoothTrace_conj hG g ⟨μ.integratedAction ρ f, _⟩]
  congr 2
  ext v
  simp [integratedAction_rightTranslation_conjAct]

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
  rw [traceDistribution_apply, smoothTrace_eq_projectiveTrace_coe]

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
