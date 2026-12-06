/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.LinearAlgebra.Trace.Projective
public import TauCeti.RepresentationTheory.Smooth.Hecke.Action
public import TauCeti.RepresentationTheory.Stabilizer
public import TauCeti.Topology.Algebra.Group.Profinite.UnitProOrder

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

* `Representation.projectiveTrace_integratedActionInvariants_of_le`: the trace of `I_{f,μ}` on
  `V^K` does not depend on `K`.
* `Representation.traceDistribution_eq_projectiveTrace`: the trace distribution is computed on
  the invariants of any open subgroup that leaves `f` invariant and has finite projective
  invariants.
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

namespace TauCeti.HaarMeasureWithValues

variable {A G V : Type*} [CommRing A] [Group G] [TopologicalSpace G] [AddCommGroup V] [Module A V]
  [ContinuousConstSMul G G] [T2Space G] (μ : HaarMeasureWithValues A G) (ρ : Representation A G V)
  [ρ.IsSmooth]

/-- If a test function `f` is invariant under left translation by a subgroup `U`, then
`f · v = ∫ f(g) ρ(g) v dμ(g)` lies in the `U`-invariants `V^U`. -/
theorem integratedAction_mem_invariants {U : Subgroup G} {f : compactlySupported A G A}
    (hf : f ∈ Representation.invariants ((compactlySupportedRep A G G A).comp U.subtype)) (v : V) :
    integratedAction μ ρ f v ∈ Representation.invariants (ρ.comp U.subtype) := fun u ↦
  Representation.mem_stabilizer.1
    (le_stabilizer_integratedAction μ ρ (fun u hu ↦ hf ⟨u, hu⟩) v u.property)

end TauCeti.HaarMeasureWithValues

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

/-- The invariants of a trivial representation, restricted to any subgroup, are the whole
module. -/
private def invariantsTrivialEquiv (K : Subgroup G) :
    invariants ((trivial A G V).comp K.subtype) ≃ₗ[A] V :=
  LinearEquiv.ofTop _ (eq_top_iff.2 fun v _ _ ↦ by simp)

omit [TopologicalSpace G] in
@[simp]
private theorem invariantsTrivialEquiv_apply (K : Subgroup G)
    (v : invariants ((trivial A G V).comp K.subtype)) : invariantsTrivialEquiv K v = v :=
  (rfl)

omit [TopologicalSpace G] in
@[simp]
private theorem coe_invariantsTrivialEquiv_symm_apply (K : Subgroup G) (v : V) :
    ((invariantsTrivialEquiv (A := A) K).symm v : V) = v := by
  rw [← invariantsTrivialEquiv_apply, LinearEquiv.apply_symm_apply]

/-- The trivial representation on a finitely generated projective module has finite projective
invariants: the invariants of every subgroup are the whole module. -/
instance hasFiniteProjectiveInvariants_trivial [Module.Finite A V] [Module.Projective A V] :
    (trivial A G V).HasFiniteProjectiveInvariants :=
  ⟨fun K _ _ ↦ .equiv (invariantsTrivialEquiv (K : Subgroup G)).symm,
    fun K _ _ ↦ .of_equiv (invariantsTrivialEquiv (K : Subgroup G)).symm⟩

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
    (hf' : f ∈ invariants ((compactlySupportedRep A G G A).comp K'.subtype))
    (μ : HaarMeasureWithValues A G) :
    LinearMap.projectiveTrace A _ (ρ.integratedActionInvariants K' ⟨f, hf'⟩ μ) =
      LinearMap.projectiveTrace A _ (ρ.integratedActionInvariants K ⟨f, hf⟩ μ) := by
  -- `I_{f,μ}` on `V^{K'}` is `ι ∘ S` and on `V^K` is `S ∘ ι`, for the inclusion
  -- `ι : V^K → V^{K'}` and the corestriction `S : V^{K'} → V^K`.
  let ι : invariants (ρ.comp K.subtype) →ₗ[A] invariants (ρ.comp K'.subtype) :=
    Submodule.inclusion fun v hv k ↦ hv ⟨k, hK k.property⟩
  let S : invariants (ρ.comp K'.subtype) →ₗ[A] invariants (ρ.comp K.subtype) :=
    (integratedAction μ ρ f).codRestrict _ (integratedAction_mem_invariants μ ρ hf) ∘ₗ
      Submodule.subtype _
  have h₁ : ρ.integratedActionInvariants K' ⟨f, hf'⟩ μ = ι ∘ₗ S := by ext; rfl
  have h₂ : ρ.integratedActionInvariants K ⟨f, hf⟩ μ = S ∘ₗ ι := by ext; rfl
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
      f ∈ invariants ((compactlySupportedRep A G G A).comp (K : Subgroup G).subtype) := by
  obtain ⟨K, hKc, hKu, hK⟩ := hG.exists_le
    ⟨(compactlySupportedRep A G G A).stabilizer f, IsSmooth.isOpen_stabilizer f⟩
  exact ⟨K, hKc, hKu, fun k ↦ mem_stabilizer.1 (hK k.property)⟩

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
  have hL : f ∈ invariants ((compactlySupportedRep A G G A).comp
      ((level hG f ⊓ K : OpenSubgroup G) : Subgroup G).subtype) :=
    fun k ↦ hf ⟨k, (inf_le_right : level hG f ⊓ K ≤ K) k.property⟩
  rw [traceDistributionAux, ← projectiveTrace_integratedActionInvariants_of_le ρ
      (OpenSubgroup.toSubgroup_le.2 inf_le_left) _ hL,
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
      traceDistributionAux_eq ρ hG K (add_mem h₁ h₂), ← map_add, ← LinearMap.add_apply, ← map_add]
    rfl
  · have := finite_invariants_level ρ hG f
    have := projective_invariants_level ρ hG f
    have h := mem_invariants_level hG f
    rw [traceDistributionAux_eq ρ hG _ h, traceDistributionAux_eq ρ hG _ (Submodule.smul_mem _ c h),
      ← map_smul, ← LinearMap.smul_apply, ← map_smul]
    rfl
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

/-- The conjugate `g K g⁻¹` of an open subgroup, as an open subgroup. -/
private def conjOpenSubgroup (K : OpenSubgroup G) (g : G) : OpenSubgroup G where
  toSubgroup := (K : Subgroup G).map (MulAut.conj g)
  isOpen' := by
    have h : (((K : Subgroup G).map (MulAut.conj g) : Subgroup G) : Set G) =
        (fun x ↦ g⁻¹ * x * g) ⁻¹' (K : Set G) := by
      ext x
      constructor
      · rintro ⟨y, hy, rfl⟩
        simpa [mul_assoc] using hy
      · intro hx
        exact ⟨g⁻¹ * x * g, hx, by simp [mul_assoc]⟩
    exact (h ▸ K.isOpen.preimage ((continuous_mul_const g).comp (continuous_const_mul g⁻¹)) :
      IsOpen (((K : Subgroup G).map (MulAut.conj g) : Subgroup G) : Set G))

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
  let K' := conjOpenSubgroup K g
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
  -- The two sides agree as vectors of `V`: both are `ρ g (f · ρ(g⁻¹) v)`.
  exact ((integratedAction_rightTranslation_conjAct μ ρ g f v).trans (congrArg (ρ g)
    (congrArg (integratedAction μ ρ f) (ρ.invariantsConjLinearEquiv_symm_apply g v).symm))).trans
    (ρ.invariantsConjLinearEquiv_apply g (ρ.integratedActionInvariants K ⟨f, hf⟩ μ (e.symm v))).symm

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

/-- **The trace distribution of a trivial representation.** On a finitely generated projective
module `V` with trivial action, `tr.dist(f, μ) = (∫ f dμ) · tr(id_V)`. -/
theorem traceDistribution_trivial [Module.Finite A V] [Module.Projective A V]
    (f : compactlySupported A G A) (μ : HaarMeasureWithValues A G) :
    (trivial A G V).traceDistribution hG f μ =
      μ.integral f * LinearMap.projectiveTrace A V LinearMap.id := by
  obtain ⟨K, hKc, hKu, hf⟩ := exists_level hG f
  have := HasFiniteProjectiveInvariants.finite_invariants (ρ := trivial A G V) K hKc hKu
  have := HasFiniteProjectiveInvariants.projective_invariants (ρ := trivial A G V) K hKc hKu
  have h : (invariantsTrivialEquiv (K : Subgroup G)).conj
      ((trivial A G V).integratedActionInvariants K ⟨f, hf⟩ μ) = μ.integral f • LinearMap.id := by
    ext v
    simp [LinearEquiv.conj_apply]
  rw [traceDistribution_eq_projectiveTrace _ hG K hf,
    ← LinearMap.projectiveTrace_conj _ (invariantsTrivialEquiv (K : Subgroup G)), h, map_smul,
    smul_eq_mul]

/-- The trace distribution of the trivial representation on `A` is the integral,
`tr.dist(f, μ) = ∫ f dμ`. -/
theorem traceDistribution_trivial_self (f : compactlySupported A G A)
    (μ : HaarMeasureWithValues A G) : (trivial A G A).traceDistribution hG f μ = μ.integral f := by
  rw [traceDistribution_trivial, LinearMap.projectiveTrace_self_apply, LinearMap.id_apply, mul_one]

end TraceDistribution

end Representation
