/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RepresentationTheory.Continuous.Completion
public import TauCeti.RepresentationTheory.Continuous.Unitary.InvariantForm
public import TauCeti.RepresentationTheory.Smooth.Admissible
public import Mathlib.Analysis.Complex.Basic
import TauCeti.RepresentationTheory.Continuous.Integrated.LocallyConstant
import TauCeti.RepresentationTheory.Continuous.SmoothVectors
import TauCeti.RepresentationTheory.Continuous.Unitary.SmoothVectors.Equivalence
import TauCeti.RepresentationTheory.Irreducible

/-!
# The Hilbert completion of a unitarizable smooth representation

Let `ρ` be an algebraic representation of `G` on a vector space `V` over `ℝ` or `ℂ`, and let `B` be
a positive definite sesquilinear form on `V` that is invariant under `ρ`. The completion of `V` for
the inner product `B` carries a unitary representation of `G` extending `ρ`, the *Hilbert
completion* of `ρ`.

For a smooth representation of a locally profinite group the Hilbert completion is strongly
continuous. For an admissible representation nothing is lost in passing to it: `V` is the space of
its smooth vectors, it is topologically irreducible exactly when `ρ` is irreducible, and over `ℂ`
irreducible representations are equivalent exactly when their Hilbert completions are unitarily
equivalent.

The Hilbert completion of a bounded form on a normed space is
`ContinuousLinearMap.HilbertCompletion`. Here `V` has no norm other than the one given by `B`.

## Main definitions

* `Representation.IsInvariantSesqForm.hilbertCompletion`: the Hilbert completion.
* `Representation.IsInvariantSesqForm.hilbertCompletionSmoothVectorsEquiv`: an admissible
  representation is equivalent to the smooth vectors of its Hilbert completion.

## Main results

* `Representation.IsInvariantSesqForm.existsUnique_hilbertCompletion_equiv`: the universal property.
* `Representation.IsInvariantSesqForm.continuous_hilbertCompletion_apply`: strong continuity.
* `Representation.IsInvariantSesqForm.isTopologicallyIrreducible_hilbertCompletion_iff`: the Hilbert
  completion is topologically irreducible exactly when the representation is irreducible.
* `Representation.IsInvariantSesqForm.unitarilyEquivalent_hilbertCompletion_iff`: Hilbert
  completions of irreducible representations are unitarily equivalent exactly when the
  representations are equivalent.

## References

* W. Casselman, *Introduction to the theory of admissible representations of p-adic reductive
  groups*, 1995, §2.1, Propositions 2.1.5, 2.1.14 and 2.1.15, pp. 20–23.
-/

public section

open UniformSpace

namespace Representation.IsInvariantSesqForm

open ContRepresentation
open LinearMap (PairingSpace)

section Monoid

variable {𝕜 G V : Type*} [RCLike 𝕜] [Monoid G] [AddCommGroup V] [Module 𝕜 V]
  {ρ : Representation 𝕜 G V} {B : V →ₗ⋆[𝕜] V →ₗ[𝕜] 𝕜} [B.IsPosDef]

/-- **The Hilbert completion** of a representation `ρ` with an invariant positive definite
sesquilinear form `B`: the representation extending `ρ` to the completion of `V` for the inner
product `B`. -/
noncomputable def hilbertCompletion (hB : IsInvariantSesqForm ρ B) :
    ContRepresentation 𝕜 G (Completion (PairingSpace B)) :=
  hB.contRepresentation.completion

/-- On vectors of `V` the Hilbert completion of `ρ` acts as `ρ`. -/
@[simp]
theorem hilbertCompletion_apply_coe (hB : IsInvariantSesqForm ρ B) (g : G) (v : V) :
    hB.hilbertCompletion g (PairingSpace.equiv B v) = (PairingSpace.equiv B (ρ g v) :) := by
  rw [hilbertCompletion, completion_apply_coe, contRepresentation_apply_equiv]

/-- The Hilbert completion is unitary. -/
theorem isUnitary_hilbertCompletion (hB : IsInvariantSesqForm ρ B) :
    hB.hilbertCompletion.IsUnitary :=
  hB.isUnitary_contRepresentation.completion

/-- **The universal property of the Hilbert completion.** An equivariant linear map `J` with dense
image from `V` to a representation `σ` on a Hilbert space that carries the form `B` to the inner
product extends uniquely to an isometric isomorphism of the Hilbert completion with that space, and
the extension is equivariant. -/
theorem existsUnique_hilbertCompletion_equiv {W : Type*} [NormedAddCommGroup W]
    [InnerProductSpace 𝕜 W] [CompleteSpace W] {σ : ContRepresentation 𝕜 G W}
    (hB : IsInvariantSesqForm ρ B) (J : V →ₗ[𝕜] W) (hJ : DenseRange J)
    (hJB : ∀ v w, inner 𝕜 (J v) (J w) = B v w) (hJσ : ∀ g v, J (ρ g v) = σ g (J v)) :
    ∃! e : Completion (PairingSpace B) ≃ₗᵢ[𝕜] W, (∀ v, e (PairingSpace.equiv B v) = J v) ∧
      ∀ g x, e (hB.hilbertCompletion g x) = σ g (e x) := by
  let J' : PairingSpace B →ₗᵢ[𝕜] W :=
    (J ∘ₗ (PairingSpace.equiv B).symm.toLinearMap).isometryOfInner fun x y ↦ by
      obtain ⟨v, rfl⟩ := (PairingSpace.equiv B).surjective x
      obtain ⟨w, rfl⟩ := (PairingSpace.equiv B).surjective y
      simp [hJB]
  have hJ' (v : V) : J' (PairingSpace.equiv B v) = J v := by simp [J']
  have hJ'd : DenseRange J' := .of_comp (g := PairingSpace.equiv B) <| by
    rwa [show J' ∘ PairingSpace.equiv B = J from funext hJ']
  have := J'.existsUnique_completion_equiv (π := hB.contRepresentation) (ρ := σ)
    hJ'd fun g x ↦ by
      obtain ⟨v, rfl⟩ := (PairingSpace.equiv B).surjective x
      rw [contRepresentation_apply_equiv, hJ', hJ', hJσ]
  simpa only [hilbertCompletion, (PairingSpace.equiv B).surjective.forall, hJ'] using this

end Monoid

section Smooth

variable {𝕜 G V : Type*} [RCLike 𝕜] [Group G] [TopologicalSpace G] [AddCommGroup V] [Module 𝕜 V]
  {ρ : Representation 𝕜 G V} {B : V →ₗ⋆[𝕜] V →ₗ[𝕜] 𝕜} [B.IsPosDef]

/-- The Hilbert completion of a smooth representation is strongly continuous. -/
theorem continuous_hilbertCompletion_apply [SeparatelyContinuousMul G] [IsSmooth ρ]
    (hB : IsInvariantSesqForm ρ B) (x : Completion (PairingSpace B)) :
    Continuous fun g ↦ hB.hilbertCompletion g x :=
  hB.isUnitary_contRepresentation.continuous_completion_apply (fun x ↦ by
    obtain ⟨v, rfl⟩ := (PairingSpace.equiv B).surjective x
    simpa only [contRepresentation_apply_equiv, Function.comp_def] using
      ((ρ.isLocallyConstant_orbit v).comp (PairingSpace.equiv B)).continuous) x

variable [NonarchimedeanGroup G] [WeaklyLocallyCompactSpace G] [IsAdmissible ρ]

/-- **The smooth vectors of the Hilbert completion** of an admissible representation `ρ` of a
locally profinite group are the vectors of `ρ`. -/
noncomputable def hilbertCompletionSmoothVectorsEquiv (hB : IsInvariantSesqForm ρ B) :
    ρ.Equiv hB.hilbertCompletion.toRepresentation.smoothVectors.toRepresentation :=
  have := hB.equiv.isAdmissible_iff.1 ‹_›
  hB.equiv.trans hB.contRepresentation.completionSmoothVectorsEquiv

/-- The equivalence of `ρ` with the smooth vectors of its Hilbert completion is the embedding of `V`
into its completion. -/
@[simp]
theorem coe_hilbertCompletionSmoothVectorsEquiv_apply (hB : IsInvariantSesqForm ρ B) (v : V) :
    (hB.hilbertCompletionSmoothVectorsEquiv v : Completion (PairingSpace B)) =
      PairingSpace.equiv B v :=
  have := hB.equiv.isAdmissible_iff.1 ‹_›
  hB.contRepresentation.coe_completionSmoothVectorsEquiv_apply (hB.equiv v)
    |>.trans (congrArg _ (hB.equiv_apply v))

/-- **The Hilbert completion of an admissible representation** of a locally profinite group is
topologically irreducible exactly when the representation is irreducible. -/
theorem isTopologicallyIrreducible_hilbertCompletion_iff (hB : IsInvariantSesqForm ρ B) :
    hB.hilbertCompletion.IsTopologicallyIrreducible ↔ ρ.IsIrreducible := by
  have := hB.equiv.isAdmissible_iff.1 ‹_›
  exact isTopologicallyIrreducible_completion_iff.trans
    ⟨hB.equiv.symm.isIrreducible, hB.equiv.isIrreducible⟩

end Smooth

section Complex

variable {G V W : Type*} [Group G] [TopologicalSpace G] [NonarchimedeanGroup G]
  [WeaklyLocallyCompactSpace G] [AddCommGroup V] [Module ℂ V] [AddCommGroup W] [Module ℂ W]
  {ρ : Representation ℂ G V} {σ : Representation ℂ G W} [IsAdmissible ρ] [IsSmooth σ]
  {B : V →ₗ⋆[ℂ] V →ₗ[ℂ] ℂ} [B.IsPosDef] {C : W →ₗ⋆[ℂ] W →ₗ[ℂ] ℂ} [C.IsPosDef]

/-- **Hilbert completions classify irreducible unitarizable representations.** Let `ρ` be an
irreducible admissible complex representation of a locally profinite group and `σ` a smooth one,
both with invariant positive definite forms. Their Hilbert completions are unitarily equivalent
exactly when `ρ` and `σ` are equivalent. The equivalence need not preserve the forms, so up to
unitary equivalence the Hilbert completion does not depend on the form. -/
theorem unitarilyEquivalent_hilbertCompletion_iff (hB : IsInvariantSesqForm ρ B)
    (hC : IsInvariantSesqForm σ C) (hρ : ρ.IsIrreducible) :
    hB.hilbertCompletion.UnitarilyEquivalent hC.hilbertCompletion ↔ Nonempty (ρ.Equiv σ) := by
  have hBirr := hB.isTopologicallyIrreducible_hilbertCompletion_iff.2 hρ
  let e := hB.hilbertCompletionSmoothVectorsEquiv
  refine ⟨fun h ↦ ?_, fun ⟨T⟩ ↦ ?_⟩
  · -- The smooth vectors of the completion of `σ` are equivalent to `ρ`, and contain `σ`.
    have := e.isAdmissible_iff.1 ‹_›
    have hCirr := h.isTopologicallyIrreducible_iff.1 hBirr
    obtain ⟨E⟩ := (unitarilyEquivalent_iff_nonempty_equiv_smoothVectors hBirr hCirr
      hB.isUnitary_hilbertCompletion hC.isUnitary_hilbertCompletion
      hB.continuous_hilbertCompletion_apply).1 h
    have := (e.trans E).isIrreducible hρ
    let c : σ.IntertwiningMap hC.hilbertCompletion.toRepresentation :=
      hC.contRepresentation.toCompletion.toIntertwiningMap.comp hC.equiv.toIntertwiningMap
    have hc (w : W) : c w = (PairingSpace.equiv C w : Completion (PairingSpace C)) :=
      (toCompletion_apply _ _).trans (congrArg _ (hC.equiv_apply w))
    have hcinj : Function.Injective c := fun w w' h ↦ (PairingSpace.equiv C).injective <|
      Completion.coe_injective _ <| by rw [← hc, ← hc, h]
    have hcd : DenseRange c := hC.contRepresentation.denseRange_toCompletion.comp
      hC.equiv.toLinearEquiv.surjective.denseRange (ContinuousLinearMap.continuous _)
    have := hCirr.nontrivial
    obtain ⟨w, hw⟩ := hcd.exists_mem_open isOpen_compl_singleton (exists_ne 0)
    have hsurj := (Representation.IsIrreducible.surjective_or_eq_zero
      c.liftSmoothVectors).resolve_right fun h0 ↦ hw <| by
        rw [← c.coe_liftSmoothVectors_apply w, h0]
        rfl
    exact ⟨(e.trans E).trans (c.liftSmoothVectors.ofBijective
      ⟨fun w w' h ↦ hcinj (by simpa using congrArg Subtype.val h), hsurj⟩).symm⟩
  · have := T.isAdmissible_iff.1 ‹_›
    have := e.isAdmissible_iff.1 ‹_›
    exact (unitarilyEquivalent_iff_nonempty_equiv_smoothVectors hBirr
      (hC.isTopologicallyIrreducible_hilbertCompletion_iff.2 (T.isIrreducible hρ))
      hB.isUnitary_hilbertCompletion hC.isUnitary_hilbertCompletion
      hB.continuous_hilbertCompletion_apply).2
        ⟨(e.symm.trans T).trans hC.hilbertCompletionSmoothVectorsEquiv⟩

end Complex

end Representation.IsInvariantSesqForm
