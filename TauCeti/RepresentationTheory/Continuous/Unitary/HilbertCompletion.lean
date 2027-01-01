/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.InnerProductSpace.SesquilinearForm.Completion
public import TauCeti.RepresentationTheory.Continuous.Completion
public import TauCeti.RepresentationTheory.Continuous.Unitary.InvariantForm
import TauCeti.RepresentationTheory.Continuous.Basic

/-!
# The Hilbert completion of a representation with an invariant positive definite form

Let `ρ` be an algebraic representation of a monoid `G` on a vector space `V` over `ℝ` or `ℂ`, and
let `B` be a positive definite sesquilinear form on `V` that is invariant under `ρ`. The completion
of `V` for the inner product `B` carries a unitary representation of `G` extending `ρ`, the
*Hilbert completion* of `ρ`.

The Hilbert completion of a bounded form on a normed space is
`ContinuousLinearMap.HilbertCompletion`. Here `V` has no norm other than the one given by `B`. For a
representation by bounded operators preserving a bounded form, the two constructions are unitarily
equivalent (`ContinuousLinearMap.unitarilyEquivalent_hilbertCompletionHom`).

## Main definitions

* `Representation.IsInvariantSesqForm.hilbertCompletion`: the Hilbert completion.
* `Representation.IsInvariantSesqForm.toHilbertCompletion`: the embedding of `ρ` into its Hilbert
  completion, as an intertwining map.

## Main results

* `Representation.IsInvariantSesqForm.isUnitary_hilbertCompletion`: the Hilbert completion is
  unitary.
* `Representation.IsInvariantSesqForm.existsUnique_hilbertCompletion_equiv`: the universal property.
* `ContinuousLinearMap.unitarilyEquivalent_hilbertCompletionHom`: for a bounded form on a normed
  space it is unitarily equivalent to `ContinuousLinearMap.hilbertCompletionHom`.
-/

public section

open UniformSpace

namespace Representation.IsInvariantSesqForm

open ContRepresentation
open LinearMap (PairingSpace)

variable {𝕜 G V : Type*} [RCLike 𝕜] [Monoid G] [AddCommGroup V] [Module 𝕜 V]
  {ρ : Representation 𝕜 G V} {B : V →ₗ⋆[𝕜] V →ₗ[𝕜] 𝕜} [B.IsPosDef]

/-- **The Hilbert completion** of a representation `ρ` with an invariant positive definite
sesquilinear form `B`: the representation extending `ρ` to the completion of `V` for the inner
product `B`. -/
noncomputable def hilbertCompletion (hB : IsInvariantSesqForm ρ B) :
    ContRepresentation 𝕜 G (Completion (PairingSpace B)) :=
  hB.contRepresentation.completion

/-- The Hilbert completion is the completion of `ρ` as a unitary representation on
`LinearMap.PairingSpace B`, so the API of `ContRepresentation.completion` applies to it. -/
theorem hilbertCompletion_eq_completion (hB : IsInvariantSesqForm ρ B) :
    hB.hilbertCompletion = hB.contRepresentation.completion :=
  (rfl)

/-- On vectors of `V` the Hilbert completion of `ρ` acts as `ρ`. -/
@[simp]
theorem hilbertCompletion_apply_coe (hB : IsInvariantSesqForm ρ B) (g : G) (v : V) :
    hB.hilbertCompletion g (PairingSpace.equiv B v) = (PairingSpace.equiv B (ρ g v) :) := by
  rw [hilbertCompletion_eq_completion, completion_apply_coe, contRepresentation_apply_equiv]

/-- **The embedding into the Hilbert completion**, as an intertwining map from `ρ`. -/
noncomputable def toHilbertCompletion (hB : IsInvariantSesqForm ρ B) :
    ρ.IntertwiningMap hB.hilbertCompletion.toRepresentation :=
  hB.contRepresentation.toCompletion.toIntertwiningMap.comp
    hB.equivContRepresentation.toIntertwiningMap

/-- The embedding into the Hilbert completion sends `v` to its image in the completion. -/
@[simp]
theorem toHilbertCompletion_apply (hB : IsInvariantSesqForm ρ B) (v : V) :
    hB.toHilbertCompletion v = (PairingSpace.equiv B v : Completion (PairingSpace B)) :=
  (hB.contRepresentation.toCompletion_apply _).trans <|
    congrArg _ (hB.equivContRepresentation_apply v)

/-- The embedding into the Hilbert completion is injective. -/
theorem toHilbertCompletion_injective (hB : IsInvariantSesqForm ρ B) :
    Function.Injective hB.toHilbertCompletion := by
  rw [funext hB.toHilbertCompletion_apply]
  exact (Completion.coe_injective _).comp (PairingSpace.equiv B).injective

/-- The image of `ρ` in its Hilbert completion is dense. -/
theorem denseRange_toHilbertCompletion (hB : IsInvariantSesqForm ρ B) :
    DenseRange hB.toHilbertCompletion := by
  rw [funext hB.toHilbertCompletion_apply]
  exact Completion.denseRange_coe.comp (PairingSpace.equiv B).surjective.denseRange
    (Completion.continuous_coe _)

/-- The Hilbert completion is unitary. -/
theorem isUnitary_hilbertCompletion (hB : IsInvariantSesqForm ρ B) :
    hB.hilbertCompletion.IsUnitary :=
  hB.hilbertCompletion_eq_completion ▸ hB.isUnitary_contRepresentation.completion

/-- **The universal property of the Hilbert completion.** An equivariant linear map `J` with dense
image from `V` to a representation `σ` on a Hilbert space that carries the form `B` to the inner
product extends uniquely to an equivariant isometric isomorphism of the Hilbert completion with that
space. -/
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
  simpa only [hilbertCompletion_eq_completion, (PairingSpace.equiv B).surjective.forall, hJ']
    using this

/- The carrier `ContinuousLinearMap.HilbertCompletion` does not unfold outside its module, so the
two representations can only be compared through an equivalence, not by an equality. The operators
of `ContRepresentation.ofMonoidHom π` are those of `π` by definition, so `hπ` applies to it. -/
/-- **Comparison with the Hilbert completion of a bounded form.** For a bounded positive definite
form `B` on a normed space and a representation `π` by bounded operators preserving `B`, the
representation `ContinuousLinearMap.hilbertCompletionHom` is unitarily equivalent to the Hilbert
completion of the underlying algebraic representation. -/
theorem _root_.ContinuousLinearMap.unitarilyEquivalent_hilbertCompletionHom {X : Type*}
    [NormedAddCommGroup X] [NormedSpace 𝕜 X] {B : X →L⋆[𝕜] X →L[𝕜] 𝕜}
    (hB : ∀ x y, starRingEnd 𝕜 (B x y) = B y x) (hpos : ∀ x, x ≠ 0 → 0 < RCLike.re (B x x))
    {π : G →* X →L[𝕜] X} (hπ : ∀ g x y, B (π g x) (π g y) = B x y) :
    haveI := B.isPosDef_toLinearMap₁₂ hB hpos
    (ContRepresentation.ofMonoidHom (B.hilbertCompletionHom hB hpos π hπ)).UnitarilyEquivalent
      (ContinuousLinearMap.isInvariantSesqForm_toLinearMap₁₂ (π := .ofMonoidHom π)
        hπ).hilbertCompletion := by
  have := B.isPosDef_toLinearMap₁₂ hB hpos
  obtain ⟨e, ⟨-, he⟩, -⟩ := existsUnique_hilbertCompletion_equiv
    (ContinuousLinearMap.isInvariantSesqForm_toLinearMap₁₂ (π := .ofMonoidHom π) hπ)
    (B.toHilbertCompletion hB hpos).toLinearMap ContinuousLinearMap.denseRange_toHilbertCompletion
    ContinuousLinearMap.inner_toHilbertCompletion
    (σ := .ofMonoidHom (B.hilbertCompletionHom hB hpos π hπ)) fun g x ↦ by
      simpa [toRepresentation_apply] using
        (B.toHilbertCompletionIntertwiningMap hB hpos π hπ).isIntertwining g x
  exact (unitarilyEquivalent_iff.2 ⟨e, he⟩).symm

end Representation.IsInvariantSesqForm
