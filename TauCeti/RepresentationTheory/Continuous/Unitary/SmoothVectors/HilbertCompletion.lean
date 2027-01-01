/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RepresentationTheory.Continuous.Unitary.HilbertCompletion
public import TauCeti.RepresentationTheory.Smooth.Admissible
public import Mathlib.Analysis.Complex.Basic
import TauCeti.RepresentationTheory.Continuous.SmoothVectors
import TauCeti.RepresentationTheory.Continuous.Unitary.SmoothVectors.Equivalence
import TauCeti.RepresentationTheory.Irreducible

/-!
# The Hilbert completion of a unitarizable smooth representation

Let `ρ` be an algebraic representation of `G` on a vector space `V` over `ℝ` or `ℂ`, and let `B` be
a positive definite sesquilinear form on `V` that is invariant under `ρ`. This file studies the
Hilbert completion of `ρ` for `B` (`Representation.IsInvariantSesqForm.hilbertCompletion`) when `ρ`
is smooth.

For a smooth representation of a locally profinite group the Hilbert completion is strongly
continuous. For an admissible representation nothing is lost in passing to it: `V` is the space of
the smooth vectors of its Hilbert completion, which is topologically irreducible exactly when `ρ` is
irreducible, and over `ℂ` irreducible admissible representations are equivalent exactly when their
Hilbert completions are unitarily equivalent.

## Main definitions

* `Representation.IsInvariantSesqForm.equivHilbertCompletionSmoothVectors`: an admissible
  representation is equivalent to the smooth vectors of its Hilbert completion.

## Main results

* `Representation.IsInvariantSesqForm.continuous_hilbertCompletion_apply`: the Hilbert completion of
  a smooth representation is strongly continuous.
* `Representation.IsInvariantSesqForm.invariants_restrict_hilbertCompletion`,
  `Representation.IsInvariantSesqForm.mem_smoothVectors_hilbertCompletion_iff`: for an admissible
  representation of a locally profinite group, the Hilbert completion has the same invariants under
  each compact open subgroup, and the same smooth vectors.
* `Representation.IsInvariantSesqForm.isTopologicallyIrreducible_hilbertCompletion_iff`: the Hilbert
  completion of an admissible representation of a locally profinite group is topologically
  irreducible exactly when the representation is irreducible.
* `Representation.IsInvariantSesqForm.unitarilyEquivalent_hilbertCompletion_iff`: for complex
  representations `ρ`, irreducible and admissible, and `σ`, smooth, of a locally profinite group,
  the Hilbert completions are unitarily equivalent exactly when `ρ` and `σ` are equivalent.
* `ContRepresentation.unitarilyEquivalent_completion_smoothVectors`: a strongly continuous
  representation of a locally profinite group on a Hilbert space is the completion of its smooth
  vectors.

## References

* W. Casselman, *Introduction to the theory of admissible representations of p-adic reductive
  groups*, 1995, §2.1, Propositions 2.1.5, 2.1.14 and 2.1.15, pp. 20–23.
-/

public section

open UniformSpace

namespace Representation.IsInvariantSesqForm

open ContRepresentation
open LinearMap (PairingSpace)

section Smooth

variable {𝕜 G V : Type*} [RCLike 𝕜] [Group G] [TopologicalSpace G] [AddCommGroup V] [Module 𝕜 V]
  {ρ : Representation 𝕜 G V} {B : V →ₗ⋆[𝕜] V →ₗ[𝕜] 𝕜} [B.IsPosDef]

/-- The Hilbert completion of a smooth representation is strongly continuous. -/
theorem continuous_hilbertCompletion_apply [SeparatelyContinuousMul G] [IsSmooth ρ]
    (hB : IsInvariantSesqForm ρ B) (x : Completion (PairingSpace B)) :
    Continuous fun g ↦ hB.hilbertCompletion g x := by
  rw [hilbertCompletion_eq_completion]
  refine continuous_completion_apply hB.isUnitary_contRepresentation.norm_le_one (fun x ↦ ?_) x
  obtain ⟨v, rfl⟩ := (PairingSpace.equiv B).surjective x
  simpa only [contRepresentation_apply_equiv, Function.comp_def] using
    ((ρ.isLocallyConstant_orbit v).comp (PairingSpace.equiv B)).continuous

/-- **The invariants of the Hilbert completion.** Let `ρ` be smooth and `K` a compact subgroup. If
the `K`-invariants of `ρ` form a finite-dimensional space, for instance if `ρ` is admissible and `K`
is open, then they are all the `K`-invariants of the Hilbert completion. -/
theorem invariants_restrict_hilbertCompletion [IsTopologicalGroup G] [IsSmooth ρ]
    (hB : IsInvariantSesqForm ρ B) {K : Subgroup G} (hK : IsCompact (K : Set G))
    [Module.Finite 𝕜 (invariants (ρ.comp K.subtype))] :
    (hB.hilbertCompletion.restrict K.subtype).invariants =
      (invariants (ρ.comp K.subtype)).map hB.toHilbertCompletion.toLinearMap :=
  (hB.toHilbertCompletion.map_invariants_eq_of_denseRange hB.denseRange_toHilbertCompletion hK).symm

variable [NonarchimedeanGroup G] [WeaklyLocallyCompactSpace G] [IsAdmissible ρ]

/-- **The smooth vectors of the Hilbert completion** of an admissible representation `ρ` of a
locally profinite group are the vectors of `ρ`. -/
theorem mem_smoothVectors_hilbertCompletion_iff (hB : IsInvariantSesqForm ρ B)
    {x : Completion (PairingSpace B)} :
    x ∈ hB.hilbertCompletion.toRepresentation.smoothVectors ↔
      ∃ v, hB.toHilbertCompletion v = x := by
  rw [← hB.toHilbertCompletion.range_eq_smoothVectors hB.denseRange_toHilbertCompletion,
    IntertwiningMap.mem_range]

/-- The equivalence of an admissible representation `ρ` of a locally profinite group with the smooth
vectors of its Hilbert completion. -/
noncomputable def equivHilbertCompletionSmoothVectors (hB : IsInvariantSesqForm ρ B) :
    ρ.Equiv hB.hilbertCompletion.toRepresentation.smoothVectors.toRepresentation :=
  hB.toHilbertCompletion.equivSmoothVectors hB.toHilbertCompletion_injective
    hB.denseRange_toHilbertCompletion

/-- The equivalence of `ρ` with the smooth vectors of its Hilbert completion is the embedding of `V`
into its completion. -/
@[simp]
theorem coe_equivHilbertCompletionSmoothVectors_apply (hB : IsInvariantSesqForm ρ B) (v : V) :
    (hB.equivHilbertCompletionSmoothVectors v : Completion (PairingSpace B)) =
      PairingSpace.equiv B v :=
  (hB.toHilbertCompletion.coe_equivSmoothVectors_apply _ _ v).trans (hB.toHilbertCompletion_apply v)

/-- **The Hilbert completion of an admissible representation** of a locally profinite group is
topologically irreducible exactly when the representation is irreducible. -/
theorem isTopologicallyIrreducible_hilbertCompletion_iff (hB : IsInvariantSesqForm ρ B) :
    hB.hilbertCompletion.IsTopologicallyIrreducible ↔ ρ.IsIrreducible :=
  isTopologicallyIrreducible_iff_of_denseRange hB.toHilbertCompletion
    hB.toHilbertCompletion_injective hB.denseRange_toHilbertCompletion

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
  let e := hB.equivHilbertCompletionSmoothVectors
  refine ⟨fun h ↦ ?_, fun ⟨T⟩ ↦ ?_⟩
  · -- The smooth vectors of the completion of `σ` are equivalent to `ρ`, and contain `σ`.
    have := e.isAdmissible_iff.1 ‹_›
    have hCirr := h.isTopologicallyIrreducible_iff.1 hBirr
    obtain ⟨E⟩ := h.nonempty_equiv_smoothVectors
    have := (e.trans E).isIrreducible hρ
    have := hCirr.nontrivial
    let c := hC.toHilbertCompletion
    have hcinj : Function.Injective c := hC.toHilbertCompletion_injective
    obtain ⟨w, hw⟩ := hC.denseRange_toHilbertCompletion.exists_mem_open isOpen_compl_singleton
      (exists_ne 0)
    have hsurj := (Representation.IsIrreducible.surjective_or_eq_zero
      c.liftSmoothVectors).resolve_right fun h0 ↦ hw <| by
        rw [← c.coe_liftSmoothVectors_apply w, h0]
        simp
    exact ⟨(e.trans E).trans (c.liftSmoothVectors.ofBijective
      ⟨fun w w' h ↦ hcinj (by simpa using congrArg Subtype.val h), hsurj⟩).symm⟩
  · have := T.isAdmissible_iff.1 ‹_›
    have := e.isAdmissible_iff.1 ‹_›
    exact (unitarilyEquivalent_iff_nonempty_equiv_smoothVectors hBirr
      (hC.isTopologicallyIrreducible_hilbertCompletion_iff.2 (T.isIrreducible hρ))
      hB.isUnitary_hilbertCompletion hC.isUnitary_hilbertCompletion
      hB.continuous_hilbertCompletion_apply).2
        ⟨(e.symm.trans T).trans hC.equivHilbertCompletionSmoothVectors⟩

end Complex

end Representation.IsInvariantSesqForm

namespace ContRepresentation

/-- **A representation on a Hilbert space is the completion of its smooth vectors**, if it is a
strongly continuous representation of a locally profinite group. -/
theorem unitarilyEquivalent_completion_smoothVectors {𝕜 G H : Type*} [RCLike 𝕜]
    [Group G] [TopologicalSpace G] [NonarchimedeanGroup G] [WeaklyLocallyCompactSpace G]
    [NormedAddCommGroup H] [InnerProductSpace 𝕜 H] [CompleteSpace H] {π : ContRepresentation 𝕜 G H}
    (hπ : ∀ v, Continuous fun g ↦ π g v) :
    (π.subrepresentation π.toRepresentation.smoothVectors.toSubmodule
      π.toRepresentation.smoothVectors.contRepresentation_apply_mem_toSubmodule
        ).completion.UnitarilyEquivalent π :=
  unitarilyEquivalent_completion_subrepresentation _ (dense_smoothVectors hπ)

end ContRepresentation
