/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Topology.Homotopy.Isotopy.Manifold

import TauCeti.AlgebraicTopology.Singular.InvarianceOfDomain

/-!
# Isotopies of homeomorphisms of compact manifolds are ambient

An isotopy (`TauCeti.Isotopy`) only asks every time slice to be a topological embedding, while an
ambient isotopy (`TauCeti.AmbientIsotopy`) is a motion of the whole space by homeomorphisms. Every
ambient isotopy `Φ` of `Y` moves a homeomorphism `f₀ : X ≃ₜ Y` by the isotopy
`t ↦ Φ_t ∘ f₀` (`TauCeti.AmbientIsotopy.isotopic`). This file proves the converse when `Y` is a
compact connected topological manifold without boundary: every isotopy starting at `f₀` is of that
form (`TauCeti.isotopic_iff_ambientIsotopic`). So for self-homeomorphisms of such a
manifold, for instance of the torus `S¹ × S¹`, isotopy in the general sense of `TauCeti.Isotopic`
is isotopy through homeomorphisms.

There are two steps.

* **Invariance of domain.** If `Y` is a compact connected manifold, every time slice of an isotopy
  `F` starting at `f₀` is onto (`TauCeti.Isotopy.surjective_apply`): read through `f₀`, it is a
  continuous injection of `Y` into itself, which is onto by invariance of domain
  (`Continuous.surjective_of_injective`).
* **Ambient isotopy.** An isotopy of a homeomorphism onto a finite-dimensional boundaryless
  manifold through onto slices traces an ambient isotopy
  (`TauCeti.Isotopy.ambientIsotopic_of_surjective`, in
  `TauCeti.Topology.Homotopy.Isotopy.Manifold`).

Separately, when `Y` is compact Hausdorff, the level-preserving total map of an isotopy with onto
slices is a continuous bijection of the compact Hausdorff space `[0, 1] × Y`, hence a
homeomorphism, with no manifold structure needed.

## Main results

* `TauCeti.Isotopy.isHomeomorph_totalMap_of_compactSpace`: the level-preserving total map
  is a homeomorphism when the target is compact Hausdorff and the time slices are onto.
* `TauCeti.Isotopy.surjective_apply`: an isotopy of a homeomorphism onto a compact connected
  manifold is onto at every time.
* `TauCeti.isotopic_iff_ambientIsotopic`: a map is isotopic to a homeomorphism `f₀` onto a
  compact connected manifold exactly when it is ambient isotopic to `f₀`, that is, it is
  `Φ₁ ∘ f₀` for an ambient isotopy `Φ`.

## References

* M. W. Hirsch, *Differential Topology*, Graduate Texts in Mathematics 33, Springer (1976),
  Chapter 8, Section 1 (isotopies and ambient isotopies).
-/

public section

noncomputable section

open Function Module Set unitInterval

namespace TauCeti

variable {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y]

/-- If the target is compact Hausdorff and the slices are onto, the level-preserving
total map is a homeomorphism by compactness. -/
theorem Isotopy.isHomeomorph_totalMap_of_compactSpace [CompactSpace Y] [T2Space Y]
    (f₀ : X ≃ₜ Y) {f₁ : C(X, Y)} (F : Isotopy (f₀ : C(X, Y)) f₁)
    (hF : ∀ t, Surjective fun x ↦ F (t, x)) :
    IsHomeomorph (F.totalMap f₀) :=
  isHomeomorph_iff_continuous_bijective.2
    ⟨(F.totalMap f₀).continuous, F.injective_totalMap f₀, F.surjective_totalMap f₀ hF⟩

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [ChartedSpace E Y] [CompactSpace Y] [T2Space Y] [ConnectedSpace Y]

include E

/-- **An isotopy of a homeomorphism onto a compact connected manifold is onto at every time.** If
`Y` is a compact connected topological manifold without boundary, every time slice of an isotopy
starting at a homeomorphism `f₀ : X ≃ₜ Y` is surjective: composed with `f₀⁻¹`, it is a continuous
injection of `Y` into itself, which is onto by invariance of domain. -/
theorem Isotopy.surjective_apply (f₀ : X ≃ₜ Y) {f₁ : C(X, Y)} (F : Isotopy (f₀ : C(X, Y)) f₁)
    (t : I) : Surjective fun x ↦ F (t, x) := by
  have hg : Surjective fun y ↦ F (t, f₀.symm y) :=
    Continuous.surjective_of_injective (E := E) (F := E) (F.continuous.comp (by fun_prop))
      ((F.isEmbedding_apply t).injective.comp f₀.symm.injective) rfl
  exact fun z ↦ let ⟨y, hy⟩ := hg z; ⟨f₀.symm y, hy⟩

/-- **Isotopy of a homeomorphism of a compact connected manifold is ambient.** If `Y` is a compact
connected topological manifold without boundary, a map `f₁ : C(X, Y)` is isotopic to a
homeomorphism `f₀ : X ≃ₜ Y` exactly when it is ambient isotopic to `f₀`, that is `f₁ = Φ₁ ∘ f₀`
for some ambient isotopy `Φ` of `Y`. -/
theorem isotopic_iff_ambientIsotopic (f₀ : X ≃ₜ Y) (f₁ : C(X, Y)) :
    Isotopic (f₀ : C(X, Y)) f₁ ↔ AmbientIsotopic (f₀ : C(X, Y)) f₁ := by
  refine ⟨fun h ↦ ?_, fun h ↦ h.isotopic f₀.isEmbedding⟩
  obtain ⟨F⟩ := isotopic_def.1 h
  exact F.ambientIsotopic_of_surjective (E := E) f₀ (F.surjective_apply (E := E) f₀)

end TauCeti
