/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RepresentationTheory.Smooth.Admissible
public import TauCeti.RepresentationTheory.Smooth.Averaging
public import TauCeti.RepresentationTheory.FinitelyGenerated

/-!
# Fixed vectors in finitely generated smooth representations

For a compact subgroup of invertible pro-order, averaging projects onto the fixed vectors.
The averages of the translates of a finite generating set span this space.

## Main results

* `Representation.finite_invariants_of_span_smoothAverage`: for a finitely generated smooth
  representation over a commutative ring and a compact subgroup of invertible pro-order,
  finite generation of the averaged orbit spans implies finite generation of the fixed space.
* `Representation.IsAdmissible.of_span_smoothAverage`: over a noetherian ring, the corresponding
  condition for compact open subgroups of invertible pro-order implies admissibility of a
  finitely generated smooth representation, provided one such subgroup exists.

## References

* J. Bernstein, *Representations of p-adic groups*, Harvard lectures 1992, written by
  K. Rumelhart, Chapter I, §5.1, proof of Proposition 11, p. 23 (compact representations).
* The finite generation argument is extracted from the proof of
  `Representation.HasCompactMatrixCoefficients.finiteDimensional_invariants`
  in `TauCeti.RepresentationTheory.Smooth.CompactMatrixCoefficients`.
-/

public section

open Function Set
open scoped MonoidAlgebra

namespace Representation

variable {A G V : Type*} [CommRing A] [Group G] [TopologicalSpace G]
  [SeparatelyContinuousMul G] [AddCommGroup V] [Module A V] {ρ : Representation A G V}
  [IsSmooth ρ] [Module.Finite A[G] ρ.asModule]

/-- For a compact subgroup of invertible pro-order, the fixed vectors of a finitely generated
smooth representation form a finitely generated module if each averaged orbit spans one. -/
theorem finite_invariants_of_span_smoothAverage (K : Subgroup G) [CompactSpace K]
    (hK : TauCeti.HasUnitProOrder A K)
    (hfin : ∀ v : V, Module.Finite A (Submodule.span A
      (range fun g ↦ smoothAverage (ρ.comp K.subtype) hK (ρ g v)))) :
    Module.Finite A (invariants (ρ.comp K.subtype)) := by
  obtain ⟨s, hs⟩ := Module.Finite.fg_top (R := A[G]) (M := ρ.asModule)
  -- `V` is spanned by the translates of the generators, so `V^K = e_K V` is spanned by the
  -- averages of these translates.
  have h : invariants (ρ.comp K.subtype) = ⨆ v ∈ s, Submodule.span A (range
      fun g ↦ smoothAverage (ρ.comp K.subtype) hK (ρ g (ρ.asModuleEquiv v))) := by
    rw [← range_smoothAverage (ρ.comp K.subtype) hK, LinearMap.range_eq_map]
    rw [← ρ.span_biUnion_range_apply_eq_top hs, Submodule.map_span, image_iUnion₂,
      Submodule.span_iUnion₂]
    refine biSup_congr fun v _ ↦ congrArg _ ?_
    simp only [← range_comp, Function.comp_def]
  have hfg : (invariants (ρ.comp K.subtype)).FG :=
    h ▸ Submodule.fg_biSup s _ fun v _ ↦ Module.Finite.iff_fg.1
      (hfin (ρ.asModuleEquiv v))
  exact Module.Finite.iff_fg.2 hfg

/-- Over a noetherian ring, a finitely generated smooth representation is admissible if the
averaged orbit spans are finitely generated for every compact open subgroup of invertible
pro-order and at least one such subgroup exists. -/
theorem IsAdmissible.of_span_smoothAverage [IsNoetherianRing A]
    (U₀ : OpenSubgroup G) (hU₀ : IsCompact (U₀ : Set G)) (hA : TauCeti.HasUnitProOrder A U₀)
    (hfin : ∀ (K : OpenSubgroup G) [CompactSpace K] (hK : TauCeti.HasUnitProOrder A K)
      (v : V), Module.Finite A (Submodule.span A
        (range fun g ↦ smoothAverage (ρ.comp K.toSubgroup.subtype) hK (ρ g v)))) :
    IsAdmissible ρ := by
  refine IsAdmissible.of_forall_le (U := fun K : OpenSubgroup G ↦ K.toSubgroup)
    (p := fun K : OpenSubgroup G ↦ IsCompact (K : Set G) ∧ TauCeti.HasUnitProOrder A K) ?_ ?_
  · intro U _
    exact ⟨U₀ ⊓ U, ⟨hU₀.inter_right U.isClosed, hA.mono_openSubgroup hU₀ inf_le_left⟩,
      inf_le_right⟩
  · rintro K ⟨hKc, hK⟩
    have : CompactSpace K := isCompact_iff_compactSpace.1 hKc
    have := finite_invariants_of_span_smoothAverage (ρ := ρ) K.toSubgroup hK (hfin K hK)
    infer_instance

end Representation
