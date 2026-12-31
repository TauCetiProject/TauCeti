/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RepresentationTheory.Smooth.Averaging
public import TauCeti.RepresentationTheory.FinitelyGenerated

/-!
# Fixed vectors in finitely generated smooth representations

For a compact open subgroup of invertible pro-order, averaging projects onto the fixed vectors.
The averages of the translates of a finite generating set span this space.

## Main result

* `Representation.finiteDimensional_invariants_of_span_smoothAverage`: finite-dimensional
  averaged orbit spans imply finite-dimensional invariants for a finitely generated smooth
  representation and a compact open subgroup of invertible pro-order.

## References

* J. Bernstein, *Representations of p-adic groups*, Harvard lectures 1992, written by
  K. Rumelhart, Chapter I, §5.1, proof of Proposition 11, p. 23 (compact representations).
* The finite generation argument is extracted from the proof of
  `Representation.HasCompactMatrixCoefficients.finiteDimensional_invariants`
  in `TauCeti.RepresentationTheory.Smooth.CompactMatrixCoefficients`.
-/

public section

open Function Module Set
open scoped MonoidAlgebra

namespace Representation

variable {k G V : Type*} [Field k] [Group G] [TopologicalSpace G]
  [SeparatelyContinuousMul G] [AddCommGroup V] [Module k V] {ρ : Representation k G V}

/-- For a finitely generated smooth representation, finite-dimensional averaged orbit spans
give finite-dimensional invariants under a compact open subgroup of invertible pro-order. -/
theorem finiteDimensional_invariants_of_span_smoothAverage [IsSmooth ρ]
    [Module.Finite k[G] ρ.asModule] (K : OpenSubgroup G) [CompactSpace K]
    (hK : TauCeti.HasUnitProOrder k K)
    (hfin : ∀ v : V, FiniteDimensional k (Submodule.span k
      (range fun g ↦ smoothAverage (ρ.comp (K : Subgroup G).subtype) hK (ρ g v)))) :
    FiniteDimensional k (invariants (ρ.comp (K : Subgroup G).subtype)) := by
  obtain ⟨s, hs⟩ := Module.Finite.fg_top (R := k[G]) (M := ρ.asModule)
  -- `V` is spanned by the translates of the generators, so `V^K = e_K V` is spanned by the
  -- averages of these translates.
  have h : invariants (ρ.comp (K : Subgroup G).subtype) = ⨆ v ∈ s, Submodule.span k (range
      fun g ↦ smoothAverage (ρ.comp (K : Subgroup G).subtype) hK
        (ρ g (ρ.asModuleEquiv v))) := by
    rw [← range_smoothAverage (ρ.comp (K : Subgroup G).subtype) hK, LinearMap.range_eq_map]
    rw [← ρ.span_biUnion_range_apply_eq_top hs, Submodule.map_span, image_iUnion₂,
      Submodule.span_iUnion₂]
    refine biSup_congr fun v _ ↦ congrArg _ ?_
    simp only [← range_comp, Function.comp_def]
  have hfg : (invariants (ρ.comp (K : Subgroup G).subtype)).FG :=
    h ▸ Submodule.fg_biSup s _ fun v _ ↦ Module.Finite.iff_fg.1
      (hfin (ρ.asModuleEquiv v))
  exact Module.Finite.iff_fg.2 hfg

end Representation
