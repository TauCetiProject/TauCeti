/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RingTheory.Huber.Perturbation
import Mathlib.Topology.Baire.CompleteMetrizable

/-!
# Dense submodules of a module-finite complete Tate-module

A dense submodule of a module-finite, complete, metrisable module over a complete Tate ring is
the whole module. This is Bosch–Güntzer–Remmert §3.7.2/1 in its intrinsic form, and it is the
step that makes finitely generated submodules closed on the route to Wedhorn 6.17/6.18.

Density gives a family in the submodule as close as one likes to a finite generating family of
the module, and a family close enough to a generating family generates
(`TauCeti.Huber.IsTateRing.eventually_span_range_eq_top`).

## Main results

* `TauCeti.Huber.eq_top_of_dense_of_module_finite`: a dense submodule of a module-finite complete
  Tate-module is everything.

## References

* [Bosch, Güntzer, Remmert, *Non-Archimedean Analysis*][bosch-guntzer-remmert], §3.7.2/1.
* [Wedhorn, *Adic Spaces*][wedhorn_adic], Propositions 6.17–6.18.

Adapted from the AINTLIB development (`github.com/CBirkbeck/AINTLIB`, Apache-2.0), branch
`dev/adic-spaces` at commit `37bbdaeb9ad9`, file
`projects/AdicSpaces/Adic spaces/WedhornBanachTheorem.lean`, where the same statement is
`eq_top_of_dense_of_finite`. The target is separated by `T0Space` rather than `T2Space`, and `A`
need not be separated. AINTLIB writes each generator as an element of the submodule plus a
combination with topologically nilpotent coefficients and applies matrix Nakayama; here that step
is replaced by the stability of generating families under small perturbations.
-/

open Filter Topology
open scoped Uniformity

public section

namespace TauCeti.Huber

variable {A : Type*} [CommRing A] [UniformSpace A] [IsUniformAddGroup A] [CompleteSpace A]
  [IsTopologicalRing A] [IsTateRing A]
  {V : Type*} [AddCommGroup V] [UniformSpace V] [IsUniformAddGroup V] [CompleteSpace V]
  [(𝓤 V).IsCountablyGenerated] [T0Space V] [Module A V] [ContinuousSMul A V]

/-- **A dense submodule of a module-finite complete Tate-module is everything**
(Bosch–Güntzer–Remmert §3.7.2/1).

`N` is a submodule of `V` whose closure is all of `V`; the conclusion is that `N` was already all
of `V`. The hypotheses are carried by the ambient instances: `A` is a complete Tate
ring, `V` is a complete `T0` topological `A`-module with countably generated uniformity and
continuous scalar action, and `V` is *module-finite* over `A`. Module-finiteness is what makes
the statement true — a dense submodule of an infinite-dimensional complete module need not be
everything. -/
theorem eq_top_of_dense_of_module_finite [Module.Finite A V] (N : Submodule A V)
    (hN : Dense (N : Set V)) : N = ⊤ := by
  obtain ⟨n, g, hspan⟩ := Module.Finite.exists_fin (R := A) (M := V)
  obtain ⟨g', hg'N, hg'⟩ := (dense_pi Set.univ fun _ _ ↦ hN).inter_nhds_nonempty
    (IsTateRing.eventually_span_range_eq_top g hspan)
  rw [eq_top_iff, ← hg', Submodule.span_le]
  exact Set.range_subset_iff.mpr fun i ↦ hg'N i (Set.mem_univ i)

end TauCeti.Huber
