/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RepresentationTheory.Homological.ContCohomology.LowDegree

/-!
# The first continuous cohomology of a product of modules

Let a topological monoid `G` act continuously on topological abelian groups `M i`, for `i` in an
arbitrary index type `ι`, and let `G` act coordinatewise on the product `∏ i, M i` with the
product topology. If `H¹(G, M i) = 0` for every `i`, then `H¹(G, ∏ i, M i) = 0`: each coordinate
of a continuous `1`-cocycle is a continuous `1`-cocycle, hence a coboundary, and the chosen
elements of the coordinates form one element whose coboundary is the given cocycle.

This is the step from Hilbert 90 for one copy of the units of a separable closure to Hilbert 90
for a finite power of the units, which is the Galois module of a split torus.

## Main results

* `TauCeti.ContCohomology.subsingleton_H1_pi`: `H¹(G, ∏ i, M i) = 0` when every `H¹(G, M i) = 0`.

## References

* J.-P. Serre, *Galois Cohomology*, Springer (1997), Chapter I, §2.
-/

public section

namespace TauCeti.ContCohomology

variable {G : Type*} [Monoid G] [TopologicalSpace G] {ι : Type*} {M : ι → Type*}
  [∀ i, AddCommGroup (M i)] [∀ i, TopologicalSpace (M i)] [∀ i, IsTopologicalAddGroup (M i)]
  [∀ i, DistribMulAction G (M i)] [∀ i, ContinuousSMul G (M i)]

/-- **`H¹` of a product vanishes when `H¹` of each factor vanishes.** For an arbitrary index type
`ι`, if `H¹(G, M i) = 0` for every `i`, then `H¹(G, ∏ i, M i) = 0`, where `G` acts on the product
coordinatewise and the product carries the product topology. -/
instance subsingleton_H1_pi [∀ i, Subsingleton (H1 G (M i))] :
    Subsingleton (H1 G (∀ i, M i)) :=
  subsingleton_of_forall_eq 0 fun x ↦ by
    induction x using QuotientAddGroup.induction_on with
    | H z =>
      have hz := mem_Z1_iff.1 z.property
      -- each coordinate of `z` is a continuous cocycle, so it is the coboundary of some `m i`
      have hi (i : ι) : ∃ m : M i, ∀ g : G, g • m - m = (z : G → ∀ i, M i) g i := by
        have hzi : (fun g ↦ (z : G → ∀ i, M i) g i) ∈ Z1 G (M i) :=
          mem_Z1_iff.2 ⟨(continuous_apply i).comp hz.1, fun g h ↦ congrFun (hz.2 g h) i⟩
        exact mem_B1_iff.1 (H1pi_eq_zero_iff.1 (Subsingleton.elim (H1pi G (M i) ⟨_, hzi⟩) 0))
      choose m hm using hi
      exact H1pi_eq_zero_iff.2 (mem_B1_iff.2 ⟨m, fun g ↦ funext fun i ↦ hm i g⟩)

end TauCeti.ContCohomology
