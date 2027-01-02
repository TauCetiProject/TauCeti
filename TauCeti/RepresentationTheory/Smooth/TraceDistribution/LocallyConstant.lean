/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RepresentationTheory.Smooth.LocallyConstant
public import TauCeti.RepresentationTheory.Smooth.TraceDistribution.CharacterValue
import TauCeti.RepresentationTheory.Smooth.Induction.LocallyConstant
import TauCeti.RepresentationTheory.Smooth.TraceDistribution.Exact
import TauCeti.RepresentationTheory.Smooth.TraceDistribution.FixedPoints
import TauCeti.Topology.Algebra.Group.FiniteType

/-!
# The character of the locally constant functions on a compact homogeneous space

Let `H` be a closed subgroup of `G` with `G ⧸ H` compact, for instance a parabolic subgroup of a
reductive group over a local field. The space `LC(G ⧸ H, A)` of locally constant functions on
`G ⧸ H`, with `G` acting by translation, is the representation induced from the trivial
representation of `H`. Its character is supported on the elements with a fixed point on `G ⧸ H`,
that is, on the conjugates of elements of `H`.

For an open subgroup `K` the `K`-invariants are the functions on the finite set `K \ G / H`, hence
finite free. The vanishing of the character away from the elements with fixed points is the case of
the trivial representation in `Representation.traceDistribution_smoothVectors_coind_eq_zero` and
`Representation.hasCharacterValueAt_smoothVectors_coind_zero`.

## Main results

* `TauCeti.hasFiniteProjectiveInvariants_locallyConstantRep`: the invariants under compact open
  subgroups are finite projective.
* `TauCeti.traceDistribution_locallyConstantRep_eq_zero`: the trace distribution vanishes on test
  functions supported on elements without fixed points.
* `TauCeti.hasCharacterValueAt_locallyConstantRep_zero`: the character has the value `0` at every
  element without fixed points.

## References

* C. J. Bushnell and G. Henniart, *The Local Langlands Conjecture for GL(2)*, Grundlehren der
  mathematischen Wissenschaften 335, Springer, 2006, §56.9.
* W. Casselman, *Characters and Jacquet modules*, Math. Ann. 230 (1977), 101–105.
-/

public section

open Function Filter Topology MulAction Representation LocallyConstant TauCeti.HaarMeasureWithValues

namespace TauCeti

variable {A G : Type*} [CommRing A] [Group G] [TopologicalSpace G] {H : Subgroup G}

variable (A H) in
/-- The locally constant functions on a compact homogeneous space have finite projective
invariants under compact open subgroups: they are functions on the finite set of orbits. -/
instance hasFiniteProjectiveInvariants_locallyConstantRep [SeparatelyContinuousMul G]
    [CompactSpace (G ⧸ H)] :
    (locallyConstantRep A G (G ⧸ H) A).HasFiniteProjectiveInvariants where
  finite_invariants K _ _ := .equiv (locallyConstantRepInvariantsEquiv A A H K).symm
  projective_invariants K _ _ := .of_equiv (locallyConstantRepInvariantsEquiv A A H K).symm

variable (A H) in
/-- The smooth induction of the trivial representation has finite projective invariants, as it is
isomorphic to `LC(G ⧸ H, A)`. Here `H` need not be closed. -/
private theorem hasFiniteProjectiveInvariants_smoothVectors_coind_trivial [ContinuousMul G]
    [CompactSpace (G ⧸ H)] :
    HasFiniteProjectiveInvariants
      (V := ((trivial A H A).coind H.subtype).smoothVectors.toSubmodule)
      ((trivial A H A).coind H.subtype).smoothVectors.toRepresentation :=
  let e := locallyConstantRepEquivSmoothVectorsCoind A A H
  .of_rightInverse (U := ((trivial A H A).coind H.subtype).smoothVectors.toSubmodule)
    e.toIntertwiningMap (s := e.symm.toLinearEquiv.toLinearMap) e.apply_symm_apply

variable [IsTopologicalGroup G] [T2Space G]

/-- **The trace distribution of `LC(G ⧸ H, A)` vanishes away from the elements with fixed points.**
If no element of the support of `f` fixes a point of `G ⧸ H`, then `tr.dist(f, μ) = 0`. -/
theorem traceDistribution_locallyConstantRep_eq_zero [CompactSpace (G ⧸ H)]
    (hG : HasCofinalUnitProOrder A G) (f : compactlySupported A G A)
    (hf : ∀ g ∈ support f.val, ∀ x : G ⧸ H, g • x ≠ x) (μ : HaarMeasureWithValues A G) :
    (locallyConstantRep A G (G ⧸ H) A).traceDistribution hG f μ = 0 := by
  have := hasFiniteProjectiveInvariants_smoothVectors_coind_trivial A H
  rw [traceDistribution_congr (U := ((trivial A H A).coind H.subtype).smoothVectors.toSubmodule) hG
    (locallyConstantRepEquivSmoothVectorsCoind A A H),
    (trivial A H A).traceDistribution_smoothVectors_coind_eq_zero hG f hf]

/-- **The character of `LC(G ⧸ H, A)` vanishes at every element without fixed points** on the
compact Hausdorff space `G ⧸ H`. -/
theorem hasCharacterValueAt_locallyConstantRep_zero [IsClosed (H : Set G)] [CompactSpace (G ⧸ H)]
    (hG : HasCofinalUnitProOrder A G) {g : G} (hg : ∀ x : G ⧸ H, g • x ≠ x) :
    (locallyConstantRep A G (G ⧸ H) A).HasCharacterValueAt hG g 0 := by
  have := hasFiniteProjectiveInvariants_smoothVectors_coind_trivial A H
  exact ((trivial A H A).hasCharacterValueAt_smoothVectors_coind_zero hG hg).congr
    (V := ((trivial A H A).coind H.subtype).smoothVectors.toSubmodule)
    (locallyConstantRepEquivSmoothVectorsCoind A A H).symm

end TauCeti
