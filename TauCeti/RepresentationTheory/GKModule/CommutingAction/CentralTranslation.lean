/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RepresentationTheory.GKModule.CommutingAction.CenterFinite
public import TauCeti.RepresentationTheory.Admissible
import TauCeti.RepresentationTheory.Admissible.Quotient

/-!
# Finiteness of central translations

Let `M` be a `(𝔤, K)`-module with a commuting action `A` of a group `G`, as the space of
automorphic forms on a reductive group is with `G` the finite adelic points. The centre of the
adelic group acts on automorphic forms by translation, and this action `C` commutes with `𝔤`, `K`
and `G`. It does not act by scalars in general, even up to finite sums: on `GL₁` the function
`log |x|` satisfies `log |x z| = log |x| + log |z|`.

This file shows that the translates of a vector under `C` nevertheless span a finite-dimensional
space. The vector `v` has to be fixed by a subgroup `J` of `G` and killed by an ideal of finite
codimension in the centre `Z(U(𝔤))`, and the vectors with these two properties, for a given ideal,
have to contain each `K`-type with finite multiplicity. For automorphic forms this is the finiteness
theorem of Harish-Chandra. The translates of `v` share its level and its `K`-types, and one ideal of
finite codimension kills them all.

For the resulting decomposition of `M` into joint generalized eigenspaces of `C`, over an
algebraically closed field and for commuting operators, see
`TauCeti.GKModule.CommutingAction.isInternal_genWeightSubmodule`, in
`TauCeti/RepresentationTheory/GKModule/CommutingAction/GenWeight.lean`.

The acting object `H` is any monoid. In the application it is the group of adelic points of the
centre, which acts at infinity too, so it need not act through `G`.

## Main statements

* `TauCeti.GKModule.CommutingAction.isGFinite_of_isCenterFinite`: the translates of one vector under
  a commuting action span a finite-dimensional space.
* `TauCeti.GKModule.CommutingAction.isGFinite_of_isSmooth`: the same for every vector finite
  under `Z(U(𝔤))`, when the action of `G` is smooth.

## References

* A. Borel and H. Jacquet, *Automorphic forms and automorphic representations*,
  Proc. Sympos. Pure Math. 33, Part 1 (1979), §4.3, p. 195.
-/

public section

namespace TauCeti.GKModule.CommutingAction

open Module Representation _root_.TauCeti.UniversalEnvelopingAlgebra

variable {k 𝔤 K : Type*} [Field k] [LieRing 𝔤] [LieAlgebra k 𝔤]
  {V : Type*} [AddCommGroup V] [Module k V] [LieRingModule 𝔤 V] [LieModule k 𝔤 V]

local notation "Z" => Subalgebra.center k (UniversalEnvelopingAlgebra k 𝔤)

variable [Group K] {Ad : Representation k K 𝔤} [IsLieAction Ad] {M : GKModule Ad V}
  {G H : Type*} [Group G] [Monoid H] {A : CommutingAction M G} {C : CommutingAction M H}

/-- **Finiteness of central translations.** Let `C` be an action on a `(𝔤, K)`-module that commutes
with the action `A` of `G`. Let `v` be fixed by the subgroup `J` of `G` and killed by an ideal of
finite codimension in `Z(U(𝔤))`. Suppose that for every such ideal `I`, each `K`-stable space of
vectors fixed by `J` and killed by `I` has finite multiplicities. Then the translates of `v` under
`C` span a finite-dimensional space. -/
theorem isGFinite_of_isCenterFinite {J : Subgroup G} (hc : ∀ h g, Commute (C.ρ h) (A.ρ g))
    (hfin : ∀ I : Ideal Z, Module.Finite k (Z ⧸ I) → ∀ P : Subrepresentation M.ρ,
      (∀ w ∈ P, w ∈ A.invariants J ∧ ∀ z ∈ I, centralAction k 𝔤 V z w = 0) →
        HasFiniteMultiplicities P.toRepresentation)
    {v : V} (hJ : v ∈ A.invariants J) (hv : IsCenterFinite k 𝔤 v) : C.ρ.IsGFinite v := by
  obtain ⟨I, hI, hvI⟩ := exists_mem_killedInvariants hJ (M.isCenterFinite_apply hv)
  refine (hfin I hI (A.killedInvariants J I) fun w hw ↦ ?_).isGFinite_of_commute
    (fun a h ↦ LinearMap.ext fun w ↦ (C.map_ρ h a w).symm) (M.isGFinite v) fun h ↦
      mem_killedInvariants.2 ⟨A.mem_invariants.2 fun g ↦ ?_, fun z hz a ↦ ?_⟩
  · exact ⟨(mem_killedInvariants.1 hw).1, fun z ↦ centralAction_eq_zero_of_mem_killedInvariants hw⟩
  · refine (DFunLike.congr_fun (hc h g) v).symm.trans (congrArg (C.ρ h) ?_)
    exact A.mem_invariants.1 hJ g
  · rw [← C.map_ρ, ← C.map_centralAction, (mem_killedInvariants.1 hvI).2 z hz, map_zero]

/-- **Finiteness of central translations** for a smooth action of a locally profinite group `G`: if
the vectors of each compact open level killed by each ideal of finite codimension have finite
multiplicities for `K`, then the translates of every vector that is finite under `Z(U(𝔤))` span a
finite-dimensional space, for every action commuting with `𝔤`, `K` and `G`. -/
theorem isGFinite_of_isSmooth [TopologicalSpace G] [NonarchimedeanGroup G]
    [WeaklyLocallyCompactSpace G] [A.ρ.IsSmooth] (hc : ∀ h g, Commute (C.ρ h) (A.ρ g))
    (hfin : ∀ J : OpenSubgroup G, IsCompact (J : Set G) → ∀ I : Ideal Z,
      Module.Finite k (Z ⧸ I) → ∀ P : Subrepresentation M.ρ,
        (∀ w ∈ P, w ∈ A.invariants J.toSubgroup ∧ ∀ z ∈ I, centralAction k 𝔤 V z w = 0) →
          HasFiniteMultiplicities P.toRepresentation)
    {v : V} (hv : IsCenterFinite k 𝔤 v) : C.ρ.IsGFinite v := by
  obtain ⟨J, hJ, hJv⟩ := isSmooth_iff_exists_isCompact_openSubgroup.1 ‹A.ρ.IsSmooth› v
  exact isGFinite_of_isCenterFinite hc (hfin J hJ) (A.mem_invariants.2 fun g ↦ hJv g.property) hv

end TauCeti.GKModule.CommutingAction
