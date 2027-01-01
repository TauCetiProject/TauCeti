/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RepresentationTheory.Smooth.Center.Basic
public import TauCeti.RepresentationTheory.Smooth.Induction.Parabolic
import TauCeti.RepresentationTheory.Smooth.Center.Functor
import TauCeti.RepresentationTheory.Smooth.CompactInduction.Coproducts

/-!
# Compatibility of central actions with parabolic induction

A central action on induced representations can be compared with the action on the inducing
representations by testing permutation representations of the Levi group. This applies the criterion
of `TauCeti.RepresentationTheory.Smooth.Center.Functor` to parabolic induction.

## Main results

* `TauCeti.SmoothCenter.app_parabolicInd_eq_map_iff`: for locally profinite groups and compact
  `G ⧸ P`, it suffices to test unnormalised induction along a continuous homomorphism `P →ₜ* M`
  on the permutation representations of compact open subgroups of `M`.

## References

* J. Bernstein and P. Deligne, *Le « centre » de Bernstein*, Proposition 2.11 and Théorème 2.13
  (central actions).
* W. Casselman, *Introduction to the theory of admissible representations of p-adic reductive
  groups*, §3.1 (parabolic induction).
-/

public section

open CategoryTheory Limits Representation

namespace TauCeti.SmoothCenter

universe u v

variable {A : Type u} [CommRing A] {M : Type v} [Group M] [TopologicalSpace M]

/-- For locally profinite groups and compact `H ⧸ P`, an element of the smooth centre of `H`
acts on unnormalised parabolic induction along `φ` by the image of a given element of the smooth
centre of `M` iff this holds for the permutation representations of compact open subgroups of
`M`. -/
theorem app_parabolicInd_eq_map_iff
    {H : Type v} [Group H] [TopologicalSpace H] [NonarchimedeanGroup H]
    [WeaklyLocallyCompactSpace H] [NonarchimedeanGroup M] [WeaklyLocallyCompactSpace M]
    {P : Subgroup H} [CompactSpace (H ⧸ P)] (z : SmoothCenter.{max u v} A H)
    (y : SmoothCenter.{max u v} A M) (φ : P →ₜ* M) :
    let F := SmoothRep.parabolicInd.{u, v, v, u} A P φ
    (∀ V, z.app (F.obj V) = F.map (y.app V)) ↔
      ∀ K : OpenSubgroup M, IsCompact (K : Set M) →
        let X := SmoothRep.of (ofMulAction A M (M ⧸ (K : Subgroup M)))
        z.app (F.obj X) = F.map (y.app X) := by
  let F := SmoothRep.parabolicInd.{u, v, v, u} A P φ
  have : ∀ I : Type (max u v), PreservesColimitsOfShape (Discrete I) F := fun I ↦ by
    have := SmoothRep.preservesColimitsOfShape_discrete_indFunctor.{max u v, u, u, v}
      (A := A) (H := P) I
    exact inferInstanceAs (PreservesColimitsOfShape (Discrete I)
      (SmoothRep.resFunctor A φ ⋙ SmoothRep.indFunctor.{u, v, u} A P))
  exact app_eq_map_iff_ofMulAction_quotient z y F (𝒦 := {K | IsCompact (K : Set M)})
    fun U ↦ (Subgroup.isOpen_iff_exists_isCompact_openSubgroup_le (U : Subgroup M)).1 U.isOpen

end TauCeti.SmoothCenter
