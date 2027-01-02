/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.CategoryTheory.Abelian.GrothendieckCategory.EnoughInjectives
public import TauCeti.CategoryTheory.Preadditive.Compact.Basic
public import TauCeti.RepresentationTheory.Smooth.Invariants.Level.FiniteIndex
public import TauCeti.RepresentationTheory.Smooth.Invariants.Prod.Basic
import TauCeti.GroupTheory.Index.Pi
import TauCeti.RepresentationTheory.Smooth.Noetherian.Cohomology
import TauCeti.RepresentationTheory.Smooth.Noetherian.Object
import TauCeti.Topology.Algebra.Group.ContinuousAut.CompactOpenSubgroup
import TauCeti.Topology.Algebra.Group.OpenSubgroup.FiniteIndex

/-!
# Finiteness of the derived invariants of a subgroup of one factor of a product

Let `G` and `J` be topological groups, let `K` be a compact open subgroup of `G`, and let `N ≤ K` be
an open subgroup that is normal in `K`. Then `K ⧸ N` is finite. This file shows that every
finiteness condition that defines a Serre class of smooth representations of `J` passes from the
derived `N`-invariants to the derived `K`-invariants of a complex `L` of smooth representations of
`G × J`, if `RΓ(N, L)` is bounded below. For instance, if the cohomology representations of
`RΓ(N, L)` are Noetherian as representations of `J`, then so are those of `RΓ(K, L)`.

The group `K ⧸ N` acts on `RΓ(N, L)`, and `RΓ(K, L)` consists of the derived invariants of this
action. So `K` can be replaced by the finite group `K ⧸ N`, and `N` by the trivial subgroup, whose
invariants are exact. In particular no condition on the pro-order of `N` is needed. For the finite
group the proof uses the hypercohomology spectral sequence and, for one representation, dimension
shifting with induced representations, which replaces the Hochschild–Serre spectral sequence. This
argument does not use the product. It is carried out in
`TauCeti.RepresentationTheory.Smooth.Invariants.Level.FiniteIndex` for an open quotient map on an
open subgroup, which here is the projection `K × J → J`.

For one smooth representation `V` of `G × J` in degree `0`, suppose that the pro-order of `N` is
invertible in the coefficient ring `A`; for a `p`-adic group and `p` invertible in `A`, every
compact open `K` has an open normal pro-`p` subgroup `N`. Then the invariants `V^N` are exact in
`V`, so that `RΓ(N, V)` is `V^N`, but `V^K` need not be exact. If `V^N` is in the Serre class, then
so are all the derived invariants `Hⁿ(K, V)`.

For the class of Noetherian objects, and in combination with the finiteness of compact complexes
(`TauCeti.SmoothRep.bounded_inf_homologyIn_of_isCompactForCoproducts`), this gives the finite
generation over `A[J]` of the cohomology `Hⁿ(K, L)` for all compact open subgroups `K` of `G`. The
hypotheses are that `RΓ(N, L)` is compact for every sufficiently small open subgroup `N` of `G`, and
that every open subgroup of `J` contains a compact open subgroup `U` of invertible pro-order for
which the permutation representation `A[J ⧸ U]` is Noetherian. This is the argument that extends the
finiteness theorem for the cohomology of local Shimura varieties from pro-`p` levels to all levels.

For a general Serre class the bound on `RΓ(N, L)` cannot be dropped: for a finite group `K` of prime
order `ℓ`, the trivial groups `N` and `J` and a field `A` of characteristic `ℓ`, let `L` be the
product of the shifts `A[n]` over all `n ≥ 0`, with the trivial action. Its cohomology is
finite-dimensional in each degree, but `H⁰(K, L)` is the product of the one-dimensional spaces
`Hⁿ(K, A)` for all `n ≥ 0`.

## Main results

* `TauCeti.SmoothRep.prop_rightDerived_prodInvariantsFunctor_obj`: if the `N`-invariants are exact
  and `V^N` is in a Serre class, then so are the derived `K`-invariants of `V`.
* `TauCeti.SmoothRep.homologyIn_rightDerivedFunctor_prodInvariantsFunctor_obj`: if the cohomology
  of `RΓ(N, L)` is in a Serre class, then so is the cohomology of `RΓ(K, L)`.
* `TauCeti.SmoothRep.isNoetherian_homology_rightDerivedFunctor_prodInvariantsFunctor_obj_of_le`,
  `TauCeti.SmoothRep.isNoetherian_homology_rightDerivedFunctor_prodInvariantsFunctor_obj`:
  finiteness of the cohomology of `RΓ(K, L)`, at one level and at all compact open levels.

## References

* L. Fargues and P. Scholze, *Geometrization of the local Langlands correspondence*,
  Theorem IX.3.1.
* J.-P. Serre, *Galois cohomology*, Chapter I, §2.5, for dimension shifting with induced modules.
-/

public section

open CategoryTheory CategoryTheory.Limits Representation DerivedCategory
open scoped MonoidAlgebra

namespace TauCeti.SmoothRep

universe w₁ w₂ u v v'

variable {A : Type u} [CommRing A]

section SerreClass

variable {G : Type v} [Group G] [TopologicalSpace G] [SeparatelyContinuousMul G]
  {J : Type v'} [Group J] [TopologicalSpace J] [SeparatelyContinuousMul J] {K N : Subgroup G}

/-- **Derived invariants of a complex modulo a Serre class.** Let `N ≤ K` be subgroups of `G` with
`N` open in `G` and normal of finite index in `K`, and let `L` be a complex of smooth
representations of `G × J` for which `RΓ(N, L)` is bounded below. If the cohomology of `RΓ(N, L)` is
in a Serre class `P` of smooth representations of `J`, then so is the cohomology of `RΓ(K, L)`.

Neither a bound on `L` nor a condition on the order of `N` is needed. -/
theorem homologyIn_rightDerivedFunctor_prodInvariantsFunctor_obj
    [HasDerivedCategory.{w₁} (SmoothRep.{max u v v'} A (G × J))]
    [HasDerivedCategory.{w₂} (SmoothRep.{max u v v'} A J)]
    (hNK : N ≤ K) (hN : IsOpen (N : Set G)) [(N.subgroupOf K).Normal] [N.IsFiniteRelIndex K]
    (P : ObjectProperty (SmoothRep.{max u v v'} A J)) [P.IsSerreClass]
    {L : DerivedCategory (SmoothRep.{max u v v'} A (G × J))} (a : ℤ)
    [((prodInvariantsFunctor A N J).rightDerivedFunctor.obj L).IsGE a]
    (hL : homologyIn P ((prodInvariantsFunctor A N J).rightDerivedFunctor.obj L)) :
    homologyIn P ((prodInvariantsFunctor A K J).rightDerivedFunctor.obj L) := by
  let e (M : Subgroup G) := (NatIso.rightDerivedFunctor
    (eqToIso (prodInvariantsFunctor_def.{max u v v'} A M J))).app L
  have := TStructure.t.isGE_of_iso (e N) a
  exact (homologyIn P).prop_of_iso (e K).symm <|
    homologyIn_rightDerivedFunctor_smoothLevelInvariantsFunctor_obj
      (K.isOpenQuotientMap_prodTopSnd J) (N.isOpenQuotientMap_prodTopSnd J)
      (Subgroup.prod_mono hNK le_rfl) (fun x ↦ by simp) (hN.prod isOpen_univ) P a
      ((homologyIn P).prop_of_iso (e N) hL)

/-- **Derived invariants of a smooth representation modulo a Serre class.** Let `N ≤ K` be subgroups
of `G` with `N` open in `G` and normal of finite index in `K`, such that the `N`-invariants are
exact on smooth representations of `G × J`, for instance because `N` is compact of invertible
pro-order in `A` (`preservesFiniteColimits_prodInvariantsFunctor`). If the `N`-invariants of a
smooth representation `V` of `G × J` are in a Serre class `P` of smooth representations of `J`, then
so are all the derived `K`-invariants of `V`. -/
theorem prop_rightDerived_prodInvariantsFunctor_obj (hNK : N ≤ K) (hN : IsOpen (N : Set G))
    [(N.subgroupOf K).Normal] [N.IsFiniteRelIndex K]
    [PreservesFiniteColimits (prodInvariantsFunctor.{max u v v'} A N J)]
    (P : ObjectProperty (SmoothRep.{max u v v'} A J)) [P.IsSerreClass]
    (V : SmoothRep.{max u v v'} A (G × J)) (hV : P ((prodInvariantsFunctor A N J).obj V)) (n : ℕ) :
    P (((prodInvariantsFunctor A K J).rightDerived n).obj V) := by
  let e (M : Subgroup G) := eqToIso (prodInvariantsFunctor_def.{max u v v'} A M J)
  have : PreservesFiniteColimits (smoothLevelInvariantsFunctor.{max u v v'} A (N.prodTopSnd J)
      (N.isOpenQuotientMap_prodTopSnd J)) := preservesFiniteColimits_of_natIso (e N)
  exact P.prop_of_iso ((NatIso.rightDerived (e K) n).app V).symm <|
    prop_rightDerived_smoothLevelInvariantsFunctor_obj
      (K.isOpenQuotientMap_prodTopSnd J) (N.isOpenQuotientMap_prodTopSnd J)
      (Subgroup.prod_mono hNK le_rfl) (fun x ↦ by simp) (hN.prod isOpen_univ) P V
      (P.prop_of_iso ((e N).app V) hV) n

end SerreClass

section Noetherian

variable {G J : Type v} [Group G] [TopologicalSpace G] [SeparatelyContinuousMul G]
  [Group J] [TopologicalSpace J] [SeparatelyContinuousMul J] {K N : Subgroup G}

/-- **Finiteness of derived invariants at one level.** Let `N ≤ K` be open subgroups of `G` with `N`
normal of finite index in `K`, and let `L` be a complex of smooth representations of `G × J`.
Suppose that every open subgroup of `J` contains a member of a family `𝒦` of compact open subgroups
of invertible pro-order in `A`, and that the permutation representations `A[J ⧸ U]` on the cosets of
the members `U` of `𝒦` are Noetherian. If `RΓ(N, L)` is a compact object of the derived category of
smooth representations of `J`, then every cohomology representation of `RΓ(K, L)` is a Noetherian
`A[J]`-module, and in particular finitely generated. -/
theorem isNoetherian_homology_rightDerivedFunctor_prodInvariantsFunctor_obj_of_le
    [HasDerivedCategory.{w₁} (SmoothRep.{max u v} A (G × J))]
    [HasDerivedCategory.{max u v} (SmoothRep.{max u v} A J)]
    (hNK : N ≤ K) (hN : IsOpen (N : Set G)) [(N.subgroupOf K).Normal] [N.IsFiniteRelIndex K]
    {𝒦 : Set (OpenSubgroup J)} (h𝒦 : IsCoinitial 𝒦) (hc : ∀ U ∈ 𝒦, IsCompact (U : Set J))
    (h𝒦A : ∀ U ∈ 𝒦, HasUnitProOrder A U)
    (hAJ : ∀ U ∈ 𝒦, IsNoetherian A[J] (ofMulAction A J (J ⧸ (U : Subgroup J))).asModule)
    {L : DerivedCategory (SmoothRep.{max u v} A (G × J))}
    (hL : IsCompactForCoproducts ((prodInvariantsFunctor A N J).rightDerivedFunctor.obj L))
    (n : ℤ) :
    IsNoetherian A[J] ((homologyFunctor _ n).obj
      ((prodInvariantsFunctor A K J).rightDerivedFunctor.obj L)).obj.ρ.asModule := by
  obtain ⟨⟨⟨a, _⟩, -⟩, h⟩ := bounded_inf_homologyIn_of_isCompactForCoproducts h𝒦 hc h𝒦A
    (fun U hU𝒦 ↦ (isNoetherianObject_iff_isNoetherian_asModule _).2 (hAJ U hU𝒦)) hL
  exact (isNoetherianObject_iff_isNoetherian_asModule _).1 <| (isNoetherianObject.is_iff _).2 <|
    (homologyIn_iff _).1
      (homologyIn_rightDerivedFunctor_prodInvariantsFunctor_obj hNK hN _ a h) n

/-- **Finiteness of derived invariants at all compact open levels.** Let `L` be a complex of smooth
representations of `G × J`. Suppose that every open subgroup of `J` contains a member of a family
`𝒦` of compact open subgroups of invertible pro-order in `A`, and that the permutation
representations `A[J ⧸ U]` on the cosets of the members `U` of `𝒦` are Noetherian. Let `W` be an
open subgroup of `G`. If `RΓ(N, L)` is a compact object of the derived category of smooth
representations of `J` for every open subgroup `N` of `W`, then for _every_ compact open subgroup
`K` of `G` the cohomology representations of `RΓ(K, L)` are Noetherian `A[J]`-modules, and in
particular finitely generated.

This is the passage to all levels in the finiteness of the cohomology of local Shimura varieties in
Fargues and Scholze, *Geometrization of the local Langlands correspondence*, Theorem IX.3.1, where
`G` is a `p`-adic group and `p` is invertible in `A`. There `W` can be any pro-`p` compact open
subgroup, so that only the levels `N ≤ W`, which are pro-`p`, are needed. At a level `K` whose
pro-order is not invertible, `RΓ(K, L)` need not be compact. -/
theorem isNoetherian_homology_rightDerivedFunctor_prodInvariantsFunctor_obj
    [HasDerivedCategory.{w₁} (SmoothRep.{max u v} A (G × J))]
    [HasDerivedCategory.{max u v} (SmoothRep.{max u v} A J)]
    {𝒦 : Set (OpenSubgroup J)} (h𝒦 : IsCoinitial 𝒦) (hc : ∀ U ∈ 𝒦, IsCompact (U : Set J))
    (h𝒦A : ∀ U ∈ 𝒦, HasUnitProOrder A U)
    (hAJ : ∀ U ∈ 𝒦, IsNoetherian A[J] (ofMulAction A J (J ⧸ (U : Subgroup J))).asModule)
    {L : DerivedCategory (SmoothRep.{max u v} A (G × J))} {W : OpenSubgroup G}
    (hL : ∀ N : OpenSubgroup G, N ≤ W → IsCompactForCoproducts
      ((prodInvariantsFunctor A (N : Subgroup G) J).rightDerivedFunctor.obj L))
    (K : OpenSubgroup G) (hK : IsCompact (K : Set G)) (n : ℤ) :
    IsNoetherian A[J] ((homologyFunctor _ n).obj
      ((prodInvariantsFunctor A (K : Subgroup G) J).rightDerivedFunctor.obj L)).obj.ρ.asModule := by
  have : CompactSpace (K : Subgroup G) := isCompact_iff_compactSpace.1 hK
  -- An open subgroup `N` of `W ∩ K` that is normal in `K`.
  obtain ⟨N, hNW, hNK, hN⟩ := CompactOpenSubgroup.exists_le_conj_smul_eq ⟨K, hK⟩ W
  have hNK' : N.toSubgroup ≤ K := (CompactOpenSubgroup.toSubgroup_le _ _).2 hNK
  have : (N.toSubgroup.subgroupOf K).Normal :=
    (Subgroup.normal_subgroupOf_iff_le_normalizer hNK').2 fun k hk ↦
      ContinuousAut.conj_smul_compactOpenSubgroup_eq_self_iff_mem_normalizer.1 (hN k hk)
  have : N.toSubgroup.IsFiniteRelIndex K :=
    ⟨Subgroup.relIndex_ne_zero_of_isOpen_of_isCompact N.isOpen hK⟩
  exact isNoetherian_homology_rightDerivedFunctor_prodInvariantsFunctor_obj_of_le hNK' N.isOpen
    h𝒦 hc h𝒦A hAJ (hL N.toOpenSubgroup hNW) n

end Noetherian

end TauCeti.SmoothRep
