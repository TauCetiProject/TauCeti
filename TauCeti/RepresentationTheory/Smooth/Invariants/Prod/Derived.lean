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
import TauCeti.Algebra.Homology.DerivedCategory.RightDerivedFunctor.Homology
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

The starting point is one smooth representation `V` of `G × J` and a subgroup `N` whose pro-order is
invertible in the coefficient ring `A`; for a `p`-adic group and `p` invertible in `A`, every
compact open `K` has an open normal pro-`p` subgroup `N`. Then the invariants `V^N` are exact in
`V`, but `V^K` need not be exact. If `V^N` is in the Serre class `P`, then so are all the derived
invariants `Hⁿ(K, V)`. The proof does not use the Hochschild–Serre spectral sequence
`H^i(K/N, V^N) ⇒ H^i(K, V)` itself, but the dimension shifting behind it: `V` embeds into the
induction from `N × J` to `K × J` of its restriction, which is acyclic and whose `N`-invariants
embed into a finite product of copies of `V^N` (see
`TauCeti.RepresentationTheory.Smooth.Invariants.Inflation.FiniteIndex`).

The hypercohomology spectral sequence extends this to bounded below complexes. For a complex the
condition on the pro-order of `N` is not needed, since `RΓ(N, L)` carries an action of the finite
group `K ⧸ N`, and `K` can be replaced by `K ⧸ N` and `N` by the trivial subgroup, whose invariants
are exact. This step does not use the product: it is carried out in
`TauCeti.RepresentationTheory.Smooth.Invariants.Level.FiniteIndex` for an open quotient map on an
open subgroup, which here is the projection `K × J → J`. The result on one representation `V` is the
case where `L` is `V` in degree `0`.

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

* `TauCeti.SmoothRep.prop_rightDerived_prodInvariantsFunctor_obj`: if `V^N` is in a Serre class,
  then so are the derived `K`-invariants of `V`.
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

universe w₁ w₂ w₃ u v

variable {A : Type u} [CommRing A] {G J : Type v} [Group G] [TopologicalSpace G]
  [Group J] [TopologicalSpace J] {K N : Subgroup G}

variable [SeparatelyContinuousMul G] [SeparatelyContinuousMul J]

/-- **Derived invariants of a complex modulo a Serre class.** Let `N ≤ K` be subgroups of `G` with
`N` open in `G` and normal of finite index in `K`, and let `L` be a complex of smooth
representations of `G × J` for which `RΓ(N, L)` is bounded below. If the cohomology of `RΓ(N, L)` is
in a Serre class `P` of smooth representations of `J`, then so is the cohomology of `RΓ(K, L)`.

Neither a bound on `L` nor a condition on the order of `N` is needed. -/
theorem homologyIn_rightDerivedFunctor_prodInvariantsFunctor_obj
    [HasDerivedCategory.{w₁} (SmoothRep.{max u v} A (G × J))]
    [HasDerivedCategory.{w₂} (SmoothRep.{max u v} A J)]
    (hNK : N ≤ K) (hN : IsOpen (N : Set G)) [(N.subgroupOf K).Normal] [(N.subgroupOf K).FiniteIndex]
    (P : ObjectProperty (SmoothRep.{max u v} A J)) [P.IsSerreClass]
    {L : DerivedCategory (SmoothRep.{max u v} A (G × J))} (a : ℤ)
    [((prodInvariantsFunctor A N J).rightDerivedFunctor.obj L).IsGE a]
    (hL : homologyIn P ((prodInvariantsFunctor A N J).rightDerivedFunctor.obj L)) :
    homologyIn P ((prodInvariantsFunctor A K J).rightDerivedFunctor.obj L) := by
  let e (M : Subgroup G) := (NatIso.rightDerivedFunctor
    (eqToIso (prodInvariantsFunctor_def.{max u v} A M J))).app L
  have : N.IsFiniteRelIndex K := Subgroup.isFiniteRelIndex_iff_finiteIndex.2 ‹_›
  have : ((N.prod (⊤ : Subgroup J)).subgroupOf (K.prod ⊤)).FiniteIndex :=
    Subgroup.isFiniteRelIndex_iff_finiteIndex.1 ⟨by
      simpa using Subgroup.relIndex_ne_zero (H := N) (K := K)⟩
  have := TStructure.t.isGE_of_iso (e N) a
  exact (homologyIn P).prop_of_iso (e K).symm <|
    homologyIn_rightDerivedFunctor_smoothLevelInvariantsFunctor_obj
      (K.isOpenQuotientMap_prodTopSnd J) (N.isOpenQuotientMap_prodTopSnd J)
      (Subgroup.prod_mono hNK le_rfl) (fun x ↦ by simp) (hN.prod isOpen_univ) P a
      ((homologyIn P).prop_of_iso (e N) hL)

/-- **Derived invariants of a smooth representation modulo a Serre class.** Let `N ≤ K` be subgroups
of `G` with `K` compact and `N` open in `G`, normal in `K` and of invertible pro-order in `A`. If
the `N`-invariants of a smooth representation `V` of `G × J` are in a Serre class `P` of smooth
representations of `J`, then so are all the derived `K`-invariants of `V`. -/
theorem prop_rightDerived_prodInvariantsFunctor_obj (hNK : N ≤ K) (hN : IsOpen (N : Set G))
    [(N.subgroupOf K).Normal] [CompactSpace K] (hU : HasUnitProOrder A N)
    (P : ObjectProperty (SmoothRep.{max u v} A J)) [P.IsSerreClass]
    (V : SmoothRep.{max u v} A (G × J)) (hV : P ((prodInvariantsFunctor A N J).obj V)) (n : ℕ) :
    P (((prodInvariantsFunctor A K J).rightDerived n).obj V) := by
  let : HasDerivedCategory (SmoothRep.{max u v} A (G × J)) := HasDerivedCategory.standard _
  let : HasDerivedCategory (SmoothRep.{max u v} A J) := HasDerivedCategory.standard _
  have : (N.subgroupOf K).FiniteIndex :=
    ⟨Subgroup.relIndex_ne_zero_of_isOpen_of_isCompact hN (isCompact_iff_compactSpace.2 ‹_›)⟩
  have : CompactSpace N :=
    Subgroup.compactSpace_of_le_of_isOpen_subgroupOf hNK (K.subgroupOf_isOpen N hN)
  have := preservesFiniteColimits_prodInvariantsFunctor.{max u v} (J := J) hU
  -- As the `N`-invariants are exact, `RΓ(N, V)` is `V^N` in degree `0`.
  let e : (prodInvariantsFunctor A N J).rightDerivedFunctor.obj ((singleFunctor _ 0).obj V) ≅
      (singleFunctor _ 0).obj ((prodInvariantsFunctor A N J).obj V) :=
    (prodInvariantsFunctor A N J).rightDerivedFunctorIsoMapDerivedCategory.app _ ≪≫
      ((prodInvariantsFunctor A N J).mapDerivedCategorySingleFunctor 0).app V
  have := TStructure.t.isGE_of_iso e.symm 0
  exact P.prop_of_iso (((prodInvariantsFunctor A K J).rightDerivedFunctorHomologyIso n).app V) <|
    (homologyIn_iff _).1 (homologyIn_rightDerivedFunctor_prodInvariantsFunctor_obj hNK hN P 0 <|
      (homologyIn P).prop_of_iso e.symm ((homologyIn_singleFunctor_obj_iff _ 0).2 hV)) n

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
    (hNK : N ≤ K) (hN : IsOpen (N : Set G)) [(N.subgroupOf K).Normal] [(N.subgroupOf K).FiniteIndex]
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
  have : (N.toSubgroup.subgroupOf K).FiniteIndex :=
    ⟨Subgroup.relIndex_ne_zero_of_isOpen_of_isCompact N.isOpen hK⟩
  exact isNoetherian_homology_rightDerivedFunctor_prodInvariantsFunctor_obj_of_le hNK' N.isOpen
    h𝒦 hc h𝒦A hAJ (hL N.toOpenSubgroup hNW) n

end TauCeti.SmoothRep
