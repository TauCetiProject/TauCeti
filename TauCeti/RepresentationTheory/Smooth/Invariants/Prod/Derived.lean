/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.CategoryTheory.Preadditive.Compact.Basic
public import TauCeti.RepresentationTheory.Smooth.Invariants.Inflation.FiniteIndex
public import TauCeti.RepresentationTheory.Smooth.Invariants.Prod.Basic
import TauCeti.GroupTheory.Index.Pi
import TauCeti.RepresentationTheory.Smooth.Induction.Exact
import TauCeti.RepresentationTheory.Smooth.Noetherian.Cohomology
import TauCeti.RepresentationTheory.Smooth.Noetherian.Object
import TauCeti.RepresentationTheory.Smooth.Projective
import TauCeti.Topology.Algebra.Group.ContinuousAut.CompactOpenSubgroup
import TauCeti.Topology.Algebra.Group.OpenSubgroup.FiniteIndex

/-!
# Finiteness of the derived invariants of a subgroup of one factor of a product

Let `G` and `J` be topological groups, let `K` be a compact open subgroup of `G`, and let `N ≤ K` be
an open subgroup that is normal in `K` and has invertible pro-order in the coefficient ring `A`; for
a `p`-adic group and `p` invertible in `A`, every compact open `K` has an open normal pro-`p`
subgroup `N`. For a smooth representation `V` of `G × J` the invariants `V^N` are exact in `V`, but
`V^K` need not be exact. This file shows that every finiteness condition that defines a Serre class
of smooth representations of `J` nevertheless passes to the derived `K`-invariants. For instance,
for a bounded below complex, if the derived `N`-invariants are Noetherian as representations of `J`
in every cohomology degree, then so are the derived `K`-invariants.

Precisely, let `P` be a Serre class of smooth representations of `J`. If `V^N` is in `P`, then so
are all the derived invariants `Hⁿ(K, V)`. The proof does not use the Hochschild–Serre spectral
sequence `H^i(K/N, V^N) ⇒ H^i(K, V)` itself, but the dimension shifting behind it: `V` embeds into
the induction from `N × J` to `K × J` of its restriction, which is acyclic and whose `N`-invariants
embed into a finite product of copies of `V^N` (see
`TauCeti.RepresentationTheory.Smooth.Invariants.Inflation.FiniteIndex`). The hypercohomology
spectral sequence extends this to bounded below complexes.

For the class of Noetherian objects, and in combination with the finiteness of compact complexes
(`TauCeti.SmoothRep.bounded_inf_homologyIn_of_isCompactForCoproducts`), this gives the finite
generation over `A[J]` of the cohomology `Hⁿ(K, L)` for all compact open subgroups `K` of `G`. The
hypotheses are that `RΓ(N, L)` is compact for every open subgroup `N` of one compact open subgroup
of `G` of invertible pro-order, and that every open subgroup of `J` contains a compact open subgroup
`U` of invertible pro-order for which the permutation representation `A[J ⧸ U]` is Noetherian. This
is the argument that extends the finiteness theorem for the cohomology of local Shimura varieties
from pro-`p` levels to all levels.

The complexes are bounded below. For a general Serre class this cannot be dropped: for a finite
group `K` of prime order `ℓ`, the trivial groups `N` and `J` and a field `A` of characteristic `ℓ`,
let `L` be the product of the shifts `A[n]` over
all `n ≥ 0`, with the trivial action. Its cohomology is finite-dimensional in each degree, but
`H⁰(K, L)` is the product of the one-dimensional spaces `Hⁿ(K, A)` for all `n ≥ 0`.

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

universe w₁ w₂ u v

variable {A : Type u} [CommRing A] {G J : Type v} [Group G] [TopologicalSpace G]
  [Group J] [TopologicalSpace J] {K N : Subgroup G}

/-- For `N ≤ K`, the isomorphism from `N × J` to its copy in `K × J`. -/
private noncomputable def prodTopToSubgroupOf (hNK : N ≤ K) :
    N.prod (⊤ : Subgroup J) →ₜ* (N.prod (⊤ : Subgroup J)).subgroupOf (K.prod ⊤) :=
  (Subgroup.subgroupOfContinuousMulEquivOfLe
    (Subgroup.prod_mono hNK (le_refl (⊤ : Subgroup J)))).symm.toContinuousMonoidHom

/-- The isomorphism from `N × J` to its copy in `K × J` does not change elements of `G × J`. -/
private theorem coe_prodTopToSubgroupOf_apply (hNK : N ≤ K) (x : N.prod (⊤ : Subgroup J)) :
    ((prodTopToSubgroupOf hNK x).val : G × J) = x := by
  simp [prodTopToSubgroupOf]

/-- The invariants under the kernel of the projection to `J` agree for `N × J` and for its copy in
`K × J`. -/
private noncomputable def kerInvariantsFunctorSubgroupOfIso (hNK : N ≤ K) :
    kerInvariantsFunctor.{max u v} A _ (K.isOpenQuotientMap_prodTopSnd_comp_subtype J N) ≅
      resFunctor A (prodTopToSubgroupOf hNK) ⋙
        kerInvariantsFunctor A (N.prodTopSnd J) (N.isOpenQuotientMap_prodTopSnd J) :=
  have : IsIso (kerInvariantsFunctorToRes.{max u v} A _
      (K.isOpenQuotientMap_prodTopSnd_comp_subtype J N) (N.isOpenQuotientMap_prodTopSnd J)
      (prodTopToSubgroupOf hNK) (ContinuousMonoidHom.ext fun x ↦
        (K.prodTopSnd_apply (prodTopToSubgroupOf hNK x).val).trans
          ((congrArg Prod.snd (coe_prodTopToSubgroupOf_apply hNK x)).trans
            (N.prodTopSnd_apply x).symm))) := by
    refine isIso_kerInvariantsFunctorToRes A _ _ _ _ _ fun x hx ↦ ?_
    -- The element `y` of `N × J` and its image `x` are the same element of `G × J`.
    let y : N.prod (⊤ : Subgroup J) := ⟨x.val.val, x.property⟩
    exact ⟨y, (N.prodTopSnd_apply y).trans ((K.prodTopSnd_apply x.val).symm.trans hx),
      Subtype.ext (Subtype.ext (coe_prodTopToSubgroupOf_apply hNK y))⟩
  asIso (kerInvariantsFunctorToRes.{max u v} A _ _ _ _ _)

variable [SeparatelyContinuousMul G] [SeparatelyContinuousMul J]

/-- **Derived invariants of a smooth representation modulo a Serre class.** Let `N ≤ K` be subgroups
of `G` with `K` compact and `N` open in `G`, normal in `K` and of invertible pro-order in `A`. If
the `N`-invariants of a smooth representation `V` of `G × J` are in a Serre class `P` of smooth
representations of `J`, then so are all the derived `K`-invariants of `V`. -/
theorem prop_rightDerived_prodInvariantsFunctor_obj (hNK : N ≤ K) (hN : IsOpen (N : Set G))
    [(N.subgroupOf K).Normal] [CompactSpace K] (hU : HasUnitProOrder A N)
    (P : ObjectProperty (SmoothRep.{max u v} A J)) [P.IsSerreClass]
    (V : SmoothRep.{max u v} A (G × J)) (hV : P ((prodInvariantsFunctor A N J).obj V)) (n : ℕ) :
    P (((prodInvariantsFunctor A K J).rightDerived n).obj V) := by
  let H := (N.prod (⊤ : Subgroup J)).subgroupOf (K.prod ⊤)
  have : H.FiniteIndex := Subgroup.isFiniteRelIndex_iff_finiteIndex.1 ⟨by
    simpa using Subgroup.relIndex_ne_zero_of_isOpen_of_isCompact hN
      (isCompact_iff_compactSpace.2 ‹CompactSpace K›)⟩
  let ιK : K.prod (⊤ : Subgroup J) →ₜ* G × J := ⟨(K.prod ⊤).subtype, continuous_subtypeVal⟩
  let ιN : N.prod (⊤ : Subgroup J) →ₜ* G × J := ⟨(N.prod ⊤).subtype, continuous_subtypeVal⟩
  let ιH : H →ₜ* K.prod (⊤ : Subgroup J) := ⟨H.subtype, continuous_subtypeVal⟩
  let i : N.prod (⊤ : Subgroup J) →ₜ* H := prodTopToSubgroupOf hNK
  have hιi : ιK.comp (ιH.comp i) = ιN :=
    ContinuousMonoidHom.ext (coe_prodTopToSubgroupOf_apply hNK)
  let e := kerInvariantsFunctorSubgroupOfIso.{u, v} (A := A) (J := J) hNK
  have : CompactSpace N :=
    Subgroup.compactSpace_of_le_of_isOpen_subgroupOf hNK (K.subgroupOf_isOpen N hN)
  have := preservesFiniteColimits_kerInvariantsFunctor_prodTopSnd.{max u v} (J := J) hU
  have := preservesFiniteColimits_of_natIso e.symm
  let R := resFunctor.{max u v} A ιK
  have hR : R.PreservesInjectiveObjects := preservesInjectiveObjects_resFunctor.{u, v, u}
    ((Subgroup.isOpen_mono hNK hN).prod isOpen_univ)
  have : PreservesFiniteColimits (indFunctor.{u, v, u} A H) :=
    preservesFiniteColimits_indFunctor_of_isOpen
      (Subgroup.subgroupOf_isOpen _ _ (hN.prod isOpen_univ))
  -- Restriction to `N × J` is restriction through `K × J` and `H`.
  let c : (resFunctor A ιN).obj V ≅ (resFunctor A i).obj ((resFunctor A ιH).obj (R.obj V)) :=
    (resFunctorCongr A hιi).symm.app V ≪≫ (resFunctorCompIso A ιK (ιH.comp i)).symm.app V ≪≫
      (resFunctorCompIso A ιH i).symm.app (R.obj V)
  rw [prodInvariantsFunctor_def] at hV
  have h := prop_rightDerived_kerInvariantsFunctor_obj (K.isOpenQuotientMap_prodTopSnd J)
    (K.isOpenQuotientMap_prodTopSnd_comp_subtype J N) P (R.obj V)
    (P.prop_of_iso ((kerInvariantsFunctor A _ (N.isOpenQuotientMap_prodTopSnd J)).mapIso c ≪≫
      (e.app _).symm) hV) n
  exact P.prop_of_iso ((Functor.rightDerivedPrecompIso (prodInvariantsFunctor A K J) R _
    (eqToIso (prodInvariantsFunctor_def A K J)) n).app V).symm h

/-- **Derived invariants of a complex modulo a Serre class.** Let `N ≤ K` be subgroups of `G` with
`K` compact and `N` open in `G`, normal in `K` and of invertible pro-order in `A`, and let `L` be a
bounded below complex of smooth representations of `G × J`. If the cohomology of `RΓ(N, L)` is in a
Serre class `P` of smooth representations of `J`, then so is the cohomology of `RΓ(K, L)`. -/
theorem homologyIn_rightDerivedFunctor_prodInvariantsFunctor_obj
    [HasDerivedCategory.{w₁} (SmoothRep.{max u v} A (G × J))]
    [HasDerivedCategory.{w₂} (SmoothRep.{max u v} A J)]
    (hNK : N ≤ K) (hN : IsOpen (N : Set G))
    [(N.subgroupOf K).Normal] [CompactSpace K] (hU : HasUnitProOrder A N)
    (P : ObjectProperty (SmoothRep.{max u v} A J)) [P.IsSerreClass]
    {L : DerivedCategory (SmoothRep.{max u v} A (G × J))} (a : ℤ) [L.IsGE a]
    (hL : homologyIn P ((prodInvariantsFunctor A N J).rightDerivedFunctor.obj L)) :
    homologyIn P ((prodInvariantsFunctor A K J).rightDerivedFunctor.obj L) := by
  have : CompactSpace N :=
    Subgroup.compactSpace_of_le_of_isOpen_subgroupOf hNK (K.subgroupOf_isOpen N hN)
  have := preservesFiniteColimits_prodInvariantsFunctor.{max u v} (J := J) hU
  refine Functor.homologyIn_rightDerivedFunctor_obj (P := P.inverseImage
    (prodInvariantsFunctor A N J)) _
    (fun n V hV ↦ prop_rightDerived_prodInvariantsFunctor_obj hNK hN hU P V hV n) a
    ((homologyIn_iff L).2 fun n ↦ P.prop_of_iso ?_ ((homologyIn_iff _).1 hL n))
  exact (homologyFunctor _ n).mapIso
    ((prodInvariantsFunctor A N J).rightDerivedFunctorIsoMapDerivedCategory.app L) ≪≫
      ((prodInvariantsFunctor A N J).mapDerivedCategoryCompHomologyFunctorIso n).app L

/-- **Finiteness of derived invariants at one level.** Let `N ≤ K` be compact open subgroups of `G`
with `N` normal in `K` and of invertible pro-order in `A`, and let `L` be a bounded below complex of
smooth representations of `G × J`. Suppose that every open subgroup of `J` contains a member of a
family `𝒦` of compact open subgroups of invertible pro-order, and that the permutation
representations `A[J ⧸ U]` on the cosets of the members `U` of `𝒦` are Noetherian. If `RΓ(N, L)` is
a compact object of the derived category of smooth representations of `J`, then every cohomology
representation of `RΓ(K, L)` is a Noetherian `A[J]`-module, and in particular finitely generated. -/
theorem isNoetherian_homology_rightDerivedFunctor_prodInvariantsFunctor_obj_of_le
    [HasDerivedCategory.{w₁} (SmoothRep.{max u v} A (G × J))]
    [HasDerivedCategory.{max u v} (SmoothRep.{max u v} A J)]
    (hNK : N ≤ K) (hN : IsOpen (N : Set G))
    [(N.subgroupOf K).Normal] [CompactSpace K] (hU : HasUnitProOrder A N)
    {𝒦 : Set (OpenSubgroup J)} (h𝒦 : IsCoinitial 𝒦) (hc : ∀ U ∈ 𝒦, IsCompact (U : Set J))
    (h𝒦A : ∀ U ∈ 𝒦, HasUnitProOrder A U)
    (hAJ : ∀ U ∈ 𝒦, IsNoetherian A[J] (ofMulAction A J (J ⧸ (U : Subgroup J))).asModule)
    {L : DerivedCategory (SmoothRep.{max u v} A (G × J))} (a : ℤ) [L.IsGE a]
    (hL : IsCompactForCoproducts ((prodInvariantsFunctor A N J).rightDerivedFunctor.obj L))
    (n : ℤ) :
    IsNoetherian A[J] ((homologyFunctor _ n).obj
      ((prodInvariantsFunctor A K J).rightDerivedFunctor.obj L)).obj.ρ.asModule := by
  have h := (bounded_inf_homologyIn_of_isCompactForCoproducts h𝒦 hc h𝒦A
    (fun U hU𝒦 ↦ (isNoetherianObject_iff_isNoetherian_asModule _).2 (hAJ U hU𝒦)) hL).2
  exact (isNoetherianObject_iff_isNoetherian_asModule _).1 <| (isNoetherianObject.is_iff _).2 <|
    (homologyIn_iff _).1
      (homologyIn_rightDerivedFunctor_prodInvariantsFunctor_obj hNK hN hU _ a h) n

/-- **Finiteness of derived invariants at all compact open levels.** Let `L` be a bounded below
complex of smooth representations of `G × J`. Suppose that every open subgroup of `J` contains a
member of a family `𝒦` of compact open subgroups of invertible pro-order in `A`, and that the
permutation representations `A[J ⧸ U]` on the cosets of the members `U` of `𝒦` are Noetherian. Let
`W` be a compact open subgroup of `G` of invertible pro-order in `A`. If `RΓ(N, L)` is a compact
object of the derived category of smooth representations of `J` for every open subgroup `N` of `W`,
then for _every_ compact open subgroup `K` of `G` the cohomology representations of `RΓ(K, L)` are
Noetherian `A[J]`-modules, and in particular finitely generated.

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
    {L : DerivedCategory (SmoothRep.{max u v} A (G × J))} (a : ℤ) [L.IsGE a]
    {W : OpenSubgroup G} (hWc : IsCompact (W : Set G)) (hW : HasUnitProOrder A W)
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
  exact isNoetherian_homology_rightDerivedFunctor_prodInvariantsFunctor_obj_of_le hNK' N.isOpen
    (hW.mono_openSubgroup hWc hNW) h𝒦 hc h𝒦A hAJ a (hL N.toOpenSubgroup hNW) n

end TauCeti.SmoothRep
