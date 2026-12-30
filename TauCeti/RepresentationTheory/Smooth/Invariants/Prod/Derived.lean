/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.CategoryTheory.Preadditive.Compact.Basic
public import TauCeti.RepresentationTheory.Smooth.Invariants.FiniteIndex
public import TauCeti.RepresentationTheory.Smooth.Invariants.Prod.Basic
import TauCeti.RepresentationTheory.Smooth.NoetherianCohomology
import TauCeti.RepresentationTheory.Smooth.Projective
import TauCeti.RepresentationTheory.Smooth.Subobject

/-!
# Finiteness of the derived invariants of a subgroup of one factor of a product

Let `G` and `J` be topological groups, let `K` be a compact open subgroup of `G`, and let `N ≤ K` be
an open subgroup that is normal in `K` and has invertible pro-order in the coefficient ring `A`; for
a `p`-adic group and `p` invertible in `A`, every compact open `K` has an open normal pro-`p`
subgroup `N`. For a smooth representation `V` of `G × J` the invariants `V^N` are exact in `V`, but
`V^K` is not. This file shows that finiteness of the derived `N`-invariants as representations of
`J` nevertheless passes to the derived `K`-invariants, cohomology degree by cohomology degree.

Precisely, let `P` be a Serre class of smooth representations of `J`. If `V^N` is in `P`, then so
are all the derived invariants `Hⁿ(K, V)`. The proof does not use the Hochschild–Serre spectral
sequence `H^i(K/N, V^N) ⇒ H^i(K, V)` itself, but the dimension shifting behind it: `V` embeds into
the induction from `N × J` to `K × J` of its restriction, which is acyclic and whose `N`-invariants
embed into a finite product of copies of `V^N` (see
`TauCeti.RepresentationTheory.Smooth.Invariants.FiniteIndex`). The hypercohomology spectral sequence
extends this to bounded below complexes.

For the class of Noetherian objects, and in combination with the finiteness of compact complexes
(`TauCeti.SmoothRep.bounded_inf_homologyIn_of_isCompactForCoproducts`), this gives the finite
generation over `A[J]` of the cohomology `Hⁿ(K, L)` for all compact open subgroups `K`, once
`RΓ(N, L)` is compact for the subgroups `N` of invertible pro-order. This is the argument that
extends the finiteness theorem for the cohomology of local Shimura varieties from pro-`p` levels to
all levels.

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
  [SeparatelyContinuousMul G] [Group J] [TopologicalSpace J] [SeparatelyContinuousMul J]
  {K N : Subgroup G}

/-- **Derived invariants of a smooth representation modulo a Serre class.** Let `N ≤ K` be subgroups
of `G` with `K` compact and `N` open in `G`, normal in `K` and of invertible pro-order in `A`. If
the `N`-invariants of a smooth representation `V` of `G × J` are in a Serre class `P` of smooth
representations of `J`, then so are all the derived `K`-invariants of `V`. -/
theorem prop_rightDerived_prodInvariantsFunctor_obj (hNK : N ≤ K) (hN : IsOpen (N : Set G))
    [(N.subgroupOf K).Normal] [CompactSpace K] (hU : HasUnitProOrder A N)
    (P : ObjectProperty (SmoothRep.{max u v} A J)) [P.IsSerreClass]
    (V : SmoothRep.{max u v} A (G × J)) (hV : P ((prodInvariantsFunctor A N J).obj V)) (n : ℕ) :
    P (((prodInvariantsFunctor A K J).rightDerived n).obj V) := by
  -- The subgroup `N × J` of `K × J`.
  let q : K.prod (⊤ : Subgroup J) →* K :=
    ((MonoidHom.fst G J).comp (K.prod ⊤).subtype).codRestrict K fun x ↦ x.property.1
  let H : Subgroup (K.prod (⊤ : Subgroup J)) := (N.subgroupOf K).comap q
  have hNK' : IsOpen (N.subgroupOf K : Set K) := hN.preimage continuous_subtypeVal
  have : Finite (K ⧸ N.subgroupOf K) := Subgroup.quotient_finite_of_isOpen _ hNK'
  have : (N.subgroupOf K).FiniteIndex := Subgroup.finiteIndex_of_finite_quotient
  have hH : IsOpen (H : Set (K.prod (⊤ : Subgroup J))) :=
    hNK'.preimage ((continuous_fst.comp continuous_subtypeVal).subtype_mk _ : Continuous q)
  -- The projection `N × J → J` factors through `i : N × J → H`, an isomorphism.
  let i : N.prod (⊤ : Subgroup J) →ₜ* H :=
    { toFun x := ⟨⟨x.val, ⟨hNK x.property.1, trivial⟩⟩, x.property.1⟩
      map_one' := rfl
      map_mul' _ _ := rfl }
  have hφH : IsOpenQuotientMap
      ((K.prodTopSnd J).comp (⟨H.subtype, continuous_subtypeVal⟩ : H →ₜ* _)) :=
    ⟨fun j ↦ ⟨i ⟨(1, j), ⟨N.one_mem, trivial⟩⟩, rfl⟩, map_continuous _,
      (K.isOpenQuotientMap_prodTopSnd J).isOpenMap.comp hH.isOpenMap_subtypeVal⟩
  have hi : IsIso (kerInvariantsFunctorToRes.{max u v} A _ hφH (N.isOpenQuotientMap_prodTopSnd J)
      i rfl) := by
    refine isIso_kerInvariantsFunctorToRes A _ hφH _ i rfl fun x hx ↦ ?_
    exact ⟨⟨x.val.val, ⟨x.property, trivial⟩⟩, hx, rfl⟩
  let e := asIso (kerInvariantsFunctorToRes.{max u v} A _ hφH (N.isOpenQuotientMap_prodTopSnd J)
    i rfl)
  have : CompactSpace N := isCompact_iff_compactSpace.1 <|
    (isCompact_iff_compactSpace.2 ‹_›).of_isClosed_subset (N.isClosed_of_isOpen hN) hNK
  have := preservesFiniteColimits_kerInvariantsFunctor_prodTopSnd.{max u v} (J := J) hU
  have := preservesFiniteColimits_of_natIso e.symm
  have hKJ : IsOpen (K.prod (⊤ : Subgroup J) : Set (G × J)) :=
    (Subgroup.isOpen_mono hNK hN).prod isOpen_univ
  let R := resFunctor.{max u v} A
    (⟨(K.prod (⊤ : Subgroup J)).subtype, continuous_subtypeVal⟩ : _ →ₜ* G × J)
  have hR : R.PreservesInjectiveObjects := preservesInjectiveObjects_resFunctor.{u, v, u} hKJ
  have h := prop_rightDerived_kerInvariantsFunctor_obj (K.isOpenQuotientMap_prodTopSnd J) hφH hH P
    (R.obj V) (P.prop_of_iso (e.app _).symm hV) n
  exact P.prop_of_iso ((Functor.rightDerivedPrecompIso (prodInvariantsFunctor A K J) R _
    (Iso.refl _) n).app V).symm h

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
  have : CompactSpace N := isCompact_iff_compactSpace.1 <|
    (isCompact_iff_compactSpace.2 ‹_›).of_isClosed_subset (N.isClosed_of_isOpen hN) hNK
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
smooth representations of `G × J`. Suppose that the permutation representations `A[J ⧸ U]` on the
cosets of the compact open subgroups `U` of invertible pro-order in `J` are Noetherian. If
`RΓ(N, L)` is a compact object of the derived category of smooth representations of `J`, then every
cohomology representation of `RΓ(K, L)` is a Noetherian `A[J]`-module, and in particular finitely
generated. -/
theorem isNoetherian_homology_rightDerivedFunctor_prodInvariantsFunctor_obj_of_le
    [HasDerivedCategory.{w₁} (SmoothRep.{max u v} A (G × J))]
    [HasDerivedCategory.{max u v} (SmoothRep.{max u v} A J)]
    (hNK : N ≤ K) (hN : IsOpen (N : Set G))
    [(N.subgroupOf K).Normal] [CompactSpace K] (hU : HasUnitProOrder A N)
    (hJ : HasCofinalUnitProOrder A J)
    (hAJ : ∀ U : OpenSubgroup J, IsCompact (U : Set J) → HasUnitProOrder A U →
      IsNoetherian A[J] (ofMulAction A J (J ⧸ (U : Subgroup J))).asModule)
    {L : DerivedCategory (SmoothRep.{max u v} A (G × J))} (a : ℤ) [L.IsGE a]
    (hL : IsCompactForCoproducts ((prodInvariantsFunctor A N J).rightDerivedFunctor.obj L))
    (n : ℤ) :
    IsNoetherian A[J] ((homologyFunctor _ n).obj
      ((prodInvariantsFunctor A K J).rightDerivedFunctor.obj L)).obj.ρ.asModule := by
  have h := (bounded_inf_homologyIn_of_isCompactForCoproducts
    (𝒦 := {U : OpenSubgroup J | IsCompact (U : Set J) ∧ HasUnitProOrder A U})
    (fun U ↦ (hJ.exists_le U).imp fun _ h ↦ ⟨⟨h.1, h.2.1⟩, h.2.2⟩) (fun _ h ↦ h.1)
    (fun _ h ↦ h.2) (fun U h ↦ (isNoetherianObject_iff_isNoetherian_asModule _).2 ?_) hL).2
  · exact (isNoetherianObject_iff_isNoetherian_asModule _).1 <| (isNoetherianObject.is_iff _).2 <|
      (homologyIn_iff _).1
        (homologyIn_rightDerivedFunctor_prodInvariantsFunctor_obj hNK hN hU _ a h) n
  · exact hAJ U h.1 h.2

/-- **Finiteness of derived invariants at all compact open levels.** Let `L` be a bounded below
complex of smooth representations of `G × J`, where the compact open subgroups of invertible
pro-order in `A` form neighbourhood bases of `1` in `G` and in `J`, and suppose that the permutation
representations `A[J ⧸ U]` for such subgroups `U` of `J` are Noetherian. If `RΓ(N, L)` is a compact
object of the derived category of smooth representations of `J` for every compact open subgroup `N`
of `G` of invertible pro-order, then for _every_ compact open subgroup `K` of `G` the cohomology
representations of `RΓ(K, L)` are Noetherian `A[J]`-modules, and in particular finitely
generated.

This is the passage to all levels in the finiteness of the cohomology of local Shimura varieties in
Fargues and Scholze, *Geometrization of the local Langlands correspondence*, Theorem IX.3.1, where
`G` is a `p`-adic group, `p` is invertible in `A` and the subgroups `N` are pro-`p`. At a level `K`
whose pro-order is not invertible, `RΓ(K, L)` need not be compact. -/
theorem isNoetherian_homology_rightDerivedFunctor_prodInvariantsFunctor_obj
    [HasDerivedCategory.{w₁} (SmoothRep.{max u v} A (G × J))]
    [HasDerivedCategory.{max u v} (SmoothRep.{max u v} A J)]
    (hG : HasCofinalUnitProOrder A G) (hJ : HasCofinalUnitProOrder A J)
    (hAJ : ∀ U : OpenSubgroup J, IsCompact (U : Set J) → HasUnitProOrder A U →
      IsNoetherian A[J] (ofMulAction A J (J ⧸ (U : Subgroup J))).asModule)
    {L : DerivedCategory (SmoothRep.{max u v} A (G × J))} (a : ℤ) [L.IsGE a]
    (hL : ∀ N : OpenSubgroup G, IsCompact (N : Set G) → HasUnitProOrder A N →
      IsCompactForCoproducts
        ((prodInvariantsFunctor A (N : Subgroup G) J).rightDerivedFunctor.obj L))
    (K : OpenSubgroup G) (hK : IsCompact (K : Set G)) (n : ℤ) :
    IsNoetherian A[J] ((homologyFunctor _ n).obj
      ((prodInvariantsFunctor A (K : Subgroup G) J).rightDerivedFunctor.obj L)).obj.ρ.asModule := by
  have : CompactSpace (K : Subgroup G) := isCompact_iff_compactSpace.1 hK
  -- An open normal subgroup `M` of `K` of invertible pro-order, and its image `N` in `G`.
  obtain ⟨M, hM⟩ := hG.exists_openNormalSubgroup hK
  let N : OpenSubgroup G := ⟨M.toSubgroup.map (K : Subgroup G).subtype, by
    exact K.isOpen.isOpenMap_subtypeVal _ M.isOpen⟩
  have hNK : (N : Subgroup G) ≤ K := Subgroup.map_subtype_le M.toSubgroup
  have hNM : (N : Subgroup G).subgroupOf K = M.toSubgroup :=
    Subgroup.comap_map_eq_self_of_injective (K : Subgroup G).subtype_injective _
  have hN : HasUnitProOrder A N :=
    (Subgroup.hasUnitProOrder_subgroupOf_iff hNK).1 (by rwa [hNM])
  have : ((N : Subgroup G).subgroupOf K).Normal := hNM ▸ M.isNormal'
  exact isNoetherian_homology_rightDerivedFunctor_prodInvariantsFunctor_obj_of_le hNK N.isOpen hN hJ
    hAJ a (hL N (hK.of_isClosed_subset N.isClosed hNK) hN) n

end TauCeti.SmoothRep
