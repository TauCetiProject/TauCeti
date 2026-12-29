/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Topology.Sheaves.KSheaf.StalkwiseVanishing

/-!
# Pure homotopy K-sheaves

A homotopy K-sheaf `F` of cochain complexes on a Hausdorff space `X`
(`TopCat.KPresheaf.IsHomotopyKSheaf`) is *pure* (Pardon, Definition A.5.1;
`TopCat.KPresheaf.IsPure`) if

* its stalks `F({x})` have cohomology only in degree `0`, and
* its cohomology is locally bounded below (`TopCat.KPresheaf.LocallyBoundedBelow`): every point
  has a neighbourhood `U` and an integer `N` such that `H^i(F(K)) = 0` for all compact `K ⊆ U` and
  all `i ≤ N`.

In Pardon's construction of virtual fundamental cycles, the partial virtual cochain complexes of a
locally orientable implicit atlas are pure, and purity is what identifies their cohomology with
Čech cohomology of the sheaf `H^0 F`. The first step is Pardon's Lemma A.5.3, proved here for
complexes of modules over a ring on a locally compact Hausdorff space: a pure homotopy K-sheaf has
no cohomology in negative degrees on any compact set (`TopCat.KPresheaf.IsPure.exactAt_of_neg`),
and its cohomology in degree `0` is a K-sheaf
(`TopCat.KPresheaf.IsPure.isKSheaf_homology_zero`). The first part is the stalkwise vanishing
criterion for homotopy K-sheaves with locally bounded below cohomology
(`TopCat.KPresheaf.IsHomotopyKSheaf.exactAt_of_forall_exactAt_singleton_of_le`) applied with
`n = -1`, and then Pardon's Lemma A.2.12 (`TopCat.KPresheaf.IsHomotopyKSheaf.isKSheaf_homology`)
applies in degree `0`.

Purity can be checked on the two pieces of a decomposition `X = U ∪ Z` into a locally closed set
`U` (for instance an open one) and a closed set `Z`: this is how a homotopy K-sheaf on a one-point
compactification `Z ∪ {∞}` is shown to be pure from its purity on `Z` and at `∞`. Pardon's
Lemma A.5.5 (`TopCat.KPresheaf.IsHomotopyKSheaf.isPure_of_isPure_pullback`) says that a homotopy
K-sheaf whose restrictions to `U` and to `Z` are pure is pure. The stalks are those of the
restrictions. For the local lower bound, the restrictions have no cohomology in negative degrees
by Lemma A.5.3, so the cohomology of `F(K)` vanishes in negative degrees on the compact sets `K`
inside `Z` and those disjoint from `Z`, and then on every compact set
(`TopCat.KPresheaf.IsHomotopyKSheaf.exactAt_of_forall_subset_or_disjoint`). Conversely, pullback
along an injective map, in particular restriction to `U` or to `Z`, preserves purity
(`TopCat.KPresheaf.IsPure.pullback`).

## Main definitions

* `TopCat.KPresheaf.IsPure`: pure homotopy K-sheaves.

## Main results

* `TopCat.KPresheaf.IsPure.exactAt_of_neg`, `TopCat.KPresheaf.IsPure.isKSheaf_homology_zero`:
  Pardon's Lemma A.5.3.
* `TopCat.KPresheaf.IsHomotopyKSheaf.isPure_of_isPure_pullback`: Pardon's Lemma A.5.5.
* `TopCat.KPresheaf.IsPure.pullback`: pullback along an injective map preserves purity.

## References

* J. Pardon, *An algebraic approach to virtual fundamental cycles on moduli spaces of
  pseudo-holomorphic curves*, Geom. Topol. 20 (2016), Appendix A.5, Definition A.5.1,
  Lemma A.5.3 and Lemma A.5.5.
-/

public section

open CategoryTheory Limits Opposite TopologicalSpace HomologicalComplex Topology

universe w v u

namespace TopCat.KPresheaf

variable {X : TopCat.{w}} [T2Space X]

section Abelian

variable {C : Type u} [Category.{v} C] [Abelian C]

/-- A K-presheaf `F` of cochain complexes on a Hausdorff space is *pure* (Pardon,
Definition A.5.1) if it is a homotopy K-sheaf, the cohomology of each stalk `F({x})` vanishes
outside degree `0`, and its cohomology is locally bounded below
(`TopCat.KPresheaf.LocallyBoundedBelow`). -/
structure IsPure (F : KPresheaf (CochainComplex C ℤ) X) : Prop extends F.IsHomotopyKSheaf where
  exactAt_singleton (x : X) {i : ℤ} (hi : i ≠ 0) : (F.obj (op {x})).ExactAt i
  locallyBoundedBelow : F.LocallyBoundedBelow

end Abelian

section Module

variable {R : Type w} [Ring R] [WeaklyLocallyCompactSpace X]

/-- **Pardon, Lemma A.5.3.** A pure homotopy K-sheaf of complexes of modules on a locally compact
Hausdorff space has no cohomology in negative degrees on any compact set. -/
theorem IsPure.exactAt_of_neg {F : KPresheaf (CochainComplex (ModuleCat.{w} R) ℤ) X}
    (hF : F.IsPure) (K : Compacts X) {i : ℤ} (hi : i < 0) : (F.obj (op K)).ExactAt i :=
  hF.exactAt_of_forall_exactAt_singleton_of_le hF.locallyBoundedBelow (n := -1) K
    (fun x _ _ hj ↦ hF.exactAt_singleton x (by omega)) (by omega)

/-- **Pardon, Lemma A.5.3.** The cohomology in degree `0` of a pure homotopy K-sheaf of complexes
of modules on a locally compact Hausdorff space, `K ↦ H^0(F(K))`, is a K-sheaf. -/
theorem IsPure.isKSheaf_homology_zero {F : KPresheaf (CochainComplex (ModuleCat.{w} R) ℤ) X}
    (hF : F.IsPure) : IsKSheaf (F ⋙ homologyFunctor (ModuleCat.{w} R) (ComplexShape.up ℤ) 0) :=
  IsHomotopyKSheaf.isKSheaf_homology F hF.toIsHomotopyKSheaf (neg_add_cancel 1) fun K ↦
    hF.exactAt_of_neg K (by omega)

omit [WeaklyLocallyCompactSpace X] in
/-- **Pardon, Lemma A.5.5.** Let `F` be a homotopy K-sheaf of complexes of modules on a locally
compact Hausdorff space `X`, and let `X = U ∪ Z` with `U` locally closed (for instance open) and
`Z` closed. If the restrictions of `F` to `U` and to `Z`, its pullbacks along the inclusions, are
pure, then `F` is pure. -/
theorem IsHomotopyKSheaf.isPure_of_isPure_pullback [LocallyCompactSpace X]
    {F : KPresheaf (CochainComplex (ModuleCat.{w} R) ℤ) X} (hF : F.IsHomotopyKSheaf)
    {U Z : Set X} (hU : IsLocallyClosed U) (hZ : IsClosed Z) (hUZ : U ∪ Z = Set.univ)
    (hFU : ((KPresheaf.pullback
      (ofHom ⟨Subtype.val, continuous_subtypeVal⟩ : of U ⟶ X)).obj F).IsPure)
    (hFZ : ((KPresheaf.pullback
      (ofHom ⟨Subtype.val, continuous_subtypeVal⟩ : of Z ⟶ X)).obj F).IsPure) :
    F.IsPure := by
  have : LocallyCompactSpace U := IsInducing.subtypeVal.locallyCompactSpace (by simpa using hU)
  have : LocallyCompactSpace Z := hZ.locallyCompactSpace
  -- the values of `F` on the compact subsets of a subspace `S` are those of its pullback to `S`
  have hres {S : Set X} (K : Compacts X) (hK : (K : Set X) ⊆ S) :
      ∃ K' : Compacts (of S), Compacts.map (ofHom ⟨Subtype.val, continuous_subtypeVal⟩ :
        of S ⟶ X) (ContinuousMap.continuous _) K' = K :=
    ⟨IsInducing.subtypeVal.preimageCompacts K.isCompact (by simpa using hK),
      Compacts.ext (by simpa [Compacts.coe_map] using hK)⟩
  refine ⟨hF, fun x i hi ↦ ?_,
    locallyBoundedBelow_iff.2 fun x ↦ ⟨Set.univ, Filter.univ_mem, -1, fun K _ i hi ↦ ?_⟩⟩
  · -- the stalk of `F` at a point of `U` or of `Z` is that of the restriction there
    obtain hx | hx := (Set.eq_univ_iff_forall.1 hUZ x)
    · simpa using hFU.exactAt_singleton ⟨x, hx⟩ hi
    · simpa using hFZ.exactAt_singleton ⟨x, hx⟩ hi
  · -- by Lemma A.5.3 the restrictions have no cohomology in negative degrees
    refine hF.exactAt_of_forall_subset_or_disjoint hZ (fun K hK i hi ↦ ?_) K hi
    obtain hK | hK := hK
    · obtain ⟨K', rfl⟩ := hres K hK
      simpa only [pullback_obj_obj, unop_op] using hFZ.exactAt_of_neg K' (by omega)
    · obtain ⟨K', rfl⟩ := hres K fun p hp ↦
        ((Set.eq_univ_iff_forall.1 hUZ p).resolve_right (Set.disjoint_left.1 hK hp))
      simpa only [pullback_obj_obj, unop_op] using hFU.exactAt_of_neg K' (by omega)

end Module

section Pullback

variable {C : Type u} [Category.{v} C] [Abelian C] [HasFilteredColimitsOfSize.{w, w} C]
  [AB5OfSize.{w, w} C] {Y : TopCat.{w}} [T2Space Y] [WeaklyLocallyCompactSpace Y]

/-- **Pullback along an injective map preserves purity.** If `X` is locally compact, `Y` is
Hausdorff and weakly locally compact, and `F` is a pure homotopy K-sheaf of cochain complexes on
`Y`, then its pullback `K ↦ F(f(K))` along an injective continuous map `f : X ⟶ Y` is pure. In
particular the restriction of a pure homotopy K-sheaf to an open or a closed subspace is pure. -/
theorem IsPure.pullback [LocallyCompactSpace X] {f : X ⟶ Y} (hf : Function.Injective f)
    {F : KPresheaf (CochainComplex C ℤ) Y} (hF : F.IsPure) :
    ((KPresheaf.pullback f).obj F).IsPure where
  toIsHomotopyKSheaf := hF.toIsHomotopyKSheaf.pullback hf
  exactAt_singleton x i hi := by
    simpa [Compacts.map_singleton] using hF.exactAt_singleton (f x) hi
  locallyBoundedBelow := hF.locallyBoundedBelow.pullback f

end Pullback

end TopCat.KPresheaf
