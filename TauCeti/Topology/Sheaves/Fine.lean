/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Category.ModuleCat.Sheaf
public import Mathlib.CategoryTheory.Limits.FunctorCategory.Shapes.Products
public import Mathlib.CategoryTheory.Limits.Lattice
public import Mathlib.CategoryTheory.Retract
public import Mathlib.CategoryTheory.Sites.GlobalSections
public import TauCeti.CategoryTheory.Limits.Shapes.BinaryProducts
public import TauCeti.Topology.Sheaves.Cohomology.Forget
public import TauCeti.Topology.Sheaves.Godement.Basic
import Mathlib.Algebra.Category.Grp.Zero
import Mathlib.CategoryTheory.Limits.Constructions.LimitsOfProductsAndEqualizers
import Mathlib.Topology.Sheaves.SheafCondition.UniqueGluing
import TauCeti.Algebra.Homology.ShortComplex.ShortExact
import TauCeti.CategoryTheory.Sites.Over.Basic
import TauCeti.CategoryTheory.Sites.SheafCohomology.LongExactSequence
import TauCeti.CategoryTheory.Thin
import TauCeti.Topology.Sheaves.Cohomology.Restriction
import TauCeti.Topology.Sheaves.Exact
import TauCeti.Topology.Sheaves.Flasque.Basic
import TauCeti.Topology.Sheaves.Gluing

/-!
# Fine sheaves are acyclic

A sheaf `F` on a topological space `X`, valued in a preadditive category, is *fine*
(`TopCat.Sheaf.IsFine`) if every open cover `U` of `X` admits a *sheaf partition of unity*
(`TopCat.Sheaf.IsPartitionOfUnity`): a family of sheaf endomorphisms `η i : F ⟶ F` such that each
`η i` vanishes on all opens inside an open `complSupport i` satisfying `U i ⊔ complSupport i = ⊤`,
and every point of `X` has an open neighbourhood `N` on which all `η i` outside a finite set `s`
vanish while `∑ i ∈ s, η i` acts as the identity on all opens inside `N`.

For sheaves of abelian groups on any topological space `X` (with no separation or paracompactness
assumptions on `X`), every fine sheaf has vanishing sheaf cohomology `CategoryTheory.Sheaf.H` in
every positive degree (`TopCat.Sheaf.subsingleton_H_succ_of_isFine`,
`TopCat.Sheaf.IsFine.subsingleton_H_of_pos`). For sheaves of modules over a commutative ring `R`,
fineness likewise forces the right derived global-section functors `RⁿΓ(F)` to vanish in every
positive degree (`TopCat.Sheaf.IsFine.isZero_rightDerived_Γ_succ`,
`TopCat.Sheaf.IsFine.isZero_rightDerived_Γ_of_pos`).

## Mathematical overview

Embed a sheaf `F` valued in an abelian category `C` (with colimits, products, and sheafification)
into its Godement sheaf `G⁰(F) = (godement C X).obj F` (`TauCeti.Topology.toGodement`), with
cokernel sheaf `Z¹(F)`. The Godement functor is additive (`TauCeti.Topology.additive_godement`) and
local (`TauCeti.Topology.godement_map_app_eq_zero_of_app_eq_zero`), so any sheaf partition of unity
on `F` pushes forward to `G⁰(F)` (`TauCeti.Topology.isPartitionOfUnity_godement_map`). By
naturality of `F ⟶ G⁰(F)` and the universal property of the cokernel, each of these endomorphisms
of `G⁰(F)` descends to an endomorphism of `Z¹(F)`. Since the cokernel projection restricts to an
epimorphism over every open, the local vanishing and sum-to-identity conditions descend too
(`CategoryTheory.Sheaf.app_eq_zero_of_epi_comp`), so these endomorphisms form a partition of unity
on `Z¹(F)`. In particular `Z¹(F)` is again fine when `F` is
(`TauCeti.Topology.isFine_cokernel_toGodement_app`).

Moreover, for sheaves of abelian groups, global sections `G⁰(F)(⊤) ⟶ Z¹(F)(⊤)` are surjective
whenever `F` is fine: any global section `z` of `Z¹(F)` lifts locally to `G⁰(F)`, extends from each
local neighbourhood to `⊤` because `G⁰(F)` is flasque (`TauCeti.Topology.isFlasque_godement_obj`),
and is reassembled by the induced partition of unity on `G⁰(F)`
(`TopCat.Sheaf.exists_gluing_finset_sum`, `TauCeti.Topology.surjective_cokernel_π_toGodement_top`).
Since `G⁰(F)` has no higher cohomology (`TauCeti.Topology.subsingleton_H_succ_of_isFlasque`),
dimension shifting along `0 ⟶ F ⟶ G⁰(F) ⟶ Z¹(F) ⟶ 0` proves `H¹(X, F) = 0` and inductively
`Hⁿ⁺²(X, F) ≅ Hⁿ⁺¹(X, Z¹(F)) = 0`.

A partition of unity `η` on a sheaf `F` of abelian groups, subordinate to `U`, also splits the
restriction maps of `F` to the members of `U`
(`TopCat.Sheaf.IsPartitionOfUnity.retractPiRestrict`). For sections `x i` of `F` over `U i ∩ W`, the
section `η i (x i)` vanishes near the points of `W` outside the support of `η i`, so it extends by
zero to `W`, and the extensions form a locally finite family with a sum over `W`. If the `x i` are
the restrictions of a section over `W`, the sum is that section. This follows
`TauCeti.smoothSheafModule.retractPiRestrict`, the case of the sheaf of smooth functions and a
smooth partition of unity, where the sum is formed pointwise; here it is formed by gluing sections.

## Main definitions

* `TopCat.Sheaf.IsPartitionOfUnity`: a sheaf partition of unity on `F` subordinate to an open
  cover `U`.
* `TopCat.Sheaf.IsFine`: class asserting that `F` admits a sheaf partition of unity subordinate to
  every open cover of `X`.
* `TopCat.Sheaf.IsPartitionOfUnity.retractPiRestrict`: a sheaf of abelian groups with a partition
  of unity subordinate to `U` is a retract of the product of its restrictions to the members of `U`.

## Main results

* `TopCat.Sheaf.IsPartitionOfUnity.exists_nhds_le_sum_eq_id`: small neighbourhoods on which a
  partition of unity is a finite sum of endomorphisms supported in members of the cover.
* `TopCat.Sheaf.IsPartitionOfUnity.retractPiRestrict_i_comp_π`,
  `TopCat.Sheaf.IsPartitionOfUnity.map_retractPiRestrict_r_app`: the inclusion of this retract is
  restriction, and its retraction is the locally finite sum `∑ᵢ η i (xᵢ)`.
* `TopCat.Sheaf.sum_sub_id_app_eq_zero_iff`: sectionwise evaluation of `∑ i ∈ s, η i - 𝟙 F`.
* `TopCat.Sheaf.IsFine.of_retract`, `TopCat.Sheaf.IsFine.of_iso`, and
  `TopCat.Sheaf.IsFine.of_isZero`: fineness is preserved by retracts and isomorphisms and holds for
  zero sheaves.
* `TopCat.Sheaf.isFine_sheafCompose`: postcomposing with an additive sheaf-preserving functor (such
  as forgetting an `R`-module structure) preserves fineness.
* `TauCeti.Topology.isFine_godement_obj` and `TauCeti.Topology.isFine_cokernel_toGodement_app`:
  for a fine sheaf `F`, both `G⁰(F)` and `Z¹(F)` are fine.
* `TopCat.Sheaf.subsingleton_H_succ_of_isFine` and `TopCat.Sheaf.IsFine.subsingleton_H_of_pos`:
  every fine abelian sheaf has vanishing cohomology `Sheaf.H` in positive degrees.
* `TopCat.Sheaf.IsFine.g_hom_app_top_surjective` and
  `TopCat.Sheaf.IsFine.shortExact_map_sheafSections_top`: global sections are exact on short exact
  sequences with fine kernel.
* `TopCat.Sheaf.IsFine.subsingleton_H'_of_sheafRestrict_of_pos`: positive-degree cohomology over an
  open subset `U` vanishes when `U.sheafRestrict.obj F` is fine.
* `TopCat.Sheaf.IsFine.isZero_rightDerived_Γ_succ` and
  `TopCat.Sheaf.IsFine.isZero_rightDerived_Γ_of_pos`: every fine sheaf of `R`-modules has vanishing
  derived global sections in positive degrees.

## References

* R. Godement, *Topologie algébrique et théorie des faisceaux*, Hermann, 1958, §3.7 and §4.4.
* R. O. Wells, *Differential Analysis on Complex Manifolds*, 3rd ed., Graduate Texts in
  Mathematics 65, Springer, 2008, Chapter II, §3.
* L. I. Nicolaescu, *Lectures on the Geometry of Manifolds*, 3rd ed., World Scientific, 2021,
  Example 7.5.31 and Proposition 7.5.32, p. 327.
-/

public noncomputable section

open CategoryTheory CategoryTheory.Limits Opposite TopologicalSpace

universe w v u

namespace TopCat.Sheaf

section Preadditive

variable {C : Type u} [Category.{v} C] [Preadditive C] {X : TopCat.{w}}

/-- A family of endomorphisms `η : ι → (F ⟶ F)` of a sheaf `F` on `X` is a *sheaf partition of
unity* subordinate to an indexed family of opens `U : ι → Opens X` if each `η i` vanishes on all
opens contained in an open `complSupport i` satisfying `U i ⊔ complSupport i = ⊤`, and every point
`x : X` has an open neighbourhood `N` on which all `η i` outside a finite set `s` vanish while
`∑ i ∈ s, η i` restricts to the identity on all opens contained in `N`. -/
def IsPartitionOfUnity (F : X.Sheaf C) {ι : Type*} (U : ι → Opens X) (η : ι → (F ⟶ F)) : Prop :=
  ∃ complSupport : ι → Opens X,
    (∀ i, U i ⊔ complSupport i = ⊤) ∧
    (∀ i ⦃W : Opens X⦄, W ≤ complSupport i → (η i).hom.app (op W) = 0) ∧
    ∀ x : X, ∃ N : Opens X, x ∈ N ∧ ∃ s : Finset ι,
      (∀ i, i ∉ s → N ≤ complSupport i) ∧
      ∀ ⦃W : Opens X⦄, W ≤ N → ∑ i ∈ s, (η i).hom.app (op W) = 𝟙 (F.obj.obj (op W))

/-- Unfolding `TopCat.Sheaf.IsPartitionOfUnity`. -/
theorem isPartitionOfUnity_iff {F : X.Sheaf C} {ι : Type*} {U : ι → Opens X}
    {η : ι → (F ⟶ F)} :
    F.IsPartitionOfUnity U η ↔
      ∃ complSupport : ι → Opens X,
        (∀ i, U i ⊔ complSupport i = ⊤) ∧
        (∀ i ⦃W : Opens X⦄, W ≤ complSupport i → (η i).hom.app (op W) = 0) ∧
        ∀ x : X, ∃ N : Opens X, x ∈ N ∧ ∃ s : Finset ι,
          (∀ i, i ∉ s → N ≤ complSupport i) ∧
          ∀ ⦃W : Opens X⦄, W ≤ N → ∑ i ∈ s, (η i).hom.app (op W) = 𝟙 (F.obj.obj (op W)) :=
  Iff.rfl

/-- A *fine sheaf* on a topological space `X` is a sheaf admitting a sheaf partition of unity
subordinate to every open cover of `X`. -/
class IsFine (F : X.Sheaf C) : Prop where
  exists_isPartitionOfUnity :
    ∀ ⦃ι : Type w⦄ (U : ι → Opens X), ⨆ i, U i = ⊤ →
      ∃ η : ι → (F ⟶ F), F.IsPartitionOfUnity U η

/-- Unfolding `TopCat.Sheaf.IsFine`. -/
theorem isFine_iff (F : X.Sheaf C) :
    F.IsFine ↔ ∀ ⦃ι : Type w⦄ (U : ι → Opens X), ⨆ i, U i = ⊤ →
      ∃ η : ι → (F ⟶ F), F.IsPartitionOfUnity U η :=
  ⟨fun h ↦ h.exists_isPartitionOfUnity, fun h ↦ ⟨h⟩⟩

namespace IsPartitionOfUnity

/-- Enlarging the members of the cover preserves subordination of a sheaf partition of unity. -/
theorem mono {F : X.Sheaf C} {ι : Type*} {U U' : ι → Opens X} (hUU' : ∀ i, U i ≤ U' i)
    {η : ι → (F ⟶ F)} (hη : F.IsPartitionOfUnity U η) :
    F.IsPartitionOfUnity U' η := by
  obtain ⟨V, htop, hzero, hloc⟩ := hη
  refine ⟨V, fun i ↦ eq_top_iff.2 ?_, hzero, hloc⟩
  calc (⊤ : Opens X) = U i ⊔ V i := (htop i).symm
    _ ≤ U' i ⊔ V i := sup_le_sup_right (hUU' i) _

/-- Every point of an open `W` has a neighbourhood `N ≤ W` which lies in `U i` for the `i` of a
finite set `s`, while `η i` vanishes on the opens in `N` for all other `i`, and on which the sum of
the `η i` with `i ∈ s` is the identity. -/
theorem exists_nhds_le_sum_eq_id {F : X.Sheaf C} {ι : Type*} {U : ι → Opens X}
    {η : ι → (F ⟶ F)} (hη : F.IsPartitionOfUnity U η) {W : Opens X} {y : X} (hy : y ∈ W) :
    ∃ N ≤ W, y ∈ N ∧ ∃ s : Finset ι, (∀ i ∈ s, N ≤ U i) ∧
      (∀ i ∉ s, ∀ ⦃N' : Opens X⦄, N' ≤ N → (η i).hom.app (op N') = 0) ∧
      ∑ i ∈ s, (η i).hom.app (op N) = 𝟙 (F.obj.obj (op N)) := by
  classical
  obtain ⟨V, hV, hzero, hloc⟩ := hη
  obtain ⟨N₀, hyN₀, s₀, hs₀, hsum⟩ := hloc y
  let s := s₀.filter fun i ↦ y ∈ U i
  let N := N₀ ⊓ W ⊓ (s.inf U ⊓ (s₀ \ s).inf V)
  have hsV (i : ι) (hi : i ∉ s) : N ≤ V i := by
    by_cases hi₀ : i ∈ s₀
    · exact inf_le_right.trans (inf_le_right.trans
        (Finset.inf_le (Finset.mem_sdiff.2 ⟨hi₀, hi⟩)))
    · exact inf_le_left.trans (inf_le_left.trans (hs₀ i hi₀))
  refine ⟨N, inf_le_left.trans inf_le_right, ⟨⟨hyN₀, hy⟩, ?_, ?_⟩, s, fun i hi ↦
    inf_le_right.trans (inf_le_left.trans (Finset.inf_le hi)), fun i hi _ hN' ↦
      hzero i (hN'.trans (hsV i hi)), ?_⟩
  · rw [Opens.coe_finset_inf, Finset.inf_set_eq_iInter, Set.mem_iInter₂]
    exact fun i hi ↦ (Finset.mem_filter.1 hi).2
  · rw [Opens.coe_finset_inf, Finset.inf_set_eq_iInter, Set.mem_iInter₂]
    intro i hi
    obtain ⟨hi₀, his⟩ := Finset.mem_sdiff.1 hi
    have : y ∈ U i ⊔ V i := hV i ▸ Opens.mem_top y
    exact this.resolve_left fun h ↦ his (Finset.mem_filter.2 ⟨hi₀, h⟩)
  · rw [← hsum (inf_le_left.trans inf_le_left : N ≤ N₀)]
    exact Finset.sum_subset (Finset.filter_subset _ _) fun i _ hi ↦ hzero i (hsV i hi)

/-- Reindexing a sheaf partition of unity along an equivalence of index types. -/
theorem reindex {F : X.Sheaf C} {ι κ : Type*} (e : ι ≃ κ) {U : κ → Opens X}
    {η : ι → (F ⟶ F)} (hη : F.IsPartitionOfUnity (U ∘ e) η) :
    F.IsPartitionOfUnity U (η ∘ e.symm) := by
  obtain ⟨V, htop, hzero, hloc⟩ := hη
  refine ⟨V ∘ e.symm, fun k ↦ by simpa [Function.comp_apply] using htop (e.symm k),
    fun k W hW ↦ hzero (e.symm k) hW, fun x ↦ ?_⟩
  obtain ⟨N, hxN, s, hsV, hsum⟩ := hloc x
  refine ⟨N, hxN, s.map e.toEmbedding, fun k hk ↦ ?_, fun W hW ↦ ?_⟩
  · refine hsV (e.symm k) fun hmem ↦ hk ?_
    exact Finset.mem_map.2 ⟨e.symm k, hmem, by simp⟩
  · rw [Finset.sum_map]
    simpa [Function.comp_apply] using hsum hW

/-- Conjugating a sheaf partition of unity along a retraction gives a sheaf partition of unity on
the retract. -/
theorem retract {F G : X.Sheaf C} (r : Retract F G) {ι : Type*} {U : ι → Opens X}
    {η : ι → (G ⟶ G)} (hη : G.IsPartitionOfUnity U η) :
    F.IsPartitionOfUnity U (fun i ↦ r.i ≫ η i ≫ r.r) := by
  obtain ⟨V, htop, hzero, hloc⟩ := hη
  refine ⟨V, htop, fun i W hW ↦ ?_, fun x ↦ ?_⟩
  · rw [TopCat.Sheaf.comp_app, TopCat.Sheaf.comp_app, hzero i hW, zero_comp, comp_zero]
  · obtain ⟨N, hxN, s, hsV, hsum⟩ := hloc x
    refine ⟨N, hxN, s, hsV, fun W hW ↦ ?_⟩
    simp_rw [TopCat.Sheaf.comp_app, ← Preadditive.comp_sum, ← Preadditive.sum_comp, hsum hW,
      Category.id_comp, ← TopCat.Sheaf.comp_app, r.retract, TopCat.Sheaf.id_app]

/-- Transporting a sheaf partition of unity across a sheaf isomorphism. -/
theorem of_iso {F G : X.Sheaf C} (e : F ≅ G) {ι : Type*} {U : ι → Opens X}
    {η : ι → (F ⟶ F)} (hη : F.IsPartitionOfUnity U η) :
    G.IsPartitionOfUnity U (fun i ↦ e.inv ≫ η i ≫ e.hom) :=
  hη.retract ⟨e.inv, e.hom, e.inv_hom_id⟩

/-- Applying an additive sheaf-preserving functor carries a sheaf partition of unity to a sheaf
partition of unity. -/
theorem sheafCompose {D : Type*} [Category* D] [Preadditive D] (G : C ⥤ D) [G.Additive]
    [(Opens.grothendieckTopology X).HasSheafCompose G] {F : X.Sheaf C} {ι : Type*}
    {U : ι → Opens X} {η : ι → (F ⟶ F)} (hη : F.IsPartitionOfUnity U η) :
    TopCat.Sheaf.IsPartitionOfUnity
      ((CategoryTheory.sheafCompose (Opens.grothendieckTopology X) G).obj F) U
      (fun i ↦ (CategoryTheory.sheafCompose (Opens.grothendieckTopology X) G).map (η i)) := by
  obtain ⟨V, htop, hzero, hloc⟩ := hη
  -- `sheafCompose` is `ObjectProperty.lift` of postcomposition by `G`, so it acts sectionwise by
  -- `G.map`.
  have happ (i : ι) (W : Opens X) :
      ((CategoryTheory.sheafCompose (Opens.grothendieckTopology X) G).map (η i)).hom.app (op W) =
        G.map ((η i).hom.app (op W)) := rfl
  refine ⟨V, htop, fun i W hW ↦
    (happ i W).trans ((congrArg G.map (hzero i hW)).trans (G.map_zero _ _)), fun x ↦ ?_⟩
  obtain ⟨N, hxN, s, hsV, hsum⟩ := hloc x
  refine ⟨N, hxN, s, hsV, fun W hW ↦ ?_⟩
  have hsum' : ∑ i ∈ s, G.map ((η i).hom.app (op W)) = 𝟙 (G.obj (F.obj.obj (op W))) := by
    rw [← G.map_sum, hsum hW, CategoryTheory.Functor.map_id]
  exact (Finset.sum_congr rfl fun i _ ↦ happ i W).trans hsum'

end IsPartitionOfUnity

/-- A retract of a fine sheaf is fine. -/
theorem IsFine.of_retract {F G : X.Sheaf C} (r : Retract F G) [G.IsFine] : F.IsFine where
  exists_isPartitionOfUnity _ U hU := by
    obtain ⟨η, hη⟩ := IsFine.exists_isPartitionOfUnity (F := G) U hU
    exact ⟨fun i ↦ r.i ≫ η i ≫ r.r, hη.retract r⟩

/-- Fineness is invariant under isomorphism of sheaves. -/
theorem IsFine.of_iso {F G : X.Sheaf C} (e : F ≅ G) [F.IsFine] : G.IsFine :=
  IsFine.of_retract ⟨e.inv, e.hom, e.inv_hom_id⟩

/-- A zero sheaf is fine: the zero endomorphisms form a partition of unity for every cover. -/
theorem IsFine.of_isZero {F : X.Sheaf C} (hF : IsZero F) : F.IsFine where
  exists_isPartitionOfUnity _ _ _ :=
    ⟨fun _ ↦ 0, fun _ ↦ ⊤, fun _ ↦ sup_top_eq _,
      fun _ _ _ ↦ by simp,
      fun x ↦ ⟨⊤, Set.mem_univ x, ∅, fun _ _ ↦ le_top, fun W _ ↦ by
        simp [← TopCat.Sheaf.id_app, hF.eq_of_src (𝟙 F) (0 : F ⟶ F)]⟩⟩

/-- Postcomposing a fine sheaf with an additive sheaf-preserving functor produces a fine sheaf. -/
instance isFine_sheafCompose {D : Type*} [Category* D] [Preadditive D] (G : C ⥤ D) [G.Additive]
    [(Opens.grothendieckTopology X).HasSheafCompose G] (F : X.Sheaf C) [F.IsFine] :
    TopCat.Sheaf.IsFine ((CategoryTheory.sheafCompose (Opens.grothendieckTopology X) G).obj F) where
  exists_isPartitionOfUnity _ U hU := by
    obtain ⟨η, hη⟩ := IsFine.exists_isPartitionOfUnity (F := F) U hU
    exact ⟨_, hη.sheafCompose G⟩

/-- For a finite family of endomorphisms `η` of a sheaf `F` valued in a preadditive category,
`(∑ i ∈ s, η i) - 𝟙 F` vanishes on `W` if and only if `∑ i ∈ s, (η i).hom.app (op W)` is the
identity on `F(W)`. -/
theorem sum_sub_id_app_eq_zero_iff {F : X.Sheaf C} {ι : Type*} (s : Finset ι) (η : ι → (F ⟶ F))
    (W : Opens X) :
    ((∑ i ∈ s, η i) - 𝟙 F).hom.app (op W) = 0 ↔
      ∑ i ∈ s, (η i).hom.app (op W) = 𝟙 (F.obj.obj (op W)) := by
  rw [← InducedCategory.homAddEquiv_apply, map_sub, map_sum]
  simp [sub_eq_zero]

end Preadditive

/-! ### A sheaf with a partition of unity is a retract of its restrictions -/

section Retract

variable {X : TopCat.{u}} {F : X.Sheaf AddCommGrpCat.{v}} {ι : Type*} {U : ι → Opens X}
  {η : ι → (F ⟶ F)}

/-- The open `N ≤ W` lies in `U i` for the finitely many `i ∈ s`, and `η i` vanishes on it for the
others. Over such an `N`, the sum of a family `η i (x i)` with `x i` defined over `U i ∩ W` is the
finite sum over `s`. -/
private structure IsAdmissible (U : ι → Opens X) (η : ι → (F ⟶ F)) (W N : Opens X)
    (s : Finset ι) : Prop where
  le : N ≤ W
  le_of_mem : ∀ i ∈ s, N ≤ U i
  eq_zero : ∀ i ∉ s, ∀ ⦃N' : Opens X⦄, N' ≤ N → (η i).hom.app (op N') = 0

private lemma IsAdmissible.mono {W N N' : Opens X} {s : Finset ι} (h : IsAdmissible U η W N s)
    (hN : N' ≤ N) : IsAdmissible U η W N' s :=
  ⟨hN.trans h.le, fun i hi ↦ hN.trans (h.le_of_mem i hi), fun i hi _ hN' ↦
    h.eq_zero i hi (hN'.trans hN)⟩

variable [HasProduct fun i ↦ (prod.functor.obj (U i)).op ⋙ F.obj]

/-- The section `η i (x i)` over an open `N`, for a family `x` of sections over the opens
`U i ∩ W`. It is only meaningful if `N` lies in `U i ∩ W`, and is zero by convention otherwise. -/
private def glueTerm (η : ι → (F ⟶ F)) {W : Opens X}
    (x : (∏ᶜ fun i ↦ (prod.functor.obj (U i)).op ⋙ F.obj).obj (op W)) (N : Opens X) (i : ι) :
    F.obj.obj (op N) :=
  open scoped Classical in
  if h : N ≤ (U i ⨯ W : Opens X) then
    (η i).hom.app (op N) (F.obj.map (homOfLE h).op
      ((Pi.π (fun i ↦ (prod.functor.obj (U i)).op ⋙ F.obj) i).app (op W) x))
  else 0

section GlueTerm

variable {W N N' : Opens X} {i : ι} {s : Finset ι}
  (x : (∏ᶜ fun i ↦ (prod.functor.obj (U i)).op ⋙ F.obj).obj (op W))

private lemma glueTerm_of_le (h : N ≤ (U i ⨯ W : Opens X)) :
    glueTerm η x N i = (η i).hom.app (op N) (F.obj.map (homOfLE h).op
      ((Pi.π (fun i ↦ (prod.functor.obj (U i)).op ⋙ F.obj) i).app (op W) x)) :=
  dite_eq_left h

private lemma glueTerm_eq_zero (h : (η i).hom.app (op N) = 0) : glueTerm η x N i = 0 := by
  by_cases hN : N ≤ (U i ⨯ W : Opens X)
  · rw [glueTerm_of_le x hN, h]
    simp
  · exact dite_eq_right hN

private lemma le_prod (h : N ≤ U i) (h' : N ≤ W) : N ≤ (U i ⨯ W : Opens X) :=
  (prod.lift (homOfLE h) (homOfLE h')).le

private lemma glueTerm_add (y : (∏ᶜ fun i ↦ (prod.functor.obj (U i)).op ⋙ F.obj).obj (op W)) :
    glueTerm η (x + y) N i = glueTerm η x N i + glueTerm η y N i := by
  by_cases h : N ≤ (U i ⨯ W : Opens X)
  · simp only [glueTerm_of_le _ h, map_add]
  · simp only [glueTerm, dite_eq_right h, add_zero]

private lemma map_glueTerm (h : N' ≤ N) (hN : N ≤ (U i ⨯ W : Opens X)) :
    F.obj.map (homOfLE h).op (glueTerm η x N i) = glueTerm η x N' i := by
  rw [glueTerm_of_le x hN, glueTerm_of_le x (h.trans hN), ← NatTrans.naturality_apply]
  exact congrArg _ (F.obj.map_map_apply _ _ _ _)

private lemma glueTerm_map (g : N' ⟶ W) (hN : N ≤ U i) (hN' : N ≤ N') :
    glueTerm η ((∏ᶜ fun i ↦ (prod.functor.obj (U i)).op ⋙ F.obj).map g.op x) N i =
      glueTerm η x N i := by
  rw [glueTerm_of_le _ (le_prod hN hN'), glueTerm_of_le _ (le_prod hN (hN'.trans g.le)),
    ← ConcreteCategory.comp_apply ((∏ᶜ fun i ↦ (prod.functor.obj (U i)).op ⋙ F.obj).map g.op),
    NatTrans.naturality, ConcreteCategory.comp_apply]
  exact congrArg _ (F.obj.map_map_apply _ _ _ _)

/-- Restriction of the finite sum over an admissible open to a smaller one. -/
private lemma map_sum_glueTerm (h : IsAdmissible U η W N s) (hN : N' ≤ N) :
    F.obj.map (homOfLE hN).op (∑ i ∈ s, glueTerm η x N i) = ∑ i ∈ s, glueTerm η x N' i := by
  rw [map_sum]
  exact Finset.sum_congr rfl fun i hi ↦ map_glueTerm x hN (le_prod (h.le_of_mem i hi) h.le)

end GlueTerm

/-- The section `b` over `W` is the locally finite sum of the sections `η i (x i)`, each extended by
zero outside `U i`. -/
private def IsGlued (η : ι → (F ⟶ F)) {W : Opens X}
    (x : (∏ᶜ fun i ↦ (prod.functor.obj (U i)).op ⋙ F.obj).obj (op W)) (b : F.obj.obj (op W)) :
    Prop :=
  ∀ ⦃N : Opens X⦄ ⦃s : Finset ι⦄ (h : IsAdmissible U η W N s),
    F.obj.map (homOfLE h.le).op b = ∑ i ∈ s, glueTerm η x N i

variable [UnivLE.{u, v}]

/-- The locally finite sum of the sections `η i (x i)` exists and is unique. -/
private lemma IsPartitionOfUnity.existsUnique_isGlued (hη : F.IsPartitionOfUnity U η) (W : Opens X)
    (x : (∏ᶜ fun i ↦ (prod.functor.obj (U i)).op ⋙ F.obj).obj (op W)) : ∃! b, IsGlued η x b := by
  obtain ⟨b, hb, hb'⟩ := F.existsUnique_gluing'
    (fun p : {p : Opens X × Finset ι // IsAdmissible U η W p.1 p.2} ↦ p.val.1) W
    (fun p ↦ homOfLE p.property.le)
    (fun y hy ↦
      let ⟨N, hN, hyN, s, hs, hs', _⟩ := hη.exists_nhds_le_sum_eq_id hy
      Opens.mem_iSup.2 ⟨⟨(N, s), hN, hs, hs'⟩, hyN⟩)
    (fun p ↦ ∑ i ∈ p.val.2, glueTerm η x p.val.1 i)
    fun p q ↦ (map_sum_glueTerm x p.property inf_le_left).trans <|
      (Finset.sum_congr_of_eq_on_inter
        (fun i _ hi ↦ glueTerm_eq_zero x (q.property.eq_zero i hi inf_le_right))
        (fun i _ hi ↦ glueTerm_eq_zero x (p.property.eq_zero i hi inf_le_left))
        fun _ _ _ ↦ rfl).trans (map_sum_glueTerm x q.property inf_le_right).symm
  exact ⟨b, fun N s h ↦ hb ⟨(N, s), h⟩, fun b' h ↦ hb' b' fun p ↦ h p.property⟩

/-- The locally finite sums of the sections `η i (x i)`, as a morphism of presheaves. -/
private def IsPartitionOfUnity.glueHom (hη : F.IsPartitionOfUnity U η) :
    (∏ᶜ fun i ↦ (prod.functor.obj (U i)).op ⋙ F.obj) ⟶ F.obj where
  app W := AddCommGrpCat.ofHom <| AddMonoidHom.mk'
    (fun x ↦ (hη.existsUnique_isGlued W.unop x).choose) fun x y ↦
    ((hη.existsUnique_isGlued W.unop (x + y)).choose_spec.2 _ fun N s h ↦ by
      rw [map_add, (hη.existsUnique_isGlued W.unop x).choose_spec.1 h,
        (hη.existsUnique_isGlued W.unop y).choose_spec.1 h, ← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl fun i _ ↦ (glueTerm_add x y).symm).symm
  naturality W W' g := by
    ext x
    refine ((hη.existsUnique_isGlued W'.unop _).choose_spec.2 _ fun N s h ↦ ?_).symm
    have h' : IsAdmissible U η W.unop N s := ⟨h.le.trans g.unop.le, h.le_of_mem, h.eq_zero⟩
    refine (F.obj.map_map_apply g (homOfLE h.le).op (homOfLE h'.le).op _).trans ?_
    refine ((hη.existsUnique_isGlued W.unop x).choose_spec.1 h').trans ?_
    exact Finset.sum_congr rfl fun i hi ↦ (glueTerm_map x g.unop (h.le_of_mem i hi) h.le).symm

/-- The values of `glueHom` are the locally finite sums. -/
private lemma IsPartitionOfUnity.isGlued_glueHom (hη : F.IsPartitionOfUnity U η) (W : Opens X)
    (x : (∏ᶜ fun i ↦ (prod.functor.obj (U i)).op ⋙ F.obj).obj (op W)) :
    IsGlued η x (hη.glueHom.app (op W) x) :=
  (hη.existsUnique_isGlued W x).choose_spec.1

omit [UnivLE.{u, v}] in
/-- The component at `i` of the restrictions of a section over `W` is its restriction to
`U i ∩ W`. -/
private lemma π_app_lift_restrictionHom_app (W : Opens X) (t : F.obj.obj (op W)) (i : ι) :
    (Pi.π (fun i ↦ (prod.functor.obj (U i)).op ⋙ F.obj) i).app (op W)
      ((Pi.lift fun i ↦ TauCeti.CategoryTheory.Limits.prod.restrictionHom (U i) F.obj).app
        (op W) t) = F.obj.map (prod.snd : U i ⨯ W ⟶ W).op t := by
  rw [← ConcreteCategory.comp_apply, ← NatTrans.comp_app, Pi.lift_comp_π,
    TauCeti.CategoryTheory.Limits.prod.restrictionHom_app]

/-- **A sheaf with a partition of unity is a retract of the product of its restrictions** to the
members of the cover: the restrictions are split by the locally finite sum
`(xᵢ)ᵢ ↦ ∑ᵢ η i (xᵢ)`, with each term extended by zero. The two maps are described by
`retractPiRestrict_i_comp_π` and `map_retractPiRestrict_r_app`. -/
def IsPartitionOfUnity.retractPiRestrict (hη : F.IsPartitionOfUnity U η) :
    Retract F.obj (∏ᶜ fun i ↦ (prod.functor.obj (U i)).op ⋙ F.obj) where
  i := Pi.lift fun i ↦ TauCeti.CategoryTheory.Limits.prod.restrictionHom (U i) F.obj
  r := hη.glueHom
  retract := by
    ext W t
    induction W using Opposite.rec with | op W
    choose! N hN hyN s hs hs' hsum using fun y (hy : y ∈ W) ↦ hη.exists_nhds_le_sum_eq_id hy
    refine F.eq_of_locally_eq' (fun y : W ↦ N y) W (fun y ↦ homOfLE (hN y y.property))
      (fun y hy ↦ Opens.mem_iSup.2 ⟨⟨y, hy⟩, hyN y hy⟩) _ _ fun ⟨y, hy⟩ ↦ ?_
    have hsum' := congrArg (AddCommGrpCat.homAddEquiv · (F.obj.map (homOfLE (hN y hy)).op t))
      (hsum y hy)
    simp only [map_sum, sum_apply, AddCommGrpCat.homAddEquiv_apply] at hsum'
    rw [NatTrans.id_app, ConcreteCategory.id_apply]
    refine (hη.isGlued_glueHom W _ ⟨hN y hy, hs y hy, hs' y hy⟩).trans <|
      (Finset.sum_congr rfl fun i hi ↦ ?_).trans hsum'
    rw [glueTerm_of_le _ (le_prod (hs y hy i hi) (hN y hy))]
    exact congrArg ((η i).hom.app (op (N y))) <|
      (congrArg _ (π_app_lift_restrictionHom_app W t i)).trans
        (F.obj.map_map_apply _ _ (homOfLE (hN y hy)).op t)

/-- The inclusion of `retractPiRestrict` is restriction to the members of the cover. -/
@[reassoc (attr := simp)]
theorem IsPartitionOfUnity.retractPiRestrict_i_comp_π (hη : F.IsPartitionOfUnity U η) (i : ι) :
    hη.retractPiRestrict.i ≫ Pi.π (fun i ↦ (prod.functor.obj (U i)).op ⋙ F.obj) i =
      TauCeti.CategoryTheory.Limits.prod.restrictionHom (U i) F.obj :=
  Pi.lift_comp_π _ i

/-- The retraction of `retractPiRestrict` is the locally finite sum `∑ᵢ η i (xᵢ)`: over an open
`N ≤ W` which lies in `U i` for the `i` of a finite set `s`, and on which `η i` vanishes for the
others, it is the finite sum over `s`. The opens `N` of this kind cover `W`
(`IsPartitionOfUnity.exists_nhds_le_sum_eq_id`), so this determines the retraction. -/
theorem IsPartitionOfUnity.map_retractPiRestrict_r_app (hη : F.IsPartitionOfUnity U η)
    {W N : Opens X} (x : (∏ᶜ fun i ↦ (prod.functor.obj (U i)).op ⋙ F.obj).obj (op W)) (hN : N ≤ W)
    {s : Finset ι} (hs : ∀ i ∈ s, N ≤ U i)
    (hs' : ∀ i ∉ s, ∀ ⦃N' : Opens X⦄, N' ≤ N → (η i).hom.app (op N') = 0) :
    F.obj.map (homOfLE hN).op (hη.retractPiRestrict.r.app (op W) x) =
      ∑ i : s, (η i).hom.app (op N)
        (F.obj.map (prod.lift (homOfLE (hs i i.property)) (homOfLE hN)).op
          ((Pi.π (fun i ↦ (prod.functor.obj (U i)).op ⋙ F.obj) i).app (op W) x)) := by
  refine (hη.isGlued_glueHom W x ⟨hN, hs, hs'⟩).trans ?_
  rw [← Finset.sum_coe_sort]
  exact Finset.sum_congr rfl fun i _ ↦ glueTerm_of_le x (le_prod (hs i i.property) hN)

end Retract

end TopCat.Sheaf

/-! ### Godement functor, dimension shifting, and acyclicity -/

namespace TauCeti.Topology

section Abelian

variable {C : Type*} [Category.{u} C] [Abelian C] [HasColimits C] [HasProducts.{u} C]
  {X : TopCat.{u}}

/-- The Godement functor carries any sheaf partition of unity on `F` to a sheaf partition of unity
on `(godement C X).obj F`. -/
theorem isPartitionOfUnity_godement_map {F : X.Sheaf C} {ι : Type*}
    {U : ι → Opens X} {η : ι → (F ⟶ F)} (hη : F.IsPartitionOfUnity U η) :
    ((godement C X).obj F).IsPartitionOfUnity U
      (fun i ↦ (godement C X).map (η i)) := by
  obtain ⟨V, htop, hzero, hloc⟩ := hη
  refine ⟨V, htop, fun i W hW ↦ godement_map_app_eq_zero_of_app_eq_zero (η i) (hzero i) hW,
    fun x ↦ ?_⟩
  obtain ⟨N, hxN, s, hsV, hsum⟩ := hloc x
  refine ⟨N, hxN, s, hsV, fun W hW ↦ (TopCat.Sheaf.sum_sub_id_app_eq_zero_iff s _ W).1 ?_⟩
  have hδ : ∀ ⦃W' : Opens X⦄, W' ≤ N → ((∑ i ∈ s, η i) - 𝟙 F).hom.app (op W') = 0 :=
    fun W' hW' ↦ (TopCat.Sheaf.sum_sub_id_app_eq_zero_iff s η W').2 (hsum hW')
  have hGδ := godement_map_app_eq_zero_of_app_eq_zero ((∑ i ∈ s, η i) - 𝟙 F) hδ hW
  have hGmap : (godement C X).map ((∑ i ∈ s, η i) - 𝟙 F) =
      (∑ i ∈ s, (godement C X).map (η i)) - 𝟙 ((godement C X).obj F) := by
    rw [Functor.map_sub, Functor.map_sum, CategoryTheory.Functor.map_id]
  exact hGmap ▸ hGδ

/-- The Godement sheaf of a fine sheaf valued in an abelian category is fine. -/
instance isFine_godement_obj (F : X.Sheaf C) [F.IsFine] :
    ((godement C X).obj F).IsFine where
  exists_isPartitionOfUnity _ U hU := by
    obtain ⟨η, hη⟩ := TopCat.Sheaf.IsFine.exists_isPartitionOfUnity (F := F) U hU
    exact ⟨_, isPartitionOfUnity_godement_map hη⟩

section Sheafify

variable [HasSheafify (Opens.grothendieckTopology X) C]

/-- Given a sheaf partition of unity on `F`, its induced endomorphisms on the cokernel sheaf
`Z¹(F) = cokernel ((toGodement C X).app F)` form a sheaf partition of unity with the same support
complements and local neighbourhoods, compatible with the Godement partition of unity. -/
private theorem exists_cokernel_toGodement_partitionOfUnity
    {F : X.Sheaf C} {ι : Type*} {U : ι → Opens X} {η : ι → (F ⟶ F)}
    (hη : F.IsPartitionOfUnity U η) :
    let G := (godement C X).obj F
    let ιG := (toGodement C X).app F
    let Z := cokernel ιG
    let π := cokernel.π ιG
    let η' : ι → (G ⟶ G) := fun i ↦ (godement C X).map (η i)
    ∃ (ζ : ι → (Z ⟶ Z)) (V : ι → Opens X),
      (∀ i, π ≫ ζ i = η' i ≫ π) ∧
      (∀ i, U i ⊔ V i = ⊤) ∧
      (∀ i ⦃W : Opens X⦄, W ≤ V i → (η' i).hom.app (op W) = 0) ∧
      (∀ i ⦃W : Opens X⦄, W ≤ V i → (ζ i).hom.app (op W) = 0) ∧
      ∀ x : X, ∃ N : Opens X, x ∈ N ∧ ∃ s : Finset ι,
        (∀ i, i ∉ s → N ≤ V i) ∧
        (∀ ⦃W : Opens X⦄, W ≤ N → ∑ i ∈ s, (η' i).hom.app (op W) = 𝟙 (G.obj.obj (op W))) ∧
        ∀ ⦃W : Opens X⦄, W ≤ N → ∑ i ∈ s, (ζ i).hom.app (op W) = 𝟙 (Z.obj.obj (op W)) := by
  intro G ιG Z π η'
  have : HasLimits C := has_limits_of_hasEqualizers_and_products
  obtain ⟨V, htop, hzero', hlocG⟩ := isPartitionOfUnity_godement_map hη
  let ζ : ι → (Z ⟶ Z) := fun i ↦ cokernel.desc ιG (η' i ≫ π) (by
    have hnat : ιG ≫ η' i = η i ≫ ιG :=
      ((toGodement C X).naturality (η i)).symm
    rw [← Category.assoc, hnat, Category.assoc, cokernel.condition, comp_zero])
  have hcomm (i : ι) : π ≫ ζ i = η' i ≫ π := cokernel.π_desc _ _ _
  have hzeroZ (i : ι) : ∀ ⦃W : Opens X⦄, W ≤ V i → (ζ i).hom.app (op W) = 0 :=
    fun _ hW ↦ Sheaf.app_eq_zero_of_epi_comp π π (η' i) (ζ i) (by rw [hcomm i])
      (Functor.map_epi _ π) (fun _ g ↦ hzero' i g.le) (homOfLE hW)
  refine ⟨ζ, V, hcomm, htop, hzero', hzeroZ, fun x ↦ ?_⟩
  obtain ⟨N, hxN, s, hsV, hsumG⟩ := hlocG x
  have hδG : ∀ ⦃W : Opens X⦄, W ≤ N → ((∑ i ∈ s, η' i) - 𝟙 G).hom.app (op W) = 0 :=
    fun W hW ↦ (TopCat.Sheaf.sum_sub_id_app_eq_zero_iff s η' W).2 (hsumG hW)
  have hcommδ : π ≫ ((∑ i ∈ s, ζ i) - 𝟙 Z) = ((∑ i ∈ s, η' i) - 𝟙 G) ≫ π := by
    rw [Preadditive.comp_sub, Preadditive.sub_comp, Preadditive.comp_sum, Preadditive.sum_comp,
      Category.comp_id, Category.id_comp]
    exact congrArg (· - π) (Finset.sum_congr rfl fun i _ ↦ hcomm i)
  have hδZ : ∀ ⦃W : Opens X⦄, W ≤ N → ((∑ i ∈ s, ζ i) - 𝟙 Z).hom.app (op W) = 0 :=
    fun _ hW ↦ Sheaf.app_eq_zero_of_epi_comp π π _ _ (by rw [hcommδ])
      (Functor.map_epi _ π) (fun _ g ↦ hδG g.le) (homOfLE hW)
  exact ⟨N, hxN, s, hsV, hsumG,
    fun W hW ↦ (TopCat.Sheaf.sum_sub_id_app_eq_zero_iff s ζ W).1 (hδZ hW)⟩

/-- The cokernel `Z¹(F)` of the canonical embedding `F ⟶ G⁰(F)` of a fine sheaf valued in an
abelian category into its Godement sheaf is again fine. -/
instance isFine_cokernel_toGodement_app (F : X.Sheaf C) [F.IsFine] :
    (cokernel ((toGodement C X).app F)).IsFine where
  exists_isPartitionOfUnity _ U hU := by
    obtain ⟨η, hη⟩ := TopCat.Sheaf.IsFine.exists_isPartitionOfUnity (F := F) U hU
    obtain ⟨ζ, V, -, htop, -, hzeroZ, hloc⟩ := exists_cokernel_toGodement_partitionOfUnity hη
    exact ⟨ζ, V, htop, hzeroZ, fun x ↦ by
      obtain ⟨N, hxN, s, hsV, -, hsumZ⟩ := hloc x
      exact ⟨N, hxN, s, hsV, hsumZ⟩⟩

end Sheafify

end Abelian

variable {X : TopCat.{u}}

/-- When `F` is a fine abelian sheaf, global sections of `G⁰(F)` map onto global sections of
`Z¹(F) = cokernel ((toGodement AddCommGrpCat X).app F)`. -/
theorem surjective_cokernel_π_toGodement_top (F : X.Sheaf AddCommGrpCat.{u}) [F.IsFine] :
    Function.Surjective
      ((cokernel.π ((toGodement AddCommGrpCat.{u} X).app F)).hom.app (op ⊤)) := by
  let G := (godement AddCommGrpCat.{u} X).obj F
  let ιG := (toGodement AddCommGrpCat.{u} X).app F
  let Z := cokernel ιG
  let π := cokernel.π ιG
  intro z
  -- Lift `z` locally near every point `x : X`, then extend each local lift to `⊤` by flasqueness.
  choose U _ hxU _ g₀ hg₀ using fun x : X ↦
    TopCat.Sheaf.exists_mem_lift_of_epi (B := Set.univ)
      (fun V _ y hy ↦ ⟨V, Set.mem_univ _, hy, le_rfl⟩) π z x (Set.mem_univ x)
  have hflasque : G.IsFlasque := isFlasque_godement_obj AddCommGrpCat.{u} X F
  choose g hg using fun x : X ↦
    (AddCommGrpCat.epi_iff_surjective (G.obj.map (homOfLE (le_top : U x ≤ ⊤)).op)).1
      inferInstance (g₀ x)
  have hU_top : ⨆ x : X, U x = ⊤ :=
    eq_top_iff.2 fun x _ ↦ Opens.mem_iSup.2 ⟨x, hxU x⟩
  obtain ⟨η, hη⟩ := TopCat.Sheaf.IsFine.exists_isPartitionOfUnity (F := F) U hU_top
  obtain ⟨ζ, V, hcomm, htop, hzeroG, hzeroZ, hloc⟩ := exists_cokernel_toGodement_partitionOfUnity hη
  let η' : X → (G ⟶ G) := fun x ↦ (godement AddCommGrpCat.{u} X).map (η x)
  let a : X → G.obj.obj (op ⊤) := fun x ↦ (η' x).hom.app (op ⊤) (g x)
  have hπa (x : X) : π.hom.app (op ⊤) (a x) = (ζ x).hom.app (op ⊤) z :=
    TopCat.Sheaf.app_apply_eq_of_le_sup π π (η' x) (ζ x) (hcomm x)
      (le_top : U x ≤ ⊤) (le_top : V x ≤ ⊤) (htop x).ge
      (hzeroG x le_rfl) (hzeroZ x le_rfl) (g x) z (by rw [hg x, hg₀ x])
  choose N hyN S hSV _ hsumZ using hloc
  have hN_top : ⨆ y : X, N y = ⊤ := eq_top_iff.2 fun y _ ↦ Opens.mem_iSup.2 ⟨y, hyN y⟩
  obtain ⟨b, hb⟩ := TopCat.Sheaf.exists_gluing_finset_sum G V a
    (fun x W _ hWV ↦ by
      dsimp only [a]
      rw [← NatTrans.naturality_apply (η' x).hom, hzeroG x hWV]
      simp)
    N (fun _ ↦ le_top) hN_top.ge S hSV
  refine ⟨b, Z.eq_of_locally_eq' N ⊤ (fun y ↦ homOfLE le_top) hN_top.ge _ _ fun y ↦ ?_⟩
  rw [← NatTrans.naturality_apply π.hom, hb y, map_sum]
  have hterm (x : X) :
      π.hom.app (op (N y)) (G.obj.map (homOfLE le_top).op (a x)) =
        (ζ x).hom.app (op (N y)) (Z.obj.map (homOfLE le_top).op z) := by
    rw [NatTrans.naturality_apply π.hom, hπa x, ← NatTrans.naturality_apply (ζ x).hom]
  simp_rw [hterm]
  have hsum_apply :
      ∑ x ∈ S y, (ζ x).hom.app (op (N y)) (Z.obj.map (homOfLE le_top).op z) =
        (∑ x ∈ S y, (ζ x).hom.app (op (N y))) (Z.obj.map (homOfLE le_top).op z) :=
    (map_sum ((AddMonoidHom.eval (Z.obj.map (homOfLE le_top).op z)).comp
        AddCommGrpCat.homAddEquiv.toAddMonoidHom)
      (fun x ↦ (ζ x).hom.app (op (N y))) (S y)).symm
  rw [hsum_apply, hsumZ y le_rfl, AddCommGrpCat.id_apply]

/-- Dimension-shifting induction along `0 ⟶ F ⟶ G⁰(F) ⟶ Z¹(F) ⟶ 0`: every fine abelian sheaf has
vanishing cohomology `Sheaf.H` in positive degrees. -/
private theorem subsingleton_H_succ_of_isFine_aux (n : ℕ) :
    ∀ (F : X.Sheaf AddCommGrpCat.{u}), F.IsFine →
      Subsingleton (_root_.CategoryTheory.Sheaf.H.{u} F (n + 1)) := by
  induction n with
  | zero =>
    intro F _
    let ιG := (toGodement AddCommGrpCat.{u} X).app F
    have hflasque : ((godement AddCommGrpCat.{u} X).obj F).IsFlasque :=
      isFlasque_godement_obj AddCommGrpCat.{u} X F
    have hS := TauCeti.cokernelSequence_shortExact ιG
    have : Subsingleton (_root_.CategoryTheory.Sheaf.H'.{u} F 1 (⊤ : Opens X)) :=
      Sheaf.H'.subsingleton_X₁_one hS (⊤ : Opens X)
        (surjective_cokernel_π_toGodement_top F)
        (subsingleton_H'_succ_of_isFlasque ((godement AddCommGrpCat.{u} X).obj F) 0 (⊤ : Opens X))
    exact (F.subsingleton_H_iff_subsingleton_H' 1 isTerminalTop).2 this
  | succ n ih =>
    intro F _
    let ιG := (toGodement AddCommGrpCat.{u} X).app F
    have hflasque : ((godement AddCommGrpCat.{u} X).obj F).IsFlasque :=
      isFlasque_godement_obj AddCommGrpCat.{u} X F
    have hS := TauCeti.cokernelSequence_shortExact ιG
    exact Sheaf.H.subsingleton_X₁ hS (n + 1) (n + 2) rfl
      (ih (cokernel ιG) inferInstance)
      (subsingleton_H_succ_of_isFlasque ((godement AddCommGrpCat.{u} X).obj F) (n + 1))

end TauCeti.Topology

namespace TopCat.Sheaf

variable {X : TopCat.{u}}

/-- Every fine sheaf of abelian groups has vanishing cohomology `Sheaf.H` in every positive degree
`n + 1`. -/
instance subsingleton_H_succ_of_isFine (F : X.Sheaf AddCommGrpCat.{u}) [F.IsFine] (n : ℕ) :
    Subsingleton (_root_.CategoryTheory.Sheaf.H.{u} F (n + 1)) :=
  TauCeti.Topology.subsingleton_H_succ_of_isFine_aux n F inferInstance

namespace IsFine

/-- Every fine sheaf of abelian groups has vanishing cohomology `Sheaf.H` in every positive degree
`0 < n`. -/
theorem subsingleton_H_of_pos {F : X.Sheaf AddCommGrpCat.{u}} [F.IsFine] (n : ℕ)
    (hn : 0 < n) : Subsingleton (_root_.CategoryTheory.Sheaf.H.{u} F n) := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hn.ne'
  exact subsingleton_H_succ_of_isFine F k

/-- Every fine sheaf of abelian groups has vanishing cohomology `Sheaf.H' _ _ ⊤` over the whole
space in every positive degree `0 < n`. -/
theorem subsingleton_H'_top_of_pos {F : X.Sheaf AddCommGrpCat.{u}} [F.IsFine] (n : ℕ)
    (hn : 0 < n) : Subsingleton (_root_.CategoryTheory.Sheaf.H'.{u} F n (⊤ : Opens X)) :=
  (F.subsingleton_H_iff_subsingleton_H' n isTerminalTop).1 (subsingleton_H_of_pos n hn)

/-- In a short exact sequence `0 ⟶ F₁ ⟶ F₂ ⟶ F₃ ⟶ 0` of abelian sheaves with `F₁` fine, every
global section of `F₃` lifts to a global section of `F₂`. -/
theorem g_hom_app_top_surjective
    {S : ShortComplex (CategoryTheory.Sheaf (Opens.grothendieckTopology X) AddCommGrpCat.{u})}
    (hS : S.ShortExact) [IsFine S.X₁] :
    Function.Surjective (S.g.hom.app (op (⊤ : Opens X))) :=
  Sheaf.H'.g_hom_app_surjective hS (⊤ : Opens X)
    (subsingleton_H'_top_of_pos 1 Nat.zero_lt_one)

/-- In a short exact sequence `0 ⟶ F₁ ⟶ F₂ ⟶ F₃ ⟶ 0` of abelian sheaves with `F₁` fine, the
sequence of global sections `0 ⟶ F₁(⊤) ⟶ F₂(⊤) ⟶ F₃(⊤) ⟶ 0` is short exact. -/
theorem shortExact_map_sheafSections_top
    {S : ShortComplex (CategoryTheory.Sheaf (Opens.grothendieckTopology X) AddCommGrpCat.{u})}
    (hS : S.ShortExact) [IsFine S.X₁] :
    (S.map (sheafToPresheaf (Opens.grothendieckTopology X) AddCommGrpCat.{u} ⋙
      (evaluation (Opens X)ᵒᵖ AddCommGrpCat.{u}).obj (op (⊤ : Opens X)))).ShortExact :=
  Sheaf.H'.shortExact_map_sheafSections hS (⊤ : Opens X)
    (subsingleton_H'_top_of_pos 1 Nat.zero_lt_one)

/-- If the restriction `U.sheafRestrict.obj F` of an abelian sheaf `F` to an open subset `U` is
fine (an open subset of a space with partitions of unity need not inherit paracompactness unless
assumed separately), then `F` has vanishing cohomology over `U` in every positive degree. -/
theorem subsingleton_H'_of_sheafRestrict_of_pos {F : X.Sheaf AddCommGrpCat.{u}} {U : Opens X}
    [IsFine (X := TopCat.of U) (U.sheafRestrict.obj F)] (n : ℕ) (hn : 0 < n) :
    Subsingleton (_root_.CategoryTheory.Sheaf.H'.{u} F n U) := by
  have := subsingleton_H_of_pos (X := TopCat.of U) (F := U.sheafRestrict.obj F) n hn
  exact (U.cohomologyPresheafObjIsoSheafRestrictH F n).addCommGroupIsoToAddEquiv
    |>.toEquiv.subsingleton

/-- Every fine sheaf of `R`-modules has vanishing right derived global sections in degree
`n + 1`. -/
theorem isZero_rightDerived_Γ_succ {R : Type u} [CommRing R]
    {F : X.Sheaf (ModuleCat.{u} R)} [F.IsFine] (n : ℕ) :
    IsZero (((Sheaf.Γ (Opens.grothendieckTopology X) (ModuleCat.{u} R)).rightDerived (n + 1)).obj
      F) := by
  let G := forget₂ (ModuleCat.{u} R) AddCommGrpCat.{u}
  let FAb := (CategoryTheory.sheafCompose (Opens.grothendieckTopology X) G).obj F
  have hAb : IsZero (G.obj (((Sheaf.Γ _ (ModuleCat.{u} R)).rightDerived (n + 1)).obj F)) :=
    (AddCommGrpCat.isZero_of_subsingleton (AddCommGrpCat.of (Sheaf.H FAb (n + 1)))).of_iso
      ((TauCeti.Topology.moduleCohomologyForgetComparison X R (n + 1)).app F)
  refine (IsZero.iff_id_eq_zero _).2 (G.map_injective ?_)
  rw [G.map_id, G.map_zero]
  exact hAb.eq_of_src _ _

/-- Every fine sheaf of `R`-modules has vanishing right derived global sections in every positive
degree `0 < n`. -/
theorem isZero_rightDerived_Γ_of_pos {R : Type u} [CommRing R]
    {F : X.Sheaf (ModuleCat.{u} R)} [F.IsFine] (n : ℕ) (hn : 0 < n) :
    IsZero (((Sheaf.Γ (Opens.grothendieckTopology X) (ModuleCat.{u} R)).rightDerived n).obj F) := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hn.ne'
  exact isZero_rightDerived_Γ_succ k

end IsFine

/-- If the restriction `U.sheafRestrict.obj F` of an abelian sheaf `F` to an open subset `U` is
fine, then `F` has vanishing cohomology over `U` in degree `n + 1`. -/
instance subsingleton_H'_succ_of_isFine_sheafRestrict (F : X.Sheaf AddCommGrpCat.{u})
    (U : Opens X) [IsFine (X := TopCat.of U) (U.sheafRestrict.obj F)] (n : ℕ) :
    Subsingleton (_root_.CategoryTheory.Sheaf.H'.{u} F (n + 1) U) :=
  IsFine.subsingleton_H'_of_sheafRestrict_of_pos (n + 1) (Nat.succ_pos n)

end TopCat.Sheaf
