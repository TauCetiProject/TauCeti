/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Topology.Sheaves.SheafCondition.Sites
public import TauCeti.Topology.Sheaves.Cech.Pushforward

/-!
# Degree one Čech cohomology of a disjoint union of open pieces

Let `X` be a topological space that is the disjoint union of the images of open embeddings
`f i : Y i ⟶ X`, such as a sigma type `Σ i, Y i` with its inclusions `Sigma.mk i`. This file shows
that a sheaf of modules `F` on `X` has vanishing degree one Čech cohomology as soon as each of its
restrictions `F|_{Y i}` does (`TauCeti.Topology.isZero_cechCohomology_one_of_isOpenEmbedding`,
and `TauCeti.Topology.isZero_cechCohomology_one_sigma` for a sigma type).

For the normalization `ν : Σ i, C i ⟶ C` of a nodal curve, whose components `C i` are the pieces,
this turns the vanishing of `H¹` on each component into the vanishing of `H¹` on the
normalization. Composed with `TauCeti.Topology.isZero_cechCohomology_one_pushforward`, it gives the
vanishing of `H¹(C, ν_* ν^* 𝒢)` for the middle term of the normalization sequence
`0 ⟶ 𝒢 ⟶ ν_* ν^* 𝒢 ⟶ ⊕_nodes 𝒢_node`, which is what
`TauCeti.Topology.isZero_cechCohomology_one_of_exact` needs to conclude `H¹(C, 𝒢) = 0`.

The proof works with cocycles. Let `c` be a cocycle of `F` for an open cover `U` of `X`.

* Its restriction to the cover `f i ⁻¹' U k` of `Y i` is a cocycle of `F|_{Y i}`, hence a coboundary
  `d aᵢ` (`TauCeti.Topology.CechOne.exists_d₀₁_eq_of_isZero_cechCohomology_one`).
* The images `f i '' (f i ⁻¹' U k)`, indexed by the pairs `(i, k)`, form an open cover of `X`
  refining `U`, and the sections of `F` over its members are by definition those of `F|_{Y i}`
  over `f i ⁻¹' U k`. On this cover the zero-cochain `(i, k) ↦ aᵢ k` bounds the restriction of
  `c`: over two members with the same `i` this is `d aᵢ = c|_{Y i}`, and two members with
  different `i` do not meet, so there is nothing to check over their empty intersection.
* Refinement is injective in degree one for a sheaf
  (`TauCeti.Topology.CechOne.exists_d₀₁_eq_of_d₀₁_eq_cochainsMap₁`), so `c` is a coboundary.

## Main results

* `TauCeti.Topology.CechOne.exists_d₀₁_eq_of_isOpenEmbedding`: every cocycle of every open cover
  of `X` is a coboundary, if the restrictions of `F` to the pieces have vanishing degree one Čech
  cohomology.
* `TauCeti.Topology.isZero_cechCohomology_one_of_isOpenEmbedding`: the degree one Čech cohomology
  of `F` vanishes under the same hypothesis.
* `TauCeti.Topology.isZero_cechCohomology_one_sigma`: the case of a sigma type.

## References

* O. Forster, *Lectures on Riemann Surfaces*, Graduate Texts in Mathematics 81, Springer, 1981,
  §12, Lemma 12.4, for the injectivity of refinement in degree one.
* W. Fulton and R. Pandharipande, *Notes on stable maps and quantum cohomology*, Proc. Sympos. Pure
  Math. 62 (1997), Part 2, 45–96, proof of Lemma 10, for the normalization sequence of a nodal
  curve.
-/

public section

noncomputable section

open CategoryTheory Limits Opposite TopologicalSpace Topology TauCeti.CategoryTheory

universe u

namespace TauCeti.Topology

variable {X : TopCat.{u}} {R : Type u} [Ring R]

namespace CechOne

/-- The restriction of a cocycle `c` of `F` to an open piece `g : Y ⟶ X` on which `F` has vanishing
degree one Čech cohomology is a coboundary, read in `F`: there are sections `a k` over the images
`g '' (g ⁻¹' U k)` with `a l - a k = c k l` over `g '' (g ⁻¹' (U k ⊓ U l))`. -/
private theorem exists_map_sub_map_eq_of_isOpenEmbedding (F : TopCat.Sheaf (ModuleCat.{u} R) X)
    {Y : TopCat.{u}} {g : Y ⟶ X} (hg : IsOpenEmbedding g)
    (h : IsZero ((cechCohomology Y (ModuleCat.{u} R) 1).obj (hg.functor.op ⋙ F.obj)))
    {κ : Type u} {U : κ → Opens X} (hU : IsOpenCover U) {c : ∀ k l, F.obj.obj (op (U k ⊓ U l))}
    (hc : c ∈ cocycles₁ F.obj U) :
    ∃ a : ∀ k, F.obj.obj (op (hg.functor.obj ((Opens.map g).obj (U k)))), ∀ k l,
      F.obj.map (homOfLE (hg.functor.monotone inf_le_right)).op (a l) -
          F.obj.map (homOfLE (hg.functor.monotone inf_le_left)).op (a k) =
        F.obj.map (homOfLE (show hg.functor.obj ((Opens.map g).obj (U k) ⊓
          (Opens.map g).obj (U l)) ≤ U k ⊓ U l by
            rintro _ ⟨y, hy, rfl⟩
            exact hy)).op (c k l) := by
  -- the restriction `F'` of `F` to `Y`, a sheaf, and the restriction map `α : F ⟶ g_* F'`
  let F' : TopCat.Sheaf (ModuleCat.{u} R) Y :=
    ⟨hg.functor.op ⋙ F.obj, TopCat.Presheaf.isSheaf_of_isOpenEmbedding hg F.property⟩
  let α := Functor.whiskerRight (NatTrans.op hg.isOpenMap.adjunction.counit) F.obj
  -- `α` lands in the direct image `g_* F'`, whose cocycles for `U` are those of `F'` for `g⁻¹(U k)`
  have hc' : cochainsMap₁OfHom U α c ∈ cocycles₁ F'.obj fun k ↦ (Opens.map g).obj (U k) :=
    (mem_cocycles₁_pushforward_iff F'.obj g).1 (cochainsMap₁OfHom_mem_cocycles₁ U α hc)
  obtain ⟨a, ha⟩ := exists_d₀₁_eq_of_isZero_cechCohomology_one F' h (hU.comap g.hom) hc'
  refine ⟨a, fun k l ↦ ?_⟩
  have e := congrFun (congrFun ha k) l
  rw [d₀₁_apply, cochainsMap₁OfHom_apply] at e
  -- the sections and restriction maps of `F'` are by definition those of `F` on images
  exact e

/-- **Cocycles on a disjoint union of open pieces are coboundaries.** Let `X` be covered by the
pairwise disjoint images of open embeddings `f i : Y i ⟶ X`, and let `F` be a sheaf of modules on
`X` whose restriction to each `Y i` has vanishing degree one Čech cohomology. Then every cocycle of
`F` for an open cover of `X` is a coboundary. -/
theorem exists_d₀₁_eq_of_isOpenEmbedding (F : TopCat.Sheaf (ModuleCat.{u} R) X) {ι : Type u}
    {Y : ι → TopCat.{u}} {f : ∀ i, Y i ⟶ X} (hf : ∀ i, IsOpenEmbedding (f i))
    (hcover : ⋃ i, Set.range (f i) = Set.univ)
    (hdisj : Pairwise fun i j ↦ Disjoint (Set.range (f i)) (Set.range (f j)))
    (h : ∀ i, IsZero ((cechCohomology (Y i) (ModuleCat.{u} R) 1).obj
      ((hf i).functor.op ⋙ F.obj)))
    {κ : Type u} {U : κ → Opens X} (hU : IsOpenCover U) {c : ∀ k l, F.obj.obj (op (U k ⊓ U l))}
    (hc : c ∈ cocycles₁ F.obj U) :
    ∃ a, d₀₁ F.obj U a = c := by
  -- the images `f i '' (f i ⁻¹' U k)`, indexed by the pairs `(i, k)`
  let V : (Σ _ : ι, κ) → Opens X := fun p ↦ (hf p.1).functor.obj ((Opens.map (f p.1)).obj (U p.2))
  -- on `Y i`, the restriction of `c` to the cover `f i ⁻¹' U k` is a coboundary
  choose a ha using fun i ↦ exists_map_sub_map_eq_of_isOpenEmbedding F (hf i) (h i) hU hc
  -- the members `V ⟨i, k⟩` cover `X` and refine `U`
  have hV : IsOpenCover V := by
    refine IsOpenCover.mk (top_unique fun x _ ↦ ?_)
    obtain ⟨i, y, rfl⟩ := Set.iUnion_eq_univ_iff.1 hcover x
    obtain ⟨k, hk⟩ := hU.exists_mem (f i y)
    exact Opens.mem_iSup.2 ⟨⟨i, k⟩, y, hk, rfl⟩
  let φ : FormalCoproduct.mk _ V ⟶ FormalCoproduct.mk _ U :=
    ⟨fun p ↦ p.2, fun p ↦ (hf p.1).isOpenMap.adjunction.counit.app (U p.2)⟩
  refine exists_d₀₁_eq_of_d₀₁_eq_cochainsMap₁ F hV φ hc (b := fun p ↦ a p.1 p.2) ?_
  funext ⟨i, k⟩ ⟨j, l⟩
  by_cases hij : i = j
  · subst hij
    -- restrict `a l - a k = c k l` from `f i '' (f i ⁻¹' (U k ⊓ U l))` to the intersection of the
    -- images, which it contains
    have hle : V ⟨i, k⟩ ⊓ V ⟨i, l⟩ ≤
        (hf i).functor.obj ((Opens.map (f i)).obj (U k) ⊓ (Opens.map (f i)).obj (U l)) := by
      rintro _ ⟨⟨y, hy, rfl⟩, ⟨y', hy', hyy'⟩⟩
      exact ⟨y, ⟨hy, (hf i).injective hyy' ▸ hy'⟩, rfl⟩
    have e := congrArg (F.obj.map (homOfLE hle).op) (ha i k l)
    simp only [map_sub, ← ConcreteCategory.comp_apply, ← Functor.map_comp, ← op_comp,
      homOfLE_comp] at e
    rw [d₀₁_apply, cochainsMap₁_apply]
    exact e
  · -- two members with different indices `i ≠ j` do not meet, and `F` has one section over `⊥`
    have hbot : V ⟨i, k⟩ ⊓ V ⟨j, l⟩ = ⊥ := by
      refine Opens.ext (Set.eq_empty_of_forall_notMem fun x hx ↦ ?_)
      obtain ⟨⟨y, -, rfl⟩, ⟨y', -, hyy'⟩⟩ := hx
      exact Set.disjoint_left.1 (hdisj hij) ⟨y, rfl⟩ ⟨y', hyy'⟩
    have : Subsingleton (F.obj.obj (op (V ⟨i, k⟩ ⊓ V ⟨j, l⟩))) :=
      ModuleCat.subsingleton_of_isZero
        ((IsZero.iff_id_eq_zero _).2 ((F.isTerminalOfEqEmpty hbot).hom_ext _ _))
    exact Subsingleton.elim _ _

end CechOne

open CechOne

/-- **Degree one Čech cohomology of a disjoint union of open pieces.** Let `X` be covered by the
pairwise disjoint images of open embeddings `f i : Y i ⟶ X`. If the restriction of a sheaf of
modules `F` on `X` to each `Y i` has vanishing degree one Čech cohomology, then so does `F`. -/
theorem isZero_cechCohomology_one_of_isOpenEmbedding (F : TopCat.Sheaf (ModuleCat.{u} R) X)
    {ι : Type u} {Y : ι → TopCat.{u}} {f : ∀ i, Y i ⟶ X} (hf : ∀ i, IsOpenEmbedding (f i))
    (hcover : ⋃ i, Set.range (f i) = Set.univ)
    (hdisj : Pairwise fun i j ↦ Disjoint (Set.range (f i)) (Set.range (f j)))
    (h : ∀ i, IsZero ((cechCohomology (Y i) (ModuleCat.{u} R) 1).obj
      ((hf i).functor.op ⋙ F.obj))) :
    IsZero ((cechCohomology X (ModuleCat.{u} R) 1).obj F.obj) := by
  refine (IsZero.iff_id_eq_zero _).2 (cechCohomology_obj_hom_ext fun U ↦ ?_)
  have : Subsingleton (((cechComplexFunctor U.opens).obj F.obj).homology 1) :=
    (subsingleton_homology_one_iff _ _).2 fun _ hc ↦
      exists_d₀₁_eq_of_isOpenEmbedding F hf hcover hdisj h U.isOpenCover hc
  have hz : IsZero (((cechComplexFunctor U.opens).obj F.obj).homology 1) :=
    ModuleCat.isZero_of_subsingleton _
  exact hz.eq_of_src _ _

/-- **Degree one Čech cohomology of a sigma type.** A sheaf of modules on `Σ i, Y i` whose
restriction to each summand `Y i` has vanishing degree one Čech cohomology has vanishing degree
one Čech cohomology. -/
theorem isZero_cechCohomology_one_sigma {ι : Type u} {Y : ι → Type u}
    [∀ i, TopologicalSpace (Y i)] (F : TopCat.Sheaf (ModuleCat.{u} R) (TopCat.of (Σ i, Y i)))
    (h : ∀ i, IsZero ((cechCohomology (TopCat.of (Y i)) (ModuleCat.{u} R) 1).obj
      ((IsOpenEmbedding.functor (f := TopCat.ofHom ⟨Sigma.mk i, continuous_sigmaMk⟩)
        IsOpenEmbedding.sigmaMk).op ⋙ F.obj))) :
    IsZero ((cechCohomology (TopCat.of (Σ i, Y i)) (ModuleCat.{u} R) 1).obj F.obj) :=
  isZero_cechCohomology_one_of_isOpenEmbedding F (fun _ ↦ IsOpenEmbedding.sigmaMk)
    (Set.iUnion_eq_univ_iff.2 fun x ↦ ⟨x.1, x.2, rfl⟩)
    (fun _ _ hij ↦ Set.disjoint_left.2 fun _ ⟨_, hx⟩ ⟨_, hx'⟩ ↦ hij (congrArg Sigma.fst
      (hx.trans hx'.symm))) h

end TauCeti.Topology
