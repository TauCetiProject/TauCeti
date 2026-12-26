/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Category.ModuleCat.Limits
public import Mathlib.Topology.Compactness.LocallyCompact
public import TauCeti.Topology.Sheaves.KSheaf.Basic
import TauCeti.Topology.Sheaves.KSheaf.Gluing

/-!
# Morphisms into a K-sheaf of modules are local

Let `X` be a locally compact Hausdorff space and `P` a property of compact subsets of `X` which
holds for every compact set inside some neighbourhood of each point (for instance, being contained
in a member of a fixed open cover), and which passes to smaller compact sets. Call the compact sets
with property `P` *small*. Every compact set is covered by finitely many small compact subsets
(`TopCat.KPresheaf.exists_finite_cover`).

A morphism of K-presheaves of modules `G ⟶ H` into a K-sheaf `H` is determined by its components
on the small compact sets (`TopCat.KPresheaf.IsKSheaf.hom_ext_of_small`), and a family of maps
`G(K) ⟶ H(K)` on the small compact sets, natural for inclusions, extends to a morphism
`TopCat.KPresheaf.IsKSheaf.glueHom` (`TopCat.KPresheaf.IsKSheaf.glueHom_app`). Its component on
an arbitrary compact `K` sends a class `g` to the class on `K` whose restriction to every small
compact `L ⊆ K` is the image of the restriction of `g`: the restrictions to a finite cover of `K`
by small compact sets agree on overlaps, and glue by the first two K-sheaf axioms of `H`. If `G`
is a K-sheaf too and the given maps are isomorphisms, the glued morphism is an isomorphism
(`TopCat.KPresheaf.IsKSheaf.isIso_glueHom`).

This is the K-sheaf form of the gluing of morphisms of sheaves along an open cover. It is how a
morphism of K-sheaves is built from local identifications, as in Pardon's pure gluing.

## References

* J. Pardon, *An algebraic approach to virtual fundamental cycles on moduli spaces of
  pseudo-holomorphic curves*, Geom. Topol. **20** (2016), 779–1034, Appendix A.1 (K-sheaves,
  Definition A.1.4) and Appendix A.8 (Lemma A.8.2).
-/

public section

open CategoryTheory Limits Opposite TopologicalSpace Topology

universe w v u

namespace TopCat.KPresheaf

variable {X : TopCat.{w}} [T2Space X] [WeaklyLocallyCompactSpace X] {P : Compacts X → Prop}

/-- **Finite covers by small compact sets.** If a property `P` of compact sets holds for every
compact set inside some neighbourhood of each point, then every compact set `K` is covered by
finitely many compact subsets with property `P`. -/
theorem exists_finite_cover (hP : ∀ x : X, ∃ N ∈ 𝓝 x, ∀ L : Compacts X, (L : Set X) ⊆ N → P L)
    (K : Compacts X) :
    ∃ (ι : Type w) (_ : Finite ι) (L : ι → Compacts X),
      (∀ i, L i ≤ K ∧ P (L i)) ∧ (K : Set X) ⊆ ⋃ i, (L i : Set X) := by
  choose N hN hNP using hP
  choose C hC hCN hCc using fun x ↦ local_compact_nhds (hN x)
  obtain ⟨t, -, hKt⟩ := K.isCompact.elim_nhds_subcover C fun x _ ↦ hC x
  refine ⟨t, inferInstance, fun x ↦ K ⊓ ⟨C x, hCc x⟩, fun x ↦ ⟨inf_le_left, hNP x _ ?_⟩,
    fun p hp ↦ ?_⟩
  · exact Set.inter_subset_right.trans (hCN x)
  · obtain ⟨x, hx, hpx⟩ := Set.mem_iUnion₂.1 (hKt hp)
    exact Set.mem_iUnion.2 ⟨⟨x, hx⟩, hp, hpx⟩

variable {R : Type u} [Ring R] {G H : KPresheaf (ModuleCat.{v} R) X}

omit [WeaklyLocallyCompactSpace X] in
/-- The underlying K-presheaf of types of a K-sheaf of modules is a sheaf for every finite family
of compact sets covering a compact set. -/
private lemma IsKSheaf.isSheafFor_forget (hH : H.IsKSheaf) {ι : Type*} [Finite ι]
    {K : Compacts X} (L : ι → Compacts X) (hL : ∀ i, L i ≤ K)
    (hK : (K : Set X) ⊆ ⋃ i, (L i : Set X)) :
    (Presieve.ofArrows L fun i ↦ homOfLE (hL i)).IsSheafFor (H ⋙ forget (ModuleCat.{v} R)) :=
  isSheafFor_ofArrows
    ⟨IsTerminal.isTerminalObj (forget (ModuleCat.{v} R)) _ hH.nonempty_isTerminal.some⟩
    (fun h ↦ (forget (ModuleCat.{v} R)).map_isPullback (hH.isPullback h)) L _ hK

omit [WeaklyLocallyCompactSpace X] in
/-- Two classes of a K-sheaf of modules on `K` agree if they agree on the members of a finite cover
of `K` by compact subsets. -/
private lemma IsKSheaf.eq_of_cover (hH : H.IsKSheaf) {ι : Type*} [Finite ι] {K : Compacts X}
    (L : ι → Compacts X) (hL : ∀ i, L i ≤ K) (hK : (K : Set X) ⊆ ⋃ i, (L i : Set X))
    {a b : H.obj (op K)}
    (h : ∀ i, (H.map (opHomOfLE (hL i))).hom a = (H.map (opHomOfLE (hL i))).hom b) : a = b := by
  obtain ⟨t, -, ht⟩ := (Presieve.isSheafFor_arrows_iff _ _).1 (hH.isSheafFor_forget L hL hK)
    (fun i ↦ (H.map (opHomOfLE (hL i))).hom a) fun i j Z gi gj _ ↦ by
      -- both sides are the restriction of `a` from `K` to `Z`
      exact (map_opHomOfLE_comp_map_opHomOfLE_apply H (hL i) (leOfHom gi) a).trans
        (map_opHomOfLE_comp_map_opHomOfLE_apply H (hL j) (leOfHom gj) a).symm
  exact (ht a fun _ ↦ rfl).trans (ht b fun i ↦ (h i).symm).symm

/-- **Classes of a K-sheaf are determined on small compact sets.** Two classes of a K-sheaf of
modules on a compact set `K` agree if their restrictions to every small compact subset of `K`
agree. -/
theorem IsKSheaf.eq_of_forall_map_eq (hH : H.IsKSheaf)
    (hP : ∀ x : X, ∃ N ∈ 𝓝 x, ∀ L : Compacts X, (L : Set X) ⊆ N → P L) {K : Compacts X}
    {a b : H.obj (op K)}
    (h : ∀ L (hL : L ≤ K), P L → (H.map (opHomOfLE hL)).hom a = (H.map (opHomOfLE hL)).hom b) :
    a = b := by
  obtain ⟨ι, _, L, hL, hK⟩ := exists_finite_cover hP K
  exact hH.eq_of_cover L (fun i ↦ (hL i).1) hK fun i ↦ h _ _ (hL i).2

/-- **Morphisms into a K-sheaf are determined on small compact sets.** Two morphisms of
K-presheaves of modules into a K-sheaf agree if their components on every small compact set
agree. -/
theorem IsKSheaf.hom_ext_of_small (hH : H.IsKSheaf)
    (hP : ∀ x : X, ∃ N ∈ 𝓝 x, ∀ L : Compacts X, (L : Set X) ⊆ N → P L) {φ φ' : G ⟶ H}
    (h : ∀ K, P K → φ.app (op K) = φ'.app (op K)) : φ = φ' := by
  ext ⟨K⟩ g
  refine hH.eq_of_forall_map_eq hP fun L hL hPL ↦ ?_
  rw [← ConcreteCategory.comp_apply, ← ConcreteCategory.comp_apply, ← φ.naturality,
    ← φ'.naturality, h L hPL]

section Glue

variable (hH : H.IsKSheaf) (hP : ∀ x : X, ∃ N ∈ 𝓝 x, ∀ L : Compacts X, (L : Set X) ⊆ N → P L)
  (hPle : ∀ ⦃K L : Compacts X⦄, L ≤ K → P K → P L)
  (ψ : ∀ K : Compacts X, P K → (G.obj (op K) ⟶ H.obj (op K)))
  (hψ : ∀ ⦃K L : Compacts X⦄ (hLK : L ≤ K) (hK : P K),
    G.map (opHomOfLE hLK) ≫ ψ L (hPle hLK hK) = ψ K hK ≫ H.map (opHomOfLE hLK))

omit [T2Space X] [WeaklyLocallyCompactSpace X] in
include hψ in
/-- The naturality of the local maps, on elements. -/
private lemma glue_naturality_apply {K L : Compacts X} (hLK : L ≤ K) (hK : P K) (hL : P L)
    (g : G.obj (op K)) :
    (ψ L hL).hom ((G.map (opHomOfLE hLK)).hom g) =
      (H.map (opHomOfLE hLK)).hom ((ψ K hK).hom g) := by
  rw [← ConcreteCategory.comp_apply, ← ConcreteCategory.comp_apply, ← hψ hLK hK]

include hH hP hψ in
/-- A class `g` on a compact set `K` determines a unique class on `K` whose restriction to every
small compact subset `L` is the image of the restriction of `g` to `L`. -/
private lemma existsUnique_glue (K : Compacts X) (g : G.obj (op K)) :
    ∃! h : H.obj (op K), ∀ L (hL : L ≤ K) (hPL : P L),
      (H.map (opHomOfLE hL)).hom h = (ψ L hPL).hom ((G.map (opHomOfLE hL)).hom g) := by
  refine existsUnique_of_exists_of_unique ?_ fun a b ha hb ↦
    hH.eq_of_forall_map_eq hP fun L hL hPL ↦ (ha L hL hPL).trans (hb L hL hPL).symm
  obtain ⟨ι, _, L, hL, hK⟩ := exists_finite_cover hP K
  -- glue the images of the restrictions of `g` to a finite cover of `K` by small compact sets
  obtain ⟨t, ht, -⟩ := (Presieve.isSheafFor_arrows_iff _ _).1
    (hH.isSheafFor_forget L (fun i ↦ (hL i).1) hK)
    (fun i ↦ (ψ (L i) (hL i).2).hom ((G.map (opHomOfLE (hL i).1)).hom g))
    fun i j Z gi gj _ ↦ by
      -- both sides are the image of the restriction of `g` to `Z`
      have hZ : P Z := hPle (leOfHom gi) (hL i).2
      refine (glue_naturality_apply hPle ψ hψ (leOfHom gi) (hL i).2 hZ _).symm.trans ?_
      refine Eq.trans ?_ (glue_naturality_apply hPle ψ hψ (leOfHom gj) (hL j).2 hZ _)
      rw [map_opHomOfLE_comp_map_opHomOfLE_apply, map_opHomOfLE_comp_map_opHomOfLE_apply]
  refine ⟨t, fun M hM hPM ↦ ?_⟩
  -- on a small `M ⊆ K`, compare both sides on the cover of `M` by the `M ∩ L i`
  refine hH.eq_of_cover (fun i ↦ M ⊓ L i) (fun _ ↦ inf_le_left) (fun p hp ↦ ?_) fun i ↦ ?_
  · obtain ⟨i, hi⟩ := Set.mem_iUnion.1 (hK (hM hp))
    exact Set.mem_iUnion.2 ⟨i, hp, hi⟩
  · have hPMi : P (M ⊓ L i) := hPle inf_le_left hPM
    rw [map_opHomOfLE_comp_map_opHomOfLE_apply, ← glue_naturality_apply hPle ψ hψ _ hPM hPMi,
      map_opHomOfLE_comp_map_opHomOfLE_apply,
      ← map_opHomOfLE_comp_map_opHomOfLE_apply H (hL i).1 inf_le_right]
    refine (congrArg _ (ht i)).trans ?_
    rw [← glue_naturality_apply hPle ψ hψ inf_le_right (hL i).2 hPMi,
      map_opHomOfLE_comp_map_opHomOfLE_apply]

/-- The glued class: the class on `K` whose restriction to every small compact subset `L` is the
image of the restriction of `g` to `L`. -/
private noncomputable def glueFun (K : Compacts X) (g : G.obj (op K)) : H.obj (op K) :=
  (existsUnique_glue hH hP hPle ψ hψ K g).exists.choose

private lemma map_glueFun {K L : Compacts X} (hL : L ≤ K) (hPL : P L) (g : G.obj (op K)) :
    (H.map (opHomOfLE hL)).hom (glueFun hH hP hPle ψ hψ K g) =
      (ψ L hPL).hom ((G.map (opHomOfLE hL)).hom g) :=
  (existsUnique_glue hH hP hPle ψ hψ K g).exists.choose_spec L hL hPL

private lemma eq_glueFun {K : Compacts X} {g : G.obj (op K)} {h : H.obj (op K)}
    (hh : ∀ L (hL : L ≤ K) (hPL : P L),
      (H.map (opHomOfLE hL)).hom h = (ψ L hPL).hom ((G.map (opHomOfLE hL)).hom g)) :
    h = glueFun hH hP hPle ψ hψ K g :=
  (existsUnique_glue hH hP hPle ψ hψ K g).unique hh fun _ hL hPL ↦
    map_glueFun hH hP hPle ψ hψ hL hPL g

/-- **Gluing morphisms into a K-sheaf.** Let `P` be a property of compact sets which passes to
smaller compact sets and holds for every compact set inside some neighbourhood of each point. A
family of maps `ψ K : G(K) ⟶ H(K)` on the compact sets with property `P`, natural for inclusions,
into a K-sheaf of modules `H` is the family of components of a unique morphism `G ⟶ H`
(`TopCat.KPresheaf.IsKSheaf.glueHom_app`, `TopCat.KPresheaf.IsKSheaf.hom_ext_of_small`). -/
noncomputable def IsKSheaf.glueHom : G ⟶ H where
  app K := ModuleCat.ofHom
    { toFun := glueFun hH hP hPle ψ hψ K.unop
      map_add' a b := (eq_glueFun hH hP hPle ψ hψ fun L hL hPL ↦ by
        simp [map_glueFun hH hP hPle ψ hψ hL hPL]).symm
      map_smul' r a := (eq_glueFun hH hP hPle ψ hψ fun L hL hPL ↦ by
        simp [map_glueFun hH hP hPle ψ hψ hL hPL]).symm }
  naturality K K' f := by
    ext g
    refine (eq_glueFun hH hP hPle ψ hψ fun L hL hPL ↦ ?_).symm
    simp only [ConcreteCategory.comp_apply, ModuleCat.hom_ofHom, LinearMap.coe_mk,
      AddHom.coe_mk]
    have hf : f = opHomOfLE (leOfHom f.unop) := rfl
    rw [hf, map_opHomOfLE_comp_map_opHomOfLE_apply, map_glueFun hH hP hPle ψ hψ _ hPL]
    exact congrArg (ψ L hPL).hom (map_opHomOfLE_comp_map_opHomOfLE_apply G _ _ g).symm

/-- The glued morphism has the given components on the small compact sets. -/
theorem IsKSheaf.glueHom_app {K : Compacts X} (hK : P K) :
    (hH.glueHom hP hPle ψ hψ).app (op K) = ψ K hK := by
  ext g
  simpa [IsKSheaf.glueHom, map_opHomOfLE_refl] using map_glueFun hH hP hPle ψ hψ le_rfl hK g

/-- **Gluing isomorphisms of K-sheaves.** If `G` is a K-sheaf too, and the local maps `ψ K` on the
small compact sets are isomorphisms, then the glued morphism `G ⟶ H` is an isomorphism. -/
theorem IsKSheaf.isIso_glueHom (hG : G.IsKSheaf) (hψiso : ∀ K hK, IsIso (ψ K hK)) :
    IsIso (hH.glueHom hP hPle ψ hψ) := by
  have hψ' : ∀ ⦃K L : Compacts X⦄ (hLK : L ≤ K) (hK : P K),
      H.map (opHomOfLE hLK) ≫ inv (ψ L (hPle hLK hK)) = inv (ψ K hK) ≫ G.map (opHomOfLE hLK) := by
    intro K L hLK hK
    rw [IsIso.comp_inv_eq, Category.assoc, hψ hLK hK, IsIso.inv_hom_id_assoc]
  refine ⟨hG.glueHom hP hPle (fun K hK ↦ inv (ψ K hK)) hψ', hG.hom_ext_of_small hP fun K hK ↦ ?_,
    hH.hom_ext_of_small hP fun K hK ↦ ?_⟩
  · rw [NatTrans.comp_app, hH.glueHom_app hP hPle ψ hψ hK, hG.glueHom_app hP hPle _ hψ' hK,
      IsIso.hom_inv_id, NatTrans.id_app]
  · rw [NatTrans.comp_app, hH.glueHom_app hP hPle ψ hψ hK, hG.glueHom_app hP hPle _ hψ' hK,
      IsIso.inv_hom_id, NatTrans.id_app]

end Glue

end TopCat.KPresheaf
