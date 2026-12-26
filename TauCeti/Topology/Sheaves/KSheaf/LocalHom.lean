/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Topology.Sheaves.KSheaf
import Mathlib.CategoryTheory.Limits.Preserves.Shapes.Terminal
import TauCeti.CategoryTheory.Sites.FiniteGluing
import TauCeti.Topology.Sets.Compacts
import TauCeti.Topology.Sheaves.KSheaf.Basic

/-!
# Locality and gluing on compact sets

Let `X` be a Hausdorff space and `P` a property of compact subsets of `X` which holds for every
compact set inside some neighbourhood of each point (for instance, being contained in a member of
a fixed open cover), and which passes to smaller compact sets. Call the compact sets with property
`P` *small*. Every compact set lies under a finite union of compact sets all of whose compact
subsets are small (`TopologicalSpace.Compacts.exists_finset_le_sup_of_forall_mem_nhds`).

For a K-presheaf of types satisfying the first two K-sheaf axioms, an element of the value on a
compact set `K` is determined by its restrictions to the small compact subsets of `K`
(`TopCat.KPresheaf.eq_of_forall_map_eq_of_forall_mem_nhds`), and a family of elements on these,
compatible under restriction, is the family of restrictions of a unique element
(`TopCat.KPresheaf.existsUnique_forall_map_eq_of_forall_mem_nhds`). This is finite gluing along
compact sets (`CategoryTheory.Functor.existsUnique_forall_map_eq_of_finset`) applied to such a
finite cover. Here `P` only has to be local at the points of `K`; for the compact sets inside a
member of an open cover of `K` these are
`TopCat.KPresheaf.IsKSheaf.eq_of_forall_map_eq_types` and
`TopCat.KPresheaf.IsKSheaf.existsUnique_forall_map_eq_types`.

Applied to the presheaf of types of maps from a fixed object to the values of a K-sheaf `H`, in
any category, which inherits the first two K-sheaf axioms from `H`, this says that maps into `H`
are local. A morphism of K-presheaves `G ⟶ H` into a K-sheaf `H` is determined by its components
on the small compact sets (`TopCat.KPresheaf.IsKSheaf.hom_ext_of_forall_app_eq`), and a family of
maps `G(K) ⟶ H(K)` on the small compact sets, natural for inclusions, extends to a morphism
`TopCat.KPresheaf.IsKSheaf.glueHom` (`TopCat.KPresheaf.IsKSheaf.glueHom_app`). Its component on
an arbitrary compact `K` is the map `G(K) ⟶ H(K)` whose restriction to every small compact
`L ⊆ K` is the restriction from `K` to `L` followed by the given map on `L`. If `G` is a K-sheaf
too and the given maps are isomorphisms, the glued morphism is an isomorphism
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

variable {X : TopCat.{w}} [T2Space X] {P : Compacts X → Prop}

section Types

variable {F : KPresheaf (Type v) X} (hF₀ : Nonempty (IsTerminal (F.obj (op ⊥))))
  (hF : ∀ {a b c d : Compacts X} (h : Lattice.BicartSq a b c d),
    IsPullback (F.map (homOfLE h.le₂₄).op) (F.map (homOfLE h.le₃₄).op)
      (F.map (homOfLE h.le₁₂).op) (F.map (homOfLE h.le₁₃).op))
  {K : Compacts X} (hP : ∀ x ∈ K, ∃ N ∈ 𝓝 x, ∀ L : Compacts X, (L : Set X) ⊆ N → P L)

include hF₀ hF hP

/-- **Locality on compact sets.** Let `F` be a K-presheaf of types on a Hausdorff space satisfying
the first two K-sheaf axioms, and let `P` be a property of compact sets which holds for every
compact set inside some neighbourhood of each point of a compact set `K`. Two elements of `F(K)`
are equal if their restrictions to every compact subset of `K` with property `P` are. -/
theorem eq_of_forall_map_eq_of_forall_mem_nhds {y y' : F.obj (op K)}
    (h : ∀ L (hL : L ≤ K), P L → F.map (opHomOfLE hL) y = F.map (opHomOfLE hL) y') : y = y' := by
  obtain ⟨t, L, hL, hKL⟩ := Compacts.exists_finset_le_sup_of_forall_mem_nhds hP
  exact Functor.eq_of_forall_map_eq_of_finset F hF₀ hF L t hKL
    fun x _ M hM hMx ↦ h M hM ((hL x).2 M hMx)

/-- **Gluing on compact sets.** Let `F` be a K-presheaf of types on a Hausdorff space satisfying
the first two K-sheaf axioms, and let `P` be a property of compact sets which passes to smaller
compact sets and holds for every compact set inside some neighbourhood of each point of a compact
set `K`. A family of elements of the values of `F` on the compact subsets of `K` with property `P`,
compatible under restriction, is the family of restrictions of a unique element of `F(K)`. -/
theorem existsUnique_forall_map_eq_of_forall_mem_nhds
    (hPle : ∀ ⦃L M : Compacts X⦄, M ≤ L → P L → P M) (y : ∀ L, L ≤ K → P L → F.obj (op L))
    (hy : ∀ ⦃L M : Compacts X⦄ (hL : L ≤ K) (hPL : P L) (h : M ≤ L),
      F.map (opHomOfLE h) (y L hL hPL) = y M (h.trans hL) (hPle h hPL)) :
    ∃! z : F.obj (op K), ∀ L (h : L ≤ K) (hL : P L), F.map (opHomOfLE h) z = y L h hL := by
  obtain ⟨t, L, hL, hKL⟩ := Compacts.exists_finset_le_sup_of_forall_mem_nhds hP
  obtain ⟨z, hz, hzu⟩ := Functor.existsUnique_forall_map_eq_of_finset F hF₀ hF L
    (fun M ↦ M ≤ K ∧ P M) (fun M hM ↦ y M hM.1 hM.2) (fun _ _ hM _ h ↦ hy hM.1 hM.2 h)
    (fun _ _ hNM hM ↦ ⟨hNM.trans hM.1, hPle hNM hM.2⟩) (fun x ↦ ⟨(hL x).1, (hL x).2 _ le_rfl⟩)
    t hKL
  exact ⟨z, fun M hM hPM ↦ hz M hM ⟨hM, hPM⟩, fun z' hz' ↦ hzu z' fun M hM hPM ↦ hz' M hM hPM.2⟩

end Types

variable {C : Type u} [Category.{v} C] {G H : KPresheaf C X}

/-- The maps from a fixed object `T` to the values of a K-sheaf form a K-presheaf of types which
satisfies the first two K-sheaf axioms. -/
private lemma IsKSheaf.finiteGluing_coyoneda (hH : H.IsKSheaf) (T : C) :
    Nonempty (IsTerminal ((H ⋙ coyoneda.obj (op T)).obj (op ⊥))) ∧
      ∀ {a b c d : Compacts X} (h : Lattice.BicartSq a b c d),
        IsPullback ((H ⋙ coyoneda.obj (op T)).map (homOfLE h.le₂₄).op)
          ((H ⋙ coyoneda.obj (op T)).map (homOfLE h.le₃₄).op)
          ((H ⋙ coyoneda.obj (op T)).map (homOfLE h.le₁₂).op)
          ((H ⋙ coyoneda.obj (op T)).map (homOfLE h.le₁₃).op) :=
  ⟨⟨IsTerminal.isTerminalObj (coyoneda.obj (op T)) _ hH.nonempty_isTerminal.some⟩,
    fun h ↦ (coyoneda.obj (op T)).map_isPullback (hH.isPullback h)⟩

/-- **Maps into a K-sheaf are determined on small compact sets.** Two maps `T ⟶ H(K)` into the
value of a K-sheaf on a compact set `K` agree if their restrictions to every small compact subset
of `K` agree. -/
theorem IsKSheaf.eq_of_forall_map_eq (hH : H.IsKSheaf)
    (hP : ∀ x : X, ∃ N ∈ 𝓝 x, ∀ L : Compacts X, (L : Set X) ⊆ N → P L) {T : C} {K : Compacts X}
    {a b : T ⟶ H.obj (op K)}
    (h : ∀ L (hL : L ≤ K), P L → a ≫ H.map (opHomOfLE hL) = b ≫ H.map (opHomOfLE hL)) :
    a = b :=
  eq_of_forall_map_eq_of_forall_mem_nhds (F := H ⋙ coyoneda.obj (op T))
    (hH.finiteGluing_coyoneda T).1 (hH.finiteGluing_coyoneda T).2 (fun x _ ↦ hP x) h

/-- **Morphisms into a K-sheaf are determined on small compact sets.** Two morphisms of
K-presheaves into a K-sheaf agree if their components on every small compact set agree. -/
theorem IsKSheaf.hom_ext_of_forall_app_eq (hH : H.IsKSheaf)
    (hP : ∀ x : X, ∃ N ∈ 𝓝 x, ∀ L : Compacts X, (L : Set X) ⊆ N → P L) {φ φ' : G ⟶ H}
    (h : ∀ K, P K → φ.app (op K) = φ'.app (op K)) : φ = φ' := by
  refine NatTrans.ext (funext fun ⟨K⟩ ↦ hH.eq_of_forall_map_eq hP fun L hL hPL ↦ ?_)
  rw [← φ.naturality, ← φ'.naturality, h L hPL]

section Glue

variable (hH : H.IsKSheaf) (hP : ∀ x : X, ∃ N ∈ 𝓝 x, ∀ L : Compacts X, (L : Set X) ⊆ N → P L)
  (hPle : ∀ ⦃K L : Compacts X⦄, L ≤ K → P K → P L)
  (ψ : ∀ K : Compacts X, P K → (G.obj (op K) ⟶ H.obj (op K)))
  (hψ : ∀ ⦃K L : Compacts X⦄ (hLK : L ≤ K) (hK : P K),
    G.map (opHomOfLE hLK) ≫ ψ L (hPle hLK hK) = ψ K hK ≫ H.map (opHomOfLE hLK))

include hH hP hψ in
/-- On a compact set `K` there is a unique map `G(K) ⟶ H(K)` whose restriction to every small
compact subset `L` is the restriction from `K` to `L` followed by `ψ L`. -/
private lemma existsUnique_glue (K : Compacts X) :
    ∃! φ : G.obj (op K) ⟶ H.obj (op K), ∀ L (hL : L ≤ K) (hPL : P L),
      φ ≫ H.map (opHomOfLE hL) = G.map (opHomOfLE hL) ≫ ψ L hPL :=
  existsUnique_forall_map_eq_of_forall_mem_nhds (F := H ⋙ coyoneda.obj (op (G.obj (op K))))
    (hH.finiteGluing_coyoneda _).1 (hH.finiteGluing_coyoneda _).2 (fun x _ ↦ hP x) hPle
    (fun L hL hPL ↦ G.map (opHomOfLE hL) ≫ ψ L hPL) fun L M hL hPL h ↦ by
      -- the elements of the presheaf of maps out of `G(K)` are maps, restricted by composition
      change (G.map (opHomOfLE hL) ≫ ψ L hPL) ≫ H.map (opHomOfLE h) = _
      -- restricting the local map on `L` to `M ≤ L` gives the local map on `M`, by naturality
      rw [Category.assoc, ← hψ h hPL, ← Category.assoc, map_opHomOfLE_comp_map_opHomOfLE]

/-- **Gluing morphisms into a K-sheaf.** Let `P` be a property of compact sets which passes to
smaller compact sets and holds for every compact set inside some neighbourhood of each point. A
family of maps `ψ K : G(K) ⟶ H(K)` on the compact sets with property `P`, natural for inclusions,
into a K-sheaf `H` is the family of components of a unique morphism `G ⟶ H`
(`TopCat.KPresheaf.IsKSheaf.glueHom_app`, `TopCat.KPresheaf.IsKSheaf.hom_ext_of_forall_app_eq`). -/
noncomputable def IsKSheaf.glueHom : G ⟶ H where
  app K := (existsUnique_glue hH hP hPle ψ hψ K.unop).exists.choose
  naturality := by
    rintro ⟨K⟩ ⟨K'⟩ f
    -- every morphism of the opposite of a partial order is the reversed inequality
    have hf : f = opHomOfLE (leOfHom f.unop) := rfl
    rw [hf]
    refine hH.eq_of_forall_map_eq hP fun L hL hPL ↦ ?_
    rw [Category.assoc, Category.assoc, map_opHomOfLE_comp_map_opHomOfLE,
      (existsUnique_glue hH hP hPle ψ hψ K).exists.choose_spec L _ hPL,
      (existsUnique_glue hH hP hPle ψ hψ K').exists.choose_spec L hL hPL, ← Category.assoc,
      map_opHomOfLE_comp_map_opHomOfLE]

/-- The glued morphism has the given components on the small compact sets. -/
@[simp]
theorem IsKSheaf.glueHom_app {K : Compacts X} (hK : P K) :
    (hH.glueHom hP hPle ψ hψ).app (op K) = ψ K hK := by
  have := (existsUnique_glue hH hP hPle ψ hψ K).exists.choose_spec K le_rfl hK
  rwa [map_opHomOfLE_refl, map_opHomOfLE_refl, Category.comp_id, Category.id_comp] at this

/-- **Gluing isomorphisms of K-sheaves.** If `G` is a K-sheaf too, and the local maps `ψ K` on the
small compact sets are isomorphisms, then the glued morphism `G ⟶ H` is an isomorphism. -/
theorem IsKSheaf.isIso_glueHom (hG : G.IsKSheaf) (hψiso : ∀ K hK, IsIso (ψ K hK)) :
    IsIso (hH.glueHom hP hPle ψ hψ) := by
  have hψ' : ∀ ⦃K L : Compacts X⦄ (hLK : L ≤ K) (hK : P K),
      H.map (opHomOfLE hLK) ≫ inv (ψ L (hPle hLK hK)) = inv (ψ K hK) ≫ G.map (opHomOfLE hLK) := by
    intro K L hLK hK
    rw [IsIso.comp_inv_eq, Category.assoc, hψ hLK hK, IsIso.inv_hom_id_assoc]
  refine ⟨hG.glueHom hP hPle (fun K hK ↦ inv (ψ K hK)) hψ',
    hG.hom_ext_of_forall_app_eq hP fun K hK ↦ ?_, hH.hom_ext_of_forall_app_eq hP fun K hK ↦ ?_⟩
  · rw [NatTrans.comp_app, hH.glueHom_app hP hPle ψ hψ hK, hG.glueHom_app hP hPle _ hψ' hK,
      IsIso.hom_inv_id, NatTrans.id_app]
  · rw [NatTrans.comp_app, hH.glueHom_app hP hPle ψ hψ hK, hG.glueHom_app hP hPle _ hψ' hK,
      IsIso.inv_hom_id, NatTrans.id_app]

end Glue

end TopCat.KPresheaf
