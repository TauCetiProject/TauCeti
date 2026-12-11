/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.CategoryTheory.Limits.Lattice
public import TauCeti.CategoryTheory.Thin
public import TauCeti.Order.CompleteLattice.MulticoequalizerDiagram
public import TauCeti.Topology.Sheaves.CoverSystems
public import TauCeti.Topology.Sheaves.KSheaf.ShortExact

/-!
# The augmented Čech complex of a finite family of compact sets

Let `F` be a K-presheaf of cochain complexes on a Hausdorff space `X` and let `W 0, …, W (n - 1)`
be compact subsets of `X`. Restricting to `M ∩ -` is an operation on K-presheaves, and the
restriction maps `F(K) ⟶ F(M ∩ K)` form a morphism `F ⟶ F(M ∩ -)`
(`TopCat.KPresheaf.infRestriction`). The *Čech cone* of `F` along `W`
(`TopCat.KPresheaf.cechCone`) is the iterated mapping cone of these restrictions: for `n = 0` it is
`F`, and for `n + 1` members it is the mapping cone of the restriction
`F_{W'} ⟶ F_{W'}(W 0 ∩ -)` of the Čech cone along the remaining members `W' = W 1, …, W n`.
Unfolding the mapping cones, its value at a compact set `Y` is, in degree `k`, the direct sum over
the subsets `s ⊆ {0, …, n - 1}` of `F(Y ∩ ⋂_{i ∈ s} W i)` in degree `k + n - #s`, with the
differential of `F` and the alternating restrictions. Informally, up to the shift by `n` and signs,
it is the total complex of the augmented ordered Čech complex
`F(Y) ⟶ ⨁ᵢ F(Y ∩ W i) ⟶ ⨁_{i < j} F(Y ∩ W i ∩ W j) ⟶ ⋯` of the family `Y ∩ W i`, oriented by the
order of the indices; this comparison is a heuristic description, not proved in this file.

**The Čech cone along a finite compact cover is acyclic**
(`TopCat.KPresheaf.acyclic_cechCone_obj`). If `F` satisfies the first two homotopy K-sheaf axioms
of Pardon (Definition A.2.5), that is, `F(∅)` is acyclic and the Mayer–Vietoris map of every
bicartesian square of compact sets is a quasi-isomorphism, then the Čech cone of `F` along `W` is
acyclic at every compact set `Y ⊆ ⋃ᵢ W i`. This is the heart of Pardon's Proposition A.4.14, by
which the global sections of such a complex compute its Čech hypercohomology for finite compact
covers; in particular the Čech cone along a finite compact cover of a compact space is acyclic at
`X` (`TopCat.KPresheaf.acyclic_cechCone_obj_top`).

The proof is an induction on the number of members, for all compact sets `Y` at once. The
Mayer–Vietoris axiom passes to the restrictions `F(M ∩ -)`, since intersecting with `M`
preserves bicartesian squares in the distributive lattice of compact sets, and to mapping cones
(`TopCat.KPresheaf.quasiIso_mayerVietorisDesc_mappingConeFunctor`), so every Čech cone `G` of `F`
satisfies it (`TopCat.KPresheaf.quasiIso_mayerVietorisDesc_cechCone`). Write
`L = W 1 ∪ ⋯ ∪ W n`. For `Y ⊆ W 0 ∪ L` the square of `W 0 ∩ Y` and `L ∩ Y` is bicartesian with
union `Y`, and by induction the Čech cone `G` along `W 1, …, W n` is acyclic at `L ∩ Y` and at
`W 0 ∩ L ∩ Y`. The Mayer–Vietoris axiom of `G` for this square then makes the restriction
`G(Y) ⟶ G(W 0 ∩ Y)` a quasi-isomorphism (`TopCat.KPresheaf.quasiIso_map_of_bicartSq`), so its
mapping cone, the Čech cone along `W` at `Y`, is acyclic.

## Main definitions

* `TopCat.KPresheaf.restrictInf F M`: the restriction `K ↦ F(M ∩ K)` of `F` to the intersections
  with `M`, with the restriction maps `TopCat.KPresheaf.infRestriction F M : F ⟶ F(M ∩ -)` and
  `TopCat.KPresheaf.restrictInfMap F h : F(M ∩ -) ⟶ F(M' ∩ -)` for `M' ⊆ M`. On a compact space,
  `TopCat.KPresheaf.prodFunctorCompIsoRestrictInf` identifies it with the composite of `F` with the
  categorical product `M ⨯ -`, and `TopCat.KPresheaf.restrictInfTopIso` identifies `F(X ∩ -)` with
  `F`.
* `TopCat.KPresheaf.restrictInfFunctor F`: the restrictions `F(Y ∩ -)` as a functor of `Y`, with
  the identifications `TopCat.KPresheaf.restrictInfFunctorEvalIso` of its values at `M` with
  `F(M ∩ -)` and, on a compact space, `TopCat.KPresheaf.restrictInfFunctorTopIso` of its values at
  `X` with `F`.
* `TopCat.KPresheaf.cechCone F W`: the iterated mapping cone of the restrictions of `F` to the
  members of a finite family `W` of compact sets.

## Main results

* `TopCat.KPresheaf.quasiIso_mayerVietorisDesc_restrictInf`,
  `TopCat.KPresheaf.quasiIso_mayerVietorisDesc_cechCone`: the Mayer–Vietoris axiom passes to the
  restrictions `F(M ∩ -)` and to Čech cones.
* `TopCat.KPresheaf.acyclic_cechCone_obj`: the Čech cone along `W` is acyclic on the compact sets
  covered by `W`.
* `TopCat.KPresheaf.acyclic_obj_of_forall_le`: local acyclicity is global. If `F` is acyclic on
  the compact subsets of each member of `W`, it is acyclic on every compact set covered by `W`,
  since the Čech cone along `W` is acyclic there, and peeling off one member at a time recovers
  `F(Y)` up to quasi-isomorphism.

## References

* J. Pardon, *An algebraic approach to virtual fundamental cycles on moduli spaces of
  pseudo-holomorphic curves*, Geom. Topol. 20 (2016), arXiv:1309.2370v6, Appendix A,
  Definition A.2.5, Definition A.4.10 and Proposition A.4.14.
-/

public section

noncomputable section

open CategoryTheory Limits Opposite TopologicalSpace HomologicalComplex CochainComplex

universe w v u

namespace TopCat.KPresheaf

variable {X : TopCat.{w}} [T2Space X]

/-! ### Restriction to the intersections with a compact set -/

section Restriction

variable {A : Type*} [Category* A] (F : KPresheaf A X) (M : Compacts X)

/-- The restriction `K ↦ F(M ∩ K)` of a K-presheaf `F` to the intersections with a compact set
`M`. -/
@[expose] def restrictInf : KPresheaf A X :=
  -- `Monotone.functor` reads the function off the type of its proof, so `show` states it.
  (show Monotone fun K : Compacts X ↦ M ⊓ K from fun _ _ h ↦ inf_le_inf_left M h).functor.op ⋙ F

/-- The value of `F(M ∩ -)` at a compact set `K` is `F(M ∩ K)`. -/
@[simp]
theorem restrictInf_obj (K : (Compacts X)ᵒᵖ) :
    (F.restrictInf M).obj K = F.obj (op (M ⊓ K.unop)) :=
  (rfl)

/-- The restriction maps of `F(M ∩ -)` are those of `F` between the intersections with `M`. -/
@[simp]
theorem restrictInf_map {K K' : (Compacts X)ᵒᵖ} (f : K ⟶ K') :
    (F.restrictInf M).map f =
      F.map (opHomOfLE (inf_le_inf_left M (leOfHom f.unop) : M ⊓ K'.unop ≤ M ⊓ K.unop)) :=
  (rfl)

/-- The restriction maps `F(K) ⟶ F(M ∩ K)` from a compact set `K` to its intersection with `M`, as
a morphism `F ⟶ F(M ∩ -)` of K-presheaves. -/
def infRestriction : F ⟶ F.restrictInf M where
  app K := F.map (opHomOfLE (inf_le_right : M ⊓ K.unop ≤ K.unop))
  naturality K K' f := by
    -- the square read through `restrictInf_obj` and `restrictInf_map`
    change F.map f ≫ F.map (opHomOfLE (inf_le_right : M ⊓ K'.unop ≤ K'.unop)) =
      F.map (opHomOfLE (inf_le_right : M ⊓ K.unop ≤ K.unop)) ≫
        F.map (opHomOfLE (inf_le_inf_left M (leOfHom f.unop) : M ⊓ K'.unop ≤ M ⊓ K.unop))
    rw [← F.map_comp, ← F.map_comp]
    -- morphisms of compact sets are proofs of inclusion
    rfl

@[simp]
theorem infRestriction_app (K : (Compacts X)ᵒᵖ) :
    (F.infRestriction M).app K = F.map (opHomOfLE (inf_le_right : M ⊓ K.unop ≤ K.unop)) :=
  (rfl)

variable {M} in
/-- The restrictions `F(M ∩ K) ⟶ F(M' ∩ K)` for `M' ⊆ M`, as a morphism `F(M ∩ -) ⟶ F(M' ∩ -)` of
K-presheaves. -/
@[expose] def restrictInfMap {M' : Compacts X} (h : M' ≤ M) :
    F.restrictInf M ⟶ F.restrictInf M' where
  app K := F.map (opHomOfLE (inf_le_inf_right K.unop h))
  naturality _ _ _ := by
    simp only [restrictInf_map]
    exact F.map_comp_map_eq_map_comp_map _ _ _ _

variable {M} in
@[simp]
theorem restrictInfMap_app {M' : Compacts X} (h : M' ≤ M) (K : (Compacts X)ᵒᵖ) :
    (F.restrictInfMap h).app K = F.map (opHomOfLE (inf_le_inf_right K.unop h)) :=
  (rfl)

/-- The restrictions `F(Y ∩ -)` of `F`, as a functor of the compact set `Y`. -/
@[expose, simps obj map]
def restrictInfFunctor : (Compacts X)ᵒᵖ ⥤ KPresheaf A X where
  obj Y := F.restrictInf Y.unop
  map f := F.restrictInfMap (leOfHom f.unop)
  map_id Y := by
    ext K
    exact F.map_id _
  map_comp f g := by
    ext K
    exact F.map_comp _ _

/-- The values of `F(Y ∩ -)` at `M`, as a functor of `Y`, form the restriction `F(M ∩ -)`. -/
def restrictInfFunctorEvalIso :
    F.restrictInfFunctor ⋙ (evaluation _ _).obj (op M) ≅ F.restrictInf M :=
  NatIso.ofComponents
    (fun Y ↦ F.mapIso (eqToIso (congrArg op (inf_comm Y.unop M).symm)).symm)
    fun _ ↦ Functor.map_comp_map_eq_map_comp_map F _ _ _ _

@[simp]
theorem restrictInfFunctorEvalIso_hom_app (Y : (Compacts X)ᵒᵖ) :
    (F.restrictInfFunctorEvalIso M).hom.app Y =
      F.map (opHomOfLE (inf_comm M Y.unop).le) :=
  F.congr_map (Subsingleton.elim _ _)

@[simp]
theorem restrictInfFunctorEvalIso_inv_app (Y : (Compacts X)ᵒᵖ) :
    (F.restrictInfFunctorEvalIso M).inv.app Y =
      F.map (opHomOfLE (inf_comm Y.unop M).le) :=
  F.congr_map (Subsingleton.elim _ _)

variable [CompactSpace X]

/-- On a compact space, the restriction `F(M ∩ -)` is the composite of `F` with the product
functor `M ⨯ -`, since the categorical product of compact sets is their intersection. -/
def prodFunctorCompIsoRestrictInf : (prod.functor.obj M).op ⋙ F ≅ F.restrictInf M :=
  NatIso.ofComponents (fun K ↦ F.mapIso (eqToIso (CompleteLattice.prod_eq_inf M K.unop)).symm.op)
    fun _ ↦ by
    simp only [Functor.comp_map, Functor.mapIso_hom, restrictInf_map]
    exact F.map_comp_map_eq_map_comp_map _ _ _ _

@[simp]
theorem prodFunctorCompIsoRestrictInf_hom_app (K : (Compacts X)ᵒᵖ) :
    (F.prodFunctorCompIsoRestrictInf M).hom.app K =
      F.map (opHomOfLE (CompleteLattice.prod_eq_inf M K.unop).ge) :=
  F.congr_map (Subsingleton.elim _ _)

@[simp]
theorem prodFunctorCompIsoRestrictInf_inv_app (K : (Compacts X)ᵒᵖ) :
    (F.prodFunctorCompIsoRestrictInf M).inv.app K =
      F.map (opHomOfLE (CompleteLattice.prod_eq_inf M K.unop).le) :=
  F.congr_map (Subsingleton.elim _ _)

/-- On a compact space, the restriction `F(X ∩ -)` to the intersections with the whole space is
`F`. -/
def restrictInfTopIso : F.restrictInf ⊤ ≅ F :=
  NatIso.ofComponents (fun K ↦ F.mapIso (iso_of_both_ways
    (homOfLE (le_inf le_top le_rfl) : K.unop ⟶ ⊤ ⊓ K.unop) (homOfLE inf_le_right)).op) fun _ ↦ by
    simp only [Functor.mapIso_hom, restrictInf_map]
    exact F.map_comp_map_eq_map_comp_map _ _ _ _

@[simp]
theorem restrictInfTopIso_hom_app (K : (Compacts X)ᵒᵖ) :
    F.restrictInfTopIso.hom.app K =
      F.map (opHomOfLE (le_inf le_top le_rfl : K.unop ≤ ⊤ ⊓ K.unop)) :=
  (rfl)

@[simp]
theorem restrictInfTopIso_inv_app (K : (Compacts X)ᵒᵖ) :
    F.restrictInfTopIso.inv.app K = F.map (opHomOfLE (inf_le_right : ⊤ ⊓ K.unop ≤ K.unop)) :=
  (rfl)

/-- The sections of `F(Y ∩ -)` over `X`, as a functor of `Y`, are those of `F`. -/
def restrictInfFunctorTopIso :
    F.restrictInfFunctor ⋙ (evaluation _ _).obj (op ⊤) ≅ F :=
  NatIso.ofComponents
    (fun Y ↦ F.mapIso (eqToIso (congrArg op (inf_top_eq Y.unop).symm)).symm)
    fun _ ↦ Functor.map_comp_map_eq_map_comp_map F _ _ _ _

@[simp]
theorem restrictInfFunctorTopIso_hom_app (Y : (Compacts X)ᵒᵖ) :
    F.restrictInfFunctorTopIso.hom.app Y = F.map (opHomOfLE (inf_top_eq Y.unop).ge) :=
  F.congr_map (Subsingleton.elim _ _)

@[simp]
theorem restrictInfFunctorTopIso_inv_app (Y : (Compacts X)ᵒᵖ) :
    F.restrictInfFunctorTopIso.inv.app Y = F.map (opHomOfLE (inf_top_eq Y.unop).le) :=
  F.congr_map (Subsingleton.elim _ _)

end Restriction

variable {C : Type u} [Category.{v} C] [Abelian C]

/-- The Mayer–Vietoris axiom passes from `F` to its restriction `F(M ∩ -)`: the Mayer–Vietoris
map of `F(M ∩ -)` for a bicartesian square is that of `F` for the intersections with `M`, which
form a bicartesian square since the lattice of compact sets is distributive. -/
theorem quasiIso_mayerVietorisDesc_restrictInf {F : KPresheaf (CochainComplex C ℤ) X}
    (M : Compacts X) {K₁ K₂ K₃ K₄ : Compacts X} (h : Lattice.BicartSq K₁ K₂ K₃ K₄)
    [hF : QuasiIso (F.mayerVietorisDesc (h.inf_left M))] :
    QuasiIso ((F.restrictInf M).mayerVietorisDesc h) := by
  -- The Mayer–Vietoris map of `F(M ∩ -)` is, by definition of the composite functor, that of
  -- `F` at the intersections with `M`.
  rw [F.mayerVietorisDesc_eq_desc] at hF
  rw [mayerVietorisDesc_eq_desc]
  exact hF

/-! ### Čech cones -/

section CechCone

variable (F : KPresheaf (CochainComplex C ℤ) X)

/-- The **Čech cone** of `F` along a finite family `W` of compact sets: `F` itself for the empty
family, and otherwise the mapping cone of the restriction `G ⟶ G(W 0 ∩ -)` of the Čech cone `G`
along the remaining members `W 1, …, W n`. Its value at a compact set `Y` is, up to a shift by the
number of members and signs, the total complex of the augmented ordered Čech complex of the
family `Y ∩ W i`. -/
def cechCone : {n : ℕ} → (Fin n → Compacts X) → KPresheaf (CochainComplex C ℤ) X
  | 0, _ => F
  | _ + 1, W => NatTrans.mappingConeFunctor ((cechCone (Fin.tail W)).infRestriction (W 0))

/-- The Čech cone along the empty family is `F`. -/
@[simp]
theorem cechCone_zero (W : Fin 0 → Compacts X) : F.cechCone W = F :=
  (rfl)

/-- The Čech cone along `W 0, …, W n` is the mapping cone of the restriction of the Čech cone
along `W 1, …, W n` to the intersections with `W 0`. -/
theorem cechCone_succ {n : ℕ} (W : Fin (n + 1) → Compacts X) :
    F.cechCone W =
      NatTrans.mappingConeFunctor ((F.cechCone (Fin.tail W)).infRestriction (W 0)) :=
  (rfl)

variable {F}

/-- **The Mayer–Vietoris axiom passes to Čech cones.** If the Mayer–Vietoris map of `F` for every
bicartesian square of compact sets is a quasi-isomorphism, then so is that of the Čech cone of `F`
along any finite family of compact sets. -/
theorem quasiIso_mayerVietorisDesc_cechCone
    (hF : ∀ ⦃K₁ K₂ K₃ K₄ : Compacts X⦄ (h : Lattice.BicartSq K₁ K₂ K₃ K₄),
      QuasiIso (F.mayerVietorisDesc h)) :
    ∀ {n : ℕ} (W : Fin n → Compacts X) ⦃K₁ K₂ K₃ K₄ : Compacts X⦄
      (h : Lattice.BicartSq K₁ K₂ K₃ K₄), QuasiIso ((F.cechCone W).mayerVietorisDesc h)
  | 0, W => fun _ _ _ _ h ↦ by
    rw [cechCone_zero]
    exact hF h
  | n + 1, W => fun _ _ _ _ h ↦ by
    have hG := quasiIso_mayerVietorisDesc_cechCone hF (Fin.tail W)
    have := hG h
    have := hG (h.inf_left (W 0))
    have := quasiIso_mayerVietorisDesc_restrictInf (F := F.cechCone (Fin.tail W)) (W 0) h
    rw [cechCone_succ]
    exact quasiIso_mayerVietorisDesc_mappingConeFunctor _ h

/-- **The Čech cone along a finite cover is acyclic** (the heart of Pardon, Proposition
A.4.14; informally, the Čech cone models the augmented ordered Čech complex up to shift and
signs). Let `F` be a K-presheaf of cochain complexes such that `F(∅)` is acyclic and
the Mayer–Vietoris map of every bicartesian square of compact sets is a quasi-isomorphism, the
first two homotopy K-sheaf axioms. Then for every finite family `W` of compact sets the Čech cone
of `F` along `W` is acyclic at every compact set `Y` covered by the members of `W`. -/
theorem acyclic_cechCone_obj (h₀ : (F.obj (op ⊥)).Acyclic)
    (hF : ∀ ⦃K₁ K₂ K₃ K₄ : Compacts X⦄ (h : Lattice.BicartSq K₁ K₂ K₃ K₄),
      QuasiIso (F.mayerVietorisDesc h)) :
    ∀ {n : ℕ} (W : Fin n → Compacts X) (Y : Compacts X), (Y : Set X) ⊆ ⋃ i, (W i : Set X) →
      ((F.cechCone W).obj (op Y)).Acyclic
  | 0, W, Y, hY => by
    -- `Y` is covered by the empty family, so it is empty
    obtain rfl : Y = ⊥ := by
      ext x
      simpa using fun hx ↦ hY hx
    rw [cechCone_zero]
    exact h₀
  | n + 1, W, Y, hY => by
    let G := F.cechCone (Fin.tail W)
    -- the union `L` of the remaining members, and the square of `W 0 ∩ Y` and `L ∩ Y`
    let L : Compacts X := Finset.univ.sup (Fin.tail W)
    have hmemL (x : X) : x ∈ (L : Set X) ↔ x ∈ ⋃ i, (Fin.tail W i : Set X) := by
      simp [L, Compacts.coe_finset_sup, Finset.sup_set_eq_biUnion]
    have hL (Z : Compacts X) (hZ : Z ≤ L) : (Z : Set X) ⊆ ⋃ i, (Fin.tail W i : Set X) :=
      fun x hx ↦ (hmemL x).1 (hZ hx)
    have hsq : Lattice.BicartSq ((W 0 ⊓ Y) ⊓ (L ⊓ Y)) (W 0 ⊓ Y) (L ⊓ Y) Y := by
      refine ⟨?_, rfl⟩
      rw [← inf_sup_right, inf_eq_right]
      intro x hx
      obtain ⟨i, hxi⟩ := Set.mem_iUnion.1 (hY hx)
      refine Fin.cases (fun hx0 ↦ Or.inl hx0) (fun i hxi ↦ Or.inr ?_) i hxi
      exact (hmemL x).2 (Set.mem_iUnion.2 ⟨i, hxi⟩)
    have := quasiIso_mayerVietorisDesc_cechCone hF (Fin.tail W) hsq
    -- by induction `G` is acyclic at `L ∩ Y` and at `W 0 ∩ Y ∩ (L ∩ Y)`, both contained in `L`
    have h₃ := acyclic_cechCone_obj h₀ hF (Fin.tail W) (L ⊓ Y) (hL _ inf_le_left)
    have h₁ := acyclic_cechCone_obj h₀ hF (Fin.tail W) ((W 0 ⊓ Y) ⊓ (L ⊓ Y))
      (hL _ (inf_le_right.trans inf_le_left))
    have hq : QuasiIso (G.map (opHomOfLE hsq.le₂₄)) := G.quasiIso_map_of_bicartSq hsq h₃ h₁
    -- this restriction is the component of `G ⟶ G(W 0 ∩ -)` at `Y`
    have hq' : QuasiIso ((G.infRestriction (W 0)).app (op Y)) := by
      rw [infRestriction_app]
      exact hq
    rw [cechCone_succ, NatTrans.mappingConeFunctor_obj]
    exact (quasiIso_iff_acyclic_mappingCone _).1 hq'

/-- On a compact Hausdorff space, the Čech cone of `F` along the members of a finite compact cover
is acyclic at `X`, when `F(∅)` is acyclic and the Mayer–Vietoris map of every bicartesian square of
compact sets is a quasi-isomorphism. -/
theorem acyclic_cechCone_obj_top [CompactSpace X] (h₀ : (F.obj (op ⊥)).Acyclic)
    (hF : ∀ ⦃K₁ K₂ K₃ K₄ : Compacts X⦄ (h : Lattice.BicartSq K₁ K₂ K₃ K₄),
      QuasiIso (F.mayerVietorisDesc h))
    (U : TauCeti.Topology.FiniteCompactCover X) :
    ((F.cechCone fun i ↦ U.compacts ⟨i⟩).obj (op ⊤)).Acyclic :=
  acyclic_cechCone_obj h₀ hF _ ⊤ fun x _ ↦ by
    obtain ⟨i, hx⟩ := Set.mem_iUnion.1 (U.iUnion_eq_univ ▸ Set.mem_univ x)
    exact Set.mem_iUnion.2 ⟨i.down, hx⟩

/-- If `F` is acyclic at every compact subset of `M`, then so is every Čech cone of `F`. -/
private theorem acyclic_cechCone_obj_of_le {M : Compacts X}
    (hM : ∀ Z ≤ M, (F.obj (op Z)).Acyclic) :
    ∀ {n : ℕ} (V : Fin n → Compacts X) (Z : Compacts X), Z ≤ M →
      ((F.cechCone V).obj (op Z)).Acyclic
  | 0, V, Z, hZ => by
    rw [cechCone_zero]
    exact hM Z hZ
  | n + 1, V, Z, hZ => by
    -- the mapping cone of a map between acyclic complexes
    rw [cechCone_succ, NatTrans.mappingConeFunctor_obj]
    exact (quasiIso_iff_acyclic_mappingCone _).1 (quasiIso_of_acyclic _
      (acyclic_cechCone_obj_of_le hM (Fin.tail V) Z hZ)
      (acyclic_cechCone_obj_of_le hM (Fin.tail V) _ (inf_le_right.trans hZ)))

/-- If the Čech cone of `F` along `W` is acyclic at `Y`, and `F` is acyclic at every compact
subset of every member of `W`, then `F` is acyclic at `Y`. -/
private theorem acyclic_obj_of_acyclic_cechCone_obj :
    ∀ {n : ℕ} (W : Fin n → Compacts X), (∀ i, ∀ Z ≤ W i, (F.obj (op Z)).Acyclic) →
      ∀ Y : Compacts X, ((F.cechCone W).obj (op Y)).Acyclic → (F.obj (op Y)).Acyclic
  | 0, W, _, Y, hY => by
    rwa [cechCone_zero] at hY
  | n + 1, W, hloc, Y, hY => by
    -- the Čech cone along `W` at `Y` is the mapping cone of a map to the Čech cone along the
    -- remaining members at `W 0 ∩ Y`, which is acyclic since `W 0 ∩ Y ≤ W 0`
    rw [cechCone_succ, NatTrans.mappingConeFunctor_obj] at hY
    have := (quasiIso_iff_acyclic_mappingCone _).2 hY
    have ht := acyclic_cechCone_obj_of_le (hloc 0) (Fin.tail W) (W 0 ⊓ Y) inf_le_left
    exact acyclic_obj_of_acyclic_cechCone_obj (Fin.tail W) (fun i ↦ hloc i.succ) Y
      fun k ↦ (exactAt_iff_of_quasiIsoAt
        (((F.cechCone (Fin.tail W)).infRestriction (W 0)).app (op Y)) k).2 (ht k)

/-- **Local acyclicity is global** for the first two homotopy K-sheaf axioms. Let `F` be a
K-presheaf of cochain complexes such that `F(∅)` is acyclic and the Mayer–Vietoris map of every
bicartesian square of compact sets is a quasi-isomorphism, and let `W` be a finite family of compact
sets such that `F` is acyclic at every compact subset of every member of `W`. Then `F` is acyclic
at every compact set covered by the members of `W`. -/
theorem acyclic_obj_of_forall_le (h₀ : (F.obj (op ⊥)).Acyclic)
    (hF : ∀ ⦃K₁ K₂ K₃ K₄ : Compacts X⦄ (h : Lattice.BicartSq K₁ K₂ K₃ K₄),
      QuasiIso (F.mayerVietorisDesc h))
    {n : ℕ} (W : Fin n → Compacts X) (hloc : ∀ i, ∀ Z ≤ W i, (F.obj (op Z)).Acyclic)
    (Y : Compacts X) (hY : (Y : Set X) ⊆ ⋃ i, (W i : Set X)) : (F.obj (op Y)).Acyclic :=
  acyclic_obj_of_acyclic_cechCone_obj W hloc Y (acyclic_cechCone_obj h₀ hF W Y hY)

end CechCone

end TopCat.KPresheaf
