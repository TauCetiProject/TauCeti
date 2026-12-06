/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.CategoryTheory.Sites.SheafCohomology.Cech.Refinement
public import TauCeti.CategoryTheory.Sites.SheafCohomology.Cech.Total.CohomologyPresheaves
public import TauCeti.Topology.Sheaves.KSheaf.Cech
public import TauCeti.Topology.Sheaves.KSheaf.Pure.Basic

/-!
# Compact-cover Čech cohomology of K-presheaves with zero stalks

On a compact Hausdorff space `X`, the compact-cover Čech cohomology of a K-presheaf
(`TauCeti.Topology.compactCoverCechCohomology`, Pardon, Definition A.4.10) is a colimit over finite
compact covers, so a Čech class vanishes as soon as it dies on some finer cover. This file shows
that for a K-presheaf of modules `G` which vanishes at `∅`, whose values are colimits over compact
neighbourhoods (the first and third K-sheaf axioms) and whose stalks `G({x})` vanish, every Čech
cochain already dies on a finer cover
(`TopCat.KPresheaf.exists_cechComplexMap_f_apply_eq_zero`). Each coordinate of the cochain is a
class on a compact set, which vanishes near every point
(`TopCat.KPresheaf.exists_mem_nhds_map_inf_eq_zero`). Near a point `p` one compact neighbourhood
`N p` serves for the finitely many coordinates. By compactness finitely many of the `N p` cover
`X`, and the pieces `U i ∩ N p` form the finer cover. Hence the compact-cover Čech cohomology of
`G` vanishes in every degree
(`TopCat.KPresheaf.isZero_compactCoverCechCohomology_obj_of_forall_isZero_singleton`).

For a K-presheaf `F` of cochain complexes of modules whose terms vanish below a common degree, with
`F(∅)` acyclic and satisfying the third homotopy K-sheaf axiom, the cohomology presheaves
`K ↦ H^q(F(K))` satisfy these hypotheses as soon as the stalks `F({x})` are acyclic, since
cohomology commutes with filtered colimits of modules. The compact-cover Čech hypercohomology of
`F` is filtered by these cohomology presheaves, so it vanishes in every degree
(`TopCat.KPresheaf.isZero_compactCoverCechHypercohomology_obj_of_forall_acyclic_singleton`). This
is the vanishing statement behind the Čech half of Pardon's Proposition A.4.18, which Pardon
deduces from it by passing to the mapping cone of a morphism that is a quasi-isomorphism on all
stalks.

The argument chases elements through filtered colimits, so it is stated for modules over a ring.

## Main results

* `TopCat.KPresheaf.exists_cechComplexMap_f_apply_eq_zero`: Čech cochains of a K-presheaf of
  modules with zero stalks die on a finer finite compact cover.
* `TopCat.KPresheaf.isZero_compactCoverCechCohomology_obj_of_forall_isZero_singleton`: its
  compact-cover Čech cohomology vanishes.
* `TopCat.KPresheaf.isZero_compactCoverCechHypercohomology_obj_of_forall_acyclic_singleton`: the
  compact-cover Čech hypercohomology of a bounded-below K-presheaf of complexes with acyclic stalks
  vanishes.

## References

* J. Pardon, *An algebraic approach to virtual fundamental cycles on moduli spaces of
  pseudo-holomorphic curves*, Geom. Topol. 20 (2016), arXiv:1309.2370v6, Appendix A.4,
  Definition A.4.10 and Proposition A.4.18.
-/

public section

open CategoryTheory Limits Opposite TopologicalSpace Topology HomologicalComplex
open TauCeti.CategoryTheory TauCeti.Topology

universe u

namespace TopCat.KPresheaf

variable {X : TopCat.{u}} [CompactSpace X] [T2Space X] {R : Type u} [Ring R]
  {G : KPresheaf (ModuleCat.{u} R) X}

/-- **Čech cochains die on a finer cover.** Let `G` be a K-presheaf of modules on a compact
Hausdorff space which vanishes at `∅`, whose values are colimits over compact neighbourhoods, and
whose stalks `G({x})` vanish. Then every Čech cochain of a finite compact cover `U` is sent to zero
by the refinement map to some finite compact cover. -/
theorem exists_cechComplexMap_f_apply_eq_zero (hbot : IsZero (G.obj (op ⊥)))
    (hcolim : ∀ K : Compacts X, Nonempty (IsColimit (G.coconeOfCompacts K)))
    (hstalk : ∀ x : X, IsZero (G.obj (op {x}))) (U : FiniteCompactCover X) (n : ℕ)
    (c : ((cechComplexFunctor U.compacts).obj G).X n) :
    ∃ (V : FiniteCompactCover X) (φ : V.toFormalCoproduct ⟶ U.toFormalCoproduct),
      ((cechComplexMap G φ).f n).hom c = 0 := by
  classical
  -- the coordinate of `c` at a tuple `a` of members, a class on `∏ⱼ U (a j)`
  let ι := ULift.{u} (Fin U.n)
  let K (a : Fin (n + 1) → ι) : Compacts X := ∏ᶜ fun j ↦ U.compacts (a j)
  let c' (a : Fin (n + 1) → ι) : G.obj (op (K a)) := (Pi.π _ a : _ ⟶ G.obj (op (K a))).hom c
  -- near each point `p`, every coordinate vanishes on a common compact neighbourhood `N p`
  choose M hM hMc using fun p (a : Fin (n + 1) → ι) ↦
    exists_mem_nhds_map_inf_eq_zero hbot hcolim (hstalk p) (K a) (c' a)
  let N (p : X) : Compacts X := Finset.univ.inf (M p)
  have hN (p : X) : (N p : Set X) ∈ 𝓝 p :=
    Finset.inf_induction (p := fun L : Compacts X ↦ (L : Set X) ∈ 𝓝 p)
      (by simp only [Compacts.coe_top, Filter.univ_mem])
      (fun _ h₁ _ h₂ ↦ by rw [Compacts.coe_inf]; exact Filter.inter_mem h₁ h₂)
      (fun a _ ↦ hM p a)
  obtain ⟨t, -, ht⟩ := isCompact_univ.elim_nhds_subcover (fun p ↦ (N p : Set X)) fun p _ ↦ hN p
  -- the finer cover by the pieces `U i ∩ N p` for `p ∈ t`
  let W (q : t × ι) : Compacts X := U.compacts q.2 ⊓ N q.1
  have hW : ⋃ q, (W q : Set X) = Set.univ := by
    refine Set.eq_univ_of_forall fun x ↦ ?_
    obtain ⟨i, hi⟩ := Set.mem_iUnion.1 (U.iUnion_eq_univ.symm ▸ Set.mem_univ x)
    obtain ⟨p, hp, hxp⟩ := Set.mem_iUnion₂.1 (ht (Set.mem_univ x))
    exact Set.mem_iUnion.2 ⟨(⟨p, hp⟩, i), by simpa [W, Compacts.coe_inf] using ⟨hi, hxp⟩⟩
  obtain ⟨V, ⟨e⟩⟩ := FiniteCompactCover.exists_iso W hW
  let ψ : FormalCoproduct.mk _ W ⟶ U.toFormalCoproduct := ⟨Prod.snd, fun _ ↦ homOfLE inf_le_left⟩
  refine ⟨V, e.hom ≫ ψ, ?_⟩
  suffices hψ : ((cechComplexMap G ψ).f n).hom c = 0 by
    rw [cechComplexMap_comp, HomologicalComplex.comp_f, ModuleCat.comp_apply, hψ, map_zero]
  refine cechComplexFunctor_obj_X_ext _ _ fun b ↦ ?_
  -- the coordinate at `b` is the coordinate of `c` at `a = Prod.snd ∘ b`, restricted to
  -- `∏ⱼ W (b j) ⊆ K a ∩ N p ⊆ K a ∩ M p a`, where `p` is the point of `b 0`
  have hle : (∏ᶜ fun j ↦ W (b j)) ≤ K (ψ.f ∘ b) ⊓ M (b 0).1 (ψ.f ∘ b) :=
    le_inf (leOfHom (Limits.Pi.map fun j ↦ ψ.φ (b j)))
      ((leOfHom (Pi.π _ 0)).trans (inf_le_right.trans (Finset.inf_le (Finset.mem_univ _))))
  rw [map_zero, map_zero, ← ConcreteCategory.comp_apply, cechXIso_hom_π]
  refine (ConcreteCategory.congr_hom (cechComplexMap_f_π G ψ n b) c).trans ?_
  rw [Subsingleton.elim (Limits.Pi.map fun j ↦ ψ.φ (b j)).op (opHomOfLE (hle.trans inf_le_left))]
  refine (map_opHomOfLE_comp_map_opHomOfLE_apply G inf_le_left hle (c' (ψ.f ∘ b))).symm.trans ?_
  rw [hMc, map_zero]

/-- **Compact-cover Čech cohomology vanishes for zero stalks** (the K-presheaf case of the Čech
half of Pardon, Proposition A.4.18). Let `G` be a K-presheaf of modules on a compact Hausdorff space
which vanishes at `∅`, whose values are colimits over compact neighbourhoods, and whose stalks
`G({x})` vanish. Then its compact-cover Čech cohomology vanishes in every degree. -/
theorem isZero_compactCoverCechCohomology_obj_of_forall_isZero_singleton
    (hbot : IsZero (G.obj (op ⊥)))
    (hcolim : ∀ K : Compacts X, Nonempty (IsColimit (G.coconeOfCompacts K)))
    (hstalk : ∀ x : X, IsZero (G.obj (op {x}))) (n : ℕ) :
    IsZero ((compactCoverCechCohomology X (ModuleCat.{u} R) n).obj G) := by
  refine isZero_cechCohomology_obj_of_forall_exists_homologyMap_eq_zero _ _ n
    (forget₂ (ModuleCat.{u} R) AddCommGrpCat.{u}) G fun U z ↦ ?_
  -- `z` is the class of a cocycle `c`, whose underlying cochain dies on a finer cover
  let C := (cechComplexFunctor U.compacts).obj G
  obtain ⟨c, rfl⟩ := (ModuleCat.epi_iff_surjective (C.homologyπ n)).1 inferInstance z
  obtain ⟨V, φ, hφ⟩ :=
    exists_cechComplexMap_f_apply_eq_zero hbot hcolim hstalk U n ((C.iCycles n).hom c)
  refine ⟨V, ⟨φ⟩, φ, ?_⟩
  have hc : (cyclesMap (cechComplexMap G φ) n).hom c = 0 := by
    refine (ModuleCat.mono_iff_injective (iCycles _ n)).1 inferInstance ?_
    rw [map_zero, ← ModuleCat.comp_apply, cyclesMap_i, ModuleCat.comp_apply, hφ]
  -- the image of `z` is the class of the image of `c`, which is zero
  refine (ConcreteCategory.congr_hom (homologyπ_naturality (cechComplexMap G φ) n) c).trans ?_
  rw [ConcreteCategory.comp_apply]
  exact (congrArg _ hc).trans (map_zero _)

/-- **Compact-cover Čech hypercohomology vanishes for acyclic stalks** (the Čech half of Pardon,
Proposition A.4.18, for the zero map out of `F`). Let `F` be a K-presheaf of cochain complexes of
modules on a compact Hausdorff space whose terms all vanish below a common degree `b`, with `F(∅)`
acyclic and satisfying the third homotopy K-sheaf axiom: the map to `F(K)` from a colimit of the
`F(K')` over the compact neighbourhoods `K'` of `K` is a quasi-isomorphism. If every stalk `F({x})`
is acyclic, then the compact-cover Čech hypercohomology of `F` vanishes in every degree. -/
theorem isZero_compactCoverCechHypercohomology_obj_of_forall_acyclic_singleton
    {F : KPresheaf (CochainComplex (ModuleCat.{u} R) ℤ) X} (b : ℤ)
    (hb : ∀ K q, q < b → IsZero ((F.obj K).X q)) (hbot : (F.obj (op ⊥)).Acyclic)
    (hcolim : ∀ K : Compacts X, ∃ (c : Cocone ((Set.mono_coe K.compactNhds).functor.op ⋙ F))
      (hc : IsColimit c), QuasiIso (hc.desc (F.coconeOfCompacts K)))
    (hstalk : ∀ x : X, (F.obj (op {x})).Acyclic) (n : ℤ) :
    IsZero ((compactCoverCechHypercohomology X (ModuleCat.{u} R) n).obj F) := by
  -- the cohomology presheaves of `F` satisfy the hypotheses of the K-presheaf case
  refine isZero_cechHypercohomology_obj_of_isZero_cechCohomology _ _ F b hb (fun q m ↦ ?_) n
  refine isZero_compactCoverCechCohomology_obj_of_forall_isZero_singleton
    ((hbot q).isZero_homology) (fun K ↦ ?_) (fun x ↦ (hstalk x q).isZero_homology) m
  obtain ⟨_, hc, _⟩ := hcolim K
  exact F.nonempty_isColimit_coconeOfCompacts_homology K hc q

end TopCat.KPresheaf
