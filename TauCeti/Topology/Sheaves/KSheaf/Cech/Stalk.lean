/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.CategoryTheory.Sites.SheafCohomology.Cech.Refinement
public import TauCeti.CategoryTheory.Sites.SheafCohomology.Cech.Total.CohomologyPresheaves
public import TauCeti.Topology.Sheaves.KSheaf.Cech.Basic
public import TauCeti.Topology.Sheaves.KSheaf.Homotopy
public import TauCeti.Topology.Sheaves.KSheaf.Module
import Mathlib.Algebra.Category.ModuleCat.AB
import TauCeti.CategoryTheory.Sites.SheafCohomology.Cech.LongExactSequence
import TauCeti.CategoryTheory.Limits.Preserves.Shapes.Kernels
import TauCeti.CategoryTheory.Sites.SheafCohomology.Cech.Total.MappingCone
import TauCeti.Topology.Sheaves.KSheaf.Kernel
import TauCeti.Topology.Sheaves.KSheaf.ShortExact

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
(`TopCat.KPresheaf.isZero_compactCoverCechHypercohomology_obj_of_forall_acyclic_singleton`).

Passing to mapping cones gives the Čech half of Pardon's Proposition A.4.18: a morphism `τ : F ⟶ G`
of such K-presheaves of complexes which is a quasi-isomorphism on every stalk `F({x}) ⟶ G({x})`
and on `F(∅) ⟶ G(∅)` induces isomorphisms on compact-cover Čech hypercohomology in every degree
(`TopCat.KPresheaf.isIso_compactCoverCechHypercohomology_map_of_forall_quasiIso_app_singleton`).
The mapping cone `K ↦ cone (τ_K)` satisfies the third homotopy K-sheaf axiom
(`TopCat.KPresheaf.exists_isColimit_quasiIso_desc_mappingConeFunctor`), is acyclic at `∅` and on
every stalk, and is bounded below, so it has no Čech hypercohomology, and Čech hypercohomology
inverts morphisms whose mapping cone has none
(`TauCeti.CategoryTheory.isIso_cechHypercohomology_map_of_isZero_mappingConeFunctor`). The
condition at `∅` cannot be dropped: the Čech complexes of a cover by two disjoint compact sets see
the values on their empty intersection.

For a morphism `τ : F ⟶ G` of K-presheaves of modules satisfying the colimit axiom which is an
isomorphism on every stalk and at `∅`, the kernel and the cokernel of `τ` satisfy the colimit axiom
(`TopCat.KPresheaf.nonempty_isColimit_coconeOfCompacts_kernel` and its cokernel analogue) and have
zero stalks, so they have no Čech cohomology, and `τ` induces isomorphisms on compact-cover Čech
cohomology
(`TopCat.KPresheaf.isIso_compactCoverCechCohomology_map_of_forall_isIso_app_singleton`).

The argument chases elements through filtered colimits, so it is stated for modules over a ring.

## Main results

* `TopCat.KPresheaf.exists_cechComplexMap_f_apply_eq_zero`: Čech cochains of a K-presheaf of
  modules with zero stalks die on a finer finite compact cover.
* `TopCat.KPresheaf.isZero_compactCoverCechCohomology_obj_of_forall_isZero_singleton`: its
  compact-cover Čech cohomology vanishes.
* `TopCat.KPresheaf.isZero_compactCoverCechHypercohomology_obj_of_forall_acyclic_singleton`: the
  compact-cover Čech hypercohomology of a bounded-below K-presheaf of complexes with acyclic stalks
  vanishes.
* `TopCat.KPresheaf.isIso_compactCoverCechHypercohomology_map_of_forall_quasiIso_app_singleton`:
  a morphism of bounded-below K-presheaves of complexes satisfying the colimit axiom which is a
  quasi-isomorphism on all stalks and at `∅` induces isomorphisms on compact-cover Čech
  hypercohomology (Pardon, Proposition A.4.18, Čech half).
* `TopCat.KPresheaf.isIso_compactCoverCechCohomology_map_of_forall_isIso_app_singleton`: a
  morphism of K-presheaves of modules satisfying the colimit axiom which is an isomorphism on all
  stalks and at `∅` induces isomorphisms on compact-cover Čech cohomology (Pardon, Proposition
  A.4.18, Čech half, for K-presheaves).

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
  refine isZero_cechCohomology_obj_of_forall_exists_cechComplexMap_f_eq_zero _ _ n
    (forget₂ (ModuleCat.{u} R) AddCommGrpCat.{u}) G fun U c ↦ ?_
  obtain ⟨V, φ, hφ⟩ := exists_cechComplexMap_f_apply_eq_zero hbot hcolim hstalk U n c
  exact ⟨V, ⟨φ⟩, φ, hφ⟩

/-- **Compact-cover Čech hypercohomology vanishes for acyclic stalks** (the Čech half of Pardon,
Proposition A.4.18, for the zero map out of `F`). Let `F` be a K-presheaf of cochain complexes of
modules on a compact Hausdorff space whose terms all vanish below a common degree `b`, with `F(∅)`
acyclic and satisfying the third homotopy K-sheaf axiom: the map to `F(K)` from a colimit of the
`F(K')` over the compact neighbourhoods `K'` of `K` is a quasi-isomorphism. If every stalk `F({x})`
is acyclic, then the compact-cover Čech hypercohomology of `F` vanishes in every degree. -/
theorem isZero_compactCoverCechHypercohomology_obj_of_forall_acyclic_singleton
    {F : KPresheaf (CochainComplex (ModuleCat.{u} R) ℤ) X} (b : ℤ)
    (hb : ∀ K q, q < b → IsZero ((F.obj K).X q)) (hbot : (F.obj (op ⊥)).Acyclic)
    (hcolim : ∀ K : Compacts X,
      ∃ (c : Cocone ((Set.subtypeVal_monotone K.compactNhds).functor.op ⋙ F)) (hc : IsColimit c),
        QuasiIso (hc.desc (F.coconeOfCompacts K)))
    (hstalk : ∀ x : X, (F.obj (op {x})).Acyclic) (n : ℤ) :
    IsZero ((compactCoverCechHypercohomology X (ModuleCat.{u} R) n).obj F) := by
  -- the cohomology presheaves of `F` satisfy the hypotheses of the K-presheaf case
  refine isZero_cechHypercohomology_obj_of_isZero_cechCohomology _ _ F b hb (fun q m ↦ ?_) n
  refine isZero_compactCoverCechCohomology_obj_of_forall_isZero_singleton
    ((hbot q).isZero_homology) (fun K ↦ ?_) (fun x ↦ (hstalk x q).isZero_homology) m
  obtain ⟨_, hc, _⟩ := hcolim K
  exact F.nonempty_isColimit_coconeOfCompacts_homology K hc q

/-- **Pardon, Proposition A.4.18, Čech half.** Let `τ : F ⟶ G` be a morphism of K-presheaves of
cochain complexes of modules on a compact Hausdorff space, whose terms all vanish below a common
degree `b`, and which satisfy the third homotopy K-sheaf axiom: the map to `F(K)` from a colimit
of the `F(K')` over the compact neighbourhoods `K'` of `K` is a quasi-isomorphism, and likewise
for `G`. If `τ` is a quasi-isomorphism `F({x}) ⟶ G({x})` on every stalk and `F(∅) ⟶ G(∅)` at the
empty set, then it induces isomorphisms on compact-cover Čech hypercohomology in every degree. -/
theorem isIso_compactCoverCechHypercohomology_map_of_forall_quasiIso_app_singleton
    {F G : KPresheaf (CochainComplex (ModuleCat.{u} R) ℤ) X} (τ : F ⟶ G) (b : ℤ)
    (hF : ∀ K q, q < b → IsZero ((F.obj K).X q)) (hG : ∀ K q, q < b → IsZero ((G.obj K).X q))
    (hFcolim : ∀ K : Compacts X,
      ∃ (c : Cocone ((Set.subtypeVal_monotone K.compactNhds).functor.op ⋙ F)) (hc : IsColimit c),
        QuasiIso (hc.desc (F.coconeOfCompacts K)))
    (hGcolim : ∀ K : Compacts X,
      ∃ (c : Cocone ((Set.subtypeVal_monotone K.compactNhds).functor.op ⋙ G)) (hc : IsColimit c),
        QuasiIso (hc.desc (G.coconeOfCompacts K)))
    (hbot : QuasiIso (τ.app (op ⊥))) (hstalk : ∀ x : X, QuasiIso (τ.app (op {x}))) (n : ℤ) :
    IsIso ((compactCoverCechHypercohomology X (ModuleCat.{u} R) n).map τ) :=
  -- the mapping cone of `τ` is bounded below by `b - 1` and acyclic at `∅` and on every stalk
  isIso_cechHypercohomology_map_of_isZero_mappingConeFunctor _ _ τ b hF
    (isZero_compactCoverCechHypercohomology_obj_of_forall_acyclic_singleton (b - 1)
      (fun K q hq ↦ (CochainComplex.mappingCone.isZero_X_iff _ q).2
        ⟨hF K _ (by omega), hG K _ (by omega)⟩)
      ((CochainComplex.quasiIso_iff_acyclic_mappingCone _).1 hbot)
      (fun K ↦ exists_isColimit_quasiIso_desc_mappingConeFunctor τ K (hFcolim K) (hGcolim K))
      (fun x ↦ (CochainComplex.quasiIso_iff_acyclic_mappingCone _).1 (hstalk x))) n

/-- **Pardon, Proposition A.4.18, Čech half, for K-presheaves.** Let `τ : F ⟶ G` be a morphism of
K-presheaves of modules on a compact Hausdorff space whose values are colimits over compact
neighbourhoods. If `τ` is an isomorphism `F({x}) ≅ G({x})` on every stalk and `F(∅) ≅ G(∅)` at the
empty set, then it induces isomorphisms on compact-cover Čech cohomology in every degree. -/
theorem isIso_compactCoverCechCohomology_map_of_forall_isIso_app_singleton
    {F G : KPresheaf (ModuleCat.{u} R) X} (τ : F ⟶ G)
    (hF : ∀ K : Compacts X, Nonempty (IsColimit (F.coconeOfCompacts K)))
    (hG : ∀ K : Compacts X, Nonempty (IsColimit (G.coconeOfCompacts K)))
    (hbot : IsIso (τ.app (op ⊥))) (hstalk : ∀ x : X, IsIso (τ.app (op {x}))) (n : ℕ) :
    IsIso ((compactCoverCechCohomology X (ModuleCat.{u} R) n).map τ) := by
  -- the kernel and the cokernel of `τ` vanish at `∅` and on every stalk
  have hK (L : Compacts X) [IsIso (τ.app (op L))] : IsZero ((kernel τ).obj (op L)) :=
    have : Mono (((evaluation _ _).obj (op L)).map τ) := inferInstanceAs (Mono (τ.app (op L)))
    ((evaluation _ _).obj (op L)).isZero_obj_kernel_of_mono_map τ
  have hC (L : Compacts X) [IsIso (τ.app (op L))] : IsZero ((cokernel τ).obj (op L)) :=
    have : Epi (((evaluation _ _).obj (op L)).map τ) := inferInstanceAs (Epi (τ.app (op L)))
    ((evaluation _ _).obj (op L)).isZero_obj_cokernel_of_epi_map τ
  exact isIso_cechCohomology_map_of_isZero_kernel_of_isZero_cokernel _ _ τ
    (isZero_compactCoverCechCohomology_obj_of_forall_isZero_singleton (hK ⊥)
      (fun K ↦ nonempty_isColimit_coconeOfCompacts_kernel τ K (hF K) (hG K))
      (fun x ↦ have := hstalk x; hK {x}))
    (isZero_compactCoverCechCohomology_obj_of_forall_isZero_singleton (hC ⊥)
      (fun K ↦ nonempty_isColimit_coconeOfCompacts_cokernel τ K (hF K) (hG K))
      (fun x ↦ have := hstalk x; hC {x})) n

end TopCat.KPresheaf
