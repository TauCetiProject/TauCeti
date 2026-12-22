/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Topology.Compactness.Paracompact
public import Mathlib.Topology.Sheaves.Stalks
public import TauCeti.Topology.Sheaves.Cech.Supports
import Mathlib.Topology.Sheaves.SheafCondition.UniqueGluing
import TauCeti.Algebra.Homology.ModuleCat.Basic
import Mathlib.Geometry.RingedSpace.Stalks
import TauCeti.Topology.Sheaves.Cech.LocallyZero
import TauCeti.Topology.Sheaves.Cech.OpenSubspace
import TauCeti.Topology.Sheaves.Stalks

/-!
# Shrinking the supports of Čech classes away from vanishing stalks

Let `P` be a sheaf of modules on a paracompact Hausdorff space `X` whose stalks vanish at the
points of a set `Z`. A Čech class of `P` with supports in a closed set `S` only sees `P` near `S`,
and near `Z` there is nothing to see: this file shows that the supports of Čech classes, and of
their vanishings, can be shrunk away from `Z`.

* **Cochains.** Every Čech cochain of the sections supported in `S`, after refinement of its cover,
  is supported in `S ∖ N` for an open neighborhood `N` of `Z`
  (`TauCeti.Topology.exists_cechComplexFunctor_map_f_apply_eq_cechComplexMap_f_apply`). The sections
  of `P` vanish near every point of `Z`, and on a locally finite refinement the components of the
  cochain vanish on the members at the points of `Z`
  (`TauCeti.Topology.exists_cechComplexMap_f_map_eq_zero_of_locally_eq_zero_on`); by the sheaf
  property a supported section vanishing on these members is supported off their union
  (`TauCeti.Topology.exists_supportedSectionsMap_app_app_apply_eq_of_forall_map_eq_zero`).
* **Classes.** Every class in `Hⁿ_S(X; P)` comes from `Hⁿ_{S'}(X; P)` for every closed `S' ⊆ S`
  containing `S ∖ N`, for some open neighborhood `N` of `Z`
  (`TauCeti.Topology.exists_supportedCechCohomology_map_app_apply_eq`): shrink a representing
  cocycle, which stays a cocycle since support enlargement is injective on cochains
  (`TauCeti.Topology.cechComplexFunctor_map_supportedSectionsMap_app_f_injective`).
* **Vanishings.** If a class in `Hⁿ_S(X; P)` vanishes in `Hⁿ_{S₂}(X; P)` for a closed `S₂ ⊇ S`,
  then it vanishes in `Hⁿ_{S₃}(X; P)` for every closed `S₃` containing `S` and `S₂ ∖ N`, for some
  open neighborhood `N` of `Z`
  (`TauCeti.Topology.exists_supportedCechCohomology_map_app_apply_eq_zero`): shrink a primitive of
  the cocycle on a refinement.

**Pardon's Lemma A.4.7.** For a sheaf `P` whose stalks vanish outside an open set `W`, take `Z` the
complement of `W`. A compact `K` of `X` minus an open neighborhood of `X ∖ W` is a compact subset of
`W`, so the classes and vanishings in the colimit `Hⁿ_c(X; P)` over the compact subsets of `X` all
come from the compact subsets of `W`. Hence extension by zero `Hⁿ_c(W; P|_W) ⟶ Hⁿ_c(X; P)` is an
isomorphism (`TopologicalSpace.Opens.isIso_compactSupportCechCohomologyExtend`, in
`TauCeti.Topology.Sheaves.Cech.ExtensionByZero`). For `P = j_! F` the extension by zero of a sheaf
`F` on `W` this is Pardon's comparison `Hⁿ_c(W; F) ≅ Hⁿ_c(X; j_! F)`
(`TopologicalSpace.Opens.isIso_compactSupportCechCohomologyExtendByZero`).

**Near the supports.** By excision only a neighborhood of the supports matters, so the shrinking
also holds on a Hausdorff space that is not paracompact, as long as the supports lie in a
paracompact open set `W`
(`TauCeti.Topology.exists_supportedCechCohomology_map_app_apply_eq_of_subset` and
`TauCeti.Topology.exists_supportedCechCohomology_map_app_apply_eq_zero_of_subset`). On a locally
compact Hausdorff space every compact set has such a neighborhood, a σ-compact one, which is how
Lemma A.4.7 holds on every locally compact Hausdorff space.

## Main results

* `TauCeti.Topology.exists_supportedCechCohomology_map_app_apply_eq`: the supports of Čech classes
  shrink away from the points where the stalks vanish.
* `TauCeti.Topology.exists_supportedCechCohomology_map_app_apply_eq_zero`: the same for the
  vanishing of a Čech class after enlarging its support.
* `TauCeti.Topology.exists_supportedCechCohomology_map_app_apply_eq_of_subset` and
  `TauCeti.Topology.exists_supportedCechCohomology_map_app_apply_eq_zero_of_subset`: the same on a
  Hausdorff space, for supports in a paracompact open set.

## References

* J. Pardon, *An algebraic approach to virtual fundamental cycles on moduli spaces of
  pseudo-holomorphic curves*, Geom. Topol. 20 (2016), 779–1034, arXiv:1309.2370v6, Appendix A,
  Definition A.4.3 and Lemma A.4.7.
* R. Godement, *Topologie algébrique et théorie des faisceaux*, Hermann, 1958, Chapter II, §5.10,
  for the shrinking argument on paracompact spaces.
-/

public section

noncomputable section

open CategoryTheory Limits Opposite TopologicalSpace Topology

universe u

namespace TauCeti.Topology

variable {X : TopCat.{u}} {R : Type u} [Ring R]

/-- **A supported section vanishing on some opens is supported off their union.** Let `s` be a
section over `T` of a sheaf of modules `P`, supported in a closed set `S`, whose restrictions to
the intersections of `T` with a family of opens `V i` vanish. Then `s` is supported in
`S ∖ ⋃ i, V i`. -/
theorem exists_supportedSectionsMap_app_app_apply_eq_of_forall_map_eq_zero
    {P : (Opens X)ᵒᵖ ⥤ ModuleCat.{u} R} (hP : Presheaf.IsSheaf (Opens.grothendieckTopology X) P)
    {S : Closeds X} {T : Opens X} {ι : Type u} (V : ι → Opens X)
    (s : ((supportedSections _ S).obj P).obj (op T))
    (hs : ∀ i, ((supportedSections _ S).obj P).map
      (homOfLE (inf_le_left : T ⊓ V i ≤ T)).op s = 0) :
    ∃ t : ((supportedSections _ (S ⊓ (⨆ i, V i).compl)).obj P).obj (op T),
      ((supportedSectionsMap _ (inf_le_left : S ⊓ (⨆ i, V i).compl ≤ S)).app P).app _ t = s := by
  let ιS : (supportedSections (ModuleCat.{u} R) S).obj P ⟶ P := (supportedSectionsι _ S).app P
  have hinj : Function.Injective (ιS.app (op T)) :=
    (ModuleCat.mono_iff_injective _).1 inferInstance
  let S' : Closeds X := S ⊓ (⨆ i, V i).compl
  -- `T ∖ S'` is covered by `T ∖ S` and the intersections `T ⊓ V i`
  let O : Option ι → Opens X := fun i ↦ i.elim (T ⊓ S.compl) fun i ↦ T ⊓ V i
  have hO (i : Option ι) : O i ≤ T ⊓ S'.compl := by
    rcases i with _ | i
    · exact inf_le_inf_left T fun x hx hxS ↦ hx hxS.1
    · exact inf_le_inf_left T fun x hx hxS ↦ hxS.2 (Opens.mem_iSup.2 ⟨i, hx⟩)
  have hcov : T ⊓ S'.compl ≤ iSup O := by
    rintro x ⟨hxT, hxS'⟩
    by_cases hxS : x ∈ S
    · obtain ⟨i, hxi⟩ := Opens.mem_iSup.1 (by_contra fun h ↦ hxS' ⟨hxS, h⟩ :
        x ∈ (⨆ i, V i : Opens X))
      exact Opens.mem_iSup.2 ⟨some i, hxT, hxi⟩
    · exact Opens.mem_iSup.2 ⟨none, hxT, hxS⟩
  -- `s`, as a section of `P`, vanishes on each member of this cover
  have hres : P.map (S'.complInclusion T).op (ιS.app _ s) = 0 := by
    refine TopCat.Sheaf.eq_of_locally_eq' (⟨P, hP⟩ : TopCat.Sheaf (ModuleCat.{u} R) X) O _
      (fun i ↦ homOfLE (hO i)) hcov _ _ fun i ↦ ?_
    rw [map_zero, ← ConcreteCategory.comp_apply, ← P.map_comp, ← op_comp]
    rcases i with _ | i
    · -- off `S` the section vanishes
      have : homOfLE (hO none) ≫ S'.complInclusion T = S.complInclusion T :=
        Subsingleton.elim _ _
      rw [this]
      refine (ConcreteCategory.comp_apply _ _ _).symm.trans
        ((ConcreteCategory.congr_hom (supportedSectionsι_app_app_comp_map S P T) _).trans ?_)
      -- the zeros of `P(T ∖ S)` and of `P(O none)` agree up to unfolding `O none`
      exact LinearMap.zero_apply _
    · have : homOfLE (hO (some i)) ≫ S'.complInclusion T = homOfLE inf_le_left :=
        Subsingleton.elim _ _
      rw [this, ← ConcreteCategory.comp_apply, ← ιS.naturality, ConcreteCategory.comp_apply]
      exact (congrArg (ιS.app _).hom (hs i)).trans (map_zero _)
  obtain ⟨t, ht⟩ := exists_supportedSectionsι_app_app_apply_eq S' P T _ hres
  refine ⟨t, hinj ?_⟩
  rw [← ConcreteCategory.comp_apply, supportedSectionsMap_app_app_comp_supportedSectionsι_app_app]
  exact ht

/-- The class of a cocycle `z` on `V` with supports in `S` vanishes with supports in `S₃ ⊇ S` if,
on a refinement `W` of `V`, the support enlargement to `S₂ ⊇ S` of the refined cocycle is the
coboundary of a cochain supported in `S₂ ∖ N ⊆ S₃`. -/
private theorem supportedCechCohomology_map_app_cechCohomologyι_app_homologyπ_eq_zero
    (P : (Opens X)ᵒᵖ ⥤ ModuleCat.{u} R) {S S₂ S₃ : Closeds X} {N : Opens X} (h : S ≤ S₂)
    (hS₃ : S ≤ S₃) (hS₂₃ : S₂ ⊓ N.compl ≤ S₃) (n : ℕ) {V W : PointOpenCover X}
    (χ : W.toFormalCoproduct ⟶ V.toFormalCoproduct)
    (z : ((cechComplexFunctor V.opens).obj ((supportedSections _ S).obj P)).cycles n)
    (b' : ((cechComplexFunctor W.opens).obj
      ((supportedSections _ (S₂ ⊓ N.compl)).obj P)).X ((ComplexShape.up ℕ).prev n))
    (hb' : ((cechComplexFunctor W.opens).obj ((supportedSections _ S₂).obj P)).d _ n
        (((cechComplexFunctor W.opens).map
          ((supportedSectionsMap _ (inf_le_left : S₂ ⊓ N.compl ≤ S₂)).app P)).f _ b') =
      ((cechComplexFunctor W.opens).map ((supportedSectionsMap (ModuleCat.{u} R) h).app P)).f n
        ((TauCeti.CategoryTheory.cechComplexMap ((supportedSections _ S).obj P) χ).f n
          (((cechComplexFunctor V.opens).obj ((supportedSections _ S).obj P)).iCycles n z))) :
    ((supportedCechCohomology X (ModuleCat.{u} R) n).map (homOfLE hS₃)).app P
      ((TauCeti.CategoryTheory.cechCohomologyι PointOpenCover.toFormalCoproduct
        (fun _ _ h ↦ h) n V).app ((supportedSections _ S).obj P)
          (((cechComplexFunctor V.opens).obj ((supportedSections _ S).obj P)).homologyπ n z)) =
      0 := by
  -- with supports in `S₄ = S ∪ (S₂ ∖ N) ⊆ S₂`, the refined cocycle is the coboundary of the
  -- support enlargement of `b'`, by injectivity of support enlargement from `S₄` to `S₂`
  have h₁ : S ≤ S ⊔ S₂ ⊓ N.compl := le_sup_left
  have h₂ : S₂ ⊓ N.compl ≤ S ⊔ S₂ ⊓ N.compl := le_sup_right
  have h₃ : S ⊔ S₂ ⊓ N.compl ≤ S₂ := sup_le h inf_le_left
  let ρ := TauCeti.CategoryTheory.cechComplexMap ((supportedSections _ S).obj P) χ
  let α₄ := (cechComplexFunctor W.opens).map ((supportedSectionsMap _ h₁).app P)
  have hd : ((cechComplexFunctor W.opens).obj ((supportedSections _ (S ⊔ S₂ ⊓ N.compl)).obj
      P)).d _ n (((cechComplexFunctor W.opens).map ((supportedSectionsMap _ h₂).app P)).f _ b') =
        α₄.f n (ρ.f n (((cechComplexFunctor V.opens).obj
          ((supportedSections _ S).obj P)).iCycles n z)) := by
    apply cechComplexFunctor_map_supportedSectionsMap_app_f_injective h₃ P W.opens n
    rw [← HomologicalComplex.Hom.comm_apply,
      cechComplexFunctor_map_supportedSectionsMap_app_f_apply,
      cechComplexFunctor_map_supportedSectionsMap_app_f_apply]
    exact hb'
  -- so the class of the refined cocycle vanishes with supports in `S₄`, and then in `S₃`
  have hρ := (HomologicalComplex.moduleCat_homologyπ_eq_zero_iff_exists_d_eq _ rfl
    (HomologicalComplex.cyclesMap α₄ n (HomologicalComplex.cyclesMap ρ n z))).2
      ⟨((cechComplexFunctor W.opens).map ((supportedSectionsMap _ h₂).app P)).f _ b', by
        rw [HomologicalComplex.moduleCat_iCycles_cyclesMap_apply,
          HomologicalComplex.moduleCat_iCycles_cyclesMap_apply]
        exact hd⟩
  have : homOfLE hS₃ = homOfLE h₁ ≫ homOfLE (sup_le hS₃ hS₂₃) := Subsingleton.elim _ _
  rw [this, Functor.map_comp, NatTrans.comp_app]
  -- `rw [ConcreteCategory.comp_apply]` fails here: the middle object of the composite is a Čech
  -- cohomology module only up to unfolding `supportedCechCohomology`
  refine (ConcreteCategory.comp_apply _ _ _).trans ((congrArg _ ?_).trans (map_zero _))
  -- the class of `z` is the class of its refinement to `W`
  rw [supportedCechCohomology_map_app,
    ← TauCeti.CategoryTheory.cechCohomologyι_app_homologyπ_cyclesMap _ _ _ ((V.le_iff W).2 ⟨χ⟩) χ z]
  -- `rw` does not match the Čech cohomology of `X` with the generic Čech cohomology of the lemma
  refine (TauCeti.CategoryTheory.cechCohomology_map_cechCohomologyι_app _ _ _ _ _).trans ?_
  rw [HomologicalComplex.moduleCat_homologyMap_homologyπ, hρ]
  exact map_zero _

section Shrinking

variable [ParacompactSpace X] [NormalSpace X] (P : (Opens X)ᵒᵖ ⥤ ModuleCat.{u} R)
  (hP : Presheaf.IsSheaf (Opens.grothendieckTopology X) P) (Z : Set X)
  (hZ : ∀ x ∈ Z, IsZero (TopCat.Presheaf.stalk P x))

include hP hZ

/-- **Shrinking the support of a Čech cochain.** Let `P` be a sheaf of modules on a paracompact
normal space whose stalks vanish at the points of a set `Z`. Every Čech cochain of the sections of
`P` supported in a closed set `S`, for a small open cover, is on some point-neighborhood refinement
supported in `S ∖ N`, for an open neighborhood `N` of `Z`. -/
theorem exists_cechComplexFunctor_map_f_apply_eq_cechComplexMap_f_apply (S : Closeds X)
    {ι : Type u} (U : ι → Opens X) (hU : IsOpenCover U) (n : ℕ)
    (c : ((cechComplexFunctor U).obj ((supportedSections _ S).obj P)).X n) :
    ∃ (V : PointOpenCover X) (φ : V.toFormalCoproduct ⟶ FormalCoproduct.mk _ U) (N : Opens X),
      Z ⊆ N ∧ ∃ c' : ((cechComplexFunctor V.opens).obj
          ((supportedSections _ (S ⊓ N.compl)).obj P)).X n,
        ((cechComplexFunctor V.opens).map
            ((supportedSectionsMap _ (inf_le_left : S ⊓ N.compl ≤ S)).app P)).f n c' =
          (TauCeti.CategoryTheory.cechComplexMap ((supportedSections _ S).obj P) φ).f n c := by
  classical
  let Q := (supportedSections (ModuleCat.{u} R) S).obj P
  let ιS : Q ⟶ P := (supportedSectionsι (ModuleCat.{u} R) S).app P
  -- the sections supported in `S` vanish near the points of `Z`
  have hQ : ∀ (W : Opens X) (s : Q.obj (op W)) (x : X), x ∈ W → x ∈ Z →
      ∃ (V : Opens X) (hVW : V ≤ W), x ∈ V ∧ Q.map (homOfLE hVW).op s = 0 := by
    intro W s x hx hxZ
    obtain ⟨V, hVW, hxV, hV⟩ :=
      (TopCat.Presheaf.isZero_stalk_iff P x).1 (hZ x hxZ) W (ιS.app _ s) hx
    refine ⟨V, hVW, hxV, (ModuleCat.mono_iff_injective (ιS.app (op V))).1 inferInstance ?_⟩
    rw [map_zero, ← ConcreteCategory.comp_apply, ιS.naturality, ConcreteCategory.comp_apply, hV]
  obtain ⟨V, φ, hc⟩ := exists_cechComplexMap_f_map_eq_zero_of_locally_eq_zero_on Q
    (isZero_supportedSections_obj_obj S P ⊥ (by simp)) Z hQ U hU n c
  -- each component of the refined cochain is supported off the members at the points of `Z`
  choose t ht using fun b : Fin (n + 1) → X ↦
    exists_supportedSectionsMap_app_app_apply_eq_of_forall_map_eq_zero hP
      (fun z : Z ↦ V.opens z) _ fun z ↦ hc b z z.property
  refine ⟨V, φ, ⨆ z : Z, V.opens z, fun z hz ↦ Opens.mem_iSup.2 ⟨⟨z, hz⟩, V.mem_opens z⟩,
    (Concrete.productEquiv (fun b : Fin (n + 1) → X ↦
      ((supportedSections _ (S ⊓ (⨆ z : Z, V.opens z).compl)).obj P).obj
        (op (∏ᶜ fun j ↦ V.opens (b j))))).symm t, ?_⟩
  -- compare the components at every tuple `b`, up to unfolding the index type as above
  refine Concrete.isLimit_ext _ (productIsProduct
    fun b : Fin (n + 1) → X ↦ Q.obj (op (∏ᶜ fun j ↦ V.opens (b j)))) _ _ fun ⟨b⟩ ↦ ?_
  refine (ConcreteCategory.congr_hom (TauCeti.CategoryTheory.cechComplexFunctor_map_f_π V.opens _
    ((supportedSectionsMap (ModuleCat.{u} R) inf_le_left).app P) n b) _).trans ?_
  refine (ConcreteCategory.comp_apply _ _ _).trans ?_
  exact (congrArg (((supportedSectionsMap _ inf_le_left).app P).app _).hom
    (Concrete.productEquiv_symm_apply_π _ t b)).trans (ht b)

/-- **Shrinking the support of a Čech class.** Let `P` be a sheaf of modules on a paracompact
normal space whose stalks vanish at the points of a set `Z`. Then for every Čech class `x` with
supports in a closed set `S` there is an open neighborhood `N` of `Z` such that `x` comes from a
class with supports in any closed `S' ⊆ S` containing `S ∖ N`. -/
theorem exists_supportedCechCohomology_map_app_apply_eq (S : Closeds X) (n : ℕ)
    (x : ((supportedCechCohomology X (ModuleCat.{u} R) n).obj S).obj P) :
    ∃ N : Opens X, Z ⊆ N ∧ ∀ (S' : Closeds X) (hS' : S' ≤ S), S ⊓ N.compl ≤ S' →
      ∃ x' : ((supportedCechCohomology X (ModuleCat.{u} R) n).obj S').obj P,
        ((supportedCechCohomology X (ModuleCat.{u} R) n).map (homOfLE hS')).app P x' = x := by
  -- `x` is the class of a cocycle `z` of a point-neighborhood cover `U`
  obtain ⟨U, a, rfl⟩ :=
    exists_cechCohomologyι_app_eq_pointOpenCover n ((supportedSections _ S).obj P) x
  obtain ⟨z, rfl⟩ := HomologicalComplex.moduleCat_homologyπ_surjective _ n a
  -- on a refinement `V`, the cocycle is supported in `S ∖ N`
  obtain ⟨V, φ, N, hZN, c', hc'⟩ := exists_cechComplexFunctor_map_f_apply_eq_cechComplexMap_f_apply
    P hP Z hZ S U.opens U.isOpenCover n
      (((cechComplexFunctor U.opens).obj ((supportedSections _ S).obj P)).iCycles n z)
  refine ⟨N, hZN, fun S' hS' hS ↦ ?_⟩
  let K' := (cechComplexFunctor V.opens).obj ((supportedSections _ (S ⊓ N.compl)).obj P)
  let α := (cechComplexFunctor V.opens).map
    ((supportedSectionsMap _ (inf_le_left : S ⊓ N.compl ≤ S)).app P)
  let ψ := TauCeti.CategoryTheory.cechComplexMap ((supportedSections _ S).obj P) φ
  -- `c'` is a cocycle, since its image under the injective support enlargement is one
  have hd : K'.d n (n + 1) c' = 0 := by
    apply cechComplexFunctor_map_supportedSectionsMap_app_f_injective
      (inf_le_left : S ⊓ N.compl ≤ S) P V.opens (n + 1)
    rw [← HomologicalComplex.Hom.comm_apply, hc', HomologicalComplex.Hom.comm_apply,
      HomologicalComplex.moduleCat_d_iCycles_apply]
    simp only [map_zero]
  obtain ⟨z', hz'⟩ : ∃ z' : K'.cycles n, K'.iCycles n z' = c' :=
    ⟨_, K'.iCycles_moduleCatCyclesMk n c' (n + 1) (by simp) hd⟩
  have hαz' : HomologicalComplex.cyclesMap α n z' = HomologicalComplex.cyclesMap ψ n z := by
    apply HomologicalComplex.moduleCat_iCycles_injective _ n
    rw [HomologicalComplex.moduleCat_iCycles_cyclesMap_apply,
      HomologicalComplex.moduleCat_iCycles_cyclesMap_apply, hz']
    exact hc'
  -- enlarging the support from `S ∖ N` to `S'` and then to `S` is enlarging it to `S`
  have hcomp : ((supportedCechCohomology X (ModuleCat.{u} R) n).map (homOfLE hS)).app P ≫
      ((supportedCechCohomology X (ModuleCat.{u} R) n).map (homOfLE hS')).app P =
        (cechCohomology X (ModuleCat.{u} R) n).map
          ((supportedSectionsMap _ (inf_le_left : S ⊓ N.compl ≤ S)).app P) := by
    rw [← NatTrans.comp_app, ← Functor.map_comp, supportedCechCohomology_map_app]
  refine ⟨((supportedCechCohomology X _ n).map (homOfLE hS)).app P
    ((TauCeti.CategoryTheory.cechCohomologyι PointOpenCover.toFormalCoproduct (fun _ _ h ↦ h) n
      V).app ((supportedSections _ (S ⊓ N.compl)).obj P) (K'.homologyπ n z')), ?_⟩
  -- as in `supportedCechCohomology_map_app_cechCohomologyι_app_homologyπ_eq_zero`, `rw` does not
  -- see these composites of linear maps through the Čech cohomology of `X`
  refine (ConcreteCategory.comp_apply _ _ _).symm.trans
    ((ConcreteCategory.congr_hom hcomp _).trans ?_)
  refine (TauCeti.CategoryTheory.cechCohomology_map_cechCohomologyι_app _ _ _ _ _).trans ?_
  -- the class of `z` is the class of its refinement to `V`
  rw [HomologicalComplex.moduleCat_homologyMap_homologyπ, hαz',
    TauCeti.CategoryTheory.cechCohomologyι_app_homologyπ_cyclesMap _ _ _ ((U.le_iff V).2 ⟨φ⟩) φ z]

/-- A cocycle `z` with supports in `S` whose support enlargement to `S₂ ⊇ S` is the coboundary of
a cochain `b` on a cover `V`: on a refinement `W` of `V`, the coboundary of a cochain supported in
`S₂ ∖ N`, for an open neighborhood `N` of `Z`, is the support enlargement of the refined
cocycle. -/
private theorem exists_d_apply_eq_of_d_apply_eq {S S₂ : Closeds X} (h : S ≤ S₂) (n : ℕ)
    (V : PointOpenCover X)
    (z : ((cechComplexFunctor V.opens).obj ((supportedSections _ S).obj P)).cycles n)
    (b : ((cechComplexFunctor V.opens).obj ((supportedSections _ S₂).obj P)).X
      ((ComplexShape.up ℕ).prev n))
    (hb : ((cechComplexFunctor V.opens).obj ((supportedSections _ S₂).obj P)).d _ n b =
      ((cechComplexFunctor V.opens).map ((supportedSectionsMap (ModuleCat.{u} R) h).app P)).f n
        (((cechComplexFunctor V.opens).obj ((supportedSections _ S).obj P)).iCycles n z)) :
    ∃ (W : PointOpenCover X) (χ : W.toFormalCoproduct ⟶ V.toFormalCoproduct) (N : Opens X),
      Z ⊆ N ∧ ∃ b' : ((cechComplexFunctor W.opens).obj
          ((supportedSections _ (S₂ ⊓ N.compl)).obj P)).X ((ComplexShape.up ℕ).prev n),
        ((cechComplexFunctor W.opens).obj ((supportedSections _ S₂).obj P)).d _ n
          (((cechComplexFunctor W.opens).map
            ((supportedSectionsMap _ (inf_le_left : S₂ ⊓ N.compl ≤ S₂)).app P)).f _ b') =
        ((cechComplexFunctor W.opens).map ((supportedSectionsMap (ModuleCat.{u} R) h).app P)).f n
          ((TauCeti.CategoryTheory.cechComplexMap ((supportedSections _ S).obj P) χ).f n
            (((cechComplexFunctor V.opens).obj ((supportedSections _ S).obj P)).iCycles n z)) := by
  obtain ⟨W, χ, N, hZN, b', hb'⟩ := exists_cechComplexFunctor_map_f_apply_eq_cechComplexMap_f_apply
    P hP Z hZ S₂ V.opens V.isOpenCover _ b
  refine ⟨W, χ, N, hZN, b', ?_⟩
  -- both sides are the refinement of `d b`
  rw [hb', HomologicalComplex.Hom.comm_apply, hb,
    TauCeti.CategoryTheory.cechComplexMap_f_cechComplexFunctor_map_f_apply]

/-- **Shrinking the support of a vanishing.** Let `P` be a sheaf of modules on a paracompact
normal space whose stalks vanish at the points of a set `Z`. If a Čech class with supports in a
closed set `S` vanishes once its support is enlarged to a closed set `S₂ ⊇ S`, then for some open
neighborhood `N` of `Z` it already vanishes with supports in any closed set containing `S` and
`S₂ ∖ N`. -/
theorem exists_supportedCechCohomology_map_app_apply_eq_zero {S S₂ : Closeds X} (h : S ≤ S₂)
    (n : ℕ) (x : ((supportedCechCohomology X (ModuleCat.{u} R) n).obj S).obj P)
    (hx : ((supportedCechCohomology X (ModuleCat.{u} R) n).map (homOfLE h)).app P x = 0) :
    ∃ N : Opens X, Z ⊆ N ∧ ∀ (S₃ : Closeds X) (hS₃ : S ≤ S₃), S₂ ⊓ N.compl ≤ S₃ →
      ((supportedCechCohomology X (ModuleCat.{u} R) n).map (homOfLE hS₃)).app P x = 0 := by
  -- `x` is the class of a cocycle `z` of a point-neighborhood cover `U`
  obtain ⟨U, a, rfl⟩ :=
    exists_cechCohomologyι_app_eq_pointOpenCover n ((supportedSections _ S).obj P) x
  obtain ⟨z, rfl⟩ := HomologicalComplex.moduleCat_homologyπ_surjective _ n a
  -- after enlarging the support to `S₂`, the class vanishes on a refinement `V`, where the
  -- refined cocycle is the coboundary of a cochain `b`
  rw [supportedCechCohomology_map_app] at hx
  -- `rw` does not match the Čech cohomology of `X` with the generic Čech cohomology of the lemma
  obtain ⟨V, -, ψ, hψ⟩ := TauCeti.CategoryTheory.exists_homologyMap_cechComplexMap_apply_eq_zero _ _
    _ ((TauCeti.CategoryTheory.cechCohomology_map_cechCohomologyι_app _ _ _ U _).symm.trans hx)
  rw [HomologicalComplex.moduleCat_homologyMap_homologyπ,
    HomologicalComplex.moduleCat_homologyMap_homologyπ] at hψ
  obtain ⟨b, hb⟩ := (HomologicalComplex.moduleCat_homologyπ_eq_zero_iff_exists_d_eq _ rfl _).1 hψ
  -- on a further refinement `W`, the cochain `b` is supported in `S₂ ∖ N`
  obtain ⟨W, χ, N, hZN, b', hb'⟩ := exists_d_apply_eq_of_d_apply_eq P hP Z hZ h n V
    (HomologicalComplex.cyclesMap
      (TauCeti.CategoryTheory.cechComplexMap ((supportedSections _ S).obj P) ψ) n z) b (by
    rw [hb, HomologicalComplex.moduleCat_iCycles_cyclesMap_apply,
      HomologicalComplex.moduleCat_iCycles_cyclesMap_apply,
      HomologicalComplex.moduleCat_iCycles_cyclesMap_apply,
      TauCeti.CategoryTheory.cechComplexMap_f_cechComplexFunctor_map_f_apply])
  refine ⟨N, hZN, fun S₃ hS₃ hS₂₃ ↦ ?_⟩
  -- the class of `z` is the class of its refinement to `V`
  rw [← TauCeti.CategoryTheory.cechCohomologyι_app_homologyπ_cyclesMap _ _ _ ((U.le_iff V).2 ⟨ψ⟩)
    ψ z]
  exact supportedCechCohomology_map_app_cechCohomologyι_app_homologyπ_eq_zero P h hS₃ hS₂₃ n χ _ b'
    hb'

end Shrinking

section Local

/-! ### Shrinking within a paracompact open neighborhood

The supports of a class and of its vanishings only matter near the supports: by excision
(`TopologicalSpace.Opens.supportedCechCohomologyRestrictIso`), the shrinking lemmas above apply on
any space where the supports lie in a paracompact open subset `W`. On a locally compact Hausdorff
space every compact set has such a neighborhood. -/

/-- For a closed set `S` inside an open set `W`, an open neighborhood `N` in `W` of the points of
`Z` in `W` gives the open neighborhood `j N ∪ (X ∖ S)` of `Z`, where `j : W → X` is the
inclusion. -/
private theorem subset_functor_obj_sup_compl {Z : Set X} {W : Opens X} {S : Closeds X}
    (hSW : (S : Set X) ⊆ W) {N : Opens ((Opens.toTopCat X).obj W)}
    (hZN : W.inclusion' ⁻¹' Z ⊆ N) :
    Z ⊆ (W.isOpenEmbedding.isOpenMap.functor.obj N ⊔ S.compl : Opens X) := fun z hz ↦ by
  by_cases hzS : z ∈ S
  · exact Or.inl ⟨⟨z, hSW hzS⟩, hZN hz, rfl⟩
  · exact Or.inr hzS

/-- If a closed set `S'` contains `S ∖ (j N ∪ (X ∖ S))`, where `j : W → X` is the inclusion of an
open set, then its trace on `W` contains the trace of `S` outside `N`. -/
private theorem preimage_inf_compl_le {W : Opens X} {S S' : Closeds X}
    {N : Opens ((Opens.toTopCat X).obj W)}
    (hS : S ⊓ (W.isOpenEmbedding.isOpenMap.functor.obj N ⊔ S.compl).compl ≤ S') :
    S.preimage W.inclusion'.hom.continuous ⊓ N.compl ≤
      S'.preimage W.inclusion'.hom.continuous := fun _ ⟨hwS, hwN⟩ ↦
  hS ⟨hwS, fun h ↦ h.elim (fun ⟨_, hv, hvw⟩ ↦ hwN (Subtype.ext hvw ▸ hv)) (· hwS)⟩

variable [T2Space X] (P : (Opens X)ᵒᵖ ⥤ ModuleCat.{u} R)
  (hP : Presheaf.IsSheaf (Opens.grothendieckTopology X) P) (Z : Set X)
  (hZ : ∀ x ∈ Z, IsZero (TopCat.Presheaf.stalk P x)) (W : Opens X) [ParacompactSpace W]

include hP hZ

omit [T2Space X] [ParacompactSpace W] in
/-- The restriction of `P` to an open set `W` is a sheaf whose stalks vanish at the points of
`Z` in `W`. -/
private theorem isSheaf_restrict_and_isZero_stalk :
    TopCat.Presheaf.IsSheaf (W.isOpenEmbedding.isOpenMap.functor.op ⋙ P) ∧
      ∀ x ∈ W.inclusion' ⁻¹' Z,
        IsZero (TopCat.Presheaf.stalk (W.isOpenEmbedding.isOpenMap.functor.op ⋙ P) x) :=
  ⟨TopCat.Presheaf.isSheaf_of_isOpenEmbedding W.isOpenEmbedding hP, fun x hx ↦ (hZ _ hx).of_iso
    (AlgebraicGeometry.PresheafedSpace.restrictStalkIso ⟨X, P⟩ W.isOpenEmbedding x)⟩

/-- **Shrinking the support of a Čech class, near the support.** Let `P` be a sheaf of modules on
a Hausdorff space whose stalks vanish at the points of a set `Z`, and let `x` be a Čech class with
supports in a closed set `S` contained in a paracompact open set `W`. Then there is an open
neighborhood `N` of `Z` such that `x` comes from a class with supports in any closed `S' ⊆ S`
containing `S ∖ N`. -/
theorem exists_supportedCechCohomology_map_app_apply_eq_of_subset (S : Closeds X)
    (hSW : (S : Set X) ⊆ W) (n : ℕ)
    (x : ((supportedCechCohomology X (ModuleCat.{u} R) n).obj S).obj P) :
    ∃ N : Opens X, Z ⊆ N ∧ ∀ (S' : Closeds X) (hS' : S' ≤ S), S ⊓ N.compl ≤ S' →
      ∃ x' : ((supportedCechCohomology X (ModuleCat.{u} R) n).obj S').obj P,
        ((supportedCechCohomology X (ModuleCat.{u} R) n).map (homOfLE hS')).app P x' = x := by
  -- the space `(Opens.toTopCat X).obj W` is the subtype `W` by definition
  have : ParacompactSpace ((Opens.toTopCat X).obj W) := ‹ParacompactSpace W›
  obtain ⟨hPW, hZW⟩ := isSheaf_restrict_and_isZero_stalk P hP Z hZ W
  -- shrink the restricted class on `W`
  obtain ⟨N, hZN, hN⟩ := exists_supportedCechCohomology_map_app_apply_eq _ hPW _ hZW
    (S.preimage W.inclusion'.hom.continuous) n
    (W.supportedCechCohomologyRestrict n S _ rfl P x)
  refine ⟨_, subset_functor_obj_sup_compl hSW hZN, fun S' hS' hS ↦ ?_⟩
  obtain ⟨y, hy⟩ := hN (S'.preimage W.inclusion'.hom.continuous) (fun w hw ↦ hS' hw)
    (preimage_inf_compl_le hS)
  -- by excision, restriction to `W` is bijective
  obtain ⟨x', he⟩ := ((ConcreteCategory.isIso_iff_bijective _).1
    (W.isIso_supportedCechCohomologyRestrict n S' _ rfl P fun _ hz ↦ hSW (hS' hz))).2 y
  refine ⟨x', ?_⟩
  apply ((ConcreteCategory.isIso_iff_bijective _).1
    (W.isIso_supportedCechCohomologyRestrict n S (S.preimage W.inclusion'.hom.continuous) rfl P
      hSW)).1
  rw [← ConcreteCategory.comp_apply,
    W.supportedCechCohomology_map_app_comp_supportedCechCohomologyRestrict n S'
      (S'.preimage W.inclusion'.hom.continuous) rfl P rfl (homOfLE hS') (homOfLE fun w hw ↦ hS' hw),
    ConcreteCategory.comp_apply, he, hy]

/-- **Shrinking the support of a vanishing, near the supports.** Let `P` be a sheaf of modules on
a Hausdorff space whose stalks vanish at the points of a set `Z`. If a Čech class with supports in
a closed set `S` vanishes once its support is enlarged to a closed set `S₂ ⊇ S` contained in a
paracompact open set `W`, then for some open neighborhood `N` of `Z` it already vanishes with
supports in any closed set containing `S` and `S₂ ∖ N`. -/
theorem exists_supportedCechCohomology_map_app_apply_eq_zero_of_subset {S S₂ : Closeds X}
    (h : S ≤ S₂) (hSW : (S₂ : Set X) ⊆ W) (n : ℕ)
    (x : ((supportedCechCohomology X (ModuleCat.{u} R) n).obj S).obj P)
    (hx : ((supportedCechCohomology X (ModuleCat.{u} R) n).map (homOfLE h)).app P x = 0) :
    ∃ N : Opens X, Z ⊆ N ∧ ∀ (S₃ : Closeds X) (hS₃ : S ≤ S₃), S₂ ⊓ N.compl ≤ S₃ →
      ((supportedCechCohomology X (ModuleCat.{u} R) n).map (homOfLE hS₃)).app P x = 0 := by
  have htr {S S' : Closeds X} (h : S ≤ S') :
      S.preimage W.inclusion'.hom.continuous ≤ S'.preimage W.inclusion'.hom.continuous :=
    fun w hw ↦ h hw
  -- the space `(Opens.toTopCat X).obj W` is the subtype `W` by definition
  have : ParacompactSpace ((Opens.toTopCat X).obj W) := ‹ParacompactSpace W›
  obtain ⟨hPW, hZW⟩ := isSheaf_restrict_and_isZero_stalk P hP Z hZ W
  -- restricted to `W`, the class still vanishes with supports in `S₂`
  have hxW : ((supportedCechCohomology _ (ModuleCat.{u} R) n).map (homOfLE (htr h))).app _
      (W.supportedCechCohomologyRestrict n S _ rfl P x) = 0 := by
    rw [← ConcreteCategory.comp_apply,
      ← W.supportedCechCohomology_map_app_comp_supportedCechCohomologyRestrict n S _ rfl P rfl
        (homOfLE h), ConcreteCategory.comp_apply, hx, map_zero]
  obtain ⟨N, hZN, hN⟩ := exists_supportedCechCohomology_map_app_apply_eq_zero _ hPW _ hZW
    (htr h) n _ hxW
  refine ⟨_, subset_functor_obj_sup_compl hSW hZN, fun S₃ hS₃ hS ↦ ?_⟩
  -- the class vanishes with supports in `S₄ = S₃ ∩ S₂ ⊆ W`, hence in `S₃`
  have h₄ : S ≤ S₃ ⊓ S₂ := le_inf hS₃ h
  have hx₄ : ((supportedCechCohomology X (ModuleCat.{u} R) n).map (homOfLE h₄)).app P x = 0 := by
    apply ((ConcreteCategory.isIso_iff_bijective _).1 (W.isIso_supportedCechCohomologyRestrict n
      (S₃ ⊓ S₂) ((S₃ ⊓ S₂).preimage W.inclusion'.hom.continuous) rfl P fun _ hz ↦ hSW hz.2)).1
    rw [← ConcreteCategory.comp_apply,
      W.supportedCechCohomology_map_app_comp_supportedCechCohomologyRestrict n S _ rfl P rfl
        (homOfLE h₄) (homOfLE (htr h₄)), ConcreteCategory.comp_apply, map_zero]
    exact hN _ (htr h₄) fun w hw ↦ ⟨preimage_inf_compl_le hS hw, hw.1⟩
  have hcomp : homOfLE hS₃ = homOfLE h₄ ≫ homOfLE (inf_le_left : S₃ ⊓ S₂ ≤ S₃) := rfl
  rw [hcomp, Functor.map_comp, NatTrans.comp_app, ConcreteCategory.comp_apply, hx₄, map_zero]

end Local

end TauCeti.Topology
