/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Topology.Compactness.Paracompact
public import Mathlib.Topology.Sheaves.Stalks
public import TauCeti.Topology.Sheaves.Cech.OpenSubspace
import Mathlib.Topology.Sheaves.SheafCondition.UniqueGluing
import TauCeti.Algebra.Homology.ModuleCat.Basic
import TauCeti.Topology.Sheaves.Cech.LocallyZero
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
  (`TauCeti.Topology.injective_cechComplexFunctor_map_supportedSectionsMap_app_f`).
* **Vanishings.** If a class in `Hⁿ_S(X; P)` vanishes in `Hⁿ_{S₂}(X; P)` for a closed `S₂ ⊇ S`,
  then it vanishes in `Hⁿ_{S₃}(X; P)` for every closed `S₃` containing `S` and `S₂ ∖ N`, for some
  open neighborhood `N` of `Z`
  (`TauCeti.Topology.exists_supportedCechCohomology_map_app_apply_eq_zero`): shrink a primitive of
  the cocycle on a refinement.

**Pardon's Lemma A.4.7.** For a sheaf `P` whose stalks vanish outside an open set `W`, take `Z` the
complement of `W`. A compact `K` of `X` minus an open neighborhood of `X ∖ W` is a compact subset of
`W`, so the classes and vanishings in the colimit `Hⁿ_c(X; P)` over the compact subsets of `X` all
come from the compact subsets of `W`. Hence extension by zero `Hⁿ_c(W; P|_W) ⟶ Hⁿ_c(X; P)` is an
isomorphism (`TopologicalSpace.Opens.isIso_compactSupportCechCohomologyExtend`). For `P = j_! F`
the extension by zero of a sheaf `F` on `W` this is Pardon's comparison
`Hⁿ_c(W; F) ≅ Hⁿ_c(X; j_! F)`
(`TopologicalSpace.Opens.isIso_compactSupportCechCohomologyExtendByZero`).

## Main results

* `TauCeti.Topology.exists_supportedCechCohomology_map_app_apply_eq`: the supports of Čech classes
  shrink away from the points where the stalks vanish.
* `TauCeti.Topology.exists_supportedCechCohomology_map_app_apply_eq_zero`: the same for the
  vanishing of a Čech class after enlarging its support.
* `TopologicalSpace.Opens.isIso_compactSupportCechCohomologyExtend`: extension by zero on Čech
  cohomology with compact supports is an isomorphism for a sheaf whose stalks vanish off `W`.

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

/-- **Sections with vanishing restriction off `S` are supported in `S`.** A section of a presheaf
of modules over `W` whose restriction to `W ∖ S` vanishes is a section supported in `S`. -/
theorem exists_supportedSectionsι_app_app_apply_eq (S : Closeds X)
    (P : (Opens X)ᵒᵖ ⥤ ModuleCat.{u} R) (W : Opens X) (s : P.obj (op W))
    (hs : P.map (S.complInclusion W).op s = 0) :
    ∃ t : ((supportedSections _ S).obj P).obj (op W),
      ((supportedSectionsι _ S).app P).app (op W) t = s := by
  let f : ModuleCat.of R R ⟶ P.obj (op W) := ModuleCat.ofHom (LinearMap.toSpanSingleton R _ s)
  have hf : f ≫ P.map (S.complInclusion W).op = 0 := by
    ext
    simp [f, hs]
  obtain ⟨l, hl⟩ := KernelFork.IsLimit.lift' (isLimitSupportedSectionsObjObj S P W) f hf
  exact ⟨l (1 : R), (ConcreteCategory.congr_hom hl (1 : R)).trans (by simp [f])⟩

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

/-- **Support enlargement is injective on Čech cochains.** For closed subsets `S ≤ S'`, the map of
Čech complexes induced by the inclusion of the sections supported in `S` into those supported in
`S'` is injective in every degree. -/
theorem injective_cechComplexFunctor_map_supportedSectionsMap_app_f {S S' : Closeds X}
    (h : S ≤ S') (P : (Opens X)ᵒᵖ ⥤ ModuleCat.{u} R) {ι : Type u} (U : ι → Opens X) (k : ℕ) :
    Function.Injective
      (((cechComplexFunctor U).map ((supportedSectionsMap (ModuleCat.{u} R) h).app P)).f k) := by
  have hinj (W : (Opens X)ᵒᵖ) :
      Function.Injective (((supportedSectionsMap (ModuleCat.{u} R) h).app P).app W) :=
    (ModuleCat.mono_iff_injective _).1
      (mono_of_mono_fac (supportedSectionsMap_app_app_comp_supportedSectionsι_app_app h P W))
  intro x y hxy
  -- compare the components at every tuple `a`; as in
  -- `TauCeti.Topology.exists_cechComplexMap_f_eq_zero_of_locally_eq_zero`, the projection at `⟨a⟩`
  -- is `Pi.π _ a` only up to unfolding the index type
  refine Concrete.isLimit_ext _ (productIsProduct fun a : Fin (k + 1) → ι ↦
    ((supportedSections _ S).obj P).obj (op (∏ᶜ fun j ↦ U (a j)))) _ _ fun ⟨a⟩ ↦ ?_
  have hα := TauCeti.CategoryTheory.cechComplexFunctor_map_f_π U _
    ((supportedSectionsMap (ModuleCat.{u} R) h).app P) k a
  have hcomp (w : ((cechComplexFunctor U).obj ((supportedSections _ S).obj P)).X k) :=
    ((ConcreteCategory.comp_apply _ _ w).symm.trans (ConcreteCategory.congr_hom hα w).symm).trans
      (ConcreteCategory.comp_apply _ _ w)
  exact hinj _ ((hcomp x).trans ((congrArg _ hxy).trans (hcomp y).symm))

/-- Enlarging supports along `S ≤ T` and then `T ≤ T'` is enlarging them along `S ≤ T'`, on Čech
cochains. -/
theorem cechComplexFunctor_map_supportedSectionsMap_app_f_apply {S T T' : Closeds X}
    (h : S ≤ T) (h' : T ≤ T') (P : (Opens X)ᵒᵖ ⥤ ModuleCat.{u} R) {ι : Type u}
    (U : ι → Opens X) (k : ℕ)
    (c : ((cechComplexFunctor U).obj ((supportedSections _ S).obj P)).X k) :
    ((cechComplexFunctor U).map ((supportedSectionsMap (ModuleCat.{u} R) h').app P)).f k
        (((cechComplexFunctor U).map ((supportedSectionsMap (ModuleCat.{u} R) h).app P)).f k c) =
      ((cechComplexFunctor U).map ((supportedSectionsMap (ModuleCat.{u} R) (h.trans h')).app P)).f
        k c := by
  refine (ConcreteCategory.comp_apply _ _ c).symm.trans (ConcreteCategory.congr_hom ?_ c)
  rw [← HomologicalComplex.comp_f, ← Functor.map_comp, ← NatTrans.comp_app,
    supportedSectionsMap_comp_supportedSectionsMap]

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
    refine injective_cechComplexFunctor_map_supportedSectionsMap_app_f h₃ P W.opens n ?_
    refine (HomologicalComplex.Hom.comm_apply _ _ n _).symm.trans <| Eq.trans ?_
      (cechComplexFunctor_map_supportedSectionsMap_app_f_apply h₁ h₃ P W.opens n _).symm
    exact (congrArg _ (cechComplexFunctor_map_supportedSectionsMap_app_f_apply h₂ h₃ P
      W.opens _ b')).trans hb'
  -- so the class of the refined cocycle vanishes with supports in `S₄`, and then in `S₃`
  have hρ := (HomologicalComplex.moduleCat_homologyπ_eq_zero_iff_exists_d_eq _ rfl
    (HomologicalComplex.cyclesMap α₄ n (HomologicalComplex.cyclesMap ρ n z))).2
      ⟨_, hd.trans <| (congrArg _ (HomologicalComplex.moduleCat_iCycles_cyclesMap_apply _ n ρ
        z).symm).trans (HomologicalComplex.moduleCat_iCycles_cyclesMap_apply _ n α₄ _).symm⟩
  have : homOfLE hS₃ = homOfLE h₁ ≫ homOfLE (sup_le hS₃ hS₂₃) := Subsingleton.elim _ _
  rw [this, Functor.map_comp, NatTrans.comp_app]
  refine (ConcreteCategory.comp_apply _ _ _).trans (Eq.trans (congrArg _ ?_) (map_zero _))
  have hmap : ((supportedCechCohomology X (ModuleCat.{u} R) n).map (homOfLE h₁)).app P =
      (cechCohomology X (ModuleCat.{u} R) n).map ((supportedSectionsMap _ h₁).app P) := by
    rw [supportedCechCohomology_map, Functor.whiskerRight_app]
  refine (ConcreteCategory.congr_hom hmap _).trans ?_
  -- the class of `z` is the class of its refinement to `W`
  refine (congrArg _ ((TauCeti.CategoryTheory.cechCohomologyι_app_homologyMap _ _ _
    ((V.le_iff W).2 ⟨χ⟩) χ _).symm.trans
      (congrArg _ (HomologicalComplex.moduleCat_homologyMap_homologyπ ρ n z)))).trans ?_
  refine (TauCeti.CategoryTheory.cechCohomology_map_cechCohomologyι_app _ _ _ _ _).trans ?_
  exact (congrArg _ ((HomologicalComplex.moduleCat_homologyMap_homologyπ α₄ n _).trans hρ)).trans
    (map_zero _)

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
  -- `x` is the class of a cocycle `z` of a point-neighborhood cover `U`. The generic
  -- `TauCeti.CategoryTheory.exists_cechCohomologyι_app_eq` is stated for an arbitrary presheaf
  -- first, as unifying it with the supported sections directly times out
  have hrep (Q : (Opens X)ᵒᵖ ⥤ ModuleCat.{u} R) (y : (cechCohomology X (ModuleCat.{u} R) n).obj Q) :
      ∃ (U : PointOpenCover X) (a : ((cechComplexFunctor U.opens).obj Q).homology n),
        (TauCeti.CategoryTheory.cechCohomologyι PointOpenCover.toFormalCoproduct
          (fun _ _ h ↦ h) n U).app Q a = y :=
    TauCeti.CategoryTheory.exists_cechCohomologyι_app_eq _ _ y
  obtain ⟨U, a, rfl⟩ := hrep ((supportedSections _ S).obj P) x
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
  have hd : K'.d n (n + 1) c' = 0 :=
    injective_cechComplexFunctor_map_supportedSectionsMap_app_f (inf_le_left : S ⊓ N.compl ≤ S) P
      V.opens (n + 1) <| (HomologicalComplex.Hom.comm_apply α n (n + 1) c').symm.trans <|
        (congrArg _ hc').trans <| (HomologicalComplex.Hom.comm_apply ψ n (n + 1) _).trans <|
          (congrArg _ (HomologicalComplex.moduleCat_d_iCycles_apply _ n (n + 1) z)).trans <|
            (map_zero _).trans (map_zero _).symm
  let z' := K'.moduleCatCyclesMk c' (n + 1) (by simp) hd
  have hz' : HomologicalComplex.cyclesMap α n z' = HomologicalComplex.cyclesMap ψ n z :=
    HomologicalComplex.moduleCat_iCycles_injective _ n <|
      (HomologicalComplex.moduleCat_iCycles_cyclesMap_apply _ n α z').trans <|
        (congrArg _ (K'.iCycles_moduleCatCyclesMk n c' (n + 1) (by simp) hd)).trans <|
          hc'.trans (HomologicalComplex.moduleCat_iCycles_cyclesMap_apply _ n ψ z).symm
  -- enlarging the support from `S ∖ N` to `S'` and then to `S` is enlarging it to `S`
  have hcomp : ((supportedCechCohomology X (ModuleCat.{u} R) n).map (homOfLE hS)).app P ≫
      ((supportedCechCohomology X (ModuleCat.{u} R) n).map (homOfLE hS')).app P =
        (cechCohomology X (ModuleCat.{u} R) n).map
          ((supportedSectionsMap _ (inf_le_left : S ⊓ N.compl ≤ S)).app P) := by
    rw [← NatTrans.comp_app, ← Functor.map_comp, supportedCechCohomology_map,
      Functor.whiskerRight_app]
  refine ⟨((supportedCechCohomology X _ n).map (homOfLE hS)).app P
    ((TauCeti.CategoryTheory.cechCohomologyι PointOpenCover.toFormalCoproduct (fun _ _ h ↦ h) n
      V).app ((supportedSections _ (S ⊓ N.compl)).obj P) (K'.homologyπ n z')), ?_⟩
  refine (ConcreteCategory.comp_apply _ _ _).symm.trans
    ((ConcreteCategory.congr_hom hcomp _).trans ?_)
  refine (TauCeti.CategoryTheory.cechCohomology_map_cechCohomologyι_app _ _ _ _ _).trans ?_
  refine Eq.trans (congrArg _ ?_)
    (TauCeti.CategoryTheory.cechCohomologyι_app_homologyMap _ _ _ ((U.le_iff V).2 ⟨φ⟩) φ _)
  exact (HomologicalComplex.moduleCat_homologyMap_homologyπ α n z').trans
    ((congrArg _ hz').trans (HomologicalComplex.moduleCat_homologyMap_homologyπ ψ n z).symm)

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
  refine (congrArg _ hb').trans <| (HomologicalComplex.Hom.comm_apply _ _ n b).trans <|
    (congrArg _ hb).trans ?_
  exact (ConcreteCategory.comp_apply _ _ _).symm.trans <| (ConcreteCategory.congr_hom
    (HomologicalComplex.congr_hom (TauCeti.CategoryTheory.cechComplexMap_naturality _ _ _) n)
      _).trans (ConcreteCategory.comp_apply _ _ _)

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
  have hmap {T T' : Closeds X} (hT : T ≤ T') :
      ((supportedCechCohomology X (ModuleCat.{u} R) n).map (homOfLE hT)).app P =
        (cechCohomology X (ModuleCat.{u} R) n).map ((supportedSectionsMap _ hT).app P) := by
    rw [supportedCechCohomology_map, Functor.whiskerRight_app]
  -- `x` is the class of a cocycle `z` of a point-neighborhood cover `U`, stated for an arbitrary
  -- presheaf first as in `exists_supportedCechCohomology_map_app_apply_eq`
  have hrep (Q : (Opens X)ᵒᵖ ⥤ ModuleCat.{u} R) (y : (cechCohomology X (ModuleCat.{u} R) n).obj Q) :
      ∃ (U : PointOpenCover X) (a : ((cechComplexFunctor U.opens).obj Q).homology n),
        (TauCeti.CategoryTheory.cechCohomologyι PointOpenCover.toFormalCoproduct
          (fun _ _ h ↦ h) n U).app Q a = y :=
    TauCeti.CategoryTheory.exists_cechCohomologyι_app_eq _ _ y
  obtain ⟨U, a, rfl⟩ := hrep ((supportedSections _ S).obj P) x
  obtain ⟨z, rfl⟩ := HomologicalComplex.moduleCat_homologyπ_surjective _ n a
  let α := (cechComplexFunctor U.opens).map ((supportedSectionsMap (ModuleCat.{u} R) h).app P)
  -- after enlarging the support to `S₂`, the class vanishes on a refinement `V`, where the
  -- refined cocycle `z₁` is the coboundary of a cochain `b`
  obtain ⟨V, ψ, hψ⟩ := exists_homologyMap_cechComplexMap_apply_eq_zero n U _
    ((congrArg _ (HomologicalComplex.moduleCat_homologyMap_homologyπ α n z)).symm.trans <|
      (TauCeti.CategoryTheory.cechCohomology_map_cechCohomologyι_app _ _ _ U _).symm.trans <|
        (ConcreteCategory.congr_hom (hmap h) _).symm.trans hx)
  let z₁ := HomologicalComplex.cyclesMap
    (TauCeti.CategoryTheory.cechComplexMap ((supportedSections _ S).obj P) ψ) n z
  obtain ⟨b, hb⟩ := (HomologicalComplex.moduleCat_homologyπ_eq_zero_iff_exists_d_eq _ rfl _).1 <|
    (HomologicalComplex.moduleCat_homologyMap_homologyπ _ n _).symm.trans hψ
  -- on a further refinement `W`, the cochain `b` is supported in `S₂ ∖ N`
  obtain ⟨W, χ, N, hZN, b', hb'⟩ := exists_d_apply_eq_of_d_apply_eq P hP Z hZ h n V z₁ b <|
    hb.trans <| (HomologicalComplex.moduleCat_iCycles_cyclesMap_apply _ n _ _).trans <|
      (congrArg _ (HomologicalComplex.moduleCat_iCycles_cyclesMap_apply _ n α z)).trans <|
        (ConcreteCategory.comp_apply _ _ _).symm.trans <| (ConcreteCategory.congr_hom
          (HomologicalComplex.congr_hom
            (TauCeti.CategoryTheory.cechComplexMap_naturality _ _ _) n) _).trans <|
          (ConcreteCategory.comp_apply _ _ _).trans
            (congrArg _ (HomologicalComplex.moduleCat_iCycles_cyclesMap_apply _ n _ _).symm)
  refine ⟨N, hZN, fun S₃ hS₃ hS₂₃ ↦ ?_⟩
  -- the class of `z` is the class of its refinement `z₁` to `V`
  refine (congrArg _ ((TauCeti.CategoryTheory.cechCohomologyι_app_homologyMap _ _ _
    ((U.le_iff V).2 ⟨ψ⟩) ψ _).symm.trans
      (congrArg _ (HomologicalComplex.moduleCat_homologyMap_homologyπ _ n z)))).trans ?_
  exact supportedCechCohomology_map_app_cechCohomologyι_app_homologyπ_eq_zero P h hS₃ hS₂₃ n χ
    z₁ b' hb'

end Shrinking

end TauCeti.Topology

namespace TopologicalSpace.Opens

open TauCeti.Topology

variable {X : TopCat.{u}} [ParacompactSpace X] [T2Space X] {R : Type u} [Ring R] (W : Opens X)
  (P : (Opens X)ᵒᵖ ⥤ ModuleCat.{u} R) (n : ℕ)

omit [ParacompactSpace X] [T2Space X] in
/-- A compact subset of `X` minus an open neighborhood of `X ∖ W` is a compact subset of `W`. -/
private theorem exists_compacts_map_inclusion'_eq_sdiff (K : Compacts X) {N : Opens X}
    (hN : (W : Set X)ᶜ ⊆ N) :
    ∃ K' : Compacts ((Opens.toTopCat X).obj W),
      (K'.map W.inclusion' (map_continuous _) : Set X) = (K : Set X) \ N :=
  Opens.exists_compacts_map_inclusion'_eq (K := ⟨_, K.isCompact.diff N.isOpen⟩)
    fun _ hx ↦ by_contra fun h ↦ hx.2 (hN h)

omit [ParacompactSpace X] in
/-- Extension by zero, on the class of `w` with supports in a compact `K` of `W`: the class of the
corresponding class with supports in `K` read in `X`. -/
private theorem compactSupportCechCohomologyExtend_compactSupportCechCohomologyι_app_apply
    (K : Compacts ((Opens.toTopCat X).obj W))
    (w : ((supportedCechCohomology _ (ModuleCat.{u} R) n).obj K.toCloseds).obj
      (W.isOpenEmbedding.isOpenMap.functor.op ⋙ P)) :
    W.compactSupportCechCohomologyExtend n P
        ((compactSupportCechCohomologyι _ (ModuleCat.{u} R) n K).app _ w) =
      (compactSupportCechCohomologyι X (ModuleCat.{u} R) n
        (K.map W.inclusion' (map_continuous _))).app P
          ((W.supportedCechCohomologyRestrictIso n
            (K.map W.inclusion' (map_continuous _)).toCloseds K.toCloseds
            (W.preimage_inclusion'_compacts_map K).symm P
            (W.compacts_map_inclusion'_subset K)).inv w) :=
  (ConcreteCategory.comp_apply _ _ _).symm.trans <| (ConcreteCategory.congr_hom
    (W.compactSupportCechCohomologyι_app_comp_compactSupportCechCohomologyExtend n P K) w).trans
      (ConcreteCategory.comp_apply _ _ _)

variable (hP : Presheaf.IsSheaf (Opens.grothendieckTopology X) P)
  (hW : ∀ x ∉ W, IsZero (TopCat.Presheaf.stalk P x))

include hP hW

/-- Extension by zero is injective on Čech cohomology with compact supports, for a sheaf whose
stalks vanish off `W`: a class with supports in a compact `K` of `W` whose extension by zero
vanishes already vanishes with supports in some compact `K₂` of `X`, hence, shrinking the
vanishing away from `X ∖ W`, with supports in a compact of `W`. -/
private theorem compactSupportCechCohomologyExtend_injective :
    Function.Injective (W.compactSupportCechCohomologyExtend n P) := by
  refine (injective_iff_map_eq_zero (W.compactSupportCechCohomologyExtend n P).hom).2 fun z hz ↦ ?_
  let ρ (K : Compacts ((Opens.toTopCat X).obj W)) :=
    W.supportedCechCohomologyRestrictIso n (K.map W.inclusion' (map_continuous _)).toCloseds
      K.toCloseds (W.preimage_inclusion'_compacts_map K).symm P (W.compacts_map_inclusion'_subset K)
  obtain ⟨K, w, rfl⟩ := Concrete.isColimit_exists_rep _
    (isColimitCompactSupportCechCohomologyCocone _ (ModuleCat.{u} R) n _) z
  have h0 : (compactSupportCechCohomologyCocone X (ModuleCat.{u} R) n P).ι.app
      (K.map W.inclusion' (map_continuous _)) ((ρ K).inv w) =
        (compactSupportCechCohomologyCocone X (ModuleCat.{u} R) n P).ι.app _ 0 :=
    ((compactSupportCechCohomologyExtend_compactSupportCechCohomologyι_app_apply W P n K
      w).symm.trans hz).trans (map_zero _).symm
  obtain ⟨K₂, f, g, hfg⟩ := (Concrete.isColimit_rep_eq_iff_exists _
    (isColimitCompactSupportCechCohomologyCocone X (ModuleCat.{u} R) n P) _ _).1 h0
  obtain ⟨N, hZN, hN⟩ := exists_supportedCechCohomology_map_app_apply_eq_zero P hP (W : Set X)ᶜ
    (fun x hx ↦ hW x hx) (leOfHom ((Compacts.toClosedsFunctor X).map f)) n ((ρ K).inv w)
    (hfg.trans (map_zero _))
  -- the vanishing shrinks to the compact `K ⊔ K₄` of `W`, where `K₄` is `K₂ ∖ N` read in `W`
  obtain ⟨K₄, hK₄⟩ := exists_compacts_map_inclusion'_eq_sdiff W K₂ hZN
  have hv := hN (((K ⊔ K₄).map W.inclusion' (map_continuous _)).toCloseds)
    (Compacts.map_mono W.inclusion' (map_continuous _) le_sup_left) fun p hp ↦
      Compacts.map_mono W.inclusion' (map_continuous _) le_sup_right
        (hK₄ ▸ (show p ∈ (K₂ : Set X) \ N from hp) :
          p ∈ (K₄.map W.inclusion' (map_continuous _) : Set X))
  -- read back in `W` through the excision isomorphisms
  have hw : ((supportedCechCohomology _ (ModuleCat.{u} R) n).map
      ((Compacts.toClosedsFunctor _).map (homOfLE (le_sup_left : K ≤ K ⊔ K₄)))).app _ w = 0 :=
    (Iso.inv_hom_id_apply (ρ (K ⊔ K₄)) _).symm.trans <| (congrArg _ <|
      (ConcreteCategory.comp_apply _ _ _).symm.trans <| (ConcreteCategory.congr_hom
        (W.supportedCechCohomology_map_app_comp_supportedCechCohomologyRestrictIso_inv n P
          (homOfLE (le_sup_left : K ≤ K ⊔ K₄))) w).trans <|
            (ConcreteCategory.comp_apply _ _ _).trans hv).trans (map_zero _)
  have hfin : (compactSupportCechCohomologyι _ (ModuleCat.{u} R) n K).app
      (W.isOpenEmbedding.isOpenMap.functor.op ⋙ P) w = 0 :=
    (ConcreteCategory.congr_hom
      (supportedCechCohomology_map_app_comp_compactSupportCechCohomologyι_app n
        (homOfLE (le_sup_left : K ≤ K ⊔ K₄)) (W.isOpenEmbedding.isOpenMap.functor.op ⋙ P))
          w).symm.trans <| (ConcreteCategory.comp_apply _ _ _).trans
      ((congrArg ((compactSupportCechCohomologyι _ (ModuleCat.{u} R) n (K ⊔ K₄)).app
        (W.isOpenEmbedding.isOpenMap.functor.op ⋙ P)).hom hw).trans (map_zero _))
  exact hfin

/-- Extension by zero is surjective on Čech cohomology with compact supports, for a sheaf whose
stalks vanish off `W`: shrinking a class with supports in a compact `K` of `X` away from `X ∖ W`
gives a class with supports in a compact of `W`. -/
private theorem compactSupportCechCohomologyExtend_surjective :
    Function.Surjective (W.compactSupportCechCohomologyExtend n P) := by
  intro y
  obtain ⟨K, x, rfl⟩ := Concrete.isColimit_exists_rep _
    (isColimitCompactSupportCechCohomologyCocone X (ModuleCat.{u} R) n P) y
  obtain ⟨N, hZN, hN⟩ := exists_supportedCechCohomology_map_app_apply_eq P hP (W : Set X)ᶜ
    (fun x hx ↦ hW x hx) K.toCloseds n x
  obtain ⟨K', hK'⟩ := exists_compacts_map_inclusion'_eq_sdiff W K hZN
  have h₁ : (K'.map W.inclusion' (map_continuous _)).toCloseds ≤ K.toCloseds := fun p hp ↦
    (hK' ▸ hp : p ∈ (K : Set X) \ N).1
  obtain ⟨x', hx'⟩ := hN _ h₁ fun p hp ↦
    (hK' ▸ (show p ∈ (K : Set X) \ N from hp) :
      p ∈ (K'.map W.inclusion' (map_continuous _) : Set X))
  refine ⟨(compactSupportCechCohomologyι _ (ModuleCat.{u} R) n K').app _
    ((W.supportedCechCohomologyRestrictIso n
      (K'.map W.inclusion' (map_continuous _)).toCloseds K'.toCloseds
      (W.preimage_inclusion'_compacts_map K').symm P
      (W.compacts_map_inclusion'_subset K')).hom x'), ?_⟩
  refine (compactSupportCechCohomologyExtend_compactSupportCechCohomologyι_app_apply W P n K'
    _).trans <| (congrArg _ (Iso.hom_inv_id_apply _ _)).trans ?_
  refine (ConcreteCategory.congr_hom
    (supportedCechCohomology_map_app_comp_compactSupportCechCohomologyι_app n
      (homOfLE h₁ : K'.map W.inclusion' (map_continuous _) ⟶ K) P) x').symm.trans ?_
  exact (ConcreteCategory.comp_apply _ _ _).trans (congrArg _ hx')

/-- **Extension by zero on Čech cohomology with compact supports is an isomorphism** for a sheaf
vanishing off an open set (Pardon, Lemma A.4.7). Let `P` be a sheaf of modules on a paracompact
Hausdorff space `X` whose stalks vanish outside an open set `W`. Then extension by zero
`Hⁿ_c(W; P|_W) ⟶ Hⁿ_c(X; P)` is an isomorphism in every degree. -/
theorem isIso_compactSupportCechCohomologyExtend :
    IsIso (W.compactSupportCechCohomologyExtend n P) :=
  (ConcreteCategory.isIso_iff_bijective _).2
    ⟨compactSupportCechCohomologyExtend_injective W P n hP hW,
      compactSupportCechCohomologyExtend_surjective W P n hP hW⟩

end TopologicalSpace.Opens
