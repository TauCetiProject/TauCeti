/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Topology.Sheaves.Cech.Cocycle.Basic
public import TauCeti.Topology.Sheaves.Cech.Cofinal
public import Mathlib.Topology.DiscreteSubset
import Mathlib.CategoryTheory.Limits.ConcreteCategory.WithAlgebraicStructures
import TauCeti.Algebra.Category.ModuleCat.FilteredColimits
import TauCeti.Topology.Sets.OpenCover

/-!
# Classes of degree one Čech cocycles in the Čech cohomology of a space

Let `P` be a presheaf of modules on a topological space `X`. A one-cocycle `c` of `P` for an open
cover `U` of `X` has a class in the degree one cohomology `H¹(U, P)` of the Čech complex of the
cover (`TauCeti.Topology.CechOne.toHomology`), and through the structure map
`TauCeti.Topology.toCechCohomology` a class in the Čech cohomology `H¹(X, P)`, the colimit of the
`H¹(U, P)` over all open covers. This file describes when that class vanishes.

* The colimit is filtered, so if the class of `c` in `H¹(X, P)` vanishes, then the restriction of
  `c` to some point-neighbourhood refinement of `U` is a coboundary
  (`TauCeti.Topology.CechOne.exists_d₀₁_eq_cochainsMap₁_of_toCechCohomology_eq_zero`).
* For a sheaf `F`, a cocycle which becomes a coboundary on a refinement is already a coboundary
  (`TauCeti.Topology.CechOne.exists_d₀₁_eq_of_d₀₁_eq_cochainsMap₁`). Hence the class of `c` in
  `H¹(X, F)` vanishes exactly when `c` is a coboundary for `U`
  (`TauCeti.Topology.CechOne.toCechCohomology_toHomology_eq_zero_iff`): the map
  `H¹(U, F) → H¹(X, F)` is injective for every open cover `U`
  (`TopCat.Sheaf.toCechCohomology_app_one_injective`).
* Conversely, every element of `H¹(X, P)` is the class of a cocycle for some point-neighbourhood
  cover (`TauCeti.Topology.CechOne.exists_toCechCohomology_toHomology_eq`).

So for a sheaf, a cocycle on any cover which is not a coboundary there stays nonzero in the
cover-independent Čech cohomology, and the vanishing of a class in `H¹(X, F)` can be tested on any
single cover carrying a representative.

Cocycles on two different covers `U` and `V` are compared on their common refinement by the
pairwise intersections `U i ⊓ V k`: if their restrictions there have the same class, then they
have the same class in `H¹(X, P)`
(`TauCeti.Topology.CechOne.toCechCohomology_toHomology_eq_of_toHomology_inf_eq`).

## Main results

* `TauCeti.Topology.CechOne.toCechCohomology_toHomology_cocyclesMap₁`: restricting a cocycle to a
  finer cover does not change its class in the Čech cohomology of `X`.
* `TauCeti.Topology.CechOne.exists_d₀₁_eq_cochainsMap₁_of_toCechCohomology_eq_zero`: a cocycle
  whose class in the Čech cohomology of `X` vanishes is a coboundary on some refinement.
* `TauCeti.Topology.CechOne.toCechCohomology_toHomology_eq_zero_iff`: for a sheaf, the class of a
  cocycle in the Čech cohomology of `X` vanishes exactly when it is a coboundary.
* `TopCat.Sheaf.toCechCohomology_app_one_injective`: for a sheaf, `H¹(U, F) → H¹(X, F)` is injective
  for every open cover `U`.
* `TauCeti.Topology.CechOne.exists_toCechCohomology_toHomology_eq`: every class in the Čech
  cohomology of `X` is the class of a cocycle on a point-neighbourhood cover.
* `TauCeti.Topology.CechOne.exists_forall_toCechCohomology_toHomology_eq`: finitely many classes
  are classes of cocycles on a single point-neighbourhood cover.
* `TauCeti.Topology.CechOne.toCechCohomology_toHomology_eq_of_toHomology_inf_eq`: cocycles on two
  covers whose restrictions to the pairwise intersections have the same class there have the same
  class in the Čech cohomology of `X`.
* `TauCeti.Topology.CechOne.map_cechCohomology_one_surjective_of_mem_codiscrete`: a morphism of
  presheaves which is bijective on the sections over every open subset of a codiscrete set is onto
  on `H¹(X, -)`.

## References

* O. Forster, *Lectures on Riemann Surfaces*, Graduate Texts in Mathematics 81, Springer, 1981,
  §12, Lemma 12.4 and the remark after Definition 12.5 (the maps `H¹(U, F) → H¹(X, F)` are
  injective).
-/

public section

noncomputable section

open CategoryTheory Limits Opposite TopologicalSpace TauCeti.CategoryTheory

universe v u r

namespace TauCeti.Topology.CechOne

variable {X : TopCat.{u}} {R : Type r} [Ring R]

/-- **Restriction to a finer cover preserves the class.** The restriction of a one-cocycle `c` of a
presheaf of modules along a refinement of open covers has the same class as `c` in the degree one
Čech cohomology of `X`. -/
theorem toCechCohomology_toHomology_cocyclesMap₁ {P : (Opens X)ᵒᵖ ⥤ ModuleCat.{max u v} R}
    {ι κ : Type u} {U : ι → Opens X} {V : κ → Opens X}
    (φ : FormalCoproduct.mk κ V ⟶ FormalCoproduct.mk ι U) (hU : IsOpenCover U)
    (hV : IsOpenCover V) (c : cocycles₁ P U) :
    (toCechCohomology (ModuleCat.{max u v} R) 1 V hV).app P (toHomology P V (cocyclesMap₁ φ c)) =
      (toCechCohomology (ModuleCat.{max u v} R) 1 U hU).app P (toHomology P U c) := by
  rw [toHomology_cocyclesMap₁, ← ConcreteCategory.comp_apply,
    homologyMap_cechComplexMap_comp_toCechCohomology_app _ _ _ hU hV]

/-- **A cocycle whose Čech class vanishes is a coboundary on a refinement.** If the class of a
one-cocycle `c` of a presheaf of modules `P` for an open cover `U` of `X` vanishes in the degree
one Čech cohomology of `X`, then the restriction of `c` along some point-neighbourhood refinement
`φ` of `U` is the coboundary of a zero-cochain. -/
theorem exists_d₀₁_eq_cochainsMap₁_of_toCechCohomology_eq_zero
    {P : (Opens X)ᵒᵖ ⥤ ModuleCat.{max u v} R} {ι : Type u} {U : ι → Opens X}
    (hU : IsOpenCover U) {c : cocycles₁ P U}
    (h : (toCechCohomology (ModuleCat.{max u v} R) 1 U hU).app P (toHomology P U c) = 0) :
    ∃ (V : PointOpenCover X) (φ : V.toFormalCoproduct ⟶ FormalCoproduct.mk ι U)
      (b : ∀ x, P.obj (op (V.opens x))), d₀₁ P V.opens b = cochainsMap₁ φ c := by
  obtain ⟨V₀, ⟨φ₀⟩⟩ := PointOpenCover.exists_refinement U hU
  -- the class of `c` restricted to `V₀` dies in the filtered colimit, hence on a finer cover
  let D := (cechCohomologyDiagram (ModuleCat.{max u v} R) PointOpenCover.toFormalCoproduct
    (fun _ _ h ↦ h) 1).flip.obj P
  have ha : colimit.ι D V₀ (toHomology P V₀.opens (cocyclesMap₁ φ₀ c)) = 0 := by
    rw [← homologyMap_cechComplexMap_comp_toCechCohomology_app _ _ φ₀ hU V₀.isOpenCover,
      ConcreteCategory.comp_apply, toCechCohomology_opens, cechCohomologyι_app] at h
    rw [toHomology_cocyclesMap₁]
    exact h
  -- the forgetful functor preserves the filtered colimit over the point-neighbourhood covers
  have := preservesFilteredColimitsOfSize_shrink.{u, v, u, v} (forget (ModuleCat.{max u v} R))
  obtain ⟨V, ψ, hψ⟩ := Concrete.colimit_rep_eq_zero.{v, u} R D V₀ _ ha
  obtain ⟨χ⟩ := leOfHom ψ
  rw [cechCohomologyDiagram_flip_obj_map _ _ _ P ψ χ] at hψ
  have hχ : toHomology P V.opens (cocyclesMap₁ χ (cocyclesMap₁ φ₀ c)) = 0 := by
    rw [toHomology_cocyclesMap₁]
    -- `hψ` is this statement, with the value of the diagram at `V` not unfolded to the
    -- cohomology of the Čech complex of `V`
    exact hψ
  obtain ⟨b, hb⟩ := (toHomology_eq_zero_iff _ _ _).1 hχ
  refine ⟨V, χ ≫ φ₀, b, ?_⟩
  rw [hb, cocyclesMap₁_apply_coe, cocyclesMap₁_apply_coe, cochainsMap₁_comp,
    LinearMap.comp_apply]

/-- **For a sheaf, the Čech class of a cocycle vanishes exactly when it is a coboundary.** Let `F`
be a sheaf of modules on `X` and `c` a one-cocycle of `F` for an open cover `U` of `X`. Its class
in the degree one Čech cohomology of `X` vanishes if and only if `c` is the coboundary of a
zero-cochain for `U`. -/
theorem toCechCohomology_toHomology_eq_zero_iff (F : TopCat.Sheaf (ModuleCat.{max u v} R) X)
    {ι : Type u} {U : ι → Opens X} (hU : IsOpenCover U) (c : cocycles₁ F.obj U) :
    (toCechCohomology (ModuleCat.{max u v} R) 1 U hU).app F.obj (toHomology F.obj U c) = 0 ↔
      ∃ a, d₀₁ F.obj U a = c := by
  refine ⟨fun h ↦ ?_, fun h ↦ ?_⟩
  · obtain ⟨V, φ, b, hb⟩ := exists_d₀₁_eq_cochainsMap₁_of_toCechCohomology_eq_zero hU h
    exact exists_d₀₁_eq_of_d₀₁_eq_cochainsMap₁ F V.isOpenCover φ c.property hb
  · rw [(toHomology_eq_zero_iff _ _ _).2 h, map_zero]

/-- **`H¹(U, F)` embeds in `H¹(X, F)`.** For a sheaf of modules `F` on `X` and any open cover `U` of
`X`, the map from the degree one Čech cohomology of the cover to that of `X` is injective. -/
theorem _root_.TopCat.Sheaf.toCechCohomology_app_one_injective
    (F : TopCat.Sheaf (ModuleCat.{max u v} R) X) {ι : Type u} {U : ι → Opens X}
    (hU : IsOpenCover U) :
    Function.Injective ((toCechCohomology (ModuleCat.{max u v} R) 1 U hU).app F.obj) := by
  refine (injective_iff_map_eq_zero _).2 fun x hx ↦ ?_
  obtain ⟨c, rfl⟩ := toHomology_surjective F.obj U x
  exact (toHomology_eq_zero_iff _ _ _).2 ((toCechCohomology_toHomology_eq_zero_iff F hU c).1 hx)

/-- **Every degree one Čech class is the class of a cocycle.** Every element of the degree one Čech
cohomology of a presheaf of modules `P` on `X` is the class of a one-cocycle of `P` for some
point-neighbourhood cover of `X`. -/
theorem exists_toCechCohomology_toHomology_eq {P : (Opens X)ᵒᵖ ⥤ ModuleCat.{max u v} R}
    (x : (cechCohomology X (ModuleCat.{max u v} R) 1).obj P) :
    ∃ (V : PointOpenCover X) (c : cocycles₁ P V.opens),
      (toCechCohomology (ModuleCat.{max u v} R) 1 V.opens V.isOpenCover).app P
        (toHomology P V.opens c) = x := by
  -- `TauCeti.CategoryTheory.exists_cechCohomologyι_app_eq` asks the modules to live in the
  -- universe of the covers, so the filtered colimit is unfolded directly
  obtain ⟨V, a, ha⟩ := TauCeti.ModuleCat.colimit_exists_rep
    (F := (cechCohomologyDiagram (ModuleCat.{max u v} R) PointOpenCover.toFormalCoproduct
      (fun _ _ h ↦ h) 1).flip.obj P) x
  obtain ⟨c, rfl⟩ := toHomology_surjective P V.opens a
  refine ⟨V, c, ?_⟩
  rw [toCechCohomology_opens, cechCohomologyι_app]
  exact ha

/-- **Finitely many degree one Čech classes live on one cover.** For a finite family of elements of
the degree one Čech cohomology of a presheaf of modules `P` on `X` there is a single
point-neighbourhood cover on which all of them are classes of one-cocycles. -/
theorem exists_forall_toCechCohomology_toHomology_eq {P : (Opens X)ᵒᵖ ⥤ ModuleCat.{max u v} R}
    {κ : Type*} [Finite κ] (x : κ → (cechCohomology X (ModuleCat.{max u v} R) 1).obj P) :
    ∃ (V : PointOpenCover X) (c : κ → cocycles₁ P V.opens), ∀ k,
      (toCechCohomology (ModuleCat.{max u v} R) 1 V.opens V.isOpenCover).app P
        (toHomology P V.opens (c k)) = x k := by
  choose W c hc using fun k ↦ exists_toCechCohomology_toHomology_eq (x k)
  obtain ⟨V, hV⟩ := Finite.exists_le W
  refine ⟨V, fun k ↦ cocyclesMap₁ (hV k).some (c k), fun k ↦ ?_⟩
  rw [toCechCohomology_toHomology_cocyclesMap₁ _ (W k).isOpenCover, hc]

/-- **Comparing cocycles on two covers.** Let `c` and `c'` be one-cocycles of a presheaf of modules
`P` for open covers `U` and `V` of `X`. If their restrictions to the cover by the pairwise
intersections `U i ⊓ V k` have the same class in its Čech cohomology, then `c` and `c'` have the
same class in the degree one Čech cohomology of `X`. -/
theorem toCechCohomology_toHomology_eq_of_toHomology_inf_eq
    {P : (Opens X)ᵒᵖ ⥤ ModuleCat.{max u v} R} {ι κ : Type u} {U : ι → Opens X}
    {V : κ → Opens X} (hU : IsOpenCover U) (hV : IsOpenCover V) {c : cocycles₁ P U}
    {c' : cocycles₁ P V}
    (h : toHomology P _ (cocyclesMap₁ (⟨Prod.fst, fun _ ↦ homOfLE inf_le_left⟩ :
        FormalCoproduct.mk _ (fun p : ι × κ ↦ U p.1 ⊓ V p.2) ⟶ FormalCoproduct.mk ι U) c) =
      toHomology P _ (cocyclesMap₁ (⟨Prod.snd, fun _ ↦ homOfLE inf_le_right⟩ :
        FormalCoproduct.mk _ (fun p : ι × κ ↦ U p.1 ⊓ V p.2) ⟶ FormalCoproduct.mk κ V) c')) :
    (toCechCohomology (ModuleCat.{max u v} R) 1 U hU).app P (toHomology P U c) =
      (toCechCohomology (ModuleCat.{max u v} R) 1 V hV).app P (toHomology P V c') := by
  rw [← toCechCohomology_toHomology_cocyclesMap₁ ⟨Prod.fst, fun _ ↦ homOfLE inf_le_left⟩ hU
      (hU.inf hV), ← toCechCohomology_toHomology_cocyclesMap₁
      ⟨Prod.snd, fun _ ↦ homOfLE inf_le_right⟩ hV (hU.inf hV), h]

/-- **A morphism bijective off isolated points is onto on degree one cohomology.** Let `α : P ⟶ Q`
be a morphism of presheaves of modules which is bijective on the sections over every open subset
of a codiscrete set `s`. Then the induced map `H¹(X, P) → H¹(X, Q)` is surjective: in a cover by
neighbourhoods `V x ⊆ s ∪ {x}` the intersection of two distinct members lies in `s`. -/
theorem map_cechCohomology_one_surjective_of_mem_codiscrete
    {P Q : (Opens X)ᵒᵖ ⥤ ModuleCat.{max u v} R} (α : P ⟶ Q) {s : Set X}
    (hs : s ∈ Filter.codiscrete X)
    (hα : ∀ W : Opens X, (W : Set X) ⊆ s → Function.Bijective (α.app (op W))) :
    Function.Surjective ((cechCohomology X (ModuleCat.{max u v} R) 1).map α) := by
  intro x
  obtain ⟨V, c, rfl⟩ := exists_toCechCohomology_toHomology_eq x
  let W : PointOpenCover X :=
    { opens x := V.opens x ⊓ ⟨interior (insert x s), isOpen_interior⟩
      mem_opens x := ⟨V.mem_opens x, mem_interior_iff_mem_nhds.2
        (insert_mem_nhds_iff.2 (mem_codiscrete_iff_forall_mem_nhdsNE.1 hs x))⟩ }
  let φ : FormalCoproduct.mk X W.opens ⟶ FormalCoproduct.mk X V.opens :=
    ⟨id, fun x ↦ homOfLE inf_le_left⟩
  have hW (x y : X) (hxy : x ≠ y) : ((W.opens x ⊓ W.opens y : Opens X) : Set X) ⊆ s := by
    rintro z ⟨⟨-, hx⟩, -, hy⟩
    rcases interior_subset hx with rfl | hz
    · exact (interior_subset hy).resolve_left hxy
    · exact hz
  obtain ⟨b, hb⟩ := exists_cocyclesMap₁OfHom_eq α (U := W.opens)
    (fun x y hxy O hO ↦ hα O (subset_trans hO (hW x y hxy))) (cocyclesMap₁ φ c)
  refine ⟨(toCechCohomology _ 1 W.opens W.isOpenCover).app P (toHomology P W.opens b), ?_⟩
  rw [← homologyMap_cechComplexMap_comp_toCechCohomology_app _ _ φ V.isOpenCover W.isOpenCover,
    ConcreteCategory.comp_apply, ← toHomology_cocyclesMap₁, ← hb, toHomology_cocyclesMap₁OfHom]
  exact (NatTrans.naturality_apply (toCechCohomology _ 1 W.opens W.isOpenCover) α _).symm

end TauCeti.Topology.CechOne
