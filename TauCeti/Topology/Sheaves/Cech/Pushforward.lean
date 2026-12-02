/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Topology.Sheaves.Cech.Cocycle
public import TauCeti.Topology.Sheaves.Cech.Colimit
import Mathlib.CategoryTheory.Limits.ConcreteCategory.WithAlgebraicStructures

/-!
# Degree one Čech cohomology of direct images

Let `F` be a sheaf of modules on a topological space `X` whose degree one Čech cohomology vanishes.
This file shows that the direct image `f_* F` along any continuous map `f : X ⟶ Y` again has
vanishing degree one Čech cohomology (`TauCeti.Topology.isZero_cechCohomology_one_pushforward`).
For the normalization map `ν` of a nodal curve, which identifies the two branches of each node,
this is the input that lets the normalization sequence `0 ⟶ 𝒢 ⟶ ν_* ν^* 𝒢 ⟶ ⊕_nodes 𝒢_node`
pass from `H¹ = 0` on the components to `H¹ = 0` on the curve, through
`TauCeti.Topology.isZero_cechCohomology_one_of_exact`.

The proof works with cocycles, in three steps.

* Degree one Čech cohomology is a filtered colimit over the point-neighbourhood covers, so it
  vanishes exactly when every cocycle of every open cover becomes a coboundary on some
  point-neighbourhood refinement
  (`TauCeti.Topology.CechOne.exists_d₀₁_eq_cochainsMap₁_of_isZero_cechCohomology_one`).
* For a sheaf, a cocycle `c` of a family `U` that becomes a coboundary `c (φ k) (φ l) = b l - b k`
  on a refinement `V` is already a coboundary: the sections `b k + c (φ k) i` over the pieces
  `V k ∩ U i` agree on overlaps by the cocycle identity, and glue to sections `a i` over `U i`
  with `c i j = a j - a i` (`TauCeti.Topology.CechOne.exists_d₀₁_eq_of_d₀₁_eq_cochainsMap₁`).
  So a sheaf with vanishing degree one Čech cohomology has no degree one cohomology on any open
  cover (`TauCeti.Topology.CechOne.exists_d₀₁_eq_of_isZero_cechCohomology_one`).
* The Čech complex of `f_* F` for an open cover `U` of `Y` is the Čech complex of `F` for the open
  cover `f⁻¹(U y)` of `X`, whose degree one cohomology therefore vanishes.

## Main results

* `TauCeti.Topology.CechOne.exists_d₀₁_eq_of_isZero_cechCohomology_one`: if the degree one Čech
  cohomology of a sheaf vanishes, every cocycle of every open cover is a coboundary.
* `TauCeti.Topology.isZero_cechCohomology_one_of_forall_exists_d₀₁_eq`: conversely, the degree one
  Čech cohomology of a presheaf vanishes if every cocycle of every point-neighbourhood cover is a
  coboundary.
* `TauCeti.Topology.isZero_cechCohomology_one_pushforward`: degree one Čech cohomology vanishes for
  the direct image of a sheaf with vanishing degree one Čech cohomology.

## References

* O. Forster, *Lectures on Riemann Surfaces*, Graduate Texts in Mathematics 81, Springer, 1981,
  §12, Lemma 12.4, for the injectivity of refinement in degree one.
* W. Fulton and R. Pandharipande, *Notes on stable maps and quantum cohomology*, Proc. Sympos. Pure
  Math. 62 (1997), Part 2, 45–96, proof of Lemma 10, for the normalization sequence of a nodal
  curve.
-/

public section

noncomputable section

open CategoryTheory Limits Opposite TopologicalSpace TauCeti.CategoryTheory

open scoped AlgebraicGeometry

universe v w u

namespace TauCeti.Topology

variable {X Y : TopCat.{u}} {R : Type u} [Ring R]

namespace CechOne

/-- The one-cocycles of a direct image `f_* P` for a family `U` of opens of `Y` are the one-cocycles
of `P` for the preimages `f⁻¹(U i)`. The two sides concern the same cochains: the sections of
`f_* P` over `U i ⊓ U j` are by definition those of `P` over `f⁻¹(U i ⊓ U j)`, which is
definitionally `f⁻¹(U i) ⊓ f⁻¹(U j)`, and likewise for triple intersections and restrictions. -/
theorem mem_cocycles₁_pushforward_iff (P : (Opens X)ᵒᵖ ⥤ ModuleCat.{v} R) (f : X ⟶ Y)
    {ι : Type w} {U : ι → Opens Y} {c : ∀ i j, (f _* P).obj (op (U i ⊓ U j))} :
    c ∈ cocycles₁ (f _* P) U ↔ c ∈ cocycles₁ P fun i ↦ (Opens.map f).obj (U i) :=
  ⟨fun hc ↦ (mem_cocycles₁_iff _ _).2 fun i j k ↦ (mem_cocycles₁_iff _ _).1 hc i j k,
    fun hc ↦ (mem_cocycles₁_iff _ _).2 fun i j k ↦ (mem_cocycles₁_iff _ _).1 hc i j k⟩

/-- **Vanishing degree one Čech cohomology through cocycles.** If the degree one Čech cohomology of
a presheaf of modules `P` on `X` vanishes, then every cocycle `c` of an open cover `U` of `X` is the
coboundary of a zero-cochain after restriction along some point-neighbourhood refinement `φ`. -/
theorem exists_d₀₁_eq_cochainsMap₁_of_isZero_cechCohomology_one
    {P : (Opens X)ᵒᵖ ⥤ ModuleCat.{u} R}
    (h : IsZero ((cechCohomology X (ModuleCat.{u} R) 1).obj P)) {ι : Type u} (U : ι → Opens X)
    (hU : IsOpenCover U) {c : ∀ i j, P.obj (op (U i ⊓ U j))} (hc : c ∈ cocycles₁ P U) :
    ∃ (V : PointOpenCover X) (φ : V.toFormalCoproduct ⟶ FormalCoproduct.mk ι U)
      (b : ∀ x, P.obj (op (V.opens x))), d₀₁ P V.opens b = cochainsMap₁ φ c := by
  obtain ⟨V₀, ⟨φ₀⟩⟩ := PointOpenCover.exists_refinement U hU
  let a := toHomology P V₀.opens (cocyclesMap₁ φ₀ ⟨c, hc⟩)
  -- the class of `c` on `V₀` dies in the colimit, hence on some finer point-neighbourhood cover
  let D := (cechCohomologyDiagram (ModuleCat.{u} R) PointOpenCover.toFormalCoproduct
    (fun _ _ h ↦ h) 1).flip.obj P
  have ha : colimit.ι D V₀ a = 0 := by
    rw [← cechCohomologyι_app, h.eq_of_tgt ((cechCohomologyι _ _ 1 V₀).app P) 0]
    -- the zero morphism of modules vanishes on elements
    rfl
  obtain ⟨V, ψ, hψ⟩ := Concrete.colimit_rep_eq_zero R D V₀ a ha
  obtain ⟨χ⟩ := leOfHom ψ
  rw [cechCohomologyDiagram_flip_obj_map _ _ _ P ψ χ] at hψ
  have hχ : toHomology P V.opens (cocyclesMap₁ χ (cocyclesMap₁ φ₀ ⟨c, hc⟩)) = 0 := by
    rw [toHomology_cocyclesMap₁]
    -- `hψ` is this statement, with the value of the diagram at `V` not unfolded to the
    -- cohomology of the Čech complex of `V`
    exact hψ
  obtain ⟨b, hb⟩ := (toHomology_eq_zero_iff _ _ _).1 hχ
  refine ⟨V, χ ≫ φ₀, b, ?_⟩
  rw [hb, cocyclesMap₁_apply_coe, cocyclesMap₁_apply_coe, cochainsMap₁_comp,
    LinearMap.comp_apply]

/-- **Vanishing degree one Čech cohomology kills the cohomology of every cover.** If the degree one
Čech cohomology of a sheaf of modules `F` on `X` vanishes, then every cocycle of `F` for an open
cover of `X` is a coboundary. -/
theorem exists_d₀₁_eq_of_isZero_cechCohomology_one (F : TopCat.Sheaf (ModuleCat.{u} R) X)
    (h : IsZero ((cechCohomology X (ModuleCat.{u} R) 1).obj F.obj)) {ι : Type u}
    {U : ι → Opens X} (hU : IsOpenCover U) {c : ∀ i j, F.obj.obj (op (U i ⊓ U j))}
    (hc : c ∈ cocycles₁ F.obj U) :
    ∃ a, d₀₁ F.obj U a = c := by
  obtain ⟨V, φ, b, hb⟩ := exists_d₀₁_eq_cochainsMap₁_of_isZero_cechCohomology_one h U hU hc
  exact exists_d₀₁_eq_of_d₀₁_eq_cochainsMap₁ F V.isOpenCover φ hc hb

end CechOne

open CechOne

/-- **Vanishing degree one Čech cohomology from cocycles.** If every cocycle of a presheaf of
modules `P` on `X` for every point-neighbourhood cover is a coboundary, then the degree one Čech
cohomology of `P` vanishes. This is the converse of
`TauCeti.Topology.CechOne.exists_d₀₁_eq_of_isZero_cechCohomology_one`. -/
theorem isZero_cechCohomology_one_of_forall_exists_d₀₁_eq (P : (Opens X)ᵒᵖ ⥤ ModuleCat.{u} R)
    (h : ∀ U : PointOpenCover X, ∀ c ∈ cocycles₁ P U.opens, ∃ a, d₀₁ P U.opens a = c) :
    IsZero ((cechCohomology X (ModuleCat.{u} R) 1).obj P) := by
  -- the colimit vanishes once the degree one cohomology of each Čech complex does
  refine (IsZero.iff_id_eq_zero _).2 (cechCohomology_obj_hom_ext fun U ↦ ?_)
  have : Subsingleton (((cechComplexFunctor U.opens).obj P).homology 1) :=
    (subsingleton_homology_one_iff _ _).2 (h U)
  have hz : IsZero (((cechComplexFunctor U.opens).obj P).homology 1) :=
    ModuleCat.isZero_of_subsingleton _
  exact hz.eq_of_src _ _

/-- **Degree one Čech cohomology of a direct image.** If a sheaf of modules `F` on `X` has vanishing
degree one Čech cohomology, then so does its direct image `f_* F` along any continuous map
`f : X ⟶ Y`. -/
theorem isZero_cechCohomology_one_pushforward (F : TopCat.Sheaf (ModuleCat.{u} R) X) (f : X ⟶ Y)
    (h : IsZero ((cechCohomology X (ModuleCat.{u} R) 1).obj F.obj)) :
    IsZero ((cechCohomology Y (ModuleCat.{u} R) 1).obj (f _* F.obj)) := by
  refine isZero_cechCohomology_one_of_forall_exists_d₀₁_eq _ fun U c hc ↦ ?_
  -- a cocycle of `f_* F` for `U` is a cocycle of `F` for the cover of `X` by the preimages
  -- `f⁻¹(U y)`, hence a coboundary there, which is a coboundary of `f_* F` for `U`
  have hU : IsOpenCover fun y ↦ (Opens.map f).obj (U.opens y) := U.isOpenCover.comap f.hom
  obtain ⟨a, ha⟩ := exists_d₀₁_eq_of_isZero_cechCohomology_one F h hU
    ((mem_cocycles₁_pushforward_iff F.obj f).1 hc)
  -- the sections and restriction maps of `f_* F` are by definition those of `F` on preimages, so
  -- the coboundaries for `f_* F` and `U` are those for `F` and `f⁻¹(U y)`
  refine ⟨a, funext fun i ↦ funext fun j ↦ ?_⟩
  have ha' := congrFun (congrFun ha i) j
  rw [d₀₁_apply] at ha'
  rw [d₀₁_apply]
  exact ha'

end TauCeti.Topology
