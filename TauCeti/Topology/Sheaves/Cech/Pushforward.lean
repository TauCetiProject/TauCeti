/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Topology.Sheaves.SheafCondition.UniqueGluing
public import TauCeti.Topology.Sheaves.Cech.Cocycle
public import TauCeti.Topology.Sheaves.Cech.Colimit
import Mathlib.CategoryTheory.Limits.ConcreteCategory.WithAlgebraicStructures
import Mathlib.Tactic.LinearCombination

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

* `TauCeti.Topology.CechOne.exists_d₀₁_eq_of_d₀₁_eq_cochainsMap₁`: refinement is injective on the
  degree one Čech cohomology of a sheaf, in terms of cocycles.
* `TauCeti.Topology.CechOne.exists_d₀₁_eq_of_isZero_cechCohomology_one`: if the degree one Čech
  cohomology of a sheaf vanishes, every cocycle of every open cover is a coboundary.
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

universe w u

namespace TauCeti.Topology

variable {X Y : TopCat.{u}} {R : Type u} [Ring R]

namespace CechOne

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

/-- **Refinement is injective in degree one.** Let `F` be a sheaf of modules on `X`, `c` a cocycle
of `F` for a family of opens `U`, and `φ` a refinement of `U` by an open cover `V` of `X`. If the
restriction of `c` along `φ` is a coboundary, then `c` is already a coboundary for `U`. -/
theorem exists_d₀₁_eq_of_d₀₁_eq_cochainsMap₁ (F : TopCat.Sheaf (ModuleCat.{u} R) X)
    {ι κ : Type w} {U : ι → Opens X} {V : κ → Opens X} (hV : IsOpenCover V)
    (φ : FormalCoproduct.mk κ V ⟶ FormalCoproduct.mk ι U) {c : ∀ i j, F.obj.obj (op (U i ⊓ U j))}
    (hc : c ∈ cocycles₁ F.obj U) {b : ∀ k, F.obj.obj (op (V k))}
    (hb : d₀₁ F.obj V b = cochainsMap₁ φ c) :
    ∃ a, d₀₁ F.obj U a = c := by
  have hle (i : ι) (k : κ) : V k ⊓ U i ≤ U (φ.f k) ⊓ U i := inf_le_inf_right _ (leOfHom (φ.φ k))
  -- over `U i`, the sections `b k + c (φ.f k) i` on the pieces `V k ⊓ U i` glue
  let s (i : ι) (k : κ) : F.obj.obj (op (V k ⊓ U i)) :=
    F.obj.map (homOfLE inf_le_left).op (b k) + F.obj.map (homOfLE (hle i k)).op (c (φ.f k) i)
  have hcover (W : Opens X) : W ≤ ⨆ k, V k ⊓ W := fun z hz ↦ by
    obtain ⟨k, hk⟩ := Opens.mem_iSup.mp (hV.symm ▸ Set.mem_univ z : z ∈ ⨆ k, V k)
    exact Opens.mem_iSup.mpr ⟨k, hk, hz⟩
  have hcompat (i : ι) : TopCat.Presheaf.IsCompatible F.obj (fun k ↦ V k ⊓ U i) (s i) := by
    intro k l
    have e₁ := congrArg (F.obj.map (homOfLE (inf_le_inf inf_le_left inf_le_left :
      (V k ⊓ U i) ⊓ (V l ⊓ U i) ≤ V k ⊓ V l)).op) (congrFun (congrFun hb k) l)
    have e₂ := map_sub_map_add_map_eq_zero hc (i := φ.f k) (j := φ.f l) (k := i)
      (W := (V k ⊓ U i) ⊓ (V l ⊓ U i)) (le_inf (le_inf (inf_le_left.trans ((hle i k).trans
        inf_le_left)) (inf_le_right.trans ((hle i l).trans inf_le_left)))
        (inf_le_left.trans inf_le_right))
    simp only [s, Opens.infLELeft, Opens.infLERight, d₀₁_apply, cochainsMap₁_apply, map_add,
      map_sub, ← ConcreteCategory.comp_apply, ← Functor.map_comp, ← op_comp, homOfLE_comp]
      at e₁ e₂ ⊢
    linear_combination (norm := abel) -e₁ - e₂
  choose a ha using fun i ↦ (F.existsUnique_gluing' (fun k ↦ V k ⊓ U i) (U i)
    (fun _ ↦ homOfLE inf_le_right) (hcover (U i)) (s i) (hcompat i)).exists
  refine ⟨a, funext fun i ↦ funext fun j ↦ ?_⟩
  -- compare `a j - a i` with `c i j` on the pieces `V k ⊓ (U i ⊓ U j)`
  refine F.eq_of_locally_eq' (fun k ↦ V k ⊓ (U i ⊓ U j)) _ (fun _ ↦ homOfLE inf_le_right)
    (hcover _) _ _ fun k ↦ ?_
  have e₁ := congrArg (F.obj.map (homOfLE (inf_le_inf_left _ inf_le_left :
    V k ⊓ (U i ⊓ U j) ≤ V k ⊓ U i)).op) (ha i k)
  have e₂ := congrArg (F.obj.map (homOfLE (inf_le_inf_left _ inf_le_right :
    V k ⊓ (U i ⊓ U j) ≤ V k ⊓ U j)).op) (ha j k)
  have e₃ := map_sub_map_add_map_eq_zero hc (i := φ.f k) (j := i) (k := j)
    (W := V k ⊓ (U i ⊓ U j)) (le_inf (le_inf (inf_le_left.trans (leOfHom (φ.φ k)))
      (inf_le_right.trans inf_le_left)) (inf_le_right.trans inf_le_right))
  simp only [s, d₀₁_apply, map_add, map_sub, ← ConcreteCategory.comp_apply, ← Functor.map_comp,
    ← op_comp, homOfLE_comp] at e₁ e₂ ⊢
  rw [e₁, e₂]
  linear_combination (norm := abel) -e₃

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

/-- **Degree one Čech cohomology of a direct image.** If a sheaf of modules `F` on `X` has vanishing
degree one Čech cohomology, then so does its direct image `f_* F` along any continuous map
`f : X ⟶ Y`. -/
theorem isZero_cechCohomology_one_pushforward (F : TopCat.Sheaf (ModuleCat.{u} R) X) (f : X ⟶ Y)
    (h : IsZero ((cechCohomology X (ModuleCat.{u} R) 1).obj F.obj)) :
    IsZero ((cechCohomology Y (ModuleCat.{u} R) 1).obj (f _* F.obj)) := by
  refine (IsZero.iff_id_eq_zero _).2 (cechCohomology_obj_hom_ext fun U ↦ ?_)
  -- a cocycle of `f_* F` for `U` is a cocycle of `F` for the cover of `X` by the preimages
  -- `f⁻¹(U y)`, hence a coboundary there, which is a coboundary of `f_* F` for `U`
  have hU : IsOpenCover fun y ↦ (Opens.map f).obj (U.opens y) :=
    top_unique fun x _ ↦ Opens.mem_iSup.mpr ⟨f x, U.mem_opens (f x)⟩
  -- the sections and restriction maps of `f_* F` are by definition those of `F` on preimages, so
  -- the cocycle identities and coboundaries for `f_* F` and `U` are those for `F` and `f⁻¹(U y)`
  have : Subsingleton (((cechComplexFunctor U.opens).obj (f _* F.obj)).homology 1) := by
    refine (subsingleton_homology_one_iff _ _).2 fun c hc ↦ ?_
    obtain ⟨a, ha⟩ := exists_d₀₁_eq_of_isZero_cechCohomology_one F h hU (c := c)
      ((mem_cocycles₁_iff _ _).2 fun i j k ↦ (mem_cocycles₁_iff _ _).1 hc i j k)
    refine ⟨a, funext fun i ↦ funext fun j ↦ ?_⟩
    have ha' := congrFun (congrFun ha i) j
    rw [d₀₁_apply] at ha'
    rw [d₀₁_apply]
    exact ha'
  have hz : IsZero (((cechComplexFunctor U.opens).obj (f _* F.obj)).homology 1) :=
    ModuleCat.isZero_of_subsingleton _
  exact hz.eq_of_src _ _

end TauCeti.Topology
