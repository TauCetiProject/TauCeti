/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.CategoryTheory.Limits.Types.Filtered
public import TauCeti.Topology.Spectral.StoneDuality
import Mathlib.Data.SetLike.Fintype
import TauCeti.Order.Sublattice
import TauCeti.Topology.Spectral.Limits.Descent
import TauCeti.Topology.Spectral.Limits.Detection
import TauCeti.Topology.Category.SpectralSpaceCat.Limits

/-!
# Maps from a cofiltered limit of spectral spaces to a finite spectral space

A spectral map from a cofiltered limit to a finite spectral space factors through a stage.
The pullbacks of all compact opens of the target descend to a common stage. The bounded
sublattice they generate there is finite, so all relations between them hold after one
further transition. This works even when the projections are not surjective.

## Main results

* `TauCeti.SpectralSpaceCat.exists_comp_eq_of_isLimit`: a map from a cofiltered limit to a
  finite spectral space factors through a projection.
* `TauCeti.SpectralSpaceCat.isColimitMapCoconeOpYonedaObj`: maps from the stages of a
  cofiltered diagram to a finite spectral space have colimit the maps from its limit.

## References

* P. Scholze, *Étale cohomology of diamonds*, §2, Theorem 2.2.
* The colimit argument follows `ProfiniteGrp.isColimitMapCoconeOpYonedaObj`.
-/

public section

universe v u

open CategoryTheory Limits Opposite TopologicalSpace

namespace TauCeti.SpectralSpaceCat

variable {J : Type v} [SmallCategory J] {F : J ⥤ SpectralSpaceCat.{max v u}}
  {c : Cone F}

/-- Pullback of a compact open along a cone factors through each transition. -/
private theorem compactOpensComap_π_compactOpensComap_map {i j : J} (a : i ⟶ j)
    (U : CompactOpens (F.obj j)) :
    (c.π.app i).hom.compactOpensComap ((F.map a).hom.compactOpensComap U) =
      (c.π.app j).hom.compactOpensComap U := by
  rw [← BoundedLatticeHom.comp_apply, ← SpectralMap.compactOpensComap_comp,
    ← hom_comp, c.w]

variable [IsCofiltered J]

/-- Lift a finite family of compact opens to one stage. -/
private theorem exists_compactOpensComap_π_eq_of_isLimit (hc : IsLimit c) {ι : Type*} [Finite ι]
    (A : ι → CompactOpens c.pt) :
    ∃ (i : J) (b : ι → CompactOpens (F.obj i)), ∀ k,
      (c.π.app i).hom.compactOpensComap (b k) = A k := by
  classical
  have h (k : ι) : ∃ (j : J) (U : CompactOpens (F.obj j)),
      (c.π.app j).hom.compactOpensComap U = A k := by
    obtain ⟨j, V, ho, hk, he⟩ := TopCat.exists_isOpen_isCompact_preimage_of_isLimit
      _ (isSpectralMap_comp_toTopCat_map F) _
      (isLimitOfPreserves toTopCat hc) (A k).isOpen (A k).isCompact
    let U : CompactOpens (F.obj j) := ⟨⟨V, hk⟩, ho⟩
    -- The projection in the underlying cone acts by the same function (coe_toTopCat_map).
    exact ⟨j, U, CompactOpens.ext ((SpectralMap.coe_compactOpensComap _ _).trans he.symm)⟩
  choose j U hj using h
  obtain ⟨i, hi⟩ := IsCofiltered.inf_objs_exists (Set.finite_range j).toFinset
  let a (k : ι) : i ⟶ j k :=
    (hi ((Set.finite_range j).mem_toFinset.mpr (Set.mem_range_self k))).some
  exact ⟨i, fun k ↦ (F.map (a k)).hom.compactOpensComap (U k),
    fun k ↦ (compactOpensComap_π_compactOpensComap_map (c := c) (a k) (U k)).trans (hj k)⟩

/-- Detect all equalities on a finite set of compact opens after one transition. -/
private theorem exists_compactOpensComap_map_eq_of_isLimit (hc : IsLimit c) {i : J}
    {S : Set (CompactOpens (F.obj i))} (hS : S.Finite) :
    ∃ (j : J) (a : j ⟶ i), ∀ U ∈ S, ∀ V ∈ S,
      (c.π.app i).hom.compactOpensComap U = (c.π.app i).hom.compactOpensComap V →
      (F.map a).hom.compactOpensComap U = (F.map a).hom.compactOpensComap V := by
  classical
  let p := (c.π.app i).hom.compactOpensComap
  let K := ((hS.prod hS).sep fun z ↦ p z.1 = p z.2).toFinset
  obtain ⟨j, a, ha⟩ := TopCat.exists_preimage_subset_of_isConstructible_finset
    _ (isSpectralMap_comp_toTopCat_map F) _
      (isLimitOfPreserves toTopCat hc) K (i := i)
    (fun z ↦ (z.1 : Set (F.obj i))) (fun z ↦ (z.2 : Set (F.obj i)))
    (fun z _ ↦ z.1.isCompact.isConstructible z.1.isOpen)
    (fun z _ ↦ z.2.isCompact.isConstructible z.2.isOpen) (by
      intro z hz
      have e : p z.1 = p z.2 := (Set.Finite.mem_toFinset _ |>.mp hz).2
      have he := congrArg (fun U : CompactOpens c.pt ↦ (U : Set c.pt)) e
      simp only [p, SpectralMap.coe_compactOpensComap] at he
      -- The underlying cone uses the same projection, by coe_toTopCat_map.
      exact he.subset)
  refine ⟨j, a, fun U hU V hV e ↦ CompactOpens.ext ?_⟩
  rw [SpectralMap.coe_compactOpensComap, SpectralMap.coe_compactOpensComap]
  -- The transition maps in ha act by the original functions, by coe_toTopCat_map.
  exact Set.Subset.antisymm
    (ha (U, V) (Set.Finite.mem_toFinset _ |>.mpr ⟨⟨hU, hV⟩, e⟩))
    (ha (V, U) (Set.Finite.mem_toFinset _ |>.mpr ⟨⟨hV, hU⟩, e.symm⟩))

variable {Y : SpectralSpaceCat.{max v u}} [Finite Y]

/-- A spectral map from a cofiltered limit of spectral spaces to a finite spectral space
factors through a stage. -/
theorem exists_comp_eq_of_isLimit (hc : IsLimit c) (f : c.pt ⟶ Y) :
    ∃ (j : J) (g : F.obj j ⟶ Y), c.π.app j ≫ g = f := by
  let A := f.hom.compactOpensComap
  obtain ⟨i, b, hb⟩ := exists_compactOpensComap_π_eq_of_isLimit hc A
  let S := Sublattice.boundedClosure (Set.range b)
  have mem (U) : b U ∈ S := Sublattice.subset_boundedClosure (Set.mem_range_self U)
  obtain ⟨j, a, ha⟩ := exists_compactOpensComap_map_eq_of_isLimit hc (i := i)
    (Sublattice.finite_boundedClosure (Set.finite_range b))
  let q := (F.map a).hom.compactOpensComap
  -- The four relations use the same finite sublattice and the same transition.
  let B : BoundedLatticeHom (CompactOpens Y) (CompactOpens (F.obj j)) :=
    { toFun := fun U ↦ q (b U)
      map_sup' := fun U V ↦ by
        rw [← map_sup]
        exact ha _ (mem _) _ (S.sup_mem (mem U) (mem V)) (by simp only [hb, map_sup])
      map_inf' := fun U V ↦ by
        rw [← map_inf]
        exact ha _ (mem _) _ (S.inf_mem (mem U) (mem V)) (by simp only [hb, map_inf])
      map_top' := by
        conv_rhs => rw [← map_top q]
        exact ha _ (mem _) _ (Sublattice.top_mem_boundedClosure _) (by simp only [hb, map_top])
      map_bot' := by
        conv_rhs => rw [← map_bot q]
        exact ha _ (mem _) _ (Sublattice.bot_mem_boundedClosure _) (by simp only [hb, map_bot]) }
  refine ⟨j, ofHom (SpectralMap.ofCompactOpensHom B), hom_ext ?_⟩
  apply SpectralMap.compactOpensComap_injective
  rw [hom_comp, hom_ofHom, SpectralMap.compactOpensComap_comp,
    SpectralMap.compactOpensComap_ofCompactOpensHom]
  exact BoundedLatticeHom.ext fun U ↦
    (compactOpensComap_π_compactOpensComap_map (c := c) a (b U)).trans (hb U)

/-- Two spectral maps from a stage to a finite spectral space that agree on the cofiltered
limit agree after some transition. -/
theorem exists_comp_eq_of_comp_eq_of_isLimit (hc : IsLimit c) {i : J} (g g' : F.obj i ⟶ Y)
    (e : c.π.app i ≫ g = c.π.app i ≫ g') :
    ∃ (j : J) (a : j ⟶ i), F.map a ≫ g = F.map a ≫ g' := by
  obtain ⟨j, a, ha⟩ := exists_compactOpensComap_map_eq_of_isLimit hc (i := i)
    ((Set.finite_range g.hom.compactOpensComap).union (Set.finite_range g'.hom.compactOpensComap))
  refine ⟨j, a, hom_ext (SpectralMap.compactOpensComap_injective ?_)⟩
  have h := congrArg (fun m : c.pt ⟶ Y ↦ m.hom.compactOpensComap) e
  simp only [hom_comp, SpectralMap.compactOpensComap_comp] at h ⊢
  exact BoundedLatticeHom.ext fun U ↦ ha _ (Or.inl (Set.mem_range_self U))
    _ (Or.inr (Set.mem_range_self U)) (DFunLike.congr_fun h U)

/-- **The Hom colimit for a finite spectral target.** Maps from the stages of a cofiltered
diagram of spectral spaces to a finite spectral space have colimit the maps from its limit. -/
noncomputable def isColimitMapCoconeOpYonedaObj (hc : IsLimit c)
    (Y : SpectralSpaceCat.{max v u}) [Finite Y] :
    IsColimit ((yoneda.obj Y).mapCocone c.op) :=
  Types.FilteredColimit.isColimitOf' _ _
    (fun f ↦ by
      obtain ⟨i, g, hg⟩ := exists_comp_eq_of_isLimit hc (Y := Y) f
      exact ⟨op i, g, hg.symm⟩)
    (fun i g g' h ↦ by
      obtain ⟨j, a, ha⟩ := exists_comp_eq_of_comp_eq_of_isLimit hc (i := i.unop) (Y := Y) g g' h
      exact ⟨op j, a.op, ha⟩)

end TauCeti.SpectralSpaceCat
