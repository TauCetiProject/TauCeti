/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Category.Grp.Basic
public import Mathlib.CategoryTheory.Functor.ReflectsIso.Basic
public import Mathlib.CategoryTheory.Limits.Preserves.Basic
public import Mathlib.CategoryTheory.Limits.Shapes.ZeroMorphisms
public import Mathlib.Topology.Sheaves.Sheaf
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.Category.Grp.Limits
import Mathlib.CategoryTheory.Limits.Shapes.ConcreteCategory
import Mathlib.Topology.Sheaves.SheafCondition.UniqueGluing
import TauCeti.Topology.Sheaves.Presheaf

/-!
# Gluing sections of sheaves

This file provides general gluing lemmas for sections of sheaves:

1. Two-open gluing along a commutative square of sheaf morphisms valued in a concrete category with
   zero morphisms (`TopCat.Sheaf.app_apply_eq_of_le_sup`): if `π₁ ≫ ζ = φ ≫ π₂`, `W ≤ U ⊔ V`,
   both `φ` and `ζ` vanish on `V`, and a section `g` over `W` lifts `z|_U` along `π₁` after
   restriction to `U`, then `π₂(φ(g)) = ζ(z)` over `W`.
2. Locally finite sums of sections of an abelian sheaf (`TopCat.Sheaf.exists_gluing_finset_sum`):
   given a family of sections `a i` of an abelian sheaf `G` over an open subset `U` such that each
   `a i` vanishes on all opens inside an open `V i`, and an open cover `N k ≤ U` of `U` on each
   member of which only finitely many `i ∈ S k` fail to satisfy `N k ≤ V i`, the finite sums
   `∑ i ∈ S k, a i|_{N k}` are compatible on overlaps and glue to a section of `G` over `U`.

3. Gluing lifts along a morphism of sheaves (`TopCat.Sheaf.exists_lift_sup`): lifts of a section
   over two opens that agree on their intersection glue to a lift over their union.

## Main results

* `TopCat.Sheaf.app_apply_eq_of_le_sup`: two-open gluing of an intertwining equality `π₂(φ(g)) =
  ζ(z)` when `φ` and `ζ` vanish on the second open.
* `TopCat.Sheaf.exists_gluing_finset_sum`: gluing of locally finite sums of sections of an abelian
  sheaf over an open subset `U`.
* `TopCat.Sheaf.exists_lift_sup`: gluing lifts along a morphism of sheaves over two opens.
-/

public noncomputable section

open CategoryTheory CategoryTheory.Limits Opposite TopologicalSpace

universe u

namespace TopCat.Sheaf

/-- If `π₁ ≫ ζ = φ ≫ π₂` is a commutative square of sheaf morphisms valued in a concrete category
with zero morphisms, `U` and `V` are open subsets of `W` covering `W` (`W ≤ U ⊔ V`), both `φ` and
`ζ` vanish on `V`, and a section `g` of `G₁` over `W` lifts `z|_U` along `π₁` after restriction to
`U`, then `π₂(φ(g)) = ζ(z)` over `W`. -/
theorem app_apply_eq_of_le_sup {C : Type*} [Category* C] {FC : C → C → Type*} {CC : C → Type*}
    [∀ X Y, FunLike (FC X Y) (CC X) (CC Y)] [ConcreteCategory C FC]
    [HasZeroMorphisms C] [HasLimitsOfSize.{u, u} C]
    [(CategoryTheory.forget C).ReflectsIsomorphisms]
    [PreservesLimitsOfSize.{u, u} (CategoryTheory.forget C)]
    {X : TopCat.{u}} {G₁ G₂ Z₁ Z₂ : X.Sheaf C}
    (π₁ : G₁ ⟶ Z₁) (π₂ : G₂ ⟶ Z₂) (φ : G₁ ⟶ G₂) (ζ : Z₁ ⟶ Z₂)
    (hcomm : π₁ ≫ ζ = φ ≫ π₂)
    {U V W : Opens X} (hUW : U ≤ W) (hVW : V ≤ W) (hcover : W ≤ U ⊔ V)
    (hφ : φ.hom.app (op V) = 0) (hζ : ζ.hom.app (op V) = 0)
    (g : ToType (G₁.obj.obj (op W))) (z : ToType (Z₁.obj.obj (op W)))
    (hg : π₁.hom.app (op U) (G₁.obj.map (homOfLE hUW).op g) = Z₁.obj.map (homOfLE hUW).op z) :
    π₂.hom.app (op W) (φ.hom.app (op W) g) = ζ.hom.app (op W) z := by
  have hcommU (x : ToType (G₁.obj.obj (op U))) :
      π₂.hom.app (op U) (φ.hom.app (op U) x) = ζ.hom.app (op U) (π₁.hom.app (op U) x) := by
    have hU : φ.hom.app (op U) ≫ π₂.hom.app (op U) = π₁.hom.app (op U) ≫ ζ.hom.app (op U) := by
      rw [← TopCat.Sheaf.comp_app, ← TopCat.Sheaf.comp_app, hcomm]
    simpa only [ConcreteCategory.comp_apply] using ConcreteCategory.congr_hom hU x
  have hzeroV (x : ToType (G₁.obj.obj (op V))) (y : ToType (Z₁.obj.obj (op V))) :
      π₂.hom.app (op V) (φ.hom.app (op V) x) = ζ.hom.app (op V) y := by
    have : HasLimitsOfSize.{0, 0} C := hasLimitsOfSizeShrink.{0, 0, u, u} C
    have : PreservesLimitsOfSize.{0, 0} (CategoryTheory.forget C) :=
      preservesSmallestLimits_of_preservesLimits (CategoryTheory.forget C)
    have hL : φ.hom.app (op V) ≫ π₂.hom.app (op V) =
        (0 : G₁.obj.obj (op V) ⟶ ⊤_ C) ≫ (0 : ⊤_ C ⟶ Z₂.obj.obj (op V)) := by
      rw [hφ, zero_comp, zero_comp]
    have hR : ζ.hom.app (op V) =
        (0 : Z₁.obj.obj (op V) ⟶ ⊤_ C) ≫ (0 : ⊤_ C ⟶ Z₂.obj.obj (op V)) := by
      rw [hζ, zero_comp]
    have hLx := ConcreteCategory.congr_hom hL x
    have hRy := ConcreteCategory.congr_hom hR y
    simp only [ConcreteCategory.comp_apply] at hLx hRy
    rw [hLx, hRy]
    exact congrArg _ (Subsingleton.elim _ _)
  refine Z₂.eq_of_locally_eq₂ (homOfLE hUW) (homOfLE hVW) hcover _ _ ?_ ?_
  · simp only [← NatTrans.naturality_apply, hcommU, hg]
  · simp only [← NatTrans.naturality_apply]
    exact hzeroV _ _

/-- Gluing a locally finite sum of sections of an abelian sheaf `G` over `U`: if each `a i`
vanishes on opens inside `V i`, and `N` covers `U` with `N k ≤ V i` for all `i ∉ S k`, then the
finite sums `∑ i ∈ S k, a i|_{N k}` glue to a section `b` over `U`. -/
theorem exists_gluing_finset_sum {X : TopCat.{u}} (G : X.Sheaf AddCommGrpCat.{u}) {U : Opens X}
    {ι κ : Type*} (V : ι → Opens X) (a : ι → G.obj.obj (op U))
    (ha : ∀ i ⦃W : Opens X⦄ (hWU : W ≤ U), W ≤ V i → G.obj.map (homOfLE hWU).op (a i) = 0)
    (N : κ → Opens X) (hNU : ∀ k, N k ≤ U) (hN : U ≤ ⨆ k, N k) (S : κ → Finset ι)
    (hSV : ∀ k i, i ∉ S k → N k ≤ V i) :
    ∃ b : G.obj.obj (op U), ∀ k,
      G.obj.map (homOfLE (hNU k)).op b =
        ∑ i ∈ S k, G.obj.map (homOfLE (hNU k)).op (a i) := by
  classical
  let sf : ∀ k : κ, G.obj.obj (op (N k)) :=
    fun k ↦ ∑ i ∈ S k, G.obj.map (homOfLE (hNU k)).op (a i)
  have hcompat : TopCat.Presheaf.IsCompatible G.obj N sf := by
    intro k₁ k₂
    let W := N k₁ ⊓ N k₂
    have hWU : W ≤ U := inf_le_left.trans (hNU k₁)
    have hrestrict (k : κ) (hWN : W ≤ N k) (hs : S k ⊆ S k₁ ∪ S k₂) :
        G.obj.map (homOfLE hWN).op (sf k) =
          ∑ i ∈ S k₁ ∪ S k₂, G.obj.map (homOfLE hWU).op (a i) := by
      simp only [sf, map_sum]
      have hterm (i : ι) :
          G.obj.map (homOfLE hWN).op (G.obj.map (homOfLE (hNU k)).op (a i)) =
            G.obj.map (homOfLE hWU).op (a i) := by
        rw [← Functor.map_comp_apply]
        exact congrArg (fun f : W ⟶ U ↦ G.obj.map f.op (a i)) (Subsingleton.elim _ _)
      simp_rw [hterm]
      exact Finset.sum_subset hs fun i _ hi ↦ ha i hWU (hWN.trans (hSV k i hi))
    exact (hrestrict k₁ inf_le_left Finset.subset_union_left).trans
      (hrestrict k₂ inf_le_right Finset.subset_union_right).symm
  obtain ⟨b, hb, -⟩ := G.existsUnique_gluing' N U (fun k ↦ homOfLE (hNU k)) hN sf hcompat
  exact ⟨b, hb⟩


/-- **Gluing lifts.** Let `g : E ⟶ Q` be a morphism of sheaves valued in a concrete category whose
forgetful functor preserves pullbacks, and let `q` be a section of `Q` over `M`. Lifts `a` and `b`
of `q` to `E` over opens `U` and `V` of `M` that agree on `U ⊓ V` glue to a lift of `q` over
`U ⊔ V` restricting to `a` and `b`. -/
theorem exists_lift_sup {C : Type*} [Category* C] {FC : C → C → Type*} {CC : C → Type*}
    [∀ X Y, FunLike (FC X Y) (CC X) (CC Y)] [ConcreteCategory C FC]
    [PreservesLimitsOfShape WalkingCospan (CategoryTheory.forget C)] {X : TopCat.{u}}
    {E Q : X.Sheaf C} (g : E ⟶ Q) {M U V : Opens X} (q : ToType (Q.obj.obj (op M)))
    (hU : U ≤ M) (hV : V ≤ M) (a : ToType (E.obj.obj (op U))) (b : ToType (E.obj.obj (op V)))
    (ha : g.hom.app _ a = Q.obj.map (homOfLE hU).op q)
    (hb : g.hom.app _ b = Q.obj.map (homOfLE hV).op q)
    (hab : E.obj.map (homOfLE inf_le_left).op a = E.obj.map (homOfLE inf_le_right).op b) :
    ∃ e : ToType (E.obj.obj (op (U ⊔ V))),
      g.hom.app _ e = Q.obj.map (homOfLE (sup_le hU hV)).op q ∧
        E.obj.map (homOfLE le_sup_left).op e = a ∧ E.obj.map (homOfLE le_sup_right).op e = b := by
  obtain ⟨e, ⟨hea, heb⟩, -⟩ :=
    TopCat.Presheaf.IsSheaf.existsUnique_gluing_sup (F := E.obj) E.property a b hab
  -- `g e` and the restriction of `q` both glue the restrictions of `q` to `U` and `V`
  have hres {W W' : Opens X} (i : W ⟶ W') (j : W' ⟶ M) (k : W ⟶ M) :
      Q.obj.map i.op (Q.obj.map j.op q) = Q.obj.map k.op q := by
    rw [← ConcreteCategory.comp_apply, ← Functor.map_comp]
    rfl
  refine ⟨e, (TopCat.Presheaf.IsSheaf.existsUnique_gluing_sup (F := Q.obj) Q.property
    (Q.obj.map (homOfLE hU).op q) (Q.obj.map (homOfLE hV).op q)
    ((hres _ _ (homOfLE (inf_le_left.trans hU))).trans (hres _ _ _).symm)).unique ⟨?_, ?_⟩
      ⟨hres _ _ _, hres _ _ _⟩, hea, heb⟩
  · exact (NatTrans.naturality_apply g.hom _ e).symm.trans ((congrArg _ hea).trans ha)
  · exact (NatTrans.naturality_apply g.hom _ e).symm.trans ((congrArg _ heb).trans hb)

end TopCat.Sheaf
