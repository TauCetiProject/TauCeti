/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Category.Grp.Limits
public import Mathlib.Topology.ContinuousMap.Algebra
public import Mathlib.Topology.Sheaves.Sheaf
import Mathlib.Algebra.Category.Grp.FilteredColimits
import Mathlib.Topology.Sheaves.SheafCondition.UniqueGluing

/-!
# The sheaf of continuous maps to a topological abelian group

For a topological space `X` and a topological abelian group `A`, the groups `C(U, A)` form a sheaf
of abelian groups on `X`. Mathlib has the sheaf of types `TopCat.sheafToTop`, and the presheaf of
abelian groups on schemes `AlgebraicGeometry.continuousMapPresheafAb`, whose form is followed here.

## Main definitions

* `TopCat.continuousMapAddCommGrpSheaf`: the sheaf `U ↦ C(U, A)` of abelian groups on `X`.
-/

public section

open CategoryTheory TopologicalSpace Opposite

universe u v

namespace TopCat

variable (X : TopCat.{u}) (A : Type v) [TopologicalSpace A] [AddCommGroup A]
  [IsTopologicalAddGroup A]

/-- The presheaf of abelian groups `U ↦ C(U, A)`; its restriction maps are the restrictions of
continuous maps. -/
@[expose] def continuousMapAddCommGrpPresheaf : X.Presheaf AddCommGrpCat.{max u v} where
  obj U := AddCommGrpCat.of C(U.unop, A)
  map i := AddCommGrpCat.ofHom (ContinuousMap.compAddMonoidHom' (.inclusion i.unop.le))

/-- Continuous maps to `A` glue: the presheaf `U ↦ C(U, A)` is a sheaf. -/
theorem isSheaf_continuousMapAddCommGrpPresheaf :
    (continuousMapAddCommGrpPresheaf X A).IsSheaf := by
  refine (Presheaf.isSheaf_iff_isSheafUniqueGluing _).mpr fun ι U sf hsf ↦ ?_
  -- The sections over `U i` are `C(U i, A)` up to unfolding `AddCommGrpCat.of`; restate `sf` so
  -- that its members coerce to functions.
  change ∀ i, C(U i, A) at sf
  let φ (i : ι) : C(((↑) ⁻¹' (U i : Set X) : Set ↥(iSup U)), A) :=
    (sf i).comp ⟨fun x ↦ ⟨x.val.val, x.property⟩, by fun_prop⟩
  have hφ (i j : ι) (x : ↥(iSup U)) (hi : x ∈ ((↑) ⁻¹' (U i : Set X) : Set ↥(iSup U)))
      (hj : x ∈ ((↑) ⁻¹' (U j : Set X) : Set ↥(iSup U))) : φ i ⟨x, hi⟩ = φ j ⟨x, hj⟩ :=
    DFunLike.congr_fun (F := C(↥(U i ⊓ U j), A)) (hsf i j) ⟨x, hi, hj⟩
  have hcov (x : ↥(iSup U)) : ∃ i, ((↑) ⁻¹' (U i : Set X) : Set ↥(iSup U)) ∈ nhds x := by
    obtain ⟨i, hi⟩ := Opens.mem_iSup.mp x.property
    exact ⟨i, ((U i).isOpen.preimage continuous_subtypeVal).mem_nhds hi⟩
  refine ⟨ContinuousMap.liftCover _ φ hφ hcov, fun i ↦ ?_, fun t ht ↦ ?_⟩
  · exact ContinuousMap.ext fun x ↦
      ContinuousMap.liftCover_coe (φ := φ) (hφ := hφ) (hS := hcov) (i := i)
        ⟨⟨x, (Opens.leISup U i).le x.property⟩, x.property⟩
  · refine ContinuousMap.ext fun x ↦ ?_
    obtain ⟨i, hi⟩ := Opens.mem_iSup.mp x.property
    exact (DFunLike.congr_fun (F := C(U i, A)) (ht i) ⟨x, hi⟩).trans
      (ContinuousMap.liftCover_coe (φ := φ) (hφ := hφ) (hS := hcov) (i := i) ⟨x, hi⟩).symm

/-- The sheaf of abelian groups `U ↦ C(U, A)` of continuous maps to a topological abelian group
`A`. -/
@[expose] def continuousMapAddCommGrpSheaf : X.Sheaf AddCommGrpCat.{max u v} :=
  ⟨continuousMapAddCommGrpPresheaf X A, isSheaf_continuousMapAddCommGrpPresheaf X A⟩

@[simp]
theorem continuousMapAddCommGrpSheaf_obj :
    (continuousMapAddCommGrpSheaf X A).obj = continuousMapAddCommGrpPresheaf X A :=
  (rfl)

@[simp]
theorem continuousMapAddCommGrpPresheaf_obj (U : (Opens X)ᵒᵖ) :
    (continuousMapAddCommGrpPresheaf X A).obj U = AddCommGrpCat.of C(U.unop, A) :=
  (rfl)

variable {X A}

@[simp]
theorem continuousMapAddCommGrpPresheaf_map_apply {U V : (Opens X)ᵒᵖ} (i : U ⟶ V)
    (f : C(U.unop, A)) :
    (continuousMapAddCommGrpPresheaf X A).map i f = f.comp (.inclusion i.unop.le) :=
  (rfl)

end TopCat
