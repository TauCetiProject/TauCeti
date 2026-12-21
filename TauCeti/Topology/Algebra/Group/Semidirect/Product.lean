/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.GroupTheory.SemidirectProduct
public import Mathlib.Topology.Algebra.ContinuousMonoidHom
public import Mathlib.Topology.ContinuousOn

/-!
# Topology of semidirect products

Equip a semidirect product with the product topology on its two coordinates. When both
factors are topological groups, the semidirect product is a topological group if the action
is jointly continuous. The projection onto the acting group
is continuous and open, and its kernel is the embedded normal factor. The product topology is
available with `open scoped SemidirectProduct`, allowing other choices of topology on the
same underlying group (for example, on permutation wreath products).
-/

public section

open Topology

namespace SemidirectProduct

variable {N G : Type*} [Group N] [Group G] {φ : G →* MulAut N}
  [TopologicalSpace N] [TopologicalSpace G]

/-- The product topology on a semidirect product, available in the `SemidirectProduct` scope. -/
scoped instance instTopologicalSpace : TopologicalSpace (N ⋊[φ] G) :=
  .induced equivProd inferInstance

/-- The product coordinates of a semidirect product give a homeomorphism. -/
def homeomorphProd : (N ⋊[φ] G) ≃ₜ N × G :=
  equivProd.toHomeomorphOfIsInducing ⟨rfl⟩

/-- The coordinate homeomorphism sends an element to its pair of coordinates. -/
@[simp]
theorem homeomorphProd_apply (x : N ⋊[φ] G) : homeomorphProd x = (x.left, x.right) := by
  rw [homeomorphProd]
  rfl

/-- The inverse coordinate homeomorphism constructs a semidirect product element. -/
@[simp]
theorem homeomorphProd_symm_apply (x : N × G) :
    (homeomorphProd (φ := φ)).symm x = ⟨x.1, x.2⟩ := by
  rw [homeomorphProd]
  rfl

/-- For the trivial action, the coordinate homeomorphism is a multiplicative equivalence. -/
def continuousMulEquivProd : (N ⋊[(1 : G →* MulAut N)] G) ≃ₜ* N × G where
  toMulEquiv := mulEquivProd
  continuous_toFun := (homeomorphProd (φ := (1 : G →* MulAut N))).continuous_toFun
  continuous_invFun := (homeomorphProd (φ := (1 : G →* MulAut N))).continuous_invFun

/-- The continuous multiplicative equivalence for the trivial action projects to coordinates. -/
@[simp]
theorem continuousMulEquivProd_apply (x : N ⋊[(1 : G →* MulAut N)] G) :
    continuousMulEquivProd x = (x.left, x.right) := by
  rw [continuousMulEquivProd]
  rfl

/-- The inverse continuous multiplicative equivalence for the trivial action forms the pair. -/
@[simp]
theorem continuousMulEquivProd_symm_apply (x : N × G) :
    (continuousMulEquivProd (N := N) (G := G)).symm x = ⟨x.1, x.2⟩ := by
  rw [continuousMulEquivProd]
  rfl

/-- A map into a semidirect product is continuous exactly when both coordinates are. -/
theorem continuous_iff {X : Type*} [TopologicalSpace X] {f : X → N ⋊[φ] G} :
    Continuous f ↔ Continuous (fun x ↦ (f x).left) ∧ Continuous (fun x ↦ (f x).right) := by
  rw [← homeomorphProd.comp_continuous_iff]
  simpa only [Function.comp_def, homeomorphProd_apply] using
    (continuous_prodMk (f := fun x ↦ (f x).left) (g := fun x ↦ (f x).right))

/-- The normal coordinate projection is continuous. -/
@[fun_prop]
theorem continuous_left : Continuous (left : (N ⋊[φ] G) → N) :=
  continuous_fst.comp homeomorphProd.continuous_toFun

/-- The acting coordinate projection is continuous. -/
@[fun_prop]
theorem continuous_right : Continuous (right : (N ⋊[φ] G) → G) :=
  continuous_snd.comp homeomorphProd.continuous_toFun

/-- The inclusion of the normal factor is continuous. -/
@[fun_prop]
theorem continuous_inl : Continuous (inl : N → N ⋊[φ] G) :=
  continuous_iff.mpr ⟨continuous_id, continuous_const⟩

/-- The inclusion of the acting factor is continuous. -/
@[fun_prop]
theorem continuous_inr : Continuous (inr : G → N ⋊[φ] G) :=
  continuous_iff.mpr ⟨continuous_const, continuous_id⟩

/-- The projection homomorphism to the acting group is continuous. -/
@[fun_prop]
theorem continuous_rightHom : Continuous (rightHom : (N ⋊[φ] G) → G) := continuous_right

/-- The projection onto the acting group is open. -/
theorem isOpenMap_rightHom : IsOpenMap (rightHom : (N ⋊[φ] G) → G) :=
  isOpenMap_snd.comp homeomorphProd.isOpenMap

/-- The inclusion of the normal factor is a topological embedding. -/
theorem isEmbedding_inl : IsEmbedding (inl : N → N ⋊[φ] G) :=
  homeomorphProd.symm.isEmbedding.comp (isEmbedding_prodMkLeft 1)

/-- The inclusion of the normal factor is a closed embedding exactly when the identity of the
acting group is closed. -/
theorem isClosedEmbedding_inl_iff : IsClosedEmbedding (inl : N → N ⋊[φ] G) ↔
    IsClosed ({1} : Set G) := by
  rw [isClosedEmbedding_iff, and_iff_right isEmbedding_inl, ← MonoidHom.coe_range,
    range_inl_eq_ker_rightHom, MonoidHom.coe_ker]
  exact (isOpenMap_rightHom.isQuotientMap continuous_rightHom rightHom_surjective).isClosed_preimage

/-- The natural map of semidirect products is continuous exactly when both of its coordinate
homomorphisms are continuous. -/
theorem continuous_map_iff {N' G' : Type*} [Group N'] [Group G']
    [TopologicalSpace N'] [TopologicalSpace G'] {φ' : G' →* MulAut N'}
    (fn : N →* N') (fg : G →* G')
    (h : ∀ g : G, fn.comp (φ g).toMonoidHom = (φ' (fg g)).toMonoidHom.comp fn) :
    Continuous (map fn fg h) ↔ Continuous fn ∧ Continuous fg := by
  rw [← (homeomorphProd (φ := φ')).comp_continuous_iff,
    ← (homeomorphProd (φ := φ)).symm.comp_continuous_iff']
  have he : (homeomorphProd (φ := φ') ∘ map fn fg h) ∘ (homeomorphProd (φ := φ)).symm =
      Prod.map fn fg := by
    funext x
    simp [Function.comp_def, Prod.map]
  rw [he, continuous_prodMap_iff]

/-- A semidirect product of topological groups is a topological group when the action is
jointly continuous. -/
theorem isTopologicalGroup_of_continuous_action [IsTopologicalGroup N] [IsTopologicalGroup G]
    (h : Continuous (fun p : G × N ↦ φ p.1 p.2)) : IsTopologicalGroup (N ⋊[φ] G) where
  continuous_mul := by
    apply continuous_iff.mpr
    exact ⟨(continuous_left.comp continuous_fst).mul
      (h.comp ((continuous_right.comp continuous_fst).prodMk
        (continuous_left.comp continuous_snd))),
      (continuous_right.comp continuous_fst).mul (continuous_right.comp continuous_snd)⟩
  continuous_inv := by
    apply continuous_iff.mpr
    exact ⟨h.comp (continuous_right.inv.prodMk continuous_left.inv), continuous_right.inv⟩

/-- Joint continuity of the defining action follows from continuous multiplication in the
semidirect product. -/
theorem continuous_action [ContinuousMul (N ⋊[φ] G)] :
    Continuous (fun p : G × N ↦ φ p.1 p.2) := by
  refine (continuous_left.comp (((continuous_inr (φ := φ)).comp continuous_fst).mul
    ((continuous_inl (φ := φ)).comp continuous_snd))).congr ?_
  intro p
  simp

/-- A semidirect product of topological groups is a topological group exactly when its action
is jointly continuous. -/
theorem isTopologicalGroup_iff [IsTopologicalGroup N] [IsTopologicalGroup G] :
    IsTopologicalGroup (N ⋊[φ] G) ↔ Continuous (fun p : G × N ↦ φ p.1 p.2) :=
  ⟨fun h ↦ by
    let := h
    exact continuous_action (φ := φ), isTopologicalGroup_of_continuous_action⟩

/-- Two topological groups form a topological semidirect product when the action factors
continuously through a discrete type acting by continuous automorphisms. -/
theorem isTopologicalGroup_comp_of_discrete {D : Type*} [MulOne D] [TopologicalSpace D]
    [DiscreteTopology D] [IsTopologicalGroup N] [IsTopologicalGroup G]
    (ψ : D →* MulAut N) (f : G →* D) (hf : Continuous f)
    (hψ : ∀ d : D, Continuous (ψ d : N → N)) : IsTopologicalGroup (N ⋊[ψ.comp f] G) := by
  apply isTopologicalGroup_of_continuous_action
  have hc : Continuous (fun p : D × N ↦ ψ p.1 p.2) :=
    continuous_prod_of_discrete_left.mpr hψ
  exact hc.comp (hf.prodMap continuous_id)

end SemidirectProduct
