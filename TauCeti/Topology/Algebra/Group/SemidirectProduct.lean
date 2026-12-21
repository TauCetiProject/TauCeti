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

Equip a semidirect product with the product topology on its two coordinates. It is a
topological group if the action is jointly continuous. The projection onto the acting group
is continuous and open, and its kernel is the embedded normal factor. The product topology is
available with `open scoped SemidirectProduct`, allowing other choices of topology on the
same underlying group (for example, on permutation wreath products).
-/

@[expose] public section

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

/-- For the trivial action, the coordinate homeomorphism is a multiplicative equivalence. -/
def continuousMulEquivProd : (N ⋊[(1 : G →* MulAut N)] G) ≃ₜ* N × G where
  toMulEquiv := mulEquivProd
  continuous_toFun := (homeomorphProd (φ := (1 : G →* MulAut N))).continuous_toFun
  continuous_invFun := (homeomorphProd (φ := (1 : G →* MulAut N))).continuous_invFun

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
  continuous_induced_rng.2 (continuous_id.prodMk continuous_const)

/-- The inclusion of the acting factor is continuous. -/
@[fun_prop]
theorem continuous_inr : Continuous (inr : G → N ⋊[φ] G) :=
  continuous_induced_rng.2 (continuous_const.prodMk continuous_id)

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
  constructor
  · intro h
    have he : (inr : G → N ⋊[φ] G) ⁻¹' Set.range (inl : N → N ⋊[φ] G) = {1} := by
      ext g
      simp only [Set.mem_preimage, Set.mem_range, Set.mem_singleton_iff]
      constructor
      · rintro ⟨n, hn⟩
        simpa using (congrArg right hn).symm
      · rintro rfl
        exact ⟨1, by simp⟩
    rw [← he]
    exact h.isClosed_range.preimage continuous_inr
  · intro h
    refine ⟨isEmbedding_inl, ?_⟩
    change IsClosed ((inl : N →* N ⋊[φ] G).range : Set (N ⋊[φ] G))
    rw [range_inl_eq_ker_rightHom, MonoidHom.coe_ker]
    exact h.preimage continuous_rightHom

/-- The natural map of semidirect products is continuous exactly when both of its coordinate
homomorphisms are continuous. -/
theorem continuous_map_iff {N' G' : Type*} [Group N'] [Group G']
    [TopologicalSpace N'] [TopologicalSpace G'] {φ' : G' →* MulAut N'}
    (fn : N →* N') (fg : G →* G')
    (h : ∀ g : G, fn.comp (φ g).toMonoidHom = (φ' (fg g)).toMonoidHom.comp fn) :
    Continuous (map fn fg h) ↔ Continuous fn ∧ Continuous fg := by
  constructor
  · intro hc
    exact ⟨by simpa only [Function.comp_def, map_inl, left_inl] using
        (continuous_left.comp (hc.comp continuous_inl)),
      by simpa only [Function.comp_def, map_inr, right_inr] using
        (continuous_right.comp (hc.comp continuous_inr))⟩
  · rintro ⟨hn, hg⟩
    exact continuous_induced_rng.2 ((hn.comp continuous_left).prodMk (hg.comp continuous_right))

/-- A semidirect product of topological groups is a topological group when the action is
jointly continuous. -/
theorem isTopologicalGroup_of_continuous_action [IsTopologicalGroup N] [IsTopologicalGroup G]
    (h : Continuous (fun p : G × N ↦ φ p.1 p.2)) : IsTopologicalGroup (N ⋊[φ] G) where
  continuous_mul := by
    apply continuous_induced_rng.2
    exact ((continuous_left.comp continuous_fst).mul
      (h.comp ((continuous_right.comp continuous_fst).prodMk
        (continuous_left.comp continuous_snd)))).prodMk
      ((continuous_right.comp continuous_fst).mul (continuous_right.comp continuous_snd))
  continuous_inv := by
    apply continuous_induced_rng.2
    exact (h.comp (continuous_right.inv.prodMk continuous_left.inv)).prodMk continuous_right.inv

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

/-- A continuous action through a discrete quotient by continuous automorphisms gives a
topological semidirect product. -/
theorem isTopologicalGroup_comp_of_discrete {D : Type*} [Group D] [TopologicalSpace D]
    [DiscreteTopology D] [IsTopologicalGroup N] [IsTopologicalGroup G]
    (ψ : D →* MulAut N) (f : G →* D) (hf : Continuous f)
    (hψ : ∀ d : D, Continuous (ψ d : N → N)) : IsTopologicalGroup (N ⋊[ψ.comp f] G) := by
  apply isTopologicalGroup_of_continuous_action
  have hc : Continuous (fun p : D × N ↦ ψ p.1 p.2) :=
    continuous_prod_of_discrete_left.mpr hψ
  exact hc.comp (hf.prodMap continuous_id)

end SemidirectProduct
