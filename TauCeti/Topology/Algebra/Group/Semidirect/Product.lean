/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.GroupTheory.SemidirectProduct
public import Mathlib.Topology.Algebra.ContinuousMonoidHom
public import Mathlib.Topology.ContinuousOn
public import Mathlib.Topology.IsLocalHomeomorph
import TauCeti.GroupTheory.SemidirectProduct
import TauCeti.Topology.Algebra.Group.Subgroup
import TauCeti.Topology.IsLocalHomeomorph.Basic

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
  simp [homeomorphProd]

/-- The inverse coordinate homeomorphism constructs a semidirect product element. -/
@[simp]
theorem homeomorphProd_symm_apply (x : N × G) :
    (homeomorphProd (φ := φ)).symm x = ⟨x.1, x.2⟩ := by
  ext <;> simp [homeomorphProd]

/-- For the trivial action, the coordinate homeomorphism is a multiplicative equivalence. The action
is given as `φ` with a proof of `φ = 1`, because it often has another form. -/
def continuousMulEquivProd (hφ : φ = 1) : (N ⋊[φ] G) ≃ₜ* N × G :=
  ContinuousMulEquiv.mk' homeomorphProd fun x y ↦ by
    simp [hφ]

/-- The continuous multiplicative equivalence for the trivial action projects to coordinates. -/
@[simp]
theorem continuousMulEquivProd_apply (hφ : φ = 1) (x : N ⋊[φ] G) :
    continuousMulEquivProd hφ x = (x.left, x.right) := by
  rw [continuousMulEquivProd, ContinuousMulEquiv.coe_mk', homeomorphProd_apply]

/-- The inverse continuous multiplicative equivalence for the trivial action forms the pair. -/
@[simp]
theorem continuousMulEquivProd_symm_apply (hφ : φ = 1) (x : N × G) :
    (continuousMulEquivProd hφ).symm x = ⟨x.1, x.2⟩ := by
  apply (continuousMulEquivProd hφ).injective
  simp only [ContinuousMulEquiv.apply_symm_apply, continuousMulEquivProd_apply]

/-- A map into a semidirect product is continuous exactly when both coordinates are. -/
theorem continuous_iff {X : Type*} [TopologicalSpace X] {f : X → N ⋊[φ] G} :
    Continuous f ↔ Continuous (fun x ↦ (f x).left) ∧ Continuous (fun x ↦ (f x).right) := by
  rw [← homeomorphProd.comp_continuous_iff]
  simpa only [Function.comp_def, homeomorphProd_apply] using
    (continuous_prodMk (f := fun x ↦ (f x).left) (g := fun x ↦ (f x).right))

/-- Continuous coordinates define a continuous map into a semidirect product. -/
@[fun_prop]
theorem _root_.Continuous.semidirectProduct_mk {X : Type*} [TopologicalSpace X]
    {f : X → N} {g : X → G} (hf : Continuous f) (hg : Continuous g) :
    Continuous (fun x ↦ (⟨f x, g x⟩ : N ⋊[φ] G)) :=
  continuous_iff.mpr ⟨hf, hg⟩

/-- The normal coordinate projection is continuous. -/
@[fun_prop]
theorem continuous_left : Continuous (left : (N ⋊[φ] G) → N) := by
  simpa only [Function.comp_def, homeomorphProd_apply] using
    continuous_fst.comp (homeomorphProd (φ := φ)).continuous

/-- The acting coordinate projection is continuous. -/
@[fun_prop]
theorem continuous_right : Continuous (right : (N ⋊[φ] G) → G) := by
  simpa only [Function.comp_def, homeomorphProd_apply] using
    continuous_snd.comp (homeomorphProd (φ := φ)).continuous

/-- The projection homomorphism to the acting group is continuous. -/
@[fun_prop]
theorem continuous_rightHom : Continuous (rightHom : (N ⋊[φ] G) → G) := by
  rw [rightHom_eq_right]
  exact continuous_right

/-- The normal coordinate projection is open. -/
theorem isOpenMap_left : IsOpenMap (left : (N ⋊[φ] G) → N) := by
  simpa only [Function.comp_def, homeomorphProd_apply] using
    isOpenMap_fst.comp (homeomorphProd (φ := φ)).isOpenMap

/-- The projection onto the acting group is open. -/
theorem isOpenMap_rightHom : IsOpenMap (rightHom : (N ⋊[φ] G) → G) := by
  rw [rightHom_eq_right]
  simpa only [Function.comp_def, homeomorphProd_apply] using
    isOpenMap_snd.comp (homeomorphProd (φ := φ)).isOpenMap

/-- The inclusion of the normal factor is a topological embedding. -/
theorem isEmbedding_inl : IsEmbedding (inl : N → N ⋊[φ] G) := by
  convert (homeomorphProd (φ := φ)).symm.isEmbedding.comp (isEmbedding_prodMkLeft (1 : G))
    using 1
  funext n
  rw [Function.comp_apply, homeomorphProd_symm_apply]
  ext <;> simp only [left_inl, right_inl]

/-- The inclusion of the normal factor is continuous. -/
@[fun_prop]
theorem continuous_inl : Continuous (inl : N → N ⋊[φ] G) :=
  isEmbedding_inl.continuous

/-- The inclusion of the normal factor is a closed embedding exactly when the identity of the
acting group is closed. -/
theorem isClosedEmbedding_inl_iff : IsClosedEmbedding (inl : N → N ⋊[φ] G) ↔
    IsClosed ({1} : Set G) := by
  rw [isClosedEmbedding_iff, and_iff_right isEmbedding_inl, ← MonoidHom.coe_range,
    range_inl_eq_ker_rightHom, MonoidHom.coe_ker]
  exact (isOpenMap_rightHom.isQuotientMap continuous_rightHom rightHom_surjective).isClosed_preimage

/-- The inclusion of the acting factor is a topological embedding. -/
theorem isEmbedding_inr : IsEmbedding (inr : G → N ⋊[φ] G) := by
  convert (homeomorphProd (φ := φ)).symm.isEmbedding.comp (isEmbedding_prodMkRight (1 : N))
    using 1
  funext g
  rw [Function.comp_apply, homeomorphProd_symm_apply]
  ext <;> simp only [left_inr, right_inr]

/-- The inclusion of the acting factor is continuous. -/
@[fun_prop]
theorem continuous_inr : Continuous (inr : G → N ⋊[φ] G) :=
  isEmbedding_inr.continuous

/-- The inclusion of the acting factor is a closed embedding exactly when the identity of the
normal group is closed. -/
theorem isClosedEmbedding_inr_iff : IsClosedEmbedding (inr : G → N ⋊[φ] G) ↔
    IsClosed ({1} : Set N) := by
  rw [isClosedEmbedding_iff, and_iff_right isEmbedding_inr, range_inr_eq_preimage_left]
  exact (isOpenMap_left.isQuotientMap continuous_left
    (fun n ↦ ⟨inl n, left_inl n⟩)).isClosed_preimage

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

/-- Compatible continuous coordinate homomorphisms define a continuous semidirect product map. -/
@[fun_prop]
theorem continuous_map {N' G' : Type*} [Group N'] [Group G']
    [TopologicalSpace N'] [TopologicalSpace G'] {φ' : G' →* MulAut N'}
    {fn : N →* N'} {fg : G →* G'}
    {h : ∀ g : G, fn.comp (φ g).toMonoidHom = (φ' (fg g)).toMonoidHom.comp fn}
    (hfn : Continuous fn) (hfg : Continuous fg) : Continuous (map fn fg h) :=
  (continuous_map_iff fn fg h).mpr ⟨hfn, hfg⟩

/-- Compatible homomorphisms that are embeddings induce an embedding of semidirect products. -/
theorem isEmbedding_map {N' G' : Type*} [Group N'] [Group G']
    [TopologicalSpace N'] [TopologicalSpace G'] {φ' : G' →* MulAut N'}
    {fn : N →* N'} {fg : G →* G'}
    {h : ∀ g : G, fn.comp (φ g).toMonoidHom = (φ' (fg g)).toMonoidHom.comp fn}
    (hfn : IsEmbedding fn) (hfg : IsEmbedding fg) : IsEmbedding (map fn fg h) := by
  rw [← homeomorphProd.isEmbedding.of_comp_iff]
  have he : homeomorphProd ∘ map fn fg h = Prod.map fn fg ∘ homeomorphProd := by
    funext x
    simp
  rw [he]
  exact (hfn.prodMap hfg).comp homeomorphProd.isEmbedding

/-- Compatible isomorphisms of topological groups between the factors give an isomorphism of
topological groups between the semidirect products. The underlying group isomorphism is
`SemidirectProduct.congr`. -/
def continuousMulEquivCongr {N' G' : Type*} [Group N'] [Group G']
    [TopologicalSpace N'] [TopologicalSpace G'] {φ' : G' →* MulAut N'}
    (fn : N ≃ₜ* N') (fg : G ≃ₜ* G')
    (h : ∀ g : G, (φ g).trans (fn : N ≃* N') = (fn : N ≃* N').trans (φ' (fg g))) :
    (N ⋊[φ] G) ≃ₜ* (N' ⋊[φ'] G') where
  toMulEquiv := congr fn fg h
  continuous_toFun := (fn.continuous.comp continuous_left).semidirectProduct_mk
    (fg.continuous.comp continuous_right)
  continuous_invFun := (fn.symm.continuous.comp continuous_left).semidirectProduct_mk
    (fg.symm.continuous.comp continuous_right)

/-- The underlying group isomorphism of `continuousMulEquivCongr` is `SemidirectProduct.congr`. -/
@[simp]
theorem coe_continuousMulEquivCongr {N' G' : Type*} [Group N'] [Group G']
    [TopologicalSpace N'] [TopologicalSpace G'] {φ' : G' →* MulAut N'}
    (fn : N ≃ₜ* N') (fg : G ≃ₜ* G')
    (h : ∀ g : G, (φ g).trans (fn : N ≃* N') = (fn : N ≃* N').trans (φ' (fg g))) :
    (continuousMulEquivCongr fn fg h : N ⋊[φ] G ≃* N' ⋊[φ'] G') = congr fn fg h :=
  (rfl)

/-- The forward map of `continuousMulEquivCongr` is `SemidirectProduct.congr`. -/
@[simp]
theorem continuousMulEquivCongr_apply {N' G' : Type*} [Group N'] [Group G']
    [TopologicalSpace N'] [TopologicalSpace G'] {φ' : G' →* MulAut N'}
    (fn : N ≃ₜ* N') (fg : G ≃ₜ* G')
    (h : ∀ g : G, (φ g).trans (fn : N ≃* N') = (fn : N ≃* N').trans (φ' (fg g)))
    (x : N ⋊[φ] G) : continuousMulEquivCongr fn fg h x = congr (fn : N ≃* N') fg h x :=
  (rfl)

/-- The inverse map of `continuousMulEquivCongr` is the inverse of `SemidirectProduct.congr`. -/
@[simp]
theorem continuousMulEquivCongr_symm_apply {N' G' : Type*} [Group N'] [Group G']
    [TopologicalSpace N'] [TopologicalSpace G'] {φ' : G' →* MulAut N'}
    (fn : N ≃ₜ* N') (fg : G ≃ₜ* G')
    (h : ∀ g : G, (φ g).trans (fn : N ≃* N') = (fn : N ≃* N').trans (φ' (fg g)))
    (x : N' ⋊[φ'] G') :
    (continuousMulEquivCongr fn fg h).symm x = (congr (fn : N ≃* N') fg h).symm x :=
  (rfl)

/-- Compatible open quotient homomorphisms induce an open quotient map on semidirect products. -/
theorem isOpenQuotientMap_map {N' G' : Type*} [Group N'] [Group G']
    [TopologicalSpace N'] [TopologicalSpace G'] {φ' : G' →* MulAut N'}
    {fn : N →* N'} {fg : G →* G'}
    {h : ∀ g : G, fn.comp (φ g).toMonoidHom = (φ' (fg g)).toMonoidHom.comp fn}
    (hfn : IsOpenQuotientMap fn) (hfg : IsOpenQuotientMap fg) :
    IsOpenQuotientMap (map fn fg h) := by
  rw [← homeomorphProd.comp_isOpenQuotientMap_iff]
  have he : homeomorphProd ∘ map fn fg h = Prod.map fn fg ∘ homeomorphProd := by
    funext x
    simp
  rw [he]
  exact (hfn.prodMap hfg).comp homeomorphProd.isOpenQuotientMap

/-- Compatible homomorphisms that are local homeomorphisms induce a local homeomorphism on
semidirect products. -/
theorem isLocalHomeomorph_map {N' G' : Type*} [Group N'] [Group G']
    [TopologicalSpace N'] [TopologicalSpace G'] {φ' : G' →* MulAut N'}
    {fn : N →* N'} {fg : G →* G'}
    {h : ∀ g : G, fn.comp (φ g).toMonoidHom = (φ' (fg g)).toMonoidHom.comp fn}
    (hfn : IsLocalHomeomorph fn) (hfg : IsLocalHomeomorph fg) :
    IsLocalHomeomorph (map fn fg h) := by
  have he : ⇑(map fn fg h) = homeomorphProd.symm ∘ Prod.map fn fg ∘ homeomorphProd := by
    funext x
    ext <;> simp
  rw [he]
  exact homeomorphProd.symm.isLocalHomeomorph.comp
    ((hfn.prodMap hfg).comp homeomorphProd.isLocalHomeomorph)

/-- When multiplication in the target is continuous, a homomorphism defined by compatible
maps out of a semidirect product is continuous exactly when both factor maps are continuous. -/
theorem continuous_lift_iff {H : Type*} [Group H] [TopologicalSpace H] [ContinuousMul H]
    (fn : N →* H) (fg : G →* H)
    (h : ∀ g, fn.comp (φ g).toMonoidHom = (MulAut.conj (fg g)).toMonoidHom.comp fn) :
    Continuous (lift fn fg h) ↔ Continuous fn ∧ Continuous fg := by
  constructor
  · intro hc
    exact ⟨by simpa only [Function.comp_def, lift_inl] using hc.comp continuous_inl,
      by simpa only [Function.comp_def, lift_inr] using hc.comp continuous_inr⟩
  · rintro ⟨hfn, hfg⟩
    exact ((hfn.comp continuous_left).mul (hfg.comp continuous_right)).congr
      (fun x ↦ (lift_apply fn fg h x).symm)

/-- When multiplication in the target is continuous, compatible continuous factor
homomorphisms induce a continuous lift. -/
@[fun_prop]
theorem continuous_lift {H : Type*} [Group H] [TopologicalSpace H] [ContinuousMul H]
    {fn : N →* H} {fg : G →* H}
    {h : ∀ g, fn.comp (φ g).toMonoidHom = (MulAut.conj (fg g)).toMonoidHom.comp fn}
    (hfn : Continuous fn) (hfg : Continuous fg) : Continuous (lift fn fg h) :=
  (continuous_lift_iff fn fg h).mpr ⟨hfn, hfg⟩

/-- With continuous multiplication on both factors, a jointly continuous action gives
continuous multiplication on the semidirect product. -/
theorem continuousMul_of_continuous_action [ContinuousMul N] [ContinuousMul G]
    (h : Continuous (fun p : G × N ↦ φ p.1 p.2)) : ContinuousMul (N ⋊[φ] G) where
  continuous_mul := by
    apply continuous_iff.mpr
    simp only [mul_left, mul_right]
    exact ⟨(continuous_left.comp continuous_fst).mul
      (h.comp ((continuous_right.comp continuous_fst).prodMk
        (continuous_left.comp continuous_snd))),
      (continuous_right.comp continuous_fst).mul (continuous_right.comp continuous_snd)⟩

/-- With continuous inversion on both factors, a jointly continuous action gives continuous
inversion on the semidirect product. -/
theorem continuousInv_of_continuous_action [ContinuousInv N] [ContinuousInv G]
    (h : Continuous (fun p : G × N ↦ φ p.1 p.2)) : ContinuousInv (N ⋊[φ] G) where
  continuous_inv := by
    apply continuous_iff.mpr
    simp only [inv_left, inv_right]
    exact ⟨h.comp (continuous_right.inv.prodMk continuous_left.inv), continuous_right.inv⟩

/-- A semidirect product of topological groups is a topological group when the action is
jointly continuous. -/
theorem isTopologicalGroup_of_continuous_action [IsTopologicalGroup N] [IsTopologicalGroup G]
    (h : Continuous (fun p : G × N ↦ φ p.1 p.2)) : IsTopologicalGroup (N ⋊[φ] G) where
  toContinuousMul := continuousMul_of_continuous_action h
  toContinuousInv := continuousInv_of_continuous_action h

/-- Joint continuity of the defining action follows from continuous multiplication in the
semidirect product. -/
theorem continuous_action [ContinuousMul (N ⋊[φ] G)] :
    Continuous (fun p : G × N ↦ φ p.1 p.2) := by
  refine (continuous_left.comp (((continuous_inr (φ := φ)).comp continuous_fst).mul
    ((continuous_inl (φ := φ)).comp continuous_snd))).congr ?_
  intro p
  simp

/-- If the multiplication of a semidirect product is separately continuous, then the orbit map
`g ↦ φ g n` of every element `n` of the normal factor is continuous. -/
theorem continuous_action_const [SeparatelyContinuousMul (N ⋊[φ] G)] (n : N) :
    Continuous fun g : G ↦ φ g n :=
  (continuous_left.comp ((continuous_mul_const (inl n : N ⋊[φ] G)).comp continuous_inr)).congr
    fun g ↦ by rw [Function.comp_apply, Function.comp_apply, mul_left, left_inr, right_inr,
      left_inl, one_mul]

/-- With continuous multiplication on both factors, multiplication on the semidirect product
is continuous exactly when the action is jointly continuous. -/
theorem continuousMul_iff [ContinuousMul N] [ContinuousMul G] :
    ContinuousMul (N ⋊[φ] G) ↔ Continuous (fun p : G × N ↦ φ p.1 p.2) :=
  ⟨fun h ↦ by
    let := h
    exact continuous_action (φ := φ), continuousMul_of_continuous_action⟩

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

/-- The normalizer, in a topological semidirect product, of a closed subgroup of the normal factor
is closed. The subgroup itself need not be closed in the semidirect product, as the normal factor is
closed only if the identity of the acting group is (`SemidirectProduct.isClosedEmbedding_inl_iff`).
-/
theorem isClosed_normalizer_map_inl [IsTopologicalGroup (N ⋊[φ] G)] {T : Subgroup N}
    (hT : IsClosed (T : Set N)) :
    IsClosed (Subgroup.normalizer ((T.map inl : Subgroup (N ⋊[φ] G)) : Set (N ⋊[φ] G)) :
      Set (N ⋊[φ] G)) := by
  -- The normalizer of `T` is that of its closure, whose intersection with the normal factor is `T`.
  set S : Subgroup (N ⋊[φ] G) := T.map inl
  have hS : S.topologicalClosure ⊓ (rightHom : N ⋊[φ] G →* G).ker = S := by
    rw [← range_inl_eq_ker_rightHom]
    refine le_antisymm ?_ (le_inf S.le_topologicalClosure (Subgroup.map_le_range _ _))
    rintro _ ⟨hx, n, rfl⟩
    refine Subgroup.mem_map_of_mem _ ?_
    rwa [← SetLike.mem_coe, ← hT.closure_eq,
      (isEmbedding_inl (φ := φ)).closure_eq_preimage_closure_image]
  have h : Subgroup.normalizer (S : Set (N ⋊[φ] G)) =
      Subgroup.normalizer (S.topologicalClosure : Set (N ⋊[φ] G)) := by
    refine le_antisymm (Subgroup.normalizer_le_normalizer_topologicalClosure _) ?_
    conv_rhs => rw [← hS]
    exact (le_inf le_rfl Subgroup.le_normalizer_of_normal).trans
      Subgroup.inf_normalizer_le_normalizer_inf
  rw [h]
  exact Subgroup.isClosed_normalizer S.isClosed_topologicalClosure

end SemidirectProduct
