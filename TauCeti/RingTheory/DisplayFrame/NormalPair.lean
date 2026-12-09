/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Category.ModuleCat.Basic
public import Mathlib.LinearAlgebra.Dimension.Constructions
public import Mathlib.LinearAlgebra.Projection
public import Mathlib.RingTheory.Finiteness.Prod
public import Mathlib.RingTheory.TensorProduct.Finite
public import TauCeti.LinearAlgebra.Basis.ExtendedIdeal
public import TauCeti.RingTheory.Ideal.Operations
public import TauCeti.LinearAlgebra.Dual.Annihilator
import TauCeti.LinearAlgebra.Dual.FiniteProjective
import TauCeti.LinearAlgebra.Submodule.Quotient

/-!
# Normal decompositions and normal pairs

Let `S` be a commutative ring with an ideal `I`; for the ideal of a frame
(`TauCeti.DisplayFrame`), `I` lies in the Jacobson radical of `S`. A *normal decomposition* of a
submodule `M₁` of an `S`-module `M` is a pair of complementary submodules `M = L ⊕ T` with
`M₁ = L ⊕ I T` (`Submodule.NormalDecomposition`). A module `M` with a submodule `M₁` admitting a
normal decomposition with finite free summands is a *normal pair* (`TauCeti.NormalPair`). Normal
pairs are the modules underlying windows and displays over a frame: the tilde module and the
display structure are built on them, with `M₁` in the role of the Hodge filtration. Existence of
a normal decomposition is a property of `(M, M₁)`, and a chosen decomposition is a coordinate
witness rather than data: the morphisms of normal pairs are all linear maps carrying `M₁` into
`M₁'`, and two of them are equal when their linear maps are.

Every normal decomposition has `I M ⊆ M₁` and `M₁ = L ⊔ I M`, so `M₁` is the preimage of the image
of `L` in `M ⧸ I M`. Moreover `M ⧸ M₁` is the base change `(S ⧸ I) ⊗[S] T`, hence, when `T` is
free, free over `S ⧸ I`, and, when `S ⧸ I` is moreover nontrivial, of the rank of `T`. If `S ⧸ I`
is nontrivial and the summands are finite free, the ranks of `L` and `T` do not depend on the
decomposition. Conversely, when `I` lies in the Jacobson radical and `M` is finite free, every
splitting of `M ⧸ I M` into two free summands lifts to a normal decomposition of the preimage of
the first summand.

With respect to normal decompositions `M = L ⊕ T` and `M' = L' ⊕ T'`, write a linear map
`f : M → M'` in block form `[[A, B], [C, D]]`, with `C : L → T'` the `T'`-component along `L'` of
the restriction of `f` to `L`. Then `f` carries `M₁` into `M₁'` exactly when `C` has values in
`I T'`, that is, when the matrix of `C` in any bases has all its entries in `I`.

The *dual filtration* of `M₁` is `M₁^∨ = {φ ∈ M^* | φ M₁ ⊆ I}` (`Submodule.dualFiltration`). For
`M` finite projective, a normal decomposition `M = L ⊕ T` gives the normal decomposition
`M^* = L^⊥ ⊕ T^⊥`, `M₁^∨ = L^⊥ ⊕ I T^⊥`, which exchanges the roles of the two summands, and `M₁`
is recovered as the set of `x` with `φ x ∈ I` for every `φ ∈ M₁^∨`. These are the filtrations of
dual windows.

## Main definitions

* `Submodule.NormalDecomposition M₁ I`: normal decompositions `M = L ⊕ T`, `M₁ = L ⊕ I T`.
* `Submodule.NormalDecomposition.ofIsCompl`: the normal decomposition of `L ⊔ I M` given by a
  complement `T` of `L`; `Submodule.NormalDecomposition.top` (`M₁ = M`, `T = 0`) and
  `Submodule.NormalDecomposition.smulTop` (`M₁ = I M`, `L = 0`) are the two extreme cases.
* `Submodule.NormalDecomposition.quotientEquivBaseChange`: `M ⧸ M₁ ≃ (S ⧸ I) ⊗[S] T` over `S ⧸ I`.
* `Submodule.dualFiltration`: the dual filtration `M₁^∨ = {φ | φ M₁ ⊆ I}` of `M^*`.
* `Submodule.NormalDecomposition.dual`: the dual normal decomposition `M^* = L^⊥ ⊕ T^⊥` of `M₁^∨`.
* `TauCeti.NormalPair I`: the category of normal pairs over `(S, I)` with finite free summands, and
  linear maps preserving the distinguished submodules.
* `TauCeti.NormalPair.forget I`: the forgetful functor `(M, M₁) ↦ M` to `S`-modules.

## Main results

* `Submodule.NormalDecomposition.smul_top_le`, `Submodule.NormalDecomposition.eq_sup_smul_top`:
  `I M ⊆ M₁` and `M₁ = L ⊔ I M`.
* `Submodule.NormalDecomposition.projection_L_projection_T`,
  `Submodule.NormalDecomposition.projection_L_projection_L`: the projections `π_L` and `π_T` of
  `M = L ⊕ T` are complementary idempotents.
* `Submodule.NormalDecomposition.mem_iff`: `x ∈ M₁` exactly when the `T`-component of `x` lies in
  `I T`; in a basis of `T`, its coordinates then lie in `I`
  (`Submodule.NormalDecomposition.repr_projectionOnto_T_mem`).
* `Submodule.NormalDecomposition.sum_repr_L_add_sum_repr_T`: every element is the sum of its
  coordinates in finite bases of `L` and `T`.
* `Submodule.NormalDecomposition.linearMap_ext`: a semilinear map out of `M₁` is determined by its
  values on `L` and on the products `a t` with `a ∈ I` and `t ∈ T`.
* `Submodule.NormalDecomposition.mem_iff_forall_mem_dualFiltration`: for `M` finite projective,
  `M₁` is the set of `x` with `φ x ∈ I` for every `φ ∈ M₁^∨`.
* `Submodule.NormalDecomposition.free_quotient`, `Submodule.NormalDecomposition.finrank_quotient`:
  for `T` free, `M ⧸ M₁` is free over `S ⧸ I`, and, when `S ⧸ I` is nontrivial, of the rank of `T`.
* `Submodule.NormalDecomposition.finrank_T_eq`, `Submodule.NormalDecomposition.finrank_L_eq`: for
  `S ⧸ I` nontrivial and finite free summands, the ranks of the summands do not depend on the
  normal decomposition.
* `Submodule.NormalDecomposition.le_comap_iff`,
  `Submodule.NormalDecomposition.le_comap_iff_toMatrix_mem`: the block criterion for a linear map
  to preserve the distinguished submodules.
* `Submodule.exists_normalDecomposition_comap_mkQ`: lifting a free splitting of `M ⧸ I M` to a
  normal decomposition, for `I` in the Jacobson radical.

## References

* E. Lau, *Relations between Dieudonné displays and crystalline Dieudonné theory*, Algebra Number
  Theory 8 (2014), §2A, p. 2214.
* M. Kisin, G. Pappas and R. Zhou, *Integral models of Shimura varieties with parahoric level
  structure, II*, §5.1.2.
-/

public section

universe u v w

open Module

open scoped TensorProduct

namespace Submodule

variable {S : Type u} [CommRing S] {M : Type v} [AddCommGroup M] [Module S M]

/-- The *dual filtration* of a submodule `M₁` of `M` relative to an ideal `I`: the functionals `φ`
on `M` with `φ M₁ ⊆ I`. For `I = ⊥` it is the dual annihilator of `M₁`. When `M₁` has a normal
decomposition and `M` is finite projective, it has the dual normal decomposition
(`Submodule.NormalDecomposition.dual`). -/
def dualFiltration (M₁ : Submodule S M) (I : Ideal S) : Submodule S (Dual S M) where
  carrier := {φ | ∀ x ∈ M₁, φ x ∈ I}
  add_mem' hφ hψ x hx := by simpa using I.add_mem (hφ x hx) (hψ x hx)
  zero_mem' x _ := by simp
  smul_mem' c φ hφ x hx := by simpa using I.mul_mem_left c (hφ x hx)

@[simp]
theorem mem_dualFiltration {M₁ : Submodule S M} {I : Ideal S} {φ : Dual S M} :
    φ ∈ M₁.dualFiltration I ↔ ∀ x ∈ M₁, φ x ∈ I :=
  Iff.rfl

/-- The scalar multiples `I M^*` of functionals lie in every dual filtration relative to `I`. -/
theorem smul_top_le_dualFiltration (M₁ : Submodule S M) (I : Ideal S) :
    I • (⊤ : Submodule S (Dual S M)) ≤ M₁.dualFiltration I :=
  smul_le.2 fun a ha φ _ x _ ↦ by simpa using I.mul_mem_right (φ x) ha

/-- A *normal decomposition* of a submodule `M₁` of `M` relative to an ideal `I`. -/
@[ext]
structure NormalDecomposition (M₁ : Submodule S M) (I : Ideal S) where
  /-- The summand `L`, contained in `M₁`. -/
  L : Submodule S M
  /-- The summand `T`, with `M₁ ∩ T = I T`. -/
  T : Submodule S M
  /-- `M = L ⊕ T`. -/
  isCompl : IsCompl L T
  /-- `M₁ = L ⊕ I T`. -/
  eq_sup : M₁ = L ⊔ I • T

namespace NormalDecomposition

variable {M₁ : Submodule S M} {I : Ideal S} (D : M₁.NormalDecomposition I)

/-- The summand `L` lies in `M₁`. -/
theorem L_le : D.L ≤ M₁ := le_sup_left.trans D.eq_sup.ge

/-- The submodule `I T` lies in `M₁`. -/
theorem smul_T_le : I • D.T ≤ M₁ := le_sup_right.trans D.eq_sup.ge

/-- The submodule `I M` lies in `M₁`. -/
theorem smul_top_le (D : M₁.NormalDecomposition I) : I • (⊤ : Submodule S M) ≤ M₁ := by
  rw [← D.isCompl.sup_eq_top, smul_sup]
  exact sup_le (smul_le_right.trans D.L_le) D.smul_T_le

/-- `M₁ = L ⊔ I M`. -/
theorem eq_sup_smul_top : M₁ = D.L ⊔ I • ⊤ :=
  le_antisymm (D.eq_sup.le.trans (sup_le_sup_left (smul_mono_right _ le_top) _))
    (sup_le D.L_le D.smul_top_le)

/-- `M₁ ∩ T = I T`. -/
theorem inf_T_eq : M₁ ⊓ D.T = I • D.T := by
  refine (congrArg (· ⊓ D.T) D.eq_sup).trans ?_
  rw [sup_comm, sup_inf_assoc_of_le _ smul_le_right, D.isCompl.inf_eq_bot, sup_bot_eq]

/-- `M₁` is the preimage in `M` of the image of `L` in `M ⧸ I M`. -/
theorem eq_comap_map_mkQ :
    M₁ = (D.L.map (I • (⊤ : Submodule S M)).mkQ).comap (I • (⊤ : Submodule S M)).mkQ := by
  rw [comap_map_mkQ, sup_comm, ← D.eq_sup_smul_top]

/-- The projection `π_L` onto `L` along `T` vanishes on the image of the projection `π_T`. -/
@[simp]
theorem projection_L_projection_T (x : M) :
    D.L.projection D.T D.isCompl (D.T.projection D.L D.isCompl.symm x) = 0 :=
  projection_apply_of_mem_right D.isCompl (projection_apply_mem _ x)

/-- The projection `π_T` onto `T` along `L` vanishes on the image of the projection `π_L`. -/
@[simp]
theorem projection_T_projection_L (x : M) :
    D.T.projection D.L D.isCompl.symm (D.L.projection D.T D.isCompl x) = 0 :=
  projection_apply_of_mem_right D.isCompl.symm (projection_apply_mem _ x)

/-- The projection `π_L` onto `L` along `T` is idempotent. -/
@[simp]
theorem projection_L_projection_L (x : M) :
    D.L.projection D.T D.isCompl (D.L.projection D.T D.isCompl x) =
      D.L.projection D.T D.isCompl x :=
  projection_apply_of_mem_left D.isCompl (projection_apply_mem _ x)

/-- The projection `π_T` onto `T` along `L` is idempotent. -/
@[simp]
theorem projection_T_projection_T (x : M) :
    D.T.projection D.L D.isCompl.symm (D.T.projection D.L D.isCompl.symm x) =
      D.T.projection D.L D.isCompl.symm x :=
  projection_apply_of_mem_left D.isCompl.symm (projection_apply_mem _ x)

/-- An element lies in `M₁` exactly when its `T`-component along `L` lies in `I T`. -/
theorem mem_iff {x : M} : x ∈ M₁ ↔ D.T.projection D.L D.isCompl.symm x ∈ I • D.T := by
  constructor
  · intro hx
    have h := D.eq_sup ▸ hx
    obtain ⟨y, hy, z, hz, rfl⟩ := mem_sup.mp h
    rw [map_add, projection_apply_of_mem_left _ (smul_le_right hz),
      (projection_apply_eq_zero_iff _).mpr hy, zero_add]
    exact hz
  · intro hx
    rw [← projection_add_projection_eq_self D.isCompl.symm x]
    exact add_mem (D.smul_T_le hx) (D.L_le (projection_apply_mem _ _))

/-- The normal decomposition of `L ⊔ I M` given by a complement `T` of `L`: the preimage in `M`
of the image of `L` in `M ⧸ I M` is `L ⊕ I T`. -/
def ofIsCompl {L T : Submodule S M} (h : IsCompl L T) (hM₁ : M₁ = L ⊔ I • ⊤) :
    M₁.NormalDecomposition I where
  L := L
  T := T
  isCompl := h
  eq_sup := by
    refine hM₁.trans
      (le_antisymm (sup_le le_sup_left ?_) (sup_le_sup_left (smul_mono_right _ le_top) _))
    rw [← h.sup_eq_top, smul_sup]
    exact sup_le_sup_right smul_le_right _

@[simp]
theorem ofIsCompl_L {L T : Submodule S M} (h : IsCompl L T) (hM₁ : M₁ = L ⊔ I • ⊤) :
    (ofIsCompl h hM₁).L = L :=
  (rfl)

@[simp]
theorem ofIsCompl_T {L T : Submodule S M} (h : IsCompl L T) (hM₁ : M₁ = L ⊔ I • ⊤) :
    (ofIsCompl h hM₁).T = T :=
  (rfl)

/-- The normal decomposition `M = M ⊕ 0` of `M₁ = M`. -/
def top : (⊤ : Submodule S M).NormalDecomposition I where
  L := ⊤
  T := ⊥
  isCompl := isCompl_top_bot
  eq_sup := by simp

@[simp]
theorem top_L : (top : (⊤ : Submodule S M).NormalDecomposition I).L = ⊤ :=
  (rfl)

@[simp]
theorem top_T : (top : (⊤ : Submodule S M).NormalDecomposition I).T = ⊥ :=
  (rfl)

/-- The normal decomposition `M = 0 ⊕ M` of `M₁ = I M`. -/
def smulTop : (I • ⊤ : Submodule S M).NormalDecomposition I where
  L := ⊥
  T := ⊤
  isCompl := isCompl_bot_top
  eq_sup := by simp

@[simp]
theorem smulTop_L : (smulTop : (I • ⊤ : Submodule S M).NormalDecomposition I).L = ⊥ :=
  (rfl)

@[simp]
theorem smulTop_T : (smulTop : (I • ⊤ : Submodule S M).NormalDecomposition I).T = ⊤ :=
  (rfl)

/-! ### The quotient `M ⧸ M₁` -/

/-- `M₁ ∩ T = I T`, as a submodule of `T`. -/
theorem comap_subtype_T_eq : M₁.comap D.T.subtype = I • ⊤ := by
  ext x
  rw [mem_comap, subtype_apply, mem_smul_top_iff, ← D.inf_T_eq, mem_inf]
  exact (and_iff_left x.property).symm

/-- In `M ⧸ M₁`, an element has the same class as its `T`-component along `L`. -/
theorem mk_projection_T (x : M) :
    (Quotient.mk (D.T.projection D.L D.isCompl.symm x) : M ⧸ M₁) = Quotient.mk x := by
  conv_rhs => rw [← projection_add_projection_eq_self D.isCompl.symm x]
  simp [(Quotient.mk_eq_zero M₁).2 (D.L_le (projection_apply_mem _ _))]

/-- Every class in `M ⧸ M₁` is represented by an element of `T`. -/
theorem mkQ_comp_subtype_T_surjective : Function.Surjective (M₁.mkQ ∘ₗ D.T.subtype) := by
  intro y
  obtain ⟨x, rfl⟩ := M₁.mkQ_surjective y
  exact ⟨D.T.projectionOnto D.L D.isCompl.symm x, by simp [D.mk_projection_T]⟩

/-- The quotient `M ⧸ M₁` is identified with `T ⧸ I T`. -/
noncomputable def quotientEquiv : (M ⧸ M₁) ≃ₗ[S] D.T ⧸ (I • ⊤ : Submodule S D.T) :=
  ((M₁.mkQ ∘ₗ D.T.subtype).quotKerEquivOfSurjective D.mkQ_comp_subtype_T_surjective).symm.trans
    (quotEquivOfEq _ _ (by rw [LinearMap.ker_comp, ker_mkQ, D.comap_subtype_T_eq]))

@[simp]
theorem quotientEquiv_mk (x : D.T) :
    D.quotientEquiv (Quotient.mk (x : M)) = Quotient.mk x := by
  have h := (M₁.mkQ ∘ₗ D.T.subtype).quotKerEquivOfSurjective_symm_apply
    D.mkQ_comp_subtype_T_surjective x
  simp only [LinearMap.comp_apply, subtype_apply, mkQ_apply] at h
  simp [quotientEquiv, h]

@[simp]
theorem quotientEquiv_symm_mk (x : D.T) :
    D.quotientEquiv.symm (Quotient.mk x) = Quotient.mk (x : M) := by
  simp [LinearEquiv.symm_apply_eq]

/-- The quotient `M ⧸ M₁` is killed by `I`. -/
theorem isTorsionBySet_quotient (D : M₁.NormalDecomposition I) :
    Module.IsTorsionBySet S (M ⧸ M₁) I :=
  (isTorsionBySet_quotient_iff _ _).mpr fun _ _ hr ↦ D.smul_top_le (smul_mem_smul hr mem_top)

section QuotientModule

variable [Module (S ⧸ I) (M ⧸ M₁)] [IsScalarTower S (S ⧸ I) (M ⧸ M₁)]

/-- The quotient `M ⧸ M₁` is the base change `(S ⧸ I) ⊗[S] T`, as an `S ⧸ I`-module. -/
noncomputable def quotientEquivBaseChange : (M ⧸ M₁) ≃ₗ[S ⧸ I] (S ⧸ I) ⊗[S] D.T :=
  (D.quotientEquiv.trans
    (TensorProduct.quotTensorEquivQuotSMul D.T I).symm).extendScalarsOfSurjective
      Ideal.Quotient.mk_surjective

@[simp]
theorem quotientEquivBaseChange_symm_tmul (x : D.T) :
    D.quotientEquivBaseChange.symm (1 ⊗ₜ x) = Quotient.mk (x : M) := by
  simp [quotientEquivBaseChange]

@[simp]
theorem quotientEquivBaseChange_mk (x : D.T) :
    D.quotientEquivBaseChange (Quotient.mk (x : M)) = 1 ⊗ₜ x := by
  rw [← quotientEquivBaseChange_symm_tmul, LinearEquiv.apply_symm_apply]

/-- If `T` is free, then `M ⧸ M₁` is a free `S ⧸ I`-module. -/
theorem free_quotient [Module.Free S D.T] : Module.Free (S ⧸ I) (M ⧸ M₁) :=
  .of_equiv D.quotientEquivBaseChange.symm

/-- If `T` is finite, then `M ⧸ M₁` is a finite `S ⧸ I`-module. -/
theorem finite_quotient [Module.Finite S D.T] : Module.Finite (S ⧸ I) (M ⧸ M₁) :=
  .equiv D.quotientEquivBaseChange.symm

/-- If `S ⧸ I` is nontrivial and `T` is free, the rank of `M ⧸ M₁` over `S ⧸ I` is the rank of
`T` over `S`. -/
theorem finrank_quotient [Nontrivial (S ⧸ I)] [Module.Free S D.T] :
    finrank (S ⧸ I) (M ⧸ M₁) = finrank S D.T := by
  have : Nontrivial S := (Ideal.Quotient.mk I).domain_nontrivial
  rw [D.quotientEquivBaseChange.finrank_eq, Module.finrank_baseChange]

end QuotientModule

/-! ### Invariance of the ranks -/

/-- If `S ⧸ I` is nontrivial, the rank of a free summand `T` does not depend on the normal
decomposition. -/
theorem finrank_T_eq [Nontrivial (S ⧸ I)] (D D' : M₁.NormalDecomposition I)
    [Module.Free S D.T] [Module.Free S D'.T] :
    finrank S D.T = finrank S D'.T := by
  let := D.isTorsionBySet_quotient.module
  rw [← D.finrank_quotient, D'.finrank_quotient]

/-- The ranks of `L` and `T` add up to the rank of `M`. -/
theorem finrank_L_add_finrank_T [StrongRankCondition S] [Module.Free S D.L] [Module.Finite S D.L]
    [Module.Free S D.T] [Module.Finite S D.T] :
    finrank S D.L + finrank S D.T = finrank S M := by
  rw [← (prodEquivOfIsCompl _ _ D.isCompl).finrank_eq, Module.finrank_prod]

/-- If `S ⧸ I` is nontrivial and the summands are finite free, the rank of the summand `L` does
not depend on the normal decomposition. -/
theorem finrank_L_eq [Nontrivial (S ⧸ I)] (D D' : M₁.NormalDecomposition I)
    [Module.Free S D.L] [Module.Finite S D.L] [Module.Free S D.T] [Module.Finite S D.T]
    [Module.Free S D'.L] [Module.Finite S D'.L] [Module.Free S D'.T] [Module.Finite S D'.T] :
    finrank S D.L = finrank S D'.L := by
  have : Nontrivial S := (Ideal.Quotient.mk I).domain_nontrivial
  have h := D.finrank_L_add_finrank_T
  have h' := D'.finrank_L_add_finrank_T
  have hT := finrank_T_eq D D'
  omega

/-- For `x ∈ M₁` and a basis of `T`, the coordinates of the `T`-component of `x` along `L` lie
in `I`. -/
theorem repr_projectionOnto_T_mem {κ : Type*} (bT : Basis κ S D.T) {x : M} (hx : x ∈ M₁)
    (k : κ) : bT.repr (D.T.projectionOnto D.L D.isCompl.symm x) k ∈ I := by
  refine bT.mem_smul_top_iff.mp ?_ k
  rw [← D.comap_subtype_T_eq, mem_comap, subtype_apply, coe_projectionOnto_apply]
  exact D.smul_T_le (D.mem_iff.mp hx)

/-- Every `y ∈ M` is the sum of its coordinates in finite bases of `L` and `T`. -/
theorem sum_repr_L_add_sum_repr_T {ι κ : Type*} [Fintype ι] [Fintype κ] (bL : Basis ι S D.L)
    (bT : Basis κ S D.T) (y : M) :
    ∑ i, bL.repr (D.L.projectionOnto D.T D.isCompl y) i • (bL i : M) +
      ∑ k, bT.repr (D.T.projectionOnto D.L D.isCompl.symm y) k • (bT k : M) = y := by
  have hL := congrArg Subtype.val (bL.sum_repr (D.L.projectionOnto D.T D.isCompl y))
  have hT := congrArg Subtype.val (bT.sum_repr (D.T.projectionOnto D.L D.isCompl.symm y))
  push_cast at hL hT
  rw [hL, hT, coe_projectionOnto_apply, coe_projectionOnto_apply,
    projection_add_projection_eq_self]

/-- Two semilinear maps out of `M₁` are equal as soon as they agree on `L` and on the products
`a t` with `a ∈ I` and `t ∈ T`, which generate `M₁ = L ⊕ I T`. -/
theorem linearMap_ext {R N : Type*} [Semiring R] {τ : S →+* R} [AddCommMonoid N] [Module R N]
    {f g : M₁ →ₛₗ[τ] N} (hL : ∀ x (hx : x ∈ D.L), f ⟨x, D.L_le hx⟩ = g ⟨x, D.L_le hx⟩)
    (hT : ∀ a ∈ I, ∀ t ∈ D.T, ∀ h : a • t ∈ M₁, f ⟨a • t, h⟩ = g ⟨a • t, h⟩) : f = g := by
  have key : M₁ ≤ (LinearMap.eqLocus f g).map M₁.subtype :=
    D.eq_sup.le.trans <| sup_le (fun x hx ↦ ⟨⟨x, D.L_le hx⟩, hL x hx, rfl⟩) <|
      smul_le.2 fun a ha t ht ↦
        ⟨⟨a • t, D.smul_T_le (smul_mem_smul ha ht)⟩, hT a ha t ht _, rfl⟩
  ext x
  obtain ⟨y, hy, hyx⟩ := key x.property
  obtain rfl : y = x := Subtype.ext hyx
  exact hy

/-! ### The dual normal decomposition -/

/-- A functional vanishing on `T` with values in `I` lies in `I T^⊥`, for `M` finite projective:
with a dual basis `x = ∑ⱼ φⱼ(x) bⱼ`, it is `∑ⱼ χ(bⱼ) (φⱼ ∘ π_L)`. -/
private theorem mem_smul_dualAnnihilator_T [Module.Finite S M] [Module.Projective S M]
    {χ : Dual S M} (hχ : χ ∈ D.T.dualAnnihilator) (hI : ∀ x, χ x ∈ I) :
    χ ∈ I • D.T.dualAnnihilator := by
  obtain ⟨n, b, φ, hb⟩ := TauCeti.exists_sum_dual_smul_eq (R := S) (M := M)
  have hχ' (x : M) : χ (D.T.projection D.L D.isCompl.symm x) = 0 :=
    (mem_dualAnnihilator χ).1 hχ _ (projection_apply_mem _ x)
  have : χ = ∑ j, χ (b j) • (φ j ∘ₗ D.L.projection D.T D.isCompl) := by
    ext x
    conv_lhs => rw [← projection_add_projection_eq_self D.isCompl x, map_add, hχ', add_zero,
      ← hb (D.L.projection D.T D.isCompl x)]
    simp [mul_comm]
  rw [this]
  refine sum_mem fun j _ ↦ smul_mem_smul (hI _) ((mem_dualAnnihilator _).2 fun x hx ↦ ?_)
  simp [projection_apply_of_mem_right D.isCompl hx]

/-- **The dual normal decomposition.** For `M` finite projective, a normal decomposition
`M = L ⊕ T`, `M₁ = L ⊕ I T` gives the normal decomposition `M^* = L^⊥ ⊕ T^⊥`,
`M₁^∨ = L^⊥ ⊕ I T^⊥` of the dual filtration `M₁^∨ = {φ | φ M₁ ⊆ I}`. The roles of the summands
are exchanged: `L^⊥` is the dual of `T` and `T^⊥` the dual of `L`
(`Submodule.dualAnnihilatorEquivOfIsCompl`). -/
def dual [Module.Finite S M] [Module.Projective S M] :
    (M₁.dualFiltration I).NormalDecomposition I where
  L := D.L.dualAnnihilator
  T := D.T.dualAnnihilator
  isCompl := isCompl_dualAnnihilator _ _ D.isCompl
  eq_sup := by
    refine le_antisymm (fun φ hφ ↦ ?_) (sup_le (fun φ hφ x hx ↦ ?_) ?_)
    · rw [← φ.comp_id, ← projection_add_projection_eq_id D.isCompl.symm, LinearMap.comp_add]
      refine add_mem_sup ((mem_dualAnnihilator _).2 fun x hx ↦ ?_)
        (D.mem_smul_dualAnnihilator_T ((mem_dualAnnihilator _).2 fun x hx ↦ ?_) fun x ↦
          hφ _ (D.L_le (projection_apply_mem _ x)))
      · simp [projection_apply_of_mem_right D.isCompl.symm hx]
      · simp [projection_apply_of_mem_right D.isCompl hx]
    · obtain ⟨l, hl, y, hy, rfl⟩ := mem_sup.1 (D.eq_sup_smul_top ▸ hx)
      rw [map_add, (mem_dualAnnihilator φ).1 hφ l hl, zero_add]
      exact (smul_le (P := Submodule.comap φ I)).2
        (fun a ha z _ ↦ by simpa using I.mul_mem_right (φ z) ha) hy
    · exact (smul_mono_right _ le_top).trans (smul_top_le_dualFiltration M₁ I)

@[simp]
theorem dual_L [Module.Finite S M] [Module.Projective S M] : D.dual.L = D.L.dualAnnihilator :=
  (rfl)

@[simp]
theorem dual_T [Module.Finite S M] [Module.Projective S M] : D.dual.T = D.T.dualAnnihilator :=
  (rfl)

include D in
/-- **Biduality of the dual filtration.** For `M` finite projective, an element `x` lies in `M₁`
exactly when `φ x ∈ I` for every `φ` in the dual filtration `M₁^∨`. -/
theorem mem_iff_forall_mem_dualFiltration [Module.Finite S M] [Module.Projective S M] {x : M} :
    x ∈ M₁ ↔ ∀ φ ∈ M₁.dualFiltration I, φ x ∈ I := by
  refine ⟨fun hx φ hφ ↦ hφ x hx, fun h ↦ D.mem_iff.2 ?_⟩
  -- with a dual basis `y = ∑ⱼ sⱼ(y) bⱼ`, the `T`-component of `x` is `∑ⱼ sⱼ(π_T x) π_T(bⱼ)`,
  -- which lies in `I T` since `sⱼ ∘ π_T ∈ L^⊥ ⊆ M₁^∨`
  obtain ⟨n, b, s, hb⟩ := TauCeti.exists_sum_dual_smul_eq (R := S) (M := M)
  have hs (j : Fin n) : s j (D.T.projection D.L D.isCompl.symm x) ∈ I :=
    h _ <| D.dual.L_le <| D.dual_L ▸ (mem_dualAnnihilator (s j ∘ₗ _)).2 fun y hy ↦ by
      simp [projection_apply_of_mem_right D.isCompl.symm hy]
  rw [← D.projection_T_projection_T x,
    ← hb (D.T.projection D.L D.isCompl.symm x), map_sum]
  exact sum_mem fun j _ ↦ by
    simpa using smul_mem_smul (hs j) (projection_apply_mem D.isCompl.symm (b j))

/-! ### Maps preserving the distinguished submodule -/

variable {M' : Type w} [AddCommGroup M'] [Module S M'] {M₁' : Submodule S M'}

/-- A linear map carries `M₁` into a submodule `N ⊇ I M'` exactly when it carries `L` into `N`. -/
theorem le_comap_iff_L_le {N : Submodule S M'} (hN : I • ⊤ ≤ N) (f : M →ₗ[S] M') :
    M₁ ≤ N.comap f ↔ D.L ≤ N.comap f := by
  refine ⟨D.L_le.trans, fun h ↦ ?_⟩
  rw [D.eq_sup_smul_top]
  refine sup_le h (smul_le.mpr fun r hr x _ ↦ ?_)
  rw [mem_comap, map_smul]
  exact hN (smul_mem_smul hr mem_top)

/-- **Block criterion.** For normal decompositions `M = L ⊕ T` and `M' = L' ⊕ T'`, a linear map
`f : M → M'` carries `M₁` into `M₁'` exactly when its block `L → T'` (the `T'`-component along
`L'` of `f` restricted to `L`) takes values in `I T'`. -/
theorem le_comap_iff (D' : M₁'.NormalDecomposition I) (f : M →ₗ[S] M') :
    M₁ ≤ M₁'.comap f ↔ ∀ x ∈ D.L, D'.T.projection D'.L D'.isCompl.symm (f x) ∈ I • D'.T := by
  rw [D.le_comap_iff_L_le D'.smul_top_le]
  exact forall₂_congr fun _ _ ↦ D'.mem_iff

/-- **Block criterion in coordinates.** For bases of `L` and of `T'`, a linear map `f : M → M'`
carries `M₁` into `M₁'` exactly when every entry of the matrix of its block `L → T'` lies in
`I`. -/
theorem le_comap_iff_toMatrix_mem (D' : M₁'.NormalDecomposition I) {ι κ : Type*} [Fintype ι]
    [Finite κ] [DecidableEq ι] (bL : Basis ι S D.L) (bT' : Basis κ S D'.T) (f : M →ₗ[S] M') :
    M₁ ≤ M₁'.comap f ↔ ∀ k i, LinearMap.toMatrix bL bT'
      (D'.T.projectionOnto D'.L D'.isCompl.symm ∘ₗ f ∘ₗ D.L.subtype) k i ∈ I := by
  set g := D'.T.projectionOnto D'.L D'.isCompl.symm ∘ₗ f ∘ₗ D.L.subtype
  have hg (x : D.L) : (g x : M') = D'.T.projection D'.L D'.isCompl.symm (f x) :=
    coe_projectionOnto_apply _ _
  have key : M₁ ≤ M₁'.comap f ↔ ⊤ ≤ (I • (⊤ : Submodule S D'.T)).comap g := by
    rw [D.le_comap_iff D']
    refine ⟨fun h x _ ↦ ?_, fun h x hx ↦ ?_⟩
    · rw [mem_comap, mem_smul_top_iff, hg]
      exact h x x.property
    · have h' := h (mem_top (x := ⟨x, hx⟩))
      rwa [mem_comap, mem_smul_top_iff, hg] at h'
  rw [key, ← bL.span_eq, span_le]
  simp_rw [Set.range_subset_iff, SetLike.mem_coe, mem_comap, bT'.mem_smul_top_iff,
    LinearMap.toMatrix_apply]
  exact forall_comm

end NormalDecomposition

/-! ### Existence of normal decompositions -/

/-- **Existence of normal decompositions.** Let `I` lie in the Jacobson radical of `S` (as for the
ideal of a frame) and let `M` be finite free. If `M ⧸ I M = N ⊕ Q` with `N` and `Q` free over
`S ⧸ I` on bases indexed by `ι` and `κ`, then the preimage of `N` in `M` has a normal decomposition
`M = L ⊕ T` with `L` and `T` free over `S` on bases indexed by `ι` and `κ`. -/
theorem exists_normalDecomposition_comap_mkQ [Module.Free S M] [Module.Finite S M] {I : Ideal S}
    (hI : I ≤ Ring.jacobson S) {N Q : Submodule (S ⧸ I) (M ⧸ I • (⊤ : Submodule S M))}
    (hNQ : IsCompl N Q) {ι κ : Type*} (bN : Basis ι (S ⧸ I) N)
    (bQ : Basis κ (S ⧸ I) Q) :
    ∃ D : ((N.restrictScalars S).comap (I • (⊤ : Submodule S M)).mkQ).NormalDecomposition I,
      Nonempty (Basis ι S D.L) ∧ Nonempty (Basis κ S D.T) := by
  classical
  set P := (I • ⊤ : Submodule S M)
  choose l hl using fun i ↦ P.mkQ_surjective (bN i : M ⧸ P)
  choose t ht using fun k ↦ P.mkQ_surjective (bQ k : M ⧸ P)
  -- `bN` and `bQ` assemble to a basis of `M ⧸ I M`; its lift `Sum.elim l t` is a basis of `M`.
  let B : Basis (ι ⊕ κ) (S ⧸ I) (M ⧸ P) := (bN.prod bQ).map (prodEquivOfIsCompl N Q hNQ)
  let bM := Basis.liftOfLeJacobson hI B (Sum.elim l t)
    (by rintro (i | k) <;> simp [B, ← hl, ← ht])
  have hbM : ⇑bM = Sum.elim l t := Basis.coe_liftOfLeJacobson _ _ _ _
  have hl' : LinearIndependent S l := by
    simpa [hbM] using bM.linearIndependent.comp _ Sum.inl_injective
  have ht' : LinearIndependent S t := by
    simpa [hbM] using bM.linearIndependent.comp _ Sum.inr_injective
  have hLT : IsCompl (span S (Set.range l)) (span S (Set.range t)) := by
    have h := bM.linearIndependent.isCompl_span_image bM.span_eq Set.isCompl_range_inl_range_inr
    rwa [hbM, ← Set.range_comp, ← Set.range_comp, Sum.elim_comp_inl, Sum.elim_comp_inr] at h
  have hN : (span S (Set.range l)).map P.mkQ = N.restrictScalars S := by
    rw [map_mkQ_span_eq_restrictScalars_span (w := N.subtype ∘ bN) hl, Set.range_comp,
      ← map_span, bN.span_eq, map_top, range_subtype]
  refine ⟨NormalDecomposition.ofIsCompl hLT ?_, ⟨Basis.span hl'⟩, ⟨Basis.span ht'⟩⟩
  rw [← hN, comap_map_mkQ, sup_comm]

end Submodule

namespace TauCeti

open CategoryTheory Submodule

variable {S : Type u} [CommRing S]

/-- A *normal pair* over `(S, I)`: a module `M` with a submodule `M₁` that has a normal
decomposition `M = L ⊕ T`, `M₁ = L ⊕ I T`, whose summands `L` and `T` are finite free. The
decomposition is not part of the data. -/
structure NormalPair (I : Ideal S) where
  /-- The underlying module `M`. -/
  carrier : Type v
  [addCommGroup : AddCommGroup carrier]
  [module : Module S carrier]
  /-- The distinguished submodule `M₁`. -/
  submodule : Submodule S carrier
  /-- `M₁` has a normal decomposition with finite free summands. -/
  exists_normalDecomposition : ∃ D : submodule.NormalDecomposition I,
    Module.Free S D.L ∧ Module.Finite S D.L ∧ Module.Free S D.T ∧ Module.Finite S D.T

attribute [instance] NormalPair.addCommGroup NormalPair.module

namespace NormalPair

variable {I : Ideal S}

instance : CoeSort (NormalPair.{u, v} I) (Type v) :=
  ⟨carrier⟩

instance (X : NormalPair.{u, v} I) : Module.Free S X := by
  obtain ⟨D, _, _, _, _⟩ := X.exists_normalDecomposition
  exact .of_equiv (prodEquivOfIsCompl _ _ D.isCompl)

instance (X : NormalPair.{u, v} I) : Module.Finite S X := by
  obtain ⟨D, _, _, _, _⟩ := X.exists_normalDecomposition
  exact .equiv (prodEquivOfIsCompl _ _ D.isCompl)

/-- The distinguished submodule of a normal pair contains `I M`. -/
theorem smul_top_le (X : NormalPair.{u, v} I) : I • (⊤ : Submodule S X) ≤ X.submodule :=
  X.exists_normalDecomposition.choose.smul_top_le

/-- A morphism of normal pairs: a linear map carrying `M₁` into `M₁'`. -/
@[ext]
structure Hom (X Y : NormalPair.{u, v} I) where
  /-- The underlying linear map `M → M'`. -/
  toLinearMap : X →ₗ[S] Y
  /-- The linear map carries `M₁` into `M₁'`. -/
  le_comap : X.submodule ≤ Y.submodule.comap toLinearMap

instance : Category (NormalPair.{u, v} I) where
  Hom := Hom
  id X := ⟨LinearMap.id, fun _ hx ↦ hx⟩
  comp f g := ⟨g.toLinearMap ∘ₗ f.toLinearMap, fun _ hx ↦ g.le_comap (f.le_comap hx)⟩

/-- Two morphisms of normal pairs with the same underlying linear map are equal. -/
@[ext]
theorem hom_ext {X Y : NormalPair.{u, v} I} {f g : X ⟶ Y} (h : f.toLinearMap = g.toLinearMap) :
    f = g :=
  Hom.ext h

@[simp]
theorem id_toLinearMap (X : NormalPair.{u, v} I) : Hom.toLinearMap (𝟙 X) = LinearMap.id :=
  (rfl)

@[simp]
theorem comp_toLinearMap {X Y Z : NormalPair.{u, v} I} (f : X ⟶ Y) (g : Y ⟶ Z) :
    (f ≫ g).toLinearMap = g.toLinearMap ∘ₗ f.toLinearMap :=
  (rfl)

variable (I) in
/-- The forgetful functor `(M, M₁) ↦ M` from normal pairs to modules. -/
@[expose, simps]
def forget : NormalPair.{u, v} I ⥤ ModuleCat.{v} S where
  obj X := ModuleCat.of S X
  map f := ModuleCat.ofHom f.toLinearMap

end NormalPair

end TauCeti
