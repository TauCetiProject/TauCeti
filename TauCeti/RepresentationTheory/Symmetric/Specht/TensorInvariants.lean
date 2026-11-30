/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RepresentationTheory.Symmetric.Specht.Complex
public import TauCeti.RepresentationTheory.Invariants
public import TauCeti.RepresentationTheory.Symmetric.Specht.SelfDual
import TauCeti.RepresentationTheory.Simple.Basic

/-!
# Diagonal invariants of tensor products of complex Specht modules

The tensor product of two complex Specht modules has no invariants for the diagonal symmetric
group unless their shapes agree. In the equal-shape case the invariant line has a canonical
generator: the inverse tensor of the complex-bilinear tabloid pairing. This is the contraction
that selects matching shapes when applying Schur–Weyl duality to two tensor powers.

For the use of diagonal symmetric-group invariants in rectangular polynomial duality, see
R. Howe, *Perspectives on invariant theory*, §2.1. The pairing is the scalar extension
of the tabloid pairing in `spechtModuleBaseChangeEquivDual`, read through the identification
`spechtModuleℂEquivBaseChange` of the complex Specht module with `ℂ ⊗[ℚ] S^μ`.
-/

public noncomputable section

namespace TauCeti

open Module TensorProduct
open _root_.Representation

variable {n : ℕ}

section Transport

variable {G : Type*} {W : Type} [Group G] [AddCommGroup W] [Module ℂ W] [FiniteDimensional ℂ W]
  {X : FDRep ℂ G} {σ : _root_.Representation ℂ G W}

/-- An equality `X = FDRep.of σ` identifies the representation carried by `X` with `σ`. -/
private def equivOfEqOf (h : X = FDRep.of σ) : _root_.Representation.Equiv X.ρ σ := by
  subst h
  exact .refl _

/-- Transport of a self-duality of `σ` along an equality `X = FDRep.of σ`. -/
private def equivDualOfEqOf (h : X = FDRep.of σ) (F : _root_.Representation.Equiv σ (dual σ)) :
    _root_.Representation.Equiv X.ρ (dual X.ρ) := by
  subst h
  exact F

/-- The transported self-duality pairs two vectors as `F` pairs their transports. -/
private theorem equivDualOfEqOf_apply (h : X = FDRep.of σ)
    (F : _root_.Representation.Equiv σ (dual σ)) (x y : X) :
    equivDualOfEqOf h F x y = F (equivOfEqOf h x) (equivOfEqOf h y) := by
  subst h
  rfl

end Transport

/-- The complex Specht module carries the scalar extension of the rational Specht
representation (`TauCeti.spechtModuleℂ_def`), as an equivalence of representations. -/
def spechtModuleℂEquivBaseChange (μ : n.Partition) :
    _root_.Representation.Equiv (spechtModuleℂ μ).ρ
      (_root_.Representation.baseChange ℂ (spechtModule (R := ℚ) μ).ρ) :=
  equivOfEqOf (spechtModuleℂ_def μ)

/-- The complex-bilinear tabloid pairing identifies the complex Specht module with its dual. It
is `spechtModuleBaseChangeEquivDual` read through `spechtModuleℂEquivBaseChange`
(`spechtModuleℂEquivDual_apply`). -/
def spechtModuleℂEquivDual (μ : n.Partition) :
    _root_.Representation.Equiv (spechtModuleℂ μ).ρ (dual (spechtModuleℂ μ).ρ) :=
  equivDualOfEqOf (spechtModuleℂ_def μ) (spechtModuleBaseChangeEquivDual (R := ℚ) ℂ μ)

/-- The complex pairing is the scalar extension of the tabloid pairing, read through the
identification of the complex Specht module with `ℂ ⊗[ℚ] S^μ`. -/
theorem spechtModuleℂEquivDual_apply (μ : n.Partition) (x y : spechtModuleℂ μ) :
    spechtModuleℂEquivDual μ x y =
      spechtModuleBaseChangeEquivDual (R := ℚ) ℂ μ (spechtModuleℂEquivBaseChange μ x)
        (spechtModuleℂEquivBaseChange μ y) :=
  equivDualOfEqOf_apply _ _ x y

/-- On pure tensors the complex pairing is the tabloid pairing: `a ⊗ v` and `b ⊗ w` pair to
`a * b * B(v, w)`. -/
@[simp] theorem spechtModuleℂEquivDual_symm_tmul (μ : n.Partition) (a b : ℂ)
    (v w : spechtModule (R := ℚ) μ) :
    spechtModuleℂEquivDual μ ((spechtModuleℂEquivBaseChange μ).symm (a ⊗ₜ v))
        ((spechtModuleℂEquivBaseChange μ).symm (b ⊗ₜ w)) =
      a * b * algebraMap ℚ ℂ (spechtModuleForm μ v w) := by
  rw [spechtModuleℂEquivDual_apply, _root_.Representation.Equiv.apply_symm_apply,
    _root_.Representation.Equiv.apply_symm_apply, spechtModuleBaseChangeEquivDual_tmul]

/-- Contraction against the first Specht factor, equivariant for the diagonal action. -/
def spechtTensorEquivLinHom (μ ν : n.Partition) :
    _root_.Representation.Equiv (tprod (spechtModuleℂ μ).ρ (spechtModuleℂ ν).ρ)
      (linHom (spechtModuleℂ μ).ρ (spechtModuleℂ ν).ρ) :=
  ((spechtModuleℂEquivDual μ).tprod (.refl _)).trans (.dualTensorHom _ _)

/-- On a pure tensor, contraction pairs the first factor with the input and scales the second. -/
@[simp] theorem spechtTensorEquivLinHom_tmul (μ ν : n.Partition)
    (v x : spechtModuleℂ μ) (w : spechtModuleℂ ν) :
    spechtTensorEquivLinHom μ ν (v ⊗ₜ[ℂ] w) x = spechtModuleℂEquivDual μ v x • w := by
  simp [spechtTensorEquivLinHom]

/-- The diagonal fixed subspace has dimension one for equal shapes and dimension zero otherwise. -/
theorem finrank_invariants_tprod_spechtModuleℂ (μ ν : n.Partition) :
    finrank ℂ (invariants (tprod (spechtModuleℂ μ).ρ (spechtModuleℂ ν).ρ)) =
      if μ = ν then 1 else 0 := by
  rw [(spechtTensorEquivLinHom μ ν).invariantsLinearEquiv.finrank_eq,
    (linHom.invariantsEquivFDRepHom _ _).finrank_eq, FDRep.finrank_hom_simple_simple]
  by_cases h : μ = ν <;> simp [h]

/-- A tensor product of distinct complex Specht modules has no nonzero diagonal invariants. -/
theorem invariants_tprod_spechtModuleℂ_eq_bot {μ ν : n.Partition} (h : μ ≠ ν) :
    invariants (tprod (spechtModuleℂ μ).ρ (spechtModuleℂ ν).ρ) = ⊥ :=
  Submodule.finrank_eq_zero.mp (by simp [finrank_invariants_tprod_spechtModuleℂ, h])

/-- The canonical invariant tensor of the complex Specht module, corresponding under contraction
by the tabloid pairing to the identity endomorphism. -/
def spechtInvariantTensor (μ : n.Partition) :
    invariants (tprod (spechtModuleℂ μ).ρ (spechtModuleℂ μ).ρ) :=
  ⟨(spechtTensorEquivLinHom μ μ).symm LinearMap.id, by
    apply (spechtTensorEquivLinHom μ μ).apply_mem_invariants_iff.mp
    rw [_root_.Representation.Equiv.apply_symm_apply]
    intro g
    rw [linHom_apply, LinearMap.id_comp, ← Module.End.mul_eq_comp, ← map_mul,
      mul_inv_cancel, map_one, Module.End.one_eq_id]⟩

/-- Contraction of the canonical invariant tensor is the identity map. -/
@[simp] theorem spechtTensorEquivLinHom_spechtInvariantTensor (μ : n.Partition) :
    spechtTensorEquivLinHom μ μ (spechtInvariantTensor μ) = LinearMap.id :=
  _root_.Representation.Equiv.apply_symm_apply _ _

/-- The canonical invariant tensor is nonzero, since its contraction is the identity of the
nonzero complex Specht module. -/
theorem spechtInvariantTensor_ne_zero (μ : n.Partition) :
    (spechtInvariantTensor μ : spechtModuleℂ μ ⊗[ℂ] spechtModuleℂ μ) ≠ 0 := by
  intro h
  have he := spechtTensorEquivLinHom_spechtInvariantTensor μ
  rw [h, map_zero] at he
  have hirr : _root_.Representation.IsIrreducible (spechtModuleℂ μ).ρ :=
    (FDRep.simple_iff_isIrreducible _).mp inferInstance
  have := hirr.nontrivial
  exact one_ne_zero (α := Module.End ℂ (spechtModuleℂ μ)) he.symm

/-- The canonical invariant tensor spans the diagonal fixed space. -/
theorem invariants_tprod_spechtModuleℂ_eq_span_singleton (μ : n.Partition) :
    invariants (tprod (spechtModuleℂ μ).ρ (spechtModuleℂ μ).ρ) =
      ℂ ∙ (spechtInvariantTensor μ : spechtModuleℂ μ ⊗[ℂ] spechtModuleℂ μ) := by
  symm
  apply Submodule.eq_of_le_of_finrank_le ((Submodule.span_singleton_le_iff_mem _ _).mpr
    (spechtInvariantTensor μ).property)
  simp [finrank_invariants_tprod_spechtModuleℂ,
    finrank_span_singleton (spechtInvariantTensor_ne_zero μ)]

/-- In any finite basis, the canonical invariant tensor pairs the basis vectors with their
preimages under the tabloid duality. The formula is independent of the chosen basis. -/
theorem spechtInvariantTensor_eq_sum {ι : Type*} [Fintype ι] (μ : n.Partition)
    (b : Basis ι ℂ (spechtModuleℂ μ)) :
    (spechtInvariantTensor μ : spechtModuleℂ μ ⊗[ℂ] spechtModuleℂ μ) =
      ∑ i, (spechtModuleℂEquivDual μ).symm (b.coord i) ⊗ₜ[ℂ] b i := by
  refine (spechtTensorEquivLinHom μ μ).injective (?_ : spechtTensorEquivLinHom μ μ _ = _)
  rw [spechtTensorEquivLinHom_spechtInvariantTensor, map_sum]
  ext x
  simp only [LinearMap.id_apply, LinearMap.sum_apply,
    _root_.Representation.Equiv.toLinearEquiv_apply,
    _root_.Representation.Equiv.coe_toIntertwiningMap, spechtTensorEquivLinHom_tmul,
    _root_.Representation.Equiv.apply_symm_apply,
    Basis.coord_apply, Basis.sum_repr]

end TauCeti
