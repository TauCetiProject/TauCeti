/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RepresentationTheory.GaloisGerb.Tensor.Coevaluation
public import TauCeti.RepresentationTheory.GaloisGerb.Tensor.Evaluation
public import TauCeti.RepresentationTheory.GaloisGerb.Tensor.Symmetric
public import Mathlib.CategoryTheory.Monoidal.Rigid.OfEquivalence
public import TauCeti.Algebra.Category.ModuleCat.FiniteProjective.Dualizable

/-!
# Rigidity of gerb representations

The contragredient representation, with weights negated, is both a right and a left
dual. The graded evaluation and coevaluation give the right pairing. The braiding
reverses the tensor factors for the left pairing. The faithful monoidal functor to
vector spaces detects both triangle identities.

The construction follows the faithful functor argument of
`TauCeti.Algebra.Category.ModuleCat.FiniteProjective.Rigid` (at revision
20ae8a5501ee5723520886dcce0052971b6901a7), using Mathlib's
`CategoryTheory.ExactPairing.ofFaithful`. Here the tensor comparison transports
the diagonal semilinear action to the ordinary tensor product.
-/

public section

noncomputable section

open CategoryTheory TauCeti Functor.LaxMonoidal Functor.OplaxMonoidal
open scoped MonoidalCategory TensorProduct

namespace GroupExtension.GerbRep

universe f k x e

variable {F : Type f} {K : Type k} {X : Type x} {E : Type e}
    [Field F] [Field K] [Algebra F K] [AddCommGroup X] [Group E]
    {S : GroupExtension (Multiplicative X →* Kˣ) E (K ≃ₐ[F] K)}
    [DecidableEq X] {ρ : Representation ℤ (K ≃ₐ[F] K) X}
    (V : GerbRep.{f, k, x, e, k} S ρ)

/-- The graded evaluation and coevaluation exhibit the contragredient as a right dual. -/
instance exactPairing : ExactPairing V V.dual := by
  letI := MulSemiringAction.compHom K S.rightHom
  let G := forgetToEquivariant.{f, k, x, e, k} S ρ ⋙ EquivariantModuleCat.forget K E
  let M := ModuleCat.of K V.toEquivariant
  letI : ExactPairing (G.obj V) (G.obj V.dual) := ModuleCat.exactPairingDual M
  refine ExactPairing.ofFaithful G V.evaluation V.coevaluation ?_ ?_
  · apply (cancel_epi (μ G V.dual V)).mp
    rw [← Category.assoc, Functor.Monoidal.μ_δ, Category.id_comp]
    -- The composite sends the bundled tensor unit to the scalar module K.
    erw [forgetToEquivariant_comp_forget_ε S ρ, Category.comp_id]
    apply ModuleCat.MonoidalCategory.tensor_ext
    intro φ v
    rw [ModuleCat.hom_comp, LinearMap.comp_apply]
    -- Forgetting keeps the underlying linear map and the dual has carrier M →ₗ[K] K.
    erw [forgetToEquivariant_comp_forget_μ_tmul V.dual V φ v]
    exact (V.evaluation_tmul φ v).trans (ModuleCat.evaluation_dual_tmul M φ v).symm
  · have hμ : (μ G V V.dual).hom =
        (SemilinearTensor.equiv K V.toEquivariant
          (Module.Dual K V.toEquivariant) K).symm.toLinearMap := by
      apply TensorProduct.ext
      apply LinearMap.ext₂
      intro v φ
      exact (forgetToEquivariant_comp_forget_μ_tmul V V.dual v φ).trans
        (SemilinearTensor.equiv_symm_tmul K (R := K) (v : V.toEquivariant)
          (φ : Module.Dual K V.toEquivariant)).symm
    -- Identify the image of the tensor unit with K for evaluation at one.
    erw [forgetToEquivariant_comp_forget_η S ρ, Category.id_comp]
    apply ModuleCat.hom_ext
    apply LinearMap.ext_ring
    erw [ModuleCat.hom_comp, LinearMap.comp_apply, hμ]
    -- The unit has carrier K. Both tensors represent the identity of M.
    erw [V.coevaluation_apply (1 : K), one_smul]
    apply congrArg (SemilinearTensor.equiv K V.toEquivariant (Module.Dual K V.toEquivariant) K).symm
    apply (TensorProduct.comm K M (Module.Dual K M)).injective
    apply dualTensorHom_bijective.1
    exact (dualTensorHom_comm_coevaluationTensor K M).trans
      (ModuleCat.dualTensorHom_comm_coevaluation_dual M).symm

instance : HasRightDual V where
  rightDual := V.dual

/-- Finite-dimensional gerb representations form a rigid symmetric monoidal category. -/
instance : RigidCategory (GerbRep.{f, k, x, e, k} S ρ) where
  leftDual _ := BraidedCategory.hasLeftDualOfHasRightDual

@[simp] theorem rightDual_eq : Vᘁ = V.dual := (rfl)

@[simp] theorem leftDual_eq : (ᘁV : GerbRep S ρ) = V.dual := (rfl)

/-- The categorical evaluation for the chosen right dual is the graded evaluation. -/
theorem evaluation_eq : ε_ V Vᘁ = V.evaluation := (rfl)

/-- The categorical coevaluation for the chosen right dual is the graded coevaluation. -/
theorem coevaluation_eq : η_ V Vᘁ = V.coevaluation := (rfl)

/-- The left evaluation swaps the factors before graded evaluation. -/
theorem evaluation_leftDual_eq :
    ε_ (ᘁV) V = (braiding V V.dual).hom ≫ V.evaluation := (rfl)

/-- The left coevaluation swaps the factors after graded coevaluation. -/
theorem coevaluation_leftDual_eq :
    η_ (ᘁV) V = V.coevaluation ≫ (braiding V.dual V).inv := (rfl)

-- Keep the generic triangle identities available. Simplify only after applying the maps.
@[simp↓] theorem evaluation_rightDual_tmul (φ : V.dual.toEquivariant) (v : V.toEquivariant) :
    letI := MulSemiringAction.compHom K S.rightHom
    (ε_ V Vᘁ).hom.hom (SemilinearTensor.tmul K φ v) =
      DFunLike.coe (F := Module.Dual K V.toEquivariant) φ v :=
  V.evaluation_tmul φ v

@[simp↓] theorem coevaluation_rightDual_apply (a : K) :
    letI := MulSemiringAction.compHom K S.rightHom
    (η_ V Vᘁ).hom.hom a = a •
      (SemilinearTensor.equiv K V.toEquivariant (Module.Dual K V.toEquivariant) K).symm
        (coevaluationTensor K V.toEquivariant) :=
  V.coevaluation_apply a

@[simp↓] theorem evaluation_leftDual_tmul (v : V.toEquivariant) (φ : V.dual.toEquivariant) :
    letI := MulSemiringAction.compHom K S.rightHom
    (ε_ (ᘁV) V).hom.hom (SemilinearTensor.tmul K v φ) =
      DFunLike.coe (F := Module.Dual K V.toEquivariant) φ v := by
  let := MulSemiringAction.compHom K S.rightHom
  rw [evaluation_leftDual_eq, comp_hom, EquivariantModuleCat.comp_hom]
  -- The carrier of V ⊗ ᘁV is the semilinear tensor with the contragredient.
  erw [LinearMap.comp_apply, braiding_hom_tmul V V.dual v φ]
  exact V.evaluation_tmul φ v

@[simp↓] theorem coevaluation_leftDual_apply (a : K) :
    letI := MulSemiringAction.compHom K S.rightHom
    (η_ (ᘁV) V).hom.hom a = a • SemilinearTensor.comm K V.toEquivariant V.dual.toEquivariant
      ((SemilinearTensor.equiv K V.toEquivariant (Module.Dual K V.toEquivariant) K).symm
        (coevaluationTensor K V.toEquivariant)) := by
  let := MulSemiringAction.compHom K S.rightHom
  rw [coevaluation_leftDual_eq, braiding_inv, comp_hom, EquivariantModuleCat.comp_hom,
    braiding_hom_hom_hom]
  -- The tensor unit has carrier K, and the graded swap acts on the semilinear tensor.
  erw [LinearMap.comp_apply, V.coevaluation_apply a, LinearEquiv.coe_toLinearMap]
  exact map_smul (SemilinearTensor.comm K V.toEquivariant V.dual.toEquivariant) a _

end GroupExtension.GerbRep
