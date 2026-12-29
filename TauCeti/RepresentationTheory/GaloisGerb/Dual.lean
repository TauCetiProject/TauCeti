/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RepresentationTheory.GaloisGerb.Basic
public import TauCeti.Algebra.Module.GradedModule.Dual.Basic

/-!
# Duals of gerb representations

The contragredient action transports the value of a functional by the image of the
extension element in the Galois group. The dual weight `x` pairs only with weight
`-x` of the original representation. This gives the object needed for rigidity.

## Main declarations

* `GroupExtension.GerbRep.dual` constructs the dual representation.
* `GroupExtension.GerbRep.dual_smul_apply_smul` computes the transported pairing.

## References

* Tau Ceti roadmap, Kottwitz gerbs and global isocrystals, §2.2.
-/

public section

open TauCeti

namespace GroupExtension.GerbRep

variable {F K X E : Type*} [Field F] [Field K] [Algebra F K] [AddCommGroup X] [Group E]
    {S : GroupExtension (Multiplicative X →* Kˣ) E (K ≃ₐ[F] K)}
    [DecidableEq X] {ρ : Representation ℤ (K ≃ₐ[F] K) X} (V : GerbRep S ρ)

-- Expose the carrier so that dual vectors can be applied to vectors of V.
/-- The dual gerb representation with contragredient action and opposite weights. -/
@[expose] noncomputable def dual : GerbRep S ρ := by
  letI := MulSemiringAction.compHom K S.rightHom
  let D := Module.Dual K V.toEquivariant
  let act (a : E) (φ : D) : D :=
    { toFun := fun v ↦ a • φ (a⁻¹ • v)
      map_add' := by intros; simp only [smul_add, map_add]
      map_smul' := by
        intro c v
        rw [smul_distrib_smul, map_smul, smul_eq_mul, smul_mul', smul_inv_smul]
        rfl }
  letI : SMul E D := ⟨act⟩
  have act_apply (a : E) (φ : D) (v : V.toEquivariant) :
      (a • φ) v = a • φ (a⁻¹ • v) := rfl
  letI : DistribMulAction E D :=
    { one_smul := by intro φ; ext v; simp [act_apply]
      mul_smul := by intro a b φ; ext v; simp [act_apply, mul_smul]
      smul_zero := by
        intro a
        exact LinearMap.ext fun _ ↦ (smul_zero a : a • (0 : K) = 0)
      smul_add := by
        intro a φ ψ
        ext v
        exact smul_add a (φ (a⁻¹ • v)) (ψ (a⁻¹ • v)) }
  letI : SMulDistribClass E K D := ⟨by
    intro a c φ
    ext v
    exact smul_mul' a c (φ (a⁻¹ • v))⟩
  refine ⟨EquivariantModuleCat.of K E D, inferInstance,
    V.grading.dual (V.grading.finite_dualPiece_ne_bot V.grading.finite_piece_ne_bot), ?_, ?_⟩
  · intro x d φ hφ
    rw [InternalGrading.dual_piece] at hφ
    apply LinearMap.ext
    intro v
    -- Unfold the local action on the bundled carrier.
    change S.rightHom (S.inl d) (φ ((S.inl d)⁻¹ • v)) = (d (.ofAdd x) : K) • φ v
    rw [S.rightHom_inl, AlgEquiv.one_apply, ← map_inv]
    induction v using DirectSum.Decomposition.inductionOn V.grading.piece with
    | zero => simp
    | add v w hv hw => simp only [smul_add, map_add, hv, hw]
    | @homogeneous y v =>
      rw [V.inl_smul y _ _ v.property, map_smul]
      by_cases hy : y = -x
      · subst y
        rw [ofAdd_neg, map_inv, inv_apply, inv_inv]
      · rw [(V.grading.mem_dualPiece_iff x φ).mp hφ y v v.property hy, smul_zero, smul_zero]
  · intro a x φ hφ
    rw [InternalGrading.dual_piece] at hφ ⊢
    refine (V.grading.mem_dualPiece_iff _ _).mpr fun y v hv hy ↦ ?_
    have hne : ρ (S.rightHom a⁻¹) y ≠ -x := by
      intro h
      apply hy
      simpa only [map_inv, Representation.self_inv_apply, map_neg] using
        congrArg (ρ (S.rightHom a)) h
    rw [act_apply]
    rw [(V.grading.mem_dualPiece_iff x φ).mp hφ _ _ (V.smul_mem a⁻¹ y v hv) hne, smul_zero]

/-- Weight `x` consists of functionals supported on the original weight `-x`. -/
@[simp] theorem dual_piece (x : X) :
    V.dual.grading.piece x = V.grading.dualPiece x :=
  V.grading.dual_piece (V.grading.finite_dualPiece_ne_bot V.grading.finite_piece_ne_bot) x

/-- Evaluation after the contragredient action. -/
theorem dual_smul_apply (a : E) (φ : V.dual.toEquivariant) (v : V.toEquivariant) :
    Module.Dual.eval K V.toEquivariant v (a • φ) =
      S.rightHom a (Module.Dual.eval K V.toEquivariant (a⁻¹ • v) φ) :=
  (rfl)

/-- Acting simultaneously on a functional and a vector transports the pairing. -/
theorem dual_smul_apply_smul (a : E) (φ : V.dual.toEquivariant) (v : V.toEquivariant) :
    Module.Dual.eval K V.toEquivariant (a • v) (a • φ) =
      S.rightHom a (Module.Dual.eval K V.toEquivariant v φ) := by
  rw [dual_smul_apply, inv_smul_smul]

end GroupExtension.GerbRep
