/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RingTheory.Idempotents.Module

/-!
# Idempotent summands of modules over a split algebra

The idempotents `(1, 0)` and `(0, 1)` split a module over `F × F` into two `F`-modules.
`TauCeti.splitSummandEquiv` gives the corresponding coordinates, and
`TauCeti.splitSummandHomEquiv` identifies linear maps over `F × F` with pairs of
`F`-linear maps between the corresponding summands.
-/

public section

open scoped Pointwise

namespace TauCeti

variable {F V : Type*} [CommRing F] [AddCommGroup V] [Module (F × F) V]
  [Module F V] [IsScalarTower F (F × F) V]

variable (F V) in
/-- The first idempotent summand of a module over the split algebra `F × F`. -/
abbrev splitFst : Submodule F V := ((1, 0) : F × F) • ⊤

variable (F V) in
/-- The second idempotent summand of a module over the split algebra `F × F`. -/
abbrev splitSnd : Submodule F V := ((0, 1) : F × F) • ⊤

/-- The first idempotent summand consists of the vectors fixed by `(1, 0)`. -/
theorem mem_splitFst_iff {v : V} : v ∈ splitFst F V ↔ ((1, 0) : F × F) • v = v :=
  IsIdempotentElem.mem_smul_top_iff_smul_eq_self (by
    ext <;> simp)

/-- The second idempotent summand consists of the vectors fixed by `(0, 1)`. -/
theorem mem_splitSnd_iff {v : V} : v ∈ splitSnd F V ↔ ((0, 1) : F × F) • v = v :=
  IsIdempotentElem.mem_smul_top_iff_smul_eq_self (by
    ext <;> simp)

variable (F V) in
/-- The two idempotent projections give coordinates on a module over the split algebra. -/
def splitSummandEquiv : V ≃ₗ[F] splitFst F V × splitSnd F V :=
  have he : IsIdempotentElem ((1, 0) : F × F) := isIdempotentElem_iff.mpr (by ext <;> simp)
  he.smulTopProdEquiv (by ext <;> simp)

/-- The first projection acts by the first idempotent. -/
@[simp]
theorem coe_splitSummandEquiv_fst (v : V) :
    ((splitSummandEquiv F V v).1 : V) = ((1, 0) : F × F) • v := by
  simp [splitSummandEquiv]

/-- The second projection acts by the second idempotent. -/
@[simp]
theorem coe_splitSummandEquiv_snd (v : V) :
    ((splitSummandEquiv F V v).2 : V) = ((0, 1) : F × F) • v := by
  simp [splitSummandEquiv]

/-- The inverse adds the two summand vectors. -/
@[simp]
theorem splitSummandEquiv_symm_apply (x : splitFst F V) (y : splitSnd F V) :
    (splitSummandEquiv F V).symm (x, y) = (x : V) + (y : V) := by
  simp [splitSummandEquiv]

/-- In idempotent coordinates, each scalar component acts on its own summand. -/
@[simp]
theorem splitSummandEquiv_smul (a : F × F) (v : V) :
    splitSummandEquiv F V (a • v) =
      (a.1 • (splitSummandEquiv F V v).1, a.2 • (splitSummandEquiv F V v).2) := by
  apply Prod.ext <;> apply Subtype.ext
  all_goals
    simp only [coe_splitSummandEquiv_fst, coe_splitSummandEquiv_snd, SetLike.val_smul]
    rw [← IsScalarTower.algebraMap_smul (R := F) (A := F × F), smul_smul, smul_smul]
    congr 1
    ext <;> simp

variable {W : Type*} [AddCommGroup W] [Module (F × F) W] [Module F W]
  [IsScalarTower F (F × F) W]

private def splitSummandLift
    (p : (splitFst F V →ₗ[F] splitFst F W) × (splitSnd F V →ₗ[F] splitSnd F W)) :
    V →ₗ[F × F] W where
  toFun v := (splitSummandEquiv F W).symm (p.1.prodMap p.2 (splitSummandEquiv F V v))
  map_add' _ _ := by simp only [map_add]
  map_smul' a v := by
    apply (splitSummandEquiv F W).injective
    simp only [LinearEquiv.apply_symm_apply, splitSummandEquiv_smul, LinearMap.prodMap_apply,
      map_smul, RingHom.id_apply]

private theorem splitSummandEquiv_splitSummandLift
    (p : (splitFst F V →ₗ[F] splitFst F W) × (splitSnd F V →ₗ[F] splitSnd F W)) (v : V) :
    splitSummandEquiv F W (splitSummandLift p v) =
      (p.1 (splitSummandEquiv F V v).1, p.2 (splitSummandEquiv F V v).2) := by
  simp [splitSummandLift, -splitSummandEquiv_symm_apply]

private theorem splitSummandEquiv_map (X : V →ₗ[F × F] W) (v : V) :
    splitSummandEquiv F W (X v) =
      (smulTopMap F (1, 0) X (splitSummandEquiv F V v).1,
        smulTopMap F (0, 1) X (splitSummandEquiv F V v).2) := by
  apply Prod.ext <;> apply Subtype.ext <;> simp

/-- Linear maps over the split algebra are pairs of linear maps on its idempotent summands.
The inverse restricts a map to each summand. -/
def splitSummandHomEquiv :
    ((splitFst F V →ₗ[F] splitFst F W) × (splitSnd F V →ₗ[F] splitSnd F W)) ≃ₗ[F]
      (V →ₗ[F × F] W) where
  toFun := splitSummandLift
  invFun X := (smulTopMap F (1, 0) X, smulTopMap F (0, 1) X)
  map_add' p q := LinearMap.ext fun v ↦ (splitSummandEquiv F W).injective <| by
    simp [splitSummandEquiv_splitSummandLift]
  map_smul' c p := LinearMap.ext fun v ↦ (splitSummandEquiv F W).injective <| by
    simp [splitSummandEquiv_splitSummandLift]
  right_inv X := LinearMap.ext fun v ↦ (splitSummandEquiv F W).injective <| by
    rw [splitSummandEquiv_splitSummandLift, splitSummandEquiv_map X]
  left_inv p := by
    have h (z : splitFst F V × splitSnd F V) :
        (smulTopMap F (1, 0) (splitSummandLift p) z.1,
          smulTopMap F (0, 1) (splitSummandLift p) z.2) = (p.1 z.1, p.2 z.2) := by
      have hz := splitSummandEquiv_map (splitSummandLift p) ((splitSummandEquiv F V).symm z)
      rw [splitSummandEquiv_splitSummandLift, LinearEquiv.apply_symm_apply] at hz
      exact hz.symm
    exact Prod.ext (LinearMap.ext fun x ↦ congrArg Prod.fst (h (x, 0)))
      (LinearMap.ext fun y ↦ congrArg Prod.snd (h (0, y)))

/-- A split-linear map assembled from two blocks applies them componentwise. -/
@[simp]
theorem splitSummandEquiv_splitSummandHomEquiv_apply
    (p : (splitFst F V →ₗ[F] splitFst F W) × (splitSnd F V →ₗ[F] splitSnd F W)) (v : V) :
    splitSummandEquiv F W (splitSummandHomEquiv p v) =
      (p.1 (splitSummandEquiv F V v).1, p.2 (splitSummandEquiv F V v).2) :=
  splitSummandEquiv_splitSummandLift p v

/-- The two inverse Hom coordinates are the restrictions to the idempotent summands. -/
@[simp]
theorem splitSummandHomEquiv_symm_apply (X : V →ₗ[F × F] W) :
    splitSummandHomEquiv.symm X = (smulTopMap F (1, 0) X, smulTopMap F (0, 1) X) := by
  simp [splitSummandHomEquiv]

end TauCeti
