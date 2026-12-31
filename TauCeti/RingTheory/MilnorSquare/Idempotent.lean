/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Data.Matrix.Pullback
public import TauCeti.LinearAlgebra.Matrix.Idempotent.Basic
public import TauCeti.RingTheory.MilnorSquare.PatchedModule

/-!
# Idempotent matrices for Milnor patches

Let `D = A₁ ×_Q A₂` and `e = diag(1,0)`. Two changes of basis `X` and `Y` over the endpoints
give conjugates of `e` that glue over `D` precisely when the transition `π₂(Y)⁻¹ π₁(X)` is
block diagonal. For transition `diag(u,v)`, the resulting `RingHom.milnorIdempotent` projects
the free module identified with `M(u) × M(v)` onto its first factor. Its image therefore
represents the patch with convention `u π₁(a) = π₂(b)`. These comparisons need no surjectivity
once the changes of basis are given.

The usual lift of `diag(u,u⁻¹)` along the first leg takes `Y = 1`. Allowing both bases to vary
also recovers the patch from an idempotent trivialized at both endpoints, as needed for
Mayer–Vietoris exactness. Changes of basis with transition `diag(u,u⁻¹)` exist for every `u` as
soon as one leg is surjective, and a morphism of squares carries the idempotent of `X` and `Y` to
the idempotent of their images.

## Main definitions

* `RingHom.milnorIdempotent`: the glued idempotent.
* `RingHom.patchedSubgroupEquivRangeMilnorIdempotent`: its image is the patch `M(u)`.

## Main results

* `RingHom.exists_unitsMap_eq_mul_fromBlocksGL_inv`: changes of basis with transition
  `diag(u,u⁻¹)` exist when one leg is surjective.
* `RingHom.milnorIdempotent_map_pullbackMap`: naturality in morphisms of squares.

## References

* J. Milnor, *Introduction to Algebraic K-Theory*, §§2–3.
* C. A. Weibel, *The K-book*, Chapter I, Patching Theorem 2.7.
-/

public section

noncomputable section

open Matrix TauCeti

namespace RingHom

variable {A₁ A₂ Q : Type*} [Ring A₁] [Ring A₂] [Ring Q]
  (π₁ : A₁ →+* Q) (π₂ : A₂ →+* Q)
  {n m : Type*} [Fintype n] [DecidableEq n] [Fintype m] [DecidableEq m]
  (X : GL (n ⊕ m) A₁) (Y : GL (n ⊕ m) A₂)

/-- Two conjugates of the first block projection agree over the common ring exactly when
the transition matrix is block diagonal. -/
theorem map_conj_fromBlocks_one_zero_eq_iff :
    (X.val * fromBlocks 1 0 0 0 * X⁻¹.val).map π₁ =
      (Y.val * fromBlocks 1 0 0 0 * Y⁻¹.val).map π₂ ↔
    ∃ (u : GL n Q) (v : GL m Q), Units.map π₁.mapMatrix.toMonoidHom X =
      Units.map π₂.mapMatrix.toMonoidHom Y * fromBlocksGL (u, v) := by
  let P := Units.map π₁.mapMatrix.toMonoidHom X
  let R := Units.map π₂.mapMatrix.toMonoidHom Y
  let e : Matrix (n ⊕ m) (n ⊕ m) Q := fromBlocks 1 0 0 0
  suffices P.val * e * P⁻¹.val = R.val * e * R⁻¹.val ↔
      ∃ (u : GL n Q) (v : GL m Q), P = R * fromBlocksGL (u, v) by
    simpa [P, R, e, Matrix.map_mul, fromBlocks_map, ← map_inv] using this
  constructor
  · intro h
    have hc : (R⁻¹ * P).val * e = e * (R⁻¹ * P).val := by
      have he := congrArg (fun z ↦ R⁻¹.val * (z * P.val)) h
      simpa [mul_assoc] using he
    have hmem : R⁻¹ * P ∈ fromBlocksGL.range := by
      rw [mem_range_fromBlocksGL_iff]
      exact ⟨by simpa [e, toBlocks₁₂_mul] using congrArg toBlocks₁₂ hc.symm,
        by simpa [e, toBlocks₂₁_mul] using congrArg toBlocks₂₁ hc⟩
    obtain ⟨⟨u, v⟩, huv⟩ := hmem
    exact ⟨u, v, by rw [huv, mul_inv_cancel_left]⟩
  · rintro ⟨u, v, h⟩
    have hc : (fromBlocksGL (u, v)).val * e = e * (fromBlocksGL (u, v)).val := by
      simp [e, fromBlocks_multiply]
    rw [h, _root_.mul_inv_rev, Units.val_mul, Units.val_mul, mul_assoc _ _ e, hc]
    simp only [mul_assoc, Units.mul_inv_cancel_left]

variable {π₁ π₂} in
/-- With one surjective leg, every `u ∈ GLₙ(Q)` admits changes of basis over the endpoints with
transition matrix `diag(u,u⁻¹)`: the elementary matrix `diag(u,u⁻¹)` lifts along that leg. -/
theorem exists_unitsMap_eq_mul_fromBlocksGL_inv
    (h : Function.Surjective π₁ ∨ Function.Surjective π₂) (u : GL n Q) :
    ∃ (X : GL (n ⊕ n) A₁) (Y : GL (n ⊕ n) A₂), Units.map π₁.mapMatrix.toMonoidHom X =
      Units.map π₂.mapMatrix.toMonoidHom Y * fromBlocksGL (u, u⁻¹) := by
  rcases h with h₁ | h₂
  · obtain ⟨X, -, hX⟩ :=
      π₁.exists_mem_elementarySubgroup_unitsMap_mapMatrix_eq_fromBlocksGL_inv h₁ u
    exact ⟨X, 1, by rw [map_one, one_mul, hX]⟩
  · obtain ⟨Y, -, hY⟩ :=
      π₂.exists_mem_elementarySubgroup_unitsMap_mapMatrix_eq_fromBlocksGL_inv h₂ u
    exact ⟨1, Y⁻¹, by rw [map_one, map_inv, hY, inv_mul_cancel]⟩

variable {π₁ π₂ X Y} {u : GL n Q} {v : GL m Q}
  (h : Units.map π₁.mapMatrix.toMonoidHom X =
    Units.map π₂.mapMatrix.toMonoidHom Y * fromBlocksGL (u, v))

variable (π₁ π₂) in
/-- The idempotent over the pullback with components `X diag(1,0) X⁻¹` and `Y diag(1,0) Y⁻¹`
for a block diagonal transition `π₂(Y)⁻¹ π₁(X) = diag(u,v)`. -/
def milnorIdempotent :
    Matrix (n ⊕ m) (n ⊕ m) (π₁.pullback π₂) :=
  (π₁.pullbackMatrixEquiv π₂).symm
    ⟨(X.val * fromBlocks 1 0 0 0 * X⁻¹.val, Y.val * fromBlocks 1 0 0 0 * Y⁻¹.val),
      by exact (map_conj_fromBlocks_one_zero_eq_iff π₁ π₂ X Y).2 ⟨u, v, h⟩⟩

@[simp↓] -- Rewrite before simp unfolds the projection into a composition.
theorem milnorIdempotent_map_fst :
    (milnorIdempotent π₁ π₂ h).map (π₁.pullbackFst π₂) =
      X.val * fromBlocks 1 0 0 0 * X⁻¹.val := by
  ext i j
  simp [milnorIdempotent]

@[simp↓] -- Rewrite before simp unfolds the projection into a composition.
theorem milnorIdempotent_map_snd :
    (milnorIdempotent π₁ π₂ h).map (π₁.pullbackSnd π₂) =
      Y.val * fromBlocks 1 0 0 0 * Y⁻¹.val := by
  ext i j
  simp [milnorIdempotent]

section Naturality

variable {A₁' A₂' Q' : Type*} [Ring A₁'] [Ring A₂'] [Ring Q']
  {π₁' : A₁' →+* Q'} {π₂' : A₂' →+* Q'}

/-- A morphism of squares carries changes of basis with transition matrix `diag(u,v)` to changes
of basis whose transition matrix is the image of `diag(u,v)`. -/
theorem unitsMap_eq_mul_fromBlocksGL_map (φ₁ : A₁ →+* A₁') (φ₂ : A₂ →+* A₂') (ψ : Q →+* Q')
    (h₁ : π₁'.comp φ₁ = ψ.comp π₁) (h₂ : π₂'.comp φ₂ = ψ.comp π₂)
    (h : Units.map π₁.mapMatrix.toMonoidHom X =
      Units.map π₂.mapMatrix.toMonoidHom Y * fromBlocksGL (u, v)) :
    Units.map π₁'.mapMatrix.toMonoidHom (Units.map φ₁.mapMatrix.toMonoidHom X) =
      Units.map π₂'.mapMatrix.toMonoidHom (Units.map φ₂.mapMatrix.toMonoidHom Y) *
        fromBlocksGL (Units.map ψ.mapMatrix.toMonoidHom u,
          Units.map ψ.mapMatrix.toMonoidHom v) := by
  have e₁ (i j) : π₁' (φ₁ (X.val i j)) = ψ (π₁ (X.val i j)) := DFunLike.congr_fun h₁ _
  have e₂ (i j) : π₂' (φ₂ (Y.val i j)) = ψ (π₂ (Y.val i j)) := DFunLike.congr_fun h₂ _
  have := congrArg (Units.map ψ.mapMatrix.toMonoidHom) h
  rw [map_mul] at this
  convert this using 1
  · ext i j; simp [e₁]
  · congr 1
    · ext i j; simp [e₂]
    · ext (i | i) (j | j) <;> simp

/-- **Naturality of the Milnor idempotent**: the map of fibre products induced by a morphism of
squares carries the idempotent of the changes of basis `X` and `Y` to that of their images. -/
theorem milnorIdempotent_map_pullbackMap (φ₁ : A₁ →+* A₁') (φ₂ : A₂ →+* A₂') (ψ : Q →+* Q')
    (h₁ : π₁'.comp φ₁ = ψ.comp π₁) (h₂ : π₂'.comp φ₂ = ψ.comp π₂)
    (h : Units.map π₁.mapMatrix.toMonoidHom X =
      Units.map π₂.mapMatrix.toMonoidHom Y * fromBlocksGL (u, v)) :
    (milnorIdempotent π₁ π₂ h).map (π₁.pullbackMap π₂ π₁' π₂' φ₁ φ₂ ψ h₁ h₂) =
      milnorIdempotent π₁' π₂' (unitsMap_eq_mul_fromBlocksGL_map φ₁ φ₂ ψ h₁ h₂ h) := by
  -- Compare the two projections: both sides are conjugates of `diag(1,0)`.
  apply matrix_pullback_ext
  · rw [milnorIdempotent_map_fst, Matrix.map_map, ← coe_comp, pullbackFst_comp_pullbackMap,
      coe_comp, ← Matrix.map_map, milnorIdempotent_map_fst]
    simp [Matrix.map_mul, fromBlocks_map, ← map_inv]
  · rw [milnorIdempotent_map_snd, Matrix.map_map, ← coe_comp, pullbackSnd_comp_pullbackMap,
      coe_comp, ← Matrix.map_map, milnorIdempotent_map_snd]
    simp [Matrix.map_mul, fromBlocks_map, ← map_inv]

end Naturality

/-- The two conjugate projections give an idempotent over the fibre product. -/
theorem isIdempotentElem_milnorIdempotent : IsIdempotentElem (milnorIdempotent π₁ π₂ h) := by
  apply IsIdempotentElem.map _ (π₁.pullbackMatrixEquiv π₂).symm
  exact Subtype.ext (Prod.ext
    ((idempotentEquivalent_conj (IsIdempotentElem.one.fromBlocks_zero₁₂_zero₂₁ .zero) X)
      |>.isIdempotentElem_right.eq)
    ((idempotentEquivalent_conj (IsIdempotentElem.one.fromBlocks_zero₁₂_zero₂₁ .zero) Y)
      |>.isIdempotentElem_right.eq))

/-- Identify the sum of the two patches with the ambient free right module by the given
changes of basis. -/
private def patchSumEquiv :
    (π₁.patchedSubgroup π₂ u × π₁.patchedSubgroup π₂ v) ≃ₗ[(π₁.pullback π₂)ᵐᵒᵖ]
      (n ⊕ m → π₁.pullback π₂) :=
  (patchedSubgroupProdEquiv π₁ π₂ u v).trans <|
    (patchedSubgroupEquivOfMul π₁ π₂ X Y (u' := 1) (by rw [one_mul, h])).trans <|
      (patchedSubgroupOneEquiv π₁ π₂ _).trans <|
        .piCongrRight fun _ ↦ (MulOpposite.opLinearEquiv (π₁.pullback π₂)ᵐᵒᵖ).symm

private theorem patchSumEquiv_fst (x : π₁.patchedSubgroup π₂ u) (y : π₁.patchedSubgroup π₂ v) :
    π₁.pullbackFst π₂ ∘ patchSumEquiv h (x, y) =
      X.val *ᵥ Sum.elim x.val.1 y.val.1 := by
  ext i
  simp [patchSumEquiv]

private theorem patchSumEquiv_snd (x : π₁.patchedSubgroup π₂ u) (y : π₁.patchedSubgroup π₂ v) :
    π₁.pullbackSnd π₂ ∘ patchSumEquiv h (x, y) =
      Y.val *ᵥ Sum.elim x.val.2 y.val.2 := by
  ext i
  simp [patchSumEquiv]

private theorem milnorIdempotent_mulVec_patchSumEquiv
    (x : π₁.patchedSubgroup π₂ u) (y : π₁.patchedSubgroup π₂ v) :
    milnorIdempotent π₁ π₂ h *ᵥ patchSumEquiv h (x, y) = patchSumEquiv h (x, 0) := by
  have he₁ := funext ((π₁.pullbackFst π₂).map_mulVec (milnorIdempotent π₁ π₂ h)
    (patchSumEquiv h (x, y)))
  have he₂ := funext ((π₁.pullbackSnd π₂).map_mulVec (milnorIdempotent π₁ π₂ h)
    (patchSumEquiv h (x, y)))
  rw [milnorIdempotent_map_fst, patchSumEquiv_fst] at he₁
  rw [milnorIdempotent_map_snd, patchSumEquiv_snd] at he₂
  rw [mulVec_mulVec, mul_assoc, Units.inv_mul, mul_one, ← mulVec_mulVec] at he₁ he₂
  simp only [fromBlocks_mulVec, Sum.elim_comp_inl, one_mulVec, zero_mulVec, add_zero] at he₁ he₂
  exact funext fun i ↦ Subtype.ext (Prod.ext
    (congrFun (he₁.trans (patchSumEquiv_fst h x 0).symm) i)
    (congrFun (he₂.trans (patchSumEquiv_snd h x 0).symm) i))

/-- The column range of the Milnor idempotent is the patched module of the first block of
the transition matrix. -/
def patchedSubgroupEquivRangeMilnorIdempotent :
    π₁.patchedSubgroup π₂ u ≃ₗ[(π₁.pullback π₂)ᵐᵒᵖ]
      LinearMap.range ((milnorIdempotent π₁ π₂ h).mulVecBilin
        (π₁.pullback π₂) (π₁.pullback π₂)ᵐᵒᵖ) := by
  let f := (patchSumEquiv h).toLinearMap ∘ₗ LinearMap.inl _ _ _
  refine (LinearEquiv.ofInjective f
    ((patchSumEquiv h).injective.comp LinearMap.inl_injective)).trans
      (LinearEquiv.ofEq _ _ ?_)
  ext z
  simp only [LinearMap.mem_range, mulVecBilin_apply]
  constructor
  · rintro ⟨a, ha⟩
    refine ⟨patchSumEquiv h (a, 0), ?_⟩
    rw [milnorIdempotent_mulVec_patchSumEquiv]
    exact ha
  · rintro ⟨w, hw⟩
    obtain ⟨⟨a, b⟩, rfl⟩ := (patchSumEquiv h).surjective w
    rw [milnorIdempotent_mulVec_patchSumEquiv] at hw
    exact ⟨a, hw⟩

private theorem patchedSubgroupEquivRangeMilnorIdempotent_val
    (x : π₁.patchedSubgroup π₂ u) :
    (patchedSubgroupEquivRangeMilnorIdempotent h x).val = patchSumEquiv h (x, 0) :=
  (rfl)

/-- In the ambient free module the patch embeds by extending each component by zero and
applying the corresponding change of basis. -/
@[simp]
theorem coe_patchedSubgroupEquivRangeMilnorIdempotent_apply
    (x : π₁.patchedSubgroup π₂ u) (i : n ⊕ m) :
    ((patchedSubgroupEquivRangeMilnorIdempotent h x).val i : A₁ × A₂) =
      ((X.val *ᵥ Sum.elim x.val.1 0) i, (Y.val *ᵥ Sum.elim x.val.2 0) i) := by
  rw [patchedSubgroupEquivRangeMilnorIdempotent_val]
  exact Prod.ext (congrFun (patchSumEquiv_fst h x 0) i) (congrFun (patchSumEquiv_snd h x 0) i)

/-- The inverse reads off the first block in each of the two local bases. -/
@[simp]
theorem coe_patchedSubgroupEquivRangeMilnorIdempotent_symm_apply
    (z : LinearMap.range ((milnorIdempotent π₁ π₂ h).mulVecBilin
      (π₁.pullback π₂) (π₁.pullback π₂)ᵐᵒᵖ)) :
    ((patchedSubgroupEquivRangeMilnorIdempotent h).symm z).val =
      ((X⁻¹.val *ᵥ (π₁.pullbackFst π₂ ∘ z.val)) ∘ Sum.inl,
       (Y⁻¹.val *ᵥ (π₁.pullbackSnd π₂ ∘ z.val)) ∘ Sum.inl) := by
  obtain ⟨x, rfl⟩ := (patchedSubgroupEquivRangeMilnorIdempotent h).surjective z
  rw [LinearEquiv.symm_apply_apply, patchedSubgroupEquivRangeMilnorIdempotent_val,
    patchSumEquiv_fst, patchSumEquiv_snd]
  simp [mulVec_mulVec]

end RingHom
