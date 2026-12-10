/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.NumberTheory.MulChar.Basic
public import Mathlib.RepresentationTheory.Basic
public import TauCeti.LinearAlgebra.Matrix.GeneralLinearGroup.UpperTriangular.Block.Character

/-!
# Parahoric types

Let `R` be a local ring with residue field `k`, `ι` a finite index type, and `σ` a representation
of `GL_ι(R)` on `W`. A vector `v` has the **parahoric type** `(ψ, χ, F)` for blocks
`b : ι → Fin (s + 1)`, with block `0` numbered by `e : r ↪ ι`, when every `k ∈ GL_ι(R)` whose
reduction is block upper triangular for `b`, with block `0` equal to `x`, sends `v` to
`∏ l, χ l (det k_{l+1}) • ψ (det x) • F x`. Such `k` form the parahoric subgroup
`parahoricSubgroup (OrderDual.toDual ∘ b) (maximalIdeal R)`, by
`TauCeti.comap_generalLinearGroupMap_residue_blockTriangularGroup`.

Parahoric types describe depth-zero vectors: a vector of a parahoric type is fixed by the principal
congruence subgroup (`Representation.HasParahoricType.apply_eq_self_of_map_residue_eq_one`), so
the action of `GL_ι(R)` on it factors through the finite group `GL_ι(k)`, and the type prescribes
the action of the block parabolic subgroup of `GL_ι(k)`.

## Main definitions

* `Representation.HasParahoricType`: `v` has the parahoric type `(ψ, χ, F)` for the blocks `b`
  numbered by `e`.

## Main results

* `Representation.HasParahoricType.F_one`: for a vector `v` with a parahoric type, `F 1 = v`.
* `Representation.HasParahoricType.apply_eq_self_of_map_residue_eq_one`: a vector with a parahoric
  type is fixed by the matrices with trivial reduction.
* `Representation.hasParahoricType_one_iff`: `v` has the trivial type `(1, ∅, fun _ ↦ v)` for the
  one-block decomposition exactly when `GL_ι(R)` fixes `v`.

## References

Adapted from `New.HasParahoricType` (with the step `h_ker` of
`New.HasParahoricType.hasProductLabel`) in
https://github.com/lsernau/grh-lean/blob/72fead102f663d5c7a407964a13dc0cf9d977207/grh/src/Lib/GaloisRep/LocalGlobal/LocalFormTypes.lean
(Apache 2.0, Copyright 2026 Anthropic, PBC). There the group is `GL_n(𝒪_w)` acting on forms
through a split place `w`; here it is `GL_ι(R)` for any local ring `R`.
-/

public section

open IsLocalRing Matrix TauCeti TauCeti.BlockTriangularGroup

namespace Representation

variable {A W R ι r : Type*} [CommSemiring A] [AddCommMonoid W] [Module A W] [CommRing R]
  [IsLocalRing R] [Fintype ι] [DecidableEq ι] [Fintype r] [DecidableEq r] {s : ℕ}

/-- `v` has the **parahoric type** `(ψ, χ, F)`. The function `b` cuts the indices into blocks
`0, …, s`, and `e` numbers block `0`. A matrix `k` whose reduction is block upper triangular for
`b` (that is, `k` lies in `parahoricSubgroup (OrderDual.toDual ∘ b) (maximalIdeal R)`), with
block `0` equal to `x`, sends `v` to `∏ l, χ l (det k_{l+1})` times `ψ (det x)` times `F x`, where
`k_{l+1}` is the reduction of the diagonal block `l + 1` of `k`. -/
structure HasParahoricType (σ : Representation A (GL ι R) W) (v : W) (e : r ↪ ι)
    (b : ι → Fin (s + 1)) (ψ : MulChar (ResidueField R) A) (χ : Fin s → MulChar (ResidueField R) A)
    (F : GL r (ResidueField R) → W) : Prop where
  /-- Block `0` is the image of `e`. -/
  eq_zero_iff_mem_range : ∀ i, b i = 0 ↔ i ∈ Set.range e
  /-- A matrix with block upper triangular reduction and block `0` equal to `x` acts on `v`
  through the characters `χ l` of the other blocks, `ψ` and `F x`. -/
  apply_eq : ∀ (k : GL ι R) (x : GL r (ResidueField R))
    (hk : GeneralLinearGroup.map (residue R) k ∈ blockTriangularGroup _ b),
    (GeneralLinearGroup.map (residue R) k : Matrix ι ι _).submatrix e e = x.val →
    σ k v = ((detProdChar b (Fin.cases 1 fun l ↦ (χ l).toUnitHom) ⟨_, hk⟩ : Aˣ) : A) •
      ψ x.det.val • F x

variable {σ : Representation A (GL ι R) W} {v : W} {e : r ↪ ι} {b : ι → Fin (s + 1)}
  {ψ : MulChar (ResidueField R) A} {χ : Fin s → MulChar (ResidueField R) A}
  {F : GL r (ResidueField R) → W}

/-- A matrix with trivial reduction sends a vector with a parahoric type to `F 1`. -/
private theorem HasParahoricType.apply_eq_of_map_residue_eq_one
    (h : σ.HasParahoricType v e b ψ χ F) {k : GL ι R}
    (hk : GeneralLinearGroup.map (residue R) k = 1) : σ k v = F 1 := by
  have hk' : GeneralLinearGroup.map (residue R) k ∈ blockTriangularGroup _ b := hk ▸ one_mem _
  rw [h.apply_eq k 1 hk' (by simp [hk])]
  simp [show (⟨_, hk'⟩ : blockTriangularGroup _ b) = 1 from Subtype.ext hk]

/-- For a vector `v` with a parahoric type `(ψ, χ, F)`, `F 1 = v`. -/
theorem HasParahoricType.F_one (h : σ.HasParahoricType v e b ψ χ F) : F 1 = v := by
  simpa using (h.apply_eq_of_map_residue_eq_one (k := 1) (map_one _)).symm

/-- A vector with a parahoric type is fixed by every matrix whose reduction is trivial. -/
theorem HasParahoricType.apply_eq_self_of_map_residue_eq_one
    (h : σ.HasParahoricType v e b ψ χ F) {k : GL ι R}
    (hk : GeneralLinearGroup.map (residue R) k = 1) : σ k v = v := by
  rw [h.apply_eq_of_map_residue_eq_one hk, h.F_one]

/-- `v` has the trivial parahoric type `(1, ∅, fun _ ↦ v)` for the one-block decomposition of the
indices exactly when `GL_ι(R)` fixes `v`. -/
@[simp]
theorem hasParahoricType_one_iff :
    σ.HasParahoricType v (Function.Embedding.refl ι) (fun _ ↦ (0 : Fin 1)) 1 Fin.elim0
        (fun _ ↦ v) ↔
      ∀ k, σ k v = v := by
  have hb (k : GL ι R) :
      GeneralLinearGroup.map (residue R) k ∈ blockTriangularGroup _ (fun _ ↦ (0 : Fin 1)) := by
    simp [mem_blockTriangularGroup_iff, BlockTriangular]
  refine ⟨fun h k ↦ ?_, fun h ↦ ⟨by simp, fun k x _ _ ↦ ?_⟩⟩
  · have hk := h.apply_eq k (GeneralLinearGroup.map (residue R) k) (hb k)
      (by rw [Function.Embedding.coe_refl, submatrix_id_id])
    rw [MulChar.one_apply_coe] at hk
    simpa [detProdChar_apply] using hk
  · rw [h k]
    simp [detProdChar_apply, MulChar.one_apply (isUnits_det_units x)]

end Representation
