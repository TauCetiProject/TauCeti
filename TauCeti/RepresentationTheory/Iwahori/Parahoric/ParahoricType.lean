/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.NumberTheory.MulChar.Basic
public import Mathlib.RepresentationTheory.Basic
public import TauCeti.LinearAlgebra.Matrix.GeneralLinearGroup.Equivalence
public import TauCeti.LinearAlgebra.Matrix.GeneralLinearGroup.UpperTriangular.Block.Character

/-!
# Parahoric types

Let `R` be a local ring with residue field `k`, `ι` a finite index type, and `σ` a representation
of `GL_ι(R)` on `W`. Blocks `b : ι → Fin (s + 1)` give the parahoric subgroup of the `g ∈ GL_ι(R)`
whose reduction is block upper triangular for `b`, i.e. `parahoricSubgroup (OrderDual.toDual ∘ b)
(maximalIdeal R)`. With block `0` numbered by `e : r ↪ ι`, `v` has the **parahoric type**
`(ψ, χ, F)` when each such `g` with block `0` equal to `x` sends `v` to
`∏ l, χ l (det g_{l+1}) • ψ (det x) • F x`.

Parahoric types describe depth-zero vectors: a vector of a parahoric type is fixed by the principal
congruence subgroup (`Representation.HasParahoricType.apply_eq_self_of_map_residue_eq_one`), so
the action of `GL_ι(R)` on it factors through `GL_ι(k)` (a finite group when `k` is finite), and
the type prescribes the action of the block parabolic subgroup of `GL_ι(k)`.

## Main definitions

* `TauCeti.BlockTriangularGroup.reindexDiagBlockZero`: block `0`, numbered by `e`.
* `Representation.HasParahoricType`: `v` has the parahoric type `(ψ, χ, F)`.

## Main results

* `Representation.HasParahoricType.apply_eq_of_mem`: the action law for a parahoric element.
* `Representation.HasParahoricType.F_one`: for a vector `v` with a parahoric type, `F 1 = v`.
* `Representation.HasParahoricType.apply_eq_self_of_map_residue_eq_one`: a vector with a parahoric
  type is fixed by the matrices with trivial reduction.
* `Representation.hasParahoricType_one_iff_forall_mem_parahoricSubgroup`: the trivial type means
  fixed by the parahoric subgroup; `Representation.hasParahoricType_one_iff` is one block.

## References

Adapted from `New.HasParahoricType` (with the step `h_ker` of
`New.HasParahoricType.hasProductLabel`) in
https://github.com/lsernau/grh-lean/blob/72fead102f663d5c7a407964a13dc0cf9d977207/grh/src/Lib/GaloisRep/LocalGlobal/LocalFormTypes.lean
(Apache 2.0, Copyright 2026 Anthropic, PBC). There the group is `GL_n(𝒪_w)` acting on forms
through a split place `w`; here it is `GL_ι(R)` for any local ring `R`.
-/

public section

open IsLocalRing Matrix TauCeti TauCeti.BlockTriangularGroup

variable {A W R ι r : Type*} [CommSemiring A] [AddCommMonoid W] [Module A W] [CommRing R]
  [IsLocalRing R] [Fintype ι] [DecidableEq ι] [Fintype r] [DecidableEq r] {s : ℕ}
  {e : r ↪ ι} {b : ι → Fin (s + 1)}

namespace TauCeti.BlockTriangularGroup

/-- Block `0` of a block upper triangular invertible matrix, with its indices numbered by `e`. -/
def reindexDiagBlockZero {K : Type*} [CommRing K] (he : ∀ i, b i = 0 ↔ i ∈ Set.range e) :
    blockTriangularGroup K b →* GL r K :=
  (((Equiv.subtypeEquivRight he).trans e.toEquivRange.symm).reindexGL K).toMonoidHom.comp
    (diagBlock b 0)

/-- Block `0`, numbered by `e`, is the submatrix along `e`. -/
theorem coe_reindexDiagBlockZero {K : Type*} [CommRing K] (he : ∀ i, b i = 0 ↔ i ∈ Set.range e)
    (g : blockTriangularGroup K b) :
    (reindexDiagBlockZero he g : Matrix r r K) = ((g : GL ι K) : Matrix ι ι K).submatrix e e := by
  ext i j
  simp [reindexDiagBlockZero, toSquareBlock_def]

end TauCeti.BlockTriangularGroup

namespace Representation

/-- `v` has the **parahoric type** `(ψ, χ, F)`. The function `b` cuts the indices into blocks
`0, …, s`, and `e` numbers block `0`. A matrix `k` whose reduction is block upper triangular for
`b`, so that `k` lies in `parahoricSubgroup (OrderDual.toDual ∘ b) (maximalIdeal R)`, and whose
reduced block `0`, numbered by `e`, is `x`, sends `v` to `∏ l, χ l (det k_{l+1})` times
`ψ (det x)` times `F x`, where `k_{l+1}` is the reduced diagonal block `l + 1` of `k`. -/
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
    σ k v = ((detProdCharOn b (Finset.univ.erase 0) (fun a ↦
      (χ (Fin.pred a.val (Finset.ne_of_mem_erase a.property))).toUnitHom) ⟨_, hk⟩ : Aˣ) : A) •
      ψ x.det.val • F x

variable {σ : Representation A (GL ι R) W} {v : W} {ψ : MulChar (ResidueField R) A}
  {χ : Fin s → MulChar (ResidueField R) A} {F : GL r (ResidueField R) → W}

/-- The action law of a parahoric type for a matrix `k` with block upper triangular reduction,
with `x` the reduced block `0` of `k`. -/
theorem HasParahoricType.apply_eq_of_mem (h : σ.HasParahoricType v e b ψ χ F) (k : GL ι R)
    (hk : GeneralLinearGroup.map (residue R) k ∈ blockTriangularGroup _ b) :
    σ k v = ((detProdCharOn b (Finset.univ.erase 0) (fun a ↦
      (χ (Fin.pred a.val (Finset.ne_of_mem_erase a.property))).toUnitHom) ⟨_, hk⟩ : Aˣ) : A) •
      ψ (reindexDiagBlockZero h.eq_zero_iff_mem_range ⟨_, hk⟩).det.val •
        F (reindexDiagBlockZero h.eq_zero_iff_mem_range ⟨_, hk⟩) :=
  h.apply_eq k _ hk (coe_reindexDiagBlockZero h.eq_zero_iff_mem_range ⟨_, hk⟩).symm

/-- A matrix with trivial reduction sends a vector with a parahoric type to `F 1`. -/
private theorem HasParahoricType.apply_eq_of_map_residue_eq_one
    (h : σ.HasParahoricType v e b ψ χ F) {k : GL ι R}
    (hk : GeneralLinearGroup.map (residue R) k = 1) : σ k v = F 1 := by
  have hk' : GeneralLinearGroup.map (residue R) k ∈ blockTriangularGroup _ b := hk ▸ one_mem _
  have hone : (⟨_, hk'⟩ : blockTriangularGroup _ b) = 1 := Subtype.ext hk
  rw [h.apply_eq k 1 hk' (by simp [hk])]
  simp [hone]

/-- For a vector `v` with a parahoric type `(ψ, χ, F)`, `F 1 = v`. -/
@[grind →] theorem HasParahoricType.F_one (h : σ.HasParahoricType v e b ψ χ F) : F 1 = v := by
  simpa using (h.apply_eq_of_map_residue_eq_one (k := 1) (map_one _)).symm

/-- A vector with a parahoric type is fixed by every matrix whose reduction is trivial. -/
@[grind →]
theorem HasParahoricType.apply_eq_self_of_map_residue_eq_one
    (h : σ.HasParahoricType v e b ψ χ F) {k : GL ι R}
    (hk : GeneralLinearGroup.map (residue R) k = 1) : σ k v = v := by
  rw [h.apply_eq_of_map_residue_eq_one hk, h.F_one]

/-- The reduction of `k` is block upper triangular for `b` exactly when `k` lies in the parahoric
subgroup of `b`. -/
private theorem map_residue_mem_blockTriangularGroup_iff {k : GL ι R} :
    GeneralLinearGroup.map (residue R) k ∈ blockTriangularGroup _ b ↔
      k ∈ parahoricSubgroup (OrderDual.toDual ∘ b) (maximalIdeal R) := by
  simp [mem_blockTriangularGroup_iff, BlockTriangular, mem_parahoricSubgroup, residue_eq_zero_iff]

/-- If block `0` is the image of `e`, then `v` has the trivial parahoric type `(1, 1, fun _ ↦ v)`
exactly when every element of the parahoric subgroup of `b` fixes `v`. -/
theorem hasParahoricType_one_iff_forall_mem_parahoricSubgroup
    (he : ∀ i, b i = 0 ↔ i ∈ Set.range e) :
    σ.HasParahoricType v e b 1 (fun _ ↦ 1) (fun _ ↦ v) ↔
      ∀ k ∈ parahoricSubgroup (OrderDual.toDual ∘ b) (maximalIdeal R), σ k v = v := by
  refine ⟨fun h k hk ↦ ?_, fun h ↦ ⟨he, fun k x hk _ ↦ ?_⟩⟩
  · have hk := h.apply_eq_of_mem k (map_residue_mem_blockTriangularGroup_iff.2 hk)
    simpa only [detProdCharOn_apply, Units.coe_prod, MulChar.coe_toUnitHom, MulChar.one_apply_coe,
      Finset.prod_const_one, one_smul] using hk
  · rw [h k (map_residue_mem_blockTriangularGroup_iff.1 hk)]
    simp only [detProdCharOn_apply, Units.coe_prod, MulChar.coe_toUnitHom, MulChar.one_apply_coe,
      Finset.prod_const_one, one_smul]

/-- `v` has the trivial parahoric type `(1, 1, fun _ ↦ v)` for the one-block decomposition of the
indices exactly when `GL_ι(R)` fixes `v`. -/
@[simp]
theorem hasParahoricType_one_iff :
    σ.HasParahoricType v (Function.Embedding.refl ι) (fun _ ↦ (0 : Fin 1)) 1 (fun _ ↦ 1)
        (fun _ ↦ v) ↔
      ∀ k, σ k v = v := by
  rw [hasParahoricType_one_iff_forall_mem_parahoricSubgroup (by simp)]
  simp [Function.comp_def, parahoricSubgroup_const]

end Representation
