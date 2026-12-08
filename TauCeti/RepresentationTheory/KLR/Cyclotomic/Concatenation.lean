/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RepresentationTheory.KLR.Concatenation
public import TauCeti.RepresentationTheory.KLR.Cyclotomic.Basic

/-!
# Concatenation of cyclotomic quiver Hecke algebras

The cyclotomic relation `y₁ ^ Λ(i₁) * e(i) = 0` lives on the first strand. Placing a quiver Hecke
algebra on the initial block of strands therefore sends the cyclotomic ideal into the cyclotomic
ideal, and induces an algebra map `R^Λₙ → R^Λₘ` for `n ≤ m`. Together with the uncut algebra on
the final block it gives the strand-count concatenation map `R^Λₙ ⊗ Rₘ → R^Λₙ₊ₘ`. On fixed
content, the unit of `R^Λ(β) ⊗ R(ν)` acts on `R^Λ(β + ν)` by the idempotent `e(β, ν)`, which can
be a proper projection. The induction functors between cyclotomic quotients use the resulting
right `(R^Λ(β) ⊗ R(ν))`-module `R^Λ(β + ν)e(β, ν)`, whose action is induced by this map; the
fixed-content restriction itself is not formalized here.

## References

* S.-J. Kang and M. Kashiwara, *Categorification of highest weight modules via
  Khovanov–Lauda–Rouquier algebras*, §4, for the cyclotomic quotient and its induction functors.
-/

public section

noncomputable section

open scoped TensorProduct

namespace TauCeti.KLR.CyclotomicQuiverHeckeAlgebra

open QuiverHeckeAlgebra

variable {I k : Type*} [Fintype I] [DecidableEq I] [CommRing k]
  {A : SymmetrizableDatum I} {P : Parameters A k} {Λ : I → ℕ}

/-- The initial-block map sends the cyclotomic relations to the cyclotomic ideal. -/
private theorem mkAlgHom_blockMap_cyclotomic {n m : ℕ} (h : 0 + n ≤ m) (r : Fin n)
    (hr : (r : ℕ) = 0) (i : Fin n → I) :
    mkAlgHom (Λ := Λ) (blockMap P 0 n m h (y r)) ^ Λ (i r) *
      mkAlgHom (blockMap P 0 n m h (e i)) = 0 := by
  rw [← map_pow, ← map_mul, mkAlgHom_eq_zero_iff, blockMap_y, blockMap_e, Finset.mul_sum]
  refine sum_mem fun j hj ↦ ?_
  have hji : j ⟨0 + r, by omega⟩ = i r := congrFun (Finset.mem_filter.mp hj).2 r
  rw [← hji]
  exact y_pow_mul_e_mem_cyclotomicIdeal Λ _ (by simp [hr]) j

variable (P Λ) in
/-- Place a cyclotomic quiver Hecke algebra on the initial `n` strands of `m ≥ n` strands. -/
def initialBlockMap (n m : ℕ) (h : n ≤ m) :
    CyclotomicQuiverHeckeAlgebra P n Λ →ₐ[k] CyclotomicQuiverHeckeAlgebra P m Λ :=
  lift (mkAlgHom.comp (blockMap P 0 n m (by omega)))
    (mkAlgHom_blockMap_cyclotomic (by omega))

/-- The initial-block map is induced by the quiver Hecke block map at position zero. -/
@[simp]
theorem initialBlockMap_mkAlgHom {n m : ℕ} (h : n ≤ m) (z : QuiverHeckeAlgebra P n) :
    initialBlockMap P Λ n m h (mkAlgHom z) = mkAlgHom (blockMap P 0 n m (by omega) z) :=
  lift_mkAlgHom _ _ z

/-- The initial-block map composed with the quotient map. -/
@[simp]
theorem initialBlockMap_comp_mkAlgHom {n m : ℕ} (h : n ≤ m) :
    (initialBlockMap P Λ n m h).comp mkAlgHom =
      mkAlgHom.comp (blockMap P 0 n m (by omega)) :=
  lift_comp_mkAlgHom _ _

/-- Placing all cyclotomic strands in their original positions is the identity. -/
@[simp]
theorem initialBlockMap_self (n : ℕ) :
    initialBlockMap P Λ n n le_rfl = AlgHom.id k _ := by
  apply hom_ext
  simp

/-- Composing initial-block maps agrees with placing the initial block directly. -/
@[simp]
theorem initialBlockMap_comp {n m l : ℕ} (h : n ≤ m) (h' : m ≤ l) :
    (initialBlockMap P Λ m l h').comp (initialBlockMap P Λ n m h) =
      initialBlockMap P Λ n l (h.trans h') := by
  apply hom_ext
  rw [AlgHom.comp_assoc, initialBlockMap_comp_mkAlgHom, ← AlgHom.comp_assoc,
    initialBlockMap_comp_mkAlgHom, AlgHom.comp_assoc, blockMap_comp]
  simp

/-- The initial-block map commutes with the image of any quiver Hecke block lying after it. -/
theorem commute_initialBlockMap_mkAlgHom_blockMap {n n' b m : ℕ} (h : n ≤ m)
    (h' : b + n' ≤ m) (hb : n ≤ b) (z : CyclotomicQuiverHeckeAlgebra P n Λ)
    (w : QuiverHeckeAlgebra P n') :
    Commute (initialBlockMap P Λ n m h z) (mkAlgHom (blockMap P b n' m h' w)) := by
  obtain ⟨z, rfl⟩ := mkAlgHom_surjective z
  rw [initialBlockMap_mkAlgHom]
  exact (commute_blockMap _ h' (by omega) z w).map mkAlgHom

variable (P Λ) in
/-- Concatenate a cyclotomic quiver Hecke algebra on the initial strands with a quiver Hecke
algebra on the final strands. This is a map from the ordinary, unsigned tensor product. -/
def concat (n m : ℕ) :
    CyclotomicQuiverHeckeAlgebra P n Λ ⊗[k] QuiverHeckeAlgebra P m →ₐ[k]
      CyclotomicQuiverHeckeAlgebra P (n + m) Λ :=
  Algebra.TensorProduct.lift (initialBlockMap P Λ n (n + m) (by omega))
    (mkAlgHom.comp (blockMap P n m (n + m) le_rfl))
    (fun z w ↦ commute_initialBlockMap_mkAlgHom_blockMap _ _ le_rfl z w)

/-- Restricting cyclotomic concatenation to the left factor gives the initial-block map. -/
@[simp]
theorem concat_comp_includeLeft (n m : ℕ) :
    (concat P Λ n m).comp Algebra.TensorProduct.includeLeft =
      initialBlockMap P Λ n (n + m) (by omega) :=
  Algebra.TensorProduct.lift_comp_includeLeft _ _ _

/-- Restricting cyclotomic concatenation to the right factor gives the shifted block map
followed by the quotient map. -/
@[simp]
theorem concat_comp_includeRight (n m : ℕ) :
    (concat P Λ n m).comp Algebra.TensorProduct.includeRight =
      mkAlgHom.comp (blockMap P n m (n + m) le_rfl) :=
  Algebra.TensorProduct.lift_comp_includeRight' _ _ _

/-- Concatenating a pure tensor multiplies its two consecutive-block images. -/
@[simp]
theorem concat_tmul (n m : ℕ) (z : CyclotomicQuiverHeckeAlgebra P n Λ)
    (w : QuiverHeckeAlgebra P m) :
    concat P Λ n m (z ⊗ₜ[k] w) =
      initialBlockMap P Λ n (n + m) (by omega) z *
        mkAlgHom (blockMap P n m (n + m) le_rfl w) :=
  Algebra.TensorProduct.lift_tmul _ _ _ _ _

/-- Cyclotomic concatenation is induced by the concatenation of quiver Hecke algebras. -/
theorem concat_mkAlgHom_tmul (n m : ℕ) (z : QuiverHeckeAlgebra P n)
    (w : QuiverHeckeAlgebra P m) :
    concat P Λ n m (mkAlgHom z ⊗ₜ[k] w) =
      mkAlgHom (QuiverHeckeAlgebra.concat P n m (z ⊗ₜ[k] w)) := by
  rw [concat_tmul, initialBlockMap_mkAlgHom, QuiverHeckeAlgebra.concat_tmul, map_mul]

/-- Cyclotomic concatenation sends sequence idempotents to the quotient class of the
concatenated sequence idempotent. -/
-- Run before concat_tmul expands the tensor into a product of block-map images.
@[simp 1100]
theorem concat_mkAlgHom_e_tmul_e {n m : ℕ} (i : Fin n → I) (j : Fin m → I) :
    concat P Λ n m (mkAlgHom (e i) ⊗ₜ[k] e j) = mkAlgHom (e (Fin.append i j)) := by
  rw [concat_mkAlgHom_tmul, QuiverHeckeAlgebra.concat_e_tmul_e]

/-- Cyclotomic concatenation of quotient classes is the quotient of quiver Hecke concatenation,
as an identity of algebra maps out of the tensor product. -/
theorem concat_comp_map_mkAlgHom (n m : ℕ) :
    (concat P Λ n m).comp (Algebra.TensorProduct.map mkAlgHom (AlgHom.id k _)) =
      mkAlgHom.comp (QuiverHeckeAlgebra.concat P n m) := by
  apply Algebra.TensorProduct.ext'
  intro z w
  simp

end TauCeti.KLR.CyclotomicQuiverHeckeAlgebra
