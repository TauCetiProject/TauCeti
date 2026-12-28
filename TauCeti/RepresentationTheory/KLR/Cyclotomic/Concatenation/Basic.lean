/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RepresentationTheory.KLR.Concatenation.Basic
public import TauCeti.RepresentationTheory.KLR.Cyclotomic.Basic
public import TauCeti.Algebra.Algebra.Tower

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

variable (P Λ) in
/-- The cyclotomic algebra on `m` strands as a right module over the cyclotomic algebra on
its initial `n ≤ m` strands. -/
@[instance_reducible]
def initialBlockModule (n m : ℕ) (h : n ≤ m) :
    Module (CyclotomicQuiverHeckeAlgebra P n Λ)ᵐᵒᵖ (CyclotomicQuiverHeckeAlgebra P m Λ) :=
  Module.compHom _ (initialBlockMap P Λ n m h).toRingHom.op

variable (P Λ) in
/-- In `initialBlockModule`, scalars act by right multiplication by their initial-block
placement. -/
@[simp]
theorem initialBlockModule_smul (n m : ℕ) (h : n ≤ m)
    (z : (CyclotomicQuiverHeckeAlgebra P n Λ)ᵐᵒᵖ)
    (x : CyclotomicQuiverHeckeAlgebra P m Λ) :
    letI := initialBlockModule P Λ n m h
    z • x = x * initialBlockMap P Λ n m h z.unop :=
  (rfl)

variable (P Λ) in
/-- Initial-block restriction of the right action respects the coefficient-ring scalars. -/
theorem initialBlockModule_isScalarTower (n m : ℕ) (h : n ≤ m) :
    letI := initialBlockModule P Λ n m h
    IsScalarTower k (CyclotomicQuiverHeckeAlgebra P n Λ)ᵐᵒᵖ
      (CyclotomicQuiverHeckeAlgebra P m Λ) :=
  (AlgHom.op (initialBlockMap P Λ n m h)).isScalarTower_compHom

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

/-- Nested initial-block placements fuse to a single placement. -/
@[simp]
theorem initialBlockMap_initialBlockMap {n m l : ℕ} (h : n ≤ m) (h' : m ≤ l)
    (z : CyclotomicQuiverHeckeAlgebra P n Λ) :
    initialBlockMap P Λ m l h' (initialBlockMap P Λ n m h z) =
      initialBlockMap P Λ n l (h.trans h') z :=
  AlgHom.congr_fun (initialBlockMap_comp h h') z

variable (P Λ) in
/-- The cyclotomic quotients on equal numbers of strands are isomorphic, by placing the strands
in their original positions. -/
def castAlgEquiv {n m : ℕ} (h : n = m) :
    CyclotomicQuiverHeckeAlgebra P n Λ ≃ₐ[k] CyclotomicQuiverHeckeAlgebra P m Λ :=
  AlgEquiv.ofAlgHom (initialBlockMap P Λ n m h.le) (initialBlockMap P Λ m n h.ge)
    (by rw [initialBlockMap_comp, initialBlockMap_self])
    (by rw [initialBlockMap_comp, initialBlockMap_self])

/-- The isomorphism `castAlgEquiv` is the initial-block map. -/
@[simp]
theorem castAlgEquiv_apply {n m : ℕ} (h : n = m) (x : CyclotomicQuiverHeckeAlgebra P n Λ) :
    castAlgEquiv P Λ h x = initialBlockMap P Λ n m h.le x :=
  (rfl)

/-- The inverse of `castAlgEquiv` is the transport in the other direction. -/
@[simp]
theorem castAlgEquiv_symm {n m : ℕ} (h : n = m) :
    (castAlgEquiv P Λ h).symm = castAlgEquiv P Λ h.symm :=
  (rfl)

/-- Transport along reflexivity is the identity algebra equivalence. -/
@[simp]
theorem castAlgEquiv_refl (n : ℕ) :
    castAlgEquiv P Λ (rfl : n = n) = AlgEquiv.refl := by
  ext x
  simp

/-- Successive transports compose to transport along the composite equality. -/
@[simp]
theorem castAlgEquiv_trans {n m l : ℕ} (h : n = m) (h' : m = l) :
    (castAlgEquiv P Λ h).trans (castAlgEquiv P Λ h') = castAlgEquiv P Λ (h.trans h') := by
  ext x
  simp

variable (P Λ) in
/-- The cyclotomic algebra on zero strands is canonically the coefficient ring. -/
def zeroStrandAlgEquiv : CyclotomicQuiverHeckeAlgebra P 0 Λ ≃ₐ[k] k :=
  AlgEquiv.ofAlgHom
    (lift (QuiverHeckeAlgebra.zeroStrandAlgEquiv P).toAlgHom (fun r ↦ Fin.elim0 r))
    (Algebra.ofId k _) (by ext)
    (by
      apply hom_ext
      apply QuiverHeckeAlgebra.hom_ext
      · intro i
        simp
      · exact fun r ↦ Fin.elim0 r
      · exact fun r ↦ Fin.elim0 r)

/-- Recover a zero-strand cyclotomic element from its coefficient. -/
@[simp]
theorem algebraMap_zeroStrandAlgEquiv (z : CyclotomicQuiverHeckeAlgebra P 0 Λ) :
    algebraMap k _ (zeroStrandAlgEquiv P Λ z) = z :=
  (zeroStrandAlgEquiv P Λ).symm_apply_apply z

/-- Placing a zero-strand cyclotomic element takes its scalar image. -/
@[simp]
theorem initialBlockMap_zeroStrand (m : ℕ) (h : 0 ≤ m)
    (z : CyclotomicQuiverHeckeAlgebra P 0 Λ) :
    initialBlockMap P Λ 0 m h z = algebraMap k _ (zeroStrandAlgEquiv P Λ z) := by
  conv_lhs => rw [← algebraMap_zeroStrandAlgEquiv z]
  rw [AlgHom.commutes]

/-- The initial-block map commutes with the image of any quiver Hecke block lying after it. -/
theorem commute_initialBlockMap_mkAlgHom_blockMap {n n' b m : ℕ} (h : n ≤ m)
    (h' : b + n' ≤ m) (hb : n ≤ b) (z : CyclotomicQuiverHeckeAlgebra P n Λ)
    (w : QuiverHeckeAlgebra P n') :
    Commute (initialBlockMap P Λ n m h z) (mkAlgHom (blockMap P b n' m h' w)) := by
  obtain ⟨z, rfl⟩ := mkAlgHom_surjective z
  rw [initialBlockMap_mkAlgHom]
  exact (commute_blockMap _ h' (by omega) z w).map mkAlgHom

variable (P Λ) in
/-- The quiver Hecke algebra `Rₘ` on the last `m` strands of the cyclotomic quotient `R^Λₙ₊ₘ`:
the restriction `z ↦ ι(1 ⊗ z)` of cyclotomic concatenation to its right factor. -/
def finalBlockMap (n m : ℕ) :
    QuiverHeckeAlgebra P m →ₐ[k] CyclotomicQuiverHeckeAlgebra P (n + m) Λ :=
  mkAlgHom.comp (blockMap P n m (n + m) le_rfl)

variable (P Λ) in
/-- The final-block map is the shifted block map followed by the quotient map. -/
theorem finalBlockMap_apply (n m : ℕ) (z : QuiverHeckeAlgebra P m) :
    finalBlockMap P Λ n m z = mkAlgHom (blockMap P n m (n + m) le_rfl z) :=
  (rfl)

variable (P Λ) in
/-- The first `n` strands commute with the last `m` strands. -/
theorem commute_initialBlockMap_finalBlockMap (n m : ℕ) (z : CyclotomicQuiverHeckeAlgebra P n Λ)
    (w : QuiverHeckeAlgebra P m) :
    Commute (initialBlockMap P Λ n (n + m) (by omega) z) (finalBlockMap P Λ n m w) := by
  rw [finalBlockMap_apply]
  exact commute_initialBlockMap_mkAlgHom_blockMap _ _ le_rfl z w

variable (P Λ) in
/-- Concatenate a cyclotomic quiver Hecke algebra on the initial strands with a quiver Hecke
algebra on the final strands. This is a map from the ordinary, unsigned tensor product. -/
def concat (n m : ℕ) :
    CyclotomicQuiverHeckeAlgebra P n Λ ⊗[k] QuiverHeckeAlgebra P m →ₐ[k]
      CyclotomicQuiverHeckeAlgebra P (n + m) Λ :=
  Algebra.TensorProduct.lift (initialBlockMap P Λ n (n + m) (by omega)) (finalBlockMap P Λ n m)
    (commute_initialBlockMap_finalBlockMap P Λ n m)

/-- Restricting cyclotomic concatenation to the left factor gives the initial-block map. -/
@[simp]
theorem concat_comp_includeLeft (n m : ℕ) :
    (concat P Λ n m).comp Algebra.TensorProduct.includeLeft =
      initialBlockMap P Λ n (n + m) (by omega) :=
  Algebra.TensorProduct.lift_comp_includeLeft _ _ _

/-- Restricting cyclotomic concatenation to the right factor gives the final-block map. -/
@[simp]
theorem concat_comp_includeRight (n m : ℕ) :
    (concat P Λ n m).comp Algebra.TensorProduct.includeRight = finalBlockMap P Λ n m :=
  Algebra.TensorProduct.lift_comp_includeRight' _ _ _

/-- Concatenating a pure tensor multiplies its two consecutive-block images. -/
@[simp]
theorem concat_tmul (n m : ℕ) (z : CyclotomicQuiverHeckeAlgebra P n Λ)
    (w : QuiverHeckeAlgebra P m) :
    concat P Λ n m (z ⊗ₜ[k] w) =
      initialBlockMap P Λ n (n + m) (by omega) z * finalBlockMap P Λ n m w :=
  Algebra.TensorProduct.lift_tmul _ _ _ _ _

variable (P Λ) in
/-- The final-block map is cyclotomic concatenation with `1` on the first `n` strands. -/
theorem concat_one_tmul (n m : ℕ) (z : QuiverHeckeAlgebra P m) :
    concat P Λ n m (1 ⊗ₜ[k] z) = finalBlockMap P Λ n m z := by
  rw [concat_tmul, map_one, one_mul]

/-- Cyclotomic concatenation is induced by the concatenation of quiver Hecke algebras. -/
theorem concat_mkAlgHom_tmul (n m : ℕ) (z : QuiverHeckeAlgebra P n)
    (w : QuiverHeckeAlgebra P m) :
    concat P Λ n m (mkAlgHom z ⊗ₜ[k] w) =
      mkAlgHom (QuiverHeckeAlgebra.concat P n m (z ⊗ₜ[k] w)) := by
  rw [concat_tmul, initialBlockMap_mkAlgHom, finalBlockMap_apply, QuiverHeckeAlgebra.concat_tmul,
    map_mul]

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
  simp [finalBlockMap_apply]

/-- Mixed concatenation is independent of the parenthesization on pure tensors. -/
theorem concat_assoc_tmul (n m l : ℕ) (z : CyclotomicQuiverHeckeAlgebra P n Λ)
    (w : QuiverHeckeAlgebra P m) (t : QuiverHeckeAlgebra P l) :
    initialBlockMap P Λ (n + m + l) (n + (m + l)) (by omega)
        (concat P Λ (n + m) l (concat P Λ n m (z ⊗ₜ[k] w) ⊗ₜ[k] t)) =
      concat P Λ n (m + l) (z ⊗ₜ[k] QuiverHeckeAlgebra.concat P m l (w ⊗ₜ[k] t)) := by
  obtain ⟨z, rfl⟩ := mkAlgHom_surjective z
  simp only [concat_mkAlgHom_tmul, initialBlockMap_mkAlgHom]
  exact congrArg mkAlgHom (QuiverHeckeAlgebra.concat_assoc_tmul n m l z w t)

/-- Mixed associativity as an identity of algebra maps with the ordinary tensor associator. -/
theorem concat_assoc (n m l : ℕ) :
    (initialBlockMap P Λ (n + m + l) (n + (m + l)) (by omega)).comp
        ((concat P Λ (n + m) l).comp
          (Algebra.TensorProduct.map (concat P Λ n m) (AlgHom.id k _))) =
      (concat P Λ n (m + l)).comp
        ((Algebra.TensorProduct.map (AlgHom.id k _) (QuiverHeckeAlgebra.concat P m l)).comp
          (Algebra.TensorProduct.assoc k k k (CyclotomicQuiverHeckeAlgebra P n Λ)
            (QuiverHeckeAlgebra P m) (QuiverHeckeAlgebra P l)).toAlgHom) := by
  apply Algebra.TensorProduct.ext'
  intro zw t
  induction zw using TensorProduct.inductionOn with
  | tmul z w =>
    simpa only [AlgHom.comp_apply, Algebra.TensorProduct.map_tmul, AlgHom.id_apply,
      AlgEquiv.coe_toAlgHom, Algebra.TensorProduct.assoc_tmul] using
      concat_assoc_tmul n m l z w t
  | add z w hz hw => simpa only [TensorProduct.add_tmul, map_add] using congrArg₂ (· + ·) hz hw

/-- Mixed concatenation with an empty cyclotomic left block is scalar multiplication
of the quotient class of the right factor. -/
theorem concat_zeroStrand_tmul_left (n : ℕ) (z : CyclotomicQuiverHeckeAlgebra P 0 Λ)
    (w : QuiverHeckeAlgebra P n) :
    initialBlockMap P Λ (0 + n) n (by omega) (concat P Λ 0 n (z ⊗ₜ[k] w)) =
      algebraMap k _ (zeroStrandAlgEquiv P Λ z) * mkAlgHom w := by
  simp [concat_tmul, finalBlockMap_apply]

/-- Mixed concatenation with an empty right block is scalar multiplication. -/
@[simp]
theorem concat_zeroStrand_tmul_right (n : ℕ) (z : CyclotomicQuiverHeckeAlgebra P n Λ)
    (w : QuiverHeckeAlgebra P 0) :
    concat P Λ n 0 (z ⊗ₜ[k] w) =
      z * algebraMap k _ (QuiverHeckeAlgebra.zeroStrandAlgEquiv P w) := by
  rw [concat_tmul, finalBlockMap_apply]
  simp

end TauCeti.KLR.CyclotomicQuiverHeckeAlgebra

namespace TauCeti.KLR.QuiverHeckeAlgebra

variable {I k : Type*} [Fintype I] [DecidableEq I] [CommRing k]
  {A : SymmetrizableDatum I} {P : Parameters A k} {Λ : I → ℕ} {n : ℕ}

/-- The cyclotomic factor commutes with the placement of every sequence idempotent. -/
theorem commute_cyclotomicFactor_blockMap_e {a l : ℕ} (h : a + l ≤ n + 1)
    (i : Fin l → I) : Commute (cyclotomicFactor P Λ n) (blockMap P a l (n + 1) h (e i)) := by
  rw [blockMap_e]
  exact Commute.sum_right _ _ _ fun j _ ↦ commute_cyclotomicFactor_e j

end TauCeti.KLR.QuiverHeckeAlgebra
