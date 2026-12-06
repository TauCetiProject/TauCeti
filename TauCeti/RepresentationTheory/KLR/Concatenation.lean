/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RepresentationTheory.KLR.Presentation
public import Mathlib.RingTheory.TensorProduct.Maps

/-!
# Concatenation of quiver Hecke algebras

Placing the generators of the finite-colour quiver Hecke algebra `Rₙ` on the `n` consecutive
strands starting at position `a` of `Rₘ` defines an algebra map `Rₙ → Rₘ`. Dots and crossings
are shifted by `a`. A sequence idempotent `e(i)` goes to the sum of the `e(j)` over the length-`m`
colour sequences `j` that read `i` on the block. These sums run over all colourings of the
strands outside the block, so the map is unital.

Maps for disjoint blocks have commuting images. The two blocks `[0, n)` and `[n, n + m)` give the
concatenation map `Rₙ ⊗ Rₘ → Rₙ₊ₘ` from the ordinary, unsigned tensor product, which sends
`e(i) ⊗ e(j)` to the idempotent `e(ij)` of the concatenated sequence. Concatenation is
associative. This is the strand-count concatenation map: `Rₙ` is the product of the
fixed-content blocks `R(ν)` with `|ν| = n`. The non-unital fixed-content embedding
`R(ν) ⊗ R(ν′) → R(ν + ν′)`, along which restriction and induction of modules are defined, is its
restriction to a pair of blocks; that restriction, and its injectivity, are not formalized here.
Only the presentation is used: neither the polynomial representation nor the basis theorem is
needed.

## References

* M. Khovanov and A. Lauda, *A diagrammatic approach to categorification of quantum groups I*,
  §2.6, for the concatenation embedding, restriction and induction.
* R. Rouquier, *Quiver Hecke algebras and 2-Lie algebras*, §3.2.2, for the presentation used
  here.
* The construction follows `TauCeti.Algebra.NilHecke.Concatenation`.
-/

public section

noncomputable section

open scoped TensorProduct

namespace TauCeti.KLR.QuiverHeckeAlgebra

variable {I k : Type*} [Fintype I] [DecidableEq I] [CommRing k]
  {A : SymmetrizableDatum I} {P : Parameters A k}

section Block

variable (a n m : ℕ) (h : a + n ≤ m)

/-- The image of `e(i)` under the block map: the sum of the `e(j)` over the colour sequences `j`
which read `i` on the block. -/
private def blockE (i : Fin n → I) : QuiverHeckeAlgebra P m :=
  ∑ j : Fin m → I with (fun r : Fin n ↦ j ⟨a + r, by omega⟩) = i, e j

variable {a n m h}

private theorem e_mul_blockE (l : Fin m → I) (i : Fin n → I) :
    e l * blockE (P := P) a n m h i =
      if (fun r : Fin n ↦ l ⟨a + r, by omega⟩) = i then e l else 0 := by
  simp [blockE, Finset.mul_sum, e_mul_e]

private theorem blockE_mul_blockE (i i' : Fin n → I) :
    blockE (P := P) a n m h i * blockE a n m h i' =
      if i = i' then blockE a n m h i else 0 := by
  refine eq_of_forall_e_mul_eq fun l ↦ ?_
  rw [← mul_assoc, e_mul_blockE]
  by_cases hl : (fun r : Fin n ↦ l ⟨a + r, by omega⟩) = i
  · subst hl
    rw [ite_eq_left rfl, e_mul_blockE]
    split_ifs <;> simp [e_mul_blockE]
  · rw [ite_eq_right hl, zero_mul]
    split_ifs with hi
    · rw [e_mul_blockE, ite_eq_right hl]
    · rw [mul_zero]

private theorem sum_blockE : ∑ i, blockE (P := P) a n m h i = 1 := by
  simp only [blockE]
  rw [Finset.sum_fiberwise, sum_e]

/-- A product with `blockE i` is computed summand by summand, when all the summands it involves
satisfy the same relation. -/
private theorem mul_blockE_of_forall {z w : QuiverHeckeAlgebra P m} {i : Fin n → I}
    (hzw : ∀ j : Fin m → I, (fun r : Fin n ↦ j ⟨a + r, by omega⟩) = i → z * e j = w * e j) :
    z * blockE a n m h i = w * blockE a n m h i := by
  simp only [blockE, Finset.mul_sum]
  exact Finset.sum_congr rfl fun j hj ↦ hzw j (Finset.mem_filter.mp hj).2

private theorem commute_blockE {z : QuiverHeckeAlgebra P m} (hz : ∀ j, Commute z (e j))
    (i : Fin n → I) : Commute z (blockE a n m h i) :=
  Commute.sum_right _ _ _ fun j _ ↦ hz j

/-- Swapping two adjacent strands inside a block swaps the corresponding strands of the block. -/
private theorem val_swap_add (r : Fin (n - 1)) (t : Fin n) :
    (Equiv.swap (⟨a + r, by omega⟩ : Fin m) ⟨a + r + 1, by omega⟩ ⟨a + t, by omega⟩ : ℕ) =
      a + (Equiv.swap (⟨r, by omega⟩ : Fin n) ⟨r + 1, by omega⟩ t : ℕ) := by
  simp only [Equiv.swap_apply_def, Fin.ext_iff]
  split_ifs <;> simp_all <;> omega

/-- A crossing inside the block permutes the colours read on the block. -/
private theorem psi_mul_blockE_of_inside (r : Fin (n - 1)) (i : Fin n → I) :
    psi (P := P) ⟨a + r, by omega⟩ * blockE a n m h i =
      blockE a n m h (i ∘ Equiv.swap ⟨r, by omega⟩ ⟨r + 1, by omega⟩) *
        psi ⟨a + r, by omega⟩ := by
  refine psi_mul_sum_e _ fun j ↦ ?_
  have hj : (fun t : Fin n ↦ (j ∘ Equiv.swap ⟨a + r, by omega⟩ ⟨a + r + 1, by omega⟩)
      ⟨a + t, by omega⟩) =
        (fun t : Fin n ↦ j ⟨a + t, by omega⟩) ∘ Equiv.swap ⟨r, by omega⟩ ⟨r + 1, by omega⟩ := by
    funext t
    simp only [Function.comp_apply]
    exact congrArg j (Fin.ext (val_swap_add (h := h) r t))
  simp only [Finset.mem_filter, Finset.mem_univ, true_and, hj]
  constructor
  · rintro rfl
    funext t
    simp [Equiv.swap_apply_self]
  · intro hi
    rw [hi]
    funext t
    simp [Equiv.swap_apply_self]

/-- A crossing outside the block does not change the colours read on the block. -/
private theorem commute_psi_blockE_of_outside (s : Fin (m - 1))
    (hs : (s : ℕ) + 1 < a ∨ a + n ≤ s) (i : Fin n → I) :
    Commute (psi (P := P) s) (blockE a n m h i) := by
  refine psi_mul_sum_e _ fun j ↦ ?_
  simp only [Finset.mem_filter, Finset.mem_univ, true_and]
  suffices (fun r : Fin n ↦ (j ∘ Equiv.swap ⟨s, by omega⟩ ⟨s + 1, by omega⟩) ⟨a + r, by omega⟩) =
      fun r : Fin n ↦ j ⟨a + r, by omega⟩ by rw [this]
  funext t
  simp only [Function.comp_apply]
  congr 1
  exact Equiv.swap_apply_of_ne_of_ne (by simp [Fin.ext_iff]; omega)
    (by simp [Fin.ext_iff]; omega)

private theorem blockRelations :
    Relations (P := P) (blockE (P := P) a n m h) (fun r ↦ y (P := P) ⟨a + r, by omega⟩)
      (fun r ↦ psi (P := P) ⟨a + r, by omega⟩) where
  idempotents := blockE_mul_blockE
  sum_idempotents := sum_blockE
  dot_idempotent r i := (commute_blockE (fun j ↦ commute_y_e _ j) i).eq
  crossing_idempotent r i := psi_mul_blockE_of_inside r i
  dots r s := (commute_y _ _).eq
  distant_dot r s h₀ h₁ := (commute_psi_y _ _ (by dsimp; omega) (by dsimp; omega)).eq
  distant_crossing hr := (commute_psi (.inl (by dsimp; omega))).eq
  psi_mul_y r i := mul_blockE_of_forall fun j hj ↦ by
    subst hj
    simpa only [Nat.add_assoc] using psi_mul_y (P := P) ⟨a + r, by omega⟩ j
  y_mul_psi r i := mul_blockE_of_forall fun j hj ↦ by
    subst hj
    simpa only [Nat.add_assoc] using y_mul_psi (P := P) ⟨a + r, by omega⟩ j
  quadratic r i := mul_blockE_of_forall fun j hj ↦ by
    subst hj
    simpa only [Nat.add_assoc] using psi_mul_self_mul_e (P := P) ⟨a + r, by omega⟩ j
  braid {r s} hrs i := by
    rw [← ite_zero_mul]
    refine mul_blockE_of_forall fun j hj ↦ ?_
    subst hj
    rw [ite_zero_mul]
    simpa only [Nat.add_assoc] using
      psi_braid (P := P) (r := ⟨a + r, by omega⟩) (s := ⟨a + s, by omega⟩) (by dsimp; omega) j

variable (P a n m h)

/-- Place a quiver Hecke algebra on the `n` consecutive strands starting at `a` in `m` strands.
All strand indices start at zero. A sequence idempotent goes to the sum of the idempotents of all
sequences which read it on the block. -/
def blockMap : QuiverHeckeAlgebra P n →ₐ[k] QuiverHeckeAlgebra P m :=
  lift (blockE a n m h) (fun r ↦ y ⟨a + r, by omega⟩) (fun r ↦ psi ⟨a + r, by omega⟩)
    blockRelations

variable {P a n m h}

/-- A block map sends a sequence idempotent to the sum of the idempotents of the sequences
which read it on the block. -/
theorem blockMap_e (i : Fin n → I) :
    blockMap P a n m h (e i) =
      ∑ j : Fin m → I with (fun r : Fin n ↦ j ⟨a + r, by omega⟩) = i, e j :=
  lift_e _ i

/-- A block map shifts dot indices by the initial position of the block. -/
@[simp]
theorem blockMap_y (r : Fin n) : blockMap P a n m h (y r) = y ⟨a + r, by omega⟩ :=
  lift_y _ r

/-- A block map shifts crossing indices by the initial position of the block. -/
@[simp]
theorem blockMap_psi (r : Fin (n - 1)) : blockMap P a n m h (psi r) = psi ⟨a + r, by omega⟩ :=
  lift_psi _ r

/-- The image of a sequence idempotent under a block map, cut down by a sequence idempotent of
the larger algebra: it survives exactly when the larger sequence reads the smaller one on the
block. -/
@[simp]
theorem e_mul_blockMap_e (l : Fin m → I) (i : Fin n → I) :
    e l * blockMap P a n m h (e i) =
      if (fun r : Fin n ↦ l ⟨a + r, by omega⟩) = i then e l else 0 := by
  simp [blockMap_e, Finset.mul_sum, e_mul_e]

/-- Placing a block inside another block adds their initial positions. -/
@[simp]
theorem blockMap_comp (b l : ℕ) (h' : b + m ≤ l) :
    (blockMap P b m l h').comp (blockMap P a n m h) = blockMap P (b + a) n l (by omega) := by
  refine hom_ext (fun i ↦ eq_of_forall_e_mul_eq fun j ↦ ?_) (fun _ ↦ by simp [Nat.add_assoc])
    (fun _ ↦ by simp [Nat.add_assoc])
  rw [AlgHom.comp_apply, blockMap_e, map_sum, Finset.mul_sum]
  simp only [e_mul_blockMap_e, Finset.sum_ite_eq, Finset.mem_filter, Finset.mem_univ, true_and,
    Nat.add_assoc]

/-- A representation commutes with an element as soon as its values on the generators do. -/
private theorem commute_map_of_commute {n : ℕ} {B : Type*} [Ring B] [Algebra k B]
    (f : QuiverHeckeAlgebra P n →ₐ[k] B) {c : B} (he : ∀ i, Commute (f (e i)) c)
    (hy : ∀ r, Commute (f (y r)) c) (hpsi : ∀ r, Commute (f (psi r)) c)
    (z : QuiverHeckeAlgebra P n) : Commute (f z) c := by
  have hz : z ∈ Algebra.adjoin k (Set.range e ∪ Set.range y ∪ Set.range psi) := by
    rw [adjoin_range_e_union_range_y_union_range_psi]
    trivial
  induction hz using Algebra.adjoin_induction with
  | mem x hx =>
    rcases hx with (⟨i, rfl⟩ | ⟨r, rfl⟩) | ⟨r, rfl⟩
    exacts [he i, hy r, hpsi r]
  | algebraMap a => simpa using Algebra.commute_algebraMap_left a c
  | add x w _ _ hx hw => simpa using hx.add_left hw
  | mul x w _ _ hx hw => simpa using hx.mul_left hw

/-- Consecutive blocks that do not overlap have commuting images. The blocks may have a gap
between them, and either block may be empty. -/
theorem commute_blockMap {a b n n' m : ℕ} (h : a + n ≤ m) (h' : b + n' ≤ m)
    (hab : a + n ≤ b) (z : QuiverHeckeAlgebra P n) (w : QuiverHeckeAlgebra P n') :
    Commute (blockMap P a n m h z) (blockMap P b n' m h' w) := by
  refine commute_map_of_commute _ (fun i ↦ ?_) (fun r ↦ ?_) (fun r ↦ ?_) z <;>
    refine (commute_map_of_commute _ (fun i' ↦ ?_) (fun s ↦ ?_) (fun s ↦ ?_) w).symm <;>
    simp only [blockMap_e, blockMap_y, blockMap_psi]
  · exact Commute.sum_left _ _ _ fun j _ ↦ Commute.sum_right _ _ _ fun j' _ ↦ commute_e j j'
  · exact Commute.sum_right _ _ _ fun j _ ↦ commute_y_e _ j
  · exact commute_psi_blockE_of_outside (h := h) _ (.inr (by dsimp; omega)) i
  · exact (Commute.sum_right _ _ _ fun j _ ↦ commute_y_e _ j).symm
  · exact commute_y _ _
  · exact commute_psi_y _ _ (by dsimp; omega) (by dsimp; omega)
  · exact (commute_psi_blockE_of_outside (h := h') _ (.inl (by dsimp; omega)) i').symm
  · exact (commute_psi_y _ _ (by dsimp; omega) (by dsimp; omega)).symm
  · exact commute_psi (.inr (by dsimp; omega))

end Block

section Small

/-- Placing all the strands in their original positions is the identity. -/
@[simp]
theorem blockMap_zero_self (n : ℕ) : blockMap P 0 n n (by omega) = AlgHom.id k _ := by
  refine hom_ext (fun i ↦ eq_of_forall_e_mul_eq fun l ↦ ?_) (fun _ ↦ by simp) (fun _ ↦ by simp)
  simp only [e_mul_blockMap_e, AlgHom.id_apply, e_mul_e, Nat.zero_add, Fin.eta]

/-- A block with no strands sends every sequence idempotent, namely the unit, to the unit. -/
@[simp]
theorem blockMap_zeroStrands_e (a m : ℕ) (h : a + 0 ≤ m) (i : Fin 0 → I) :
    blockMap P a 0 m h (e i) = 1 := by
  rw [blockMap_e, ← sum_e (P := P)]
  exact Finset.sum_congr (by ext; simp [funext_iff]) fun _ _ ↦ rfl

end Small

section Concat

variable (P) in
/-- Concatenate two quiver Hecke algebras by placing their generators on the left and right
blocks. This is a map from the ordinary, unsigned tensor product of algebras. -/
def concat (n m : ℕ) :
    QuiverHeckeAlgebra P n ⊗[k] QuiverHeckeAlgebra P m →ₐ[k] QuiverHeckeAlgebra P (n + m) :=
  Algebra.TensorProduct.lift (blockMap P 0 n (n + m) (by omega))
    (blockMap P n m (n + m) (by omega)) (commute_blockMap _ _ (by omega))

/-- Restricting concatenation to the left tensor factor gives its zero-offset block map. -/
@[simp]
theorem concat_comp_includeLeft (n m : ℕ) :
    (concat P n m).comp Algebra.TensorProduct.includeLeft =
      blockMap P 0 n (n + m) (by omega) :=
  Algebra.TensorProduct.lift_comp_includeLeft _ _ _

/-- Restricting concatenation to the right tensor factor gives its shifted block map. -/
@[simp]
theorem concat_comp_includeRight (n m : ℕ) :
    (concat P n m).comp Algebra.TensorProduct.includeRight =
      blockMap P n m (n + m) (by omega) :=
  Algebra.TensorProduct.lift_comp_includeRight' _ _ _

/-- Concatenating a pure tensor multiplies its two consecutive-block images. -/
@[simp]
theorem concat_tmul (n m : ℕ) (z : QuiverHeckeAlgebra P n) (w : QuiverHeckeAlgebra P m) :
    concat P n m (z ⊗ₜ[k] w) =
      blockMap P 0 n (n + m) (by omega) z * blockMap P n m (n + m) (by omega) w :=
  Algebra.TensorProduct.lift_tmul _ _ _ _ _

omit [Fintype I] [DecidableEq I] in
/-- A colour sequence of length `n + m` is the concatenation of two given sequences exactly when
it reads the first on the initial `n` strands and the second on the final `m` strands. -/
private theorem eq_append_iff {n m : ℕ} (l : Fin (n + m) → I) (i : Fin n → I) (j : Fin m → I) :
    l = Fin.append i j ↔
      (fun r : Fin n ↦ l ⟨0 + r, by omega⟩) = i ∧ (fun r : Fin m ↦ l ⟨n + r, by omega⟩) = j := by
  constructor
  · rintro rfl
    constructor <;> funext r
    · rw [← Fin.append_left i j r]
      congr 1
      ext
      simp
    · rw [← Fin.append_right i j r]
      congr 1
  · rintro ⟨rfl, rfl⟩
    funext x
    refine Fin.addCases (fun r ↦ ?_) (fun r ↦ ?_) x
    · rw [Fin.append_left]
      congr 1
      ext
      simp
    · rw [Fin.append_right]
      congr 1

/-- Concatenation sends a tensor product of sequence idempotents to the idempotent of the
concatenated sequence. -/
theorem concat_e_tmul_e {n m : ℕ} (i : Fin n → I) (j : Fin m → I) :
    concat P n m (e i ⊗ₜ[k] e j) = e (Fin.append i j) := by
  refine eq_of_forall_e_mul_eq fun l ↦ ?_
  rw [concat_tmul, ← mul_assoc, e_mul_blockMap_e, ite_mul, zero_mul, e_mul_blockMap_e]
  by_cases h₁ : (fun r : Fin n ↦ l ⟨0 + r, by omega⟩) = i <;>
    by_cases h₂ : (fun r : Fin m ↦ l ⟨n + r, by omega⟩) = j <;>
    simp_all [e_mul_e, eq_append_iff]

/-- Placing a concatenation inside a larger algebra places the two factors on their
corresponding consecutive blocks. -/
theorem blockMap_concat_tmul (a n m l : ℕ) (h : a + (n + m) ≤ l)
    (z : QuiverHeckeAlgebra P n) (w : QuiverHeckeAlgebra P m) :
    blockMap P a (n + m) l h (concat P n m (z ⊗ₜ[k] w)) =
      blockMap P a n l (by omega) z * blockMap P (a + n) m l (by omega) w := by
  rw [concat_tmul, map_mul]
  congr 1
  · simpa only [AlgHom.comp_apply, Nat.add_zero] using
      AlgHom.congr_fun (blockMap_comp (P := P) a l (h := (by omega : 0 + n ≤ n + m)) h) z
  · simpa only [AlgHom.comp_apply] using
      AlgHom.congr_fun (blockMap_comp (P := P) a l (h := (by omega : n + m ≤ n + m)) h) w

/-- Concatenating three elements is independent of the parenthesization. The zero-offset
block map identifies the two equal total strand counts. -/
theorem concat_assoc_tmul (n m l : ℕ) (z : QuiverHeckeAlgebra P n)
    (w : QuiverHeckeAlgebra P m) (t : QuiverHeckeAlgebra P l) :
    blockMap P 0 (n + m + l) (n + (m + l)) (by omega)
        (concat P (n + m) l (concat P n m (z ⊗ₜ[k] w) ⊗ₜ[k] t)) =
      concat P n (m + l) (z ⊗ₜ[k] concat P m l (w ⊗ₜ[k] t)) := by
  rw [blockMap_concat_tmul, blockMap_concat_tmul, concat_tmul, blockMap_concat_tmul]
  simp [mul_assoc]

/-- Associativity of concatenation as an identity of algebra maps, with the ordinary
tensor-product associator on the source. -/
theorem concat_assoc (n m l : ℕ) :
    (blockMap P 0 (n + m + l) (n + (m + l)) (by omega)).comp
        ((concat P (n + m) l).comp
          (Algebra.TensorProduct.map (concat P n m) (AlgHom.id k _))) =
      (concat P n (m + l)).comp
        ((Algebra.TensorProduct.map (AlgHom.id k _) (concat P m l)).comp
          (Algebra.TensorProduct.assoc k k k (QuiverHeckeAlgebra P n)
            (QuiverHeckeAlgebra P m) (QuiverHeckeAlgebra P l)).toAlgHom) := by
  apply Algebra.TensorProduct.ext'
  intro zw t
  induction zw using TensorProduct.inductionOn with
  | tmul z w =>
    simpa only [AlgHom.comp_apply, Algebra.TensorProduct.map_tmul, AlgHom.id_apply,
      AlgEquiv.coe_toAlgHom, Algebra.TensorProduct.assoc_tmul] using
      concat_assoc_tmul n m l z w t
  | add z w hz hw => simpa only [TensorProduct.add_tmul, map_add] using congrArg₂ (· + ·) hz hw

end Concat

end TauCeti.KLR.QuiverHeckeAlgebra
