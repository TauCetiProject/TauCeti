/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RepresentationTheory.KLR.OneStrand
public import TauCeti.RepresentationTheory.KLR.Symmetries.Basic
public import Mathlib.Logic.Equiv.Fin.Basic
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
* The construction follows `TauCeti.Algebra.NilHecke.Concatenation.Basic`.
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
  diagonal (fun j ↦ if (fun r : Fin n ↦ j ⟨a + r, by omega⟩) = i then 1 else 0)

variable {a n m h}

private theorem blockE_eq_sum (i : Fin n → I) :
    blockE (P := P) a n m h i =
      ∑ j : Fin m → I with (fun r : Fin n ↦ j ⟨a + r, by omega⟩) = i, e j := by
  simp [blockE, diagonal_def, Finset.sum_filter, ite_smul]

private theorem e_mul_blockE (l : Fin m → I) (i : Fin n → I) :
    e l * blockE (P := P) a n m h i =
      if (fun r : Fin n ↦ l ⟨a + r, by omega⟩) = i then e l else 0 := by
  simp [blockE, e_mul_diagonal, ite_smul]

private theorem blockE_mul_blockE (i i' : Fin n → I) :
    blockE (P := P) a n m h i * blockE a n m h i' =
      if i = i' then blockE a n m h i else 0 := by
  rw [blockE, blockE, diagonal_mul_diagonal]
  split_ifs with hi
  · subst hi
    congr 1
    funext j
    simp only [Pi.mul_apply]
    split_ifs <;> simp
  · have hz : (fun j : Fin m → I ↦
        (if (fun r : Fin n ↦ j ⟨a + r, by omega⟩) = i then (1 : k) else 0) *
        (if (fun r : Fin n ↦ j ⟨a + r, by omega⟩) = i' then 1 else 0)) = 0 := by
      funext j
      split_ifs <;> simp_all
    rw [Pi.mul_def, hz]
    simp [diagonal_def]

private theorem sum_blockE : ∑ i, blockE (P := P) a n m h i = 1 := by
  simp only [blockE_eq_sum]
  rw [Finset.sum_fiberwise, sum_e]

/-- A product with `blockE i` is computed summand by summand, when all the summands it involves
satisfy the same relation. -/
private theorem mul_blockE_of_forall {z w : QuiverHeckeAlgebra P m} {i : Fin n → I}
    (hzw : ∀ j : Fin m → I, (fun r : Fin n ↦ j ⟨a + r, by omega⟩) = i → z * e j = w * e j) :
    z * blockE a n m h i = w * blockE a n m h i := by
  simp only [blockE_eq_sum, Finset.mul_sum]
  exact Finset.sum_congr rfl fun j hj ↦ hzw j (Finset.mem_filter.mp hj).2

/-- A crossing inside the block permutes the colours read on the block. -/
private theorem psi_mul_blockE_of_inside (r : Fin (n - 1)) (i : Fin n → I) :
    psi (P := P) ⟨a + r, by omega⟩ * blockE a n m h i =
      blockE a n m h (i ∘ Equiv.swap ⟨r, by omega⟩ ⟨r + 1, by omega⟩) *
        psi ⟨a + r, by omega⟩ := by
  simp only [blockE]
  rw [diagonal_mul_psi]
  congr 1
  congr 1
  funext j
  have hj : (fun t : Fin n ↦ (j ∘ Equiv.swap ⟨a + r, by omega⟩ ⟨a + r + 1, by omega⟩)
      ⟨a + t, by omega⟩) =
        (fun t : Fin n ↦ j ⟨a + t, by omega⟩) ∘ Equiv.swap ⟨r, by omega⟩ ⟨r + 1, by omega⟩ := by
    funext t
    simp only [Function.comp_apply]
    let f : Fin n ↪ Fin m := (Fin.natAddEmb a).trans (Fin.castLEEmb h)
    have hf (x : Fin n) : f x = ⟨a + x, by omega⟩ := by
      apply Fin.ext
      simp [f]
    exact congrArg j (by
      simpa only [hf, Nat.add_assoc] using
        f.injective.swap_apply ⟨r, by omega⟩ ⟨r + 1, by omega⟩ t)
  simp only [Function.comp_apply] at *
  have hswap : Function.Involutive
      (fun f : Fin n → I ↦ f ∘ Equiv.swap ⟨r, by omega⟩ ⟨r + 1, by omega⟩) := by
    intro f
    funext t
    simp [Equiv.swap_apply_self]
  simp only [hj, hswap.injective.eq_iff]

/-- A crossing outside the block does not change the colours read on the block. -/
private theorem commute_psi_blockE_of_outside (s : Fin (m - 1))
    (hs : (s : ℕ) + 1 < a ∨ a + n ≤ s) (i : Fin n → I) :
    Commute (psi (P := P) s) (blockE a n m h i) := by
  rw [commute_iff_eq]
  symm
  rw [blockE, diagonal_mul_psi]
  congr 1
  congr 1
  funext j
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
  dot_idempotent r i := (commute_diagonal_y _ _).symm.eq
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
  (lift_e _ i).trans (blockE_eq_sum i)

/-- A placed sequence idempotent is the diagonal indicator of that sequence on the block. -/
theorem blockMap_e_eq_diagonal (i : Fin n → I) :
    blockMap P a n m h (e i) =
      diagonal (fun j ↦ if (fun r : Fin n ↦ j ⟨a + r, by omega⟩) = i then 1 else 0) :=
  lift_e blockRelations i

/-- A placed one-strand idempotent selects the colour at its strand. -/
theorem blockMap_e_const_eq_diagonal {N : ℕ} (r : Fin N) (i : I) :
    blockMap P r 1 N (Nat.succ_le_iff.mpr r.isLt) (e fun _ ↦ i) =
      diagonal (fun j ↦ if j r = i then 1 else 0) := by
  rw [blockMap_e_eq_diagonal]
  simp [funext_iff]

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
  exact (congrArg (e l * ·) (lift_e blockRelations i)).trans (e_mul_blockE l i)

/-- Block placement sends the equal-colour projector to the corresponding projector on the
larger set of strands. -/
@[simp]
theorem blockMap_sameColorIdempotent (r : Fin (n - 1)) :
    blockMap P a n m h (sameColorIdempotent P r) =
      sameColorIdempotent P ⟨a + r, by omega⟩ := by
  apply eq_of_forall_e_mul_eq
  intro j
  rw [sameColorIdempotent_def, map_sum, Finset.mul_sum]
  simp only [apply_ite, map_zero, e_mul_blockMap_e, mul_zero]
  rw [Finset.sum_ite]
  simp only [Finset.sum_ite_eq, Finset.sum_const_zero,
    add_zero, e_mul_sameColorIdempotent]
  simp [Nat.add_assoc]

/-- Placing a block inside another block adds their initial positions. -/
@[simp]
theorem blockMap_comp (b l : ℕ) (h' : b + m ≤ l) :
    (blockMap P b m l h').comp (blockMap P a n m h) = blockMap P (b + a) n l (by omega) := by
  refine hom_ext (fun i ↦ eq_of_forall_e_mul_eq fun j ↦ ?_) (fun _ ↦ by simp [Nat.add_assoc])
    (fun _ ↦ by simp [Nat.add_assoc])
  rw [AlgHom.comp_apply, blockMap_e, map_sum, Finset.mul_sum]
  simp only [e_mul_blockMap_e, Finset.sum_ite_eq, Finset.mem_filter, Finset.mem_univ, true_and,
    Nat.add_assoc]

/-- Nested block placements fuse by adding their initial positions. -/
@[simp]
theorem blockMap_blockMap (b l : ℕ) (h' : b + m ≤ l) (z : QuiverHeckeAlgebra P n) :
    blockMap P b m l h' (blockMap P a n m h z) =
      blockMap P (b + a) n l (by omega) z :=
  AlgHom.congr_fun (blockMap_comp b l h') z

/-- Consecutive blocks that do not overlap have commuting images. The blocks may have a gap
between them, and either block may be empty. -/
theorem commute_blockMap {a b n n' m : ℕ} (h : a + n ≤ m) (h' : b + n' ≤ m)
    (hab : a + n ≤ b) (z : QuiverHeckeAlgebra P n) (w : QuiverHeckeAlgebra P n') :
    Commute (blockMap P a n m h z) (blockMap P b n' m h' w) := by
  refine commute_map_of_commute _ (fun i ↦ ?_) (fun r ↦ ?_) (fun r ↦ ?_) z <;>
    refine (commute_map_of_commute _ (fun i' ↦ ?_) (fun s ↦ ?_) (fun s ↦ ?_) w).symm <;>
    simp only [blockMap, lift_e, lift_y, lift_psi]
  · exact commute_diagonal_diagonal _ _
  · exact (commute_diagonal_y _ _).symm
  · exact commute_psi_blockE_of_outside (h := h) _ (.inr (by dsimp; omega)) i
  · exact commute_diagonal_y _ _
  · exact commute_y _ _
  · exact commute_psi_y _ _ (by dsimp; omega) (by dsimp; omega)
  · exact (commute_psi_blockE_of_outside (h := h') _ (.inl (by dsimp; omega)) i').symm
  · exact (commute_psi_y _ _ (by dsimp; omega) (by dsimp; omega)).symm
  · exact commute_psi (.inr (by dsimp; omega))

/-- Horizontal reflection commutes with placing a block. -/
@[simp]
theorem unop_reverseOpEquiv_blockMap (z : QuiverHeckeAlgebra P n) :
    MulOpposite.unop (reverseOpEquiv P m (blockMap P a n m h z)) =
      blockMap P a n m h (MulOpposite.unop (reverseOpEquiv P n z)) := by
  have hcomp : (reverseOpEquiv P m).toAlgHom.comp (blockMap P a n m h) =
      (AlgHom.op (blockMap P a n m h)).comp (reverseOpEquiv P n).toAlgHom :=
    hom_ext (fun i ↦ by simp [blockMap_e]) (fun r ↦ by simp)
      (fun r ↦ by simp)
  exact congrArg MulOpposite.unop (AlgHom.congr_fun hcomp z)

/-- A block sequence idempotent, cut down on the right by a sequence idempotent of the larger
algebra, survives exactly when the larger sequence reads the smaller one on the block. -/
@[simp]
theorem blockMap_e_mul_e (i : Fin n → I) (l : Fin m → I) :
    blockMap P a n m h (e i) * e l =
      if (fun r : Fin n ↦ l ⟨a + r, by omega⟩) = i then e l else 0 := by
  apply (reverseOpEquiv P m).injective
  apply MulOpposite.unop_injective
  simp only [map_mul, MulOpposite.unop_mul, reverseOpEquiv_e, MulOpposite.unop_op,
    unop_reverseOpEquiv_blockMap, e_mul_blockMap_e, apply_ite, map_zero,
    MulOpposite.unop_zero]
  split_ifs <;> simp_all

end Block

/-- The idempotent selecting the sequences with last colour `i`. -/
def lastColorIdempotent (P : Parameters A k) (n : ℕ) (i : I) :
    QuiverHeckeAlgebra P (n + 1) :=
  blockMap P n 1 (n + 1) (by omega) (e fun _ ↦ i)

/-- The last-colour idempotent is the placement of a one-strand idempotent on the final strand. -/
theorem lastColorIdempotent_def (P : Parameters A k) (n : ℕ) (i : I) :
    lastColorIdempotent P n i = blockMap P n 1 (n + 1) (by omega) (e fun _ ↦ i) := (rfl)

/-- The last-colour idempotent is the diagonal indicator of the final strand's colour. -/
theorem lastColorIdempotent_eq_diagonal (P : Parameters A k) (n : ℕ) (i : I) :
    lastColorIdempotent P n i = diagonal (fun j ↦ if j (Fin.last n) = i then 1 else 0) :=
  (lastColorIdempotent_def P n i).trans (blockMap_e_const_eq_diagonal (Fin.last n) i)

omit [Fintype I] [DecidableEq I] in
private theorem lastBlock_eq_const_iff {n : ℕ} (s : Fin (n + 1) → I) (i : I) :
    (fun r : Fin 1 ↦ s ⟨n + r, by omega⟩) = (fun _ ↦ i) ↔ s (Fin.last n) = i := by
  refine ⟨fun h ↦ ?_, fun h ↦ funext fun r ↦ ?_⟩
  · simpa [Fin.last] using congrFun h 0
  · simpa [Subsingleton.elim r (0 : Fin 1), Fin.last] using h

/-- Cutting a sequence idempotent on the right selects its last colour. -/
@[simp]
theorem e_mul_lastColorIdempotent {n : ℕ} (s : Fin (n + 1) → I) (i : I) :
    e (P := P) s * lastColorIdempotent P n i = if s (Fin.last n) = i then e s else 0 := by
  simp only [lastColorIdempotent, e_mul_blockMap_e, lastBlock_eq_const_iff]

/-- Cutting a sequence idempotent on the left selects its last colour. -/
@[simp]
theorem lastColorIdempotent_mul_e {n : ℕ} (s : Fin (n + 1) → I) (i : I) :
    lastColorIdempotent P n i * e s = if s (Fin.last n) = i then e s else 0 := by
  simp only [lastColorIdempotent, blockMap_e_mul_e, lastBlock_eq_const_iff]

/-- Last-colour idempotents are pairwise orthogonal and square to themselves. -/
@[simp]
theorem lastColorIdempotent_mul_lastColorIdempotent {n : ℕ} (i j : I) :
    lastColorIdempotent P n i * lastColorIdempotent P n j =
      if i = j then lastColorIdempotent P n i else 0 := by
  simp only [lastColorIdempotent, ← map_mul, e_mul_e]
  by_cases hij : i = j
  · subst j
    simp
  · have h : (fun _ : Fin 1 ↦ i) ≠ fun _ ↦ j := fun he ↦ hij (congrFun he 0)
    simp [hij, h]

/-- A last-colour idempotent squares to itself. -/
theorem isIdempotentElem_lastColorIdempotent (P : Parameters A k) (n : ℕ) (i : I) :
    IsIdempotentElem (lastColorIdempotent P n i) :=
  (lastColorIdempotent_mul_lastColorIdempotent (P := P) i i).trans (ite_eq_left rfl)

/-- The last-colour idempotents sum to the unit. -/
theorem sum_lastColorIdempotent (P : Parameters A k) (n : ℕ) :
    ∑ i, lastColorIdempotent P n i = 1 := by
  apply eq_of_forall_e_mul_eq
  intro s
  simp only [Finset.mul_sum, e_mul_lastColorIdempotent, Finset.sum_ite_eq, Finset.mem_univ,
    ite_true, mul_one]

/-- A last-colour idempotent commutes with elements placed on the initial strands. -/
theorem commute_lastColorIdempotent_blockMap {n : ℕ} (i : I) (z : QuiverHeckeAlgebra P n) :
    Commute (lastColorIdempotent P n i) (blockMap P 0 n (n + 1) (by omega) z) :=
  (commute_blockMap _ _ (by omega) z (e fun _ ↦ i)).symm

section Small

/-- Placing all the strands in their original positions is the identity. -/
@[simp]
theorem blockMap_zero_self (n : ℕ) : blockMap P 0 n n (by omega) = AlgHom.id k _ := by
  refine hom_ext (fun i ↦ eq_of_forall_e_mul_eq fun l ↦ ?_) (fun _ ↦ by simp) (fun _ ↦ by simp)
  simp only [e_mul_blockMap_e, AlgHom.id_apply, e_mul_e, Nat.zero_add, Fin.eta]

/-- The unique sequence idempotent on zero strands is the unit. -/
@[simp]
theorem e_zeroStrand (i : Fin 0 → I) : e (P := P) i = 1 := by
  simpa only [Fintype.sum_unique, Subsingleton.elim (default : Fin 0 → I) i] using
    (sum_e (P := P) (n := 0))

private theorem zeroStrandRelations :
    Relations (P := P) (fun _ : Fin 0 → I ↦ (1 : k)) Fin.elim0 Fin.elim0 where
  idempotents i j := by simp [Subsingleton.elim i j]
  sum_idempotents := by simp
  dot_idempotent r := Fin.elim0 r
  crossing_idempotent r := Fin.elim0 r
  dots r := Fin.elim0 r
  distant_dot r := Fin.elim0 r
  distant_crossing {r} := Fin.elim0 r
  psi_mul_y r := Fin.elim0 r
  y_mul_psi r := Fin.elim0 r
  quadratic r := Fin.elim0 r
  braid {r} := Fin.elim0 r

variable (P) in
/-- The quiver Hecke algebra on zero strands is canonically the coefficient ring. -/
def zeroStrandAlgEquiv : QuiverHeckeAlgebra P 0 ≃ₐ[k] k :=
  AlgEquiv.ofAlgHom (lift (fun _ ↦ 1) Fin.elim0 Fin.elim0 zeroStrandRelations)
    (Algebra.ofId k _) (by ext)
    (hom_ext (fun i ↦ by simp) (fun r ↦ Fin.elim0 r) (fun r ↦ Fin.elim0 r))

/-- Recover a zero-strand element from its coefficient. -/
@[simp]
theorem algebraMap_zeroStrandAlgEquiv (z : QuiverHeckeAlgebra P 0) :
    algebraMap k _ (zeroStrandAlgEquiv P z) = z :=
  (zeroStrandAlgEquiv P).symm_apply_apply z

/-- Any placement of a zero-strand element is its scalar image. -/
@[simp]
theorem blockMap_zeroStrand (a m : ℕ) (h : a + 0 ≤ m) (z : QuiverHeckeAlgebra P 0) :
    blockMap P a 0 m h z = algebraMap k _ (zeroStrandAlgEquiv P z) := by
  conv_lhs => rw [← algebraMap_zeroStrandAlgEquiv z]
  rw [AlgHom.commutes]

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

/-- Concatenation sends a tensor product of sequence idempotents to the idempotent of the
concatenated sequence. -/
-- Run before concat_tmul expands the tensor into a product of block-map images.
@[simp 1100]
theorem concat_e_tmul_e {n m : ℕ} (i : Fin n → I) (j : Fin m → I) :
    concat P n m (e i ⊗ₜ[k] e j) = e (Fin.append i j) := by
  refine eq_of_forall_e_mul_eq fun l ↦ ?_
  rw [concat_tmul, ← mul_assoc, e_mul_blockMap_e, ite_mul, zero_mul, e_mul_blockMap_e]
  -- The inverse of appendEquiv records exactly the two block readings.
  have hl : l = Fin.append i j ↔
      (fun r : Fin n ↦ l ⟨0 + r, by omega⟩) = i ∧
        (fun r : Fin m ↦ l ⟨n + r, by omega⟩) = j := by
    have happ : Fin.appendEquiv n m (i, j) = Fin.append i j :=
      funext fun t ↦ Fin.appendEquiv_apply n m (i, j) t
    rw [← happ, ← Equiv.symm_apply_eq, Fin.appendEquiv_symm_apply,
      Prod.ext_iff]
    have hleft : (fun r : Fin n ↦ l ⟨0 + r, by omega⟩) = fun r ↦ l (Fin.castAdd m r) := by
      funext r
      exact congrArg l (Fin.ext (by simp))
    have hright : (fun r : Fin m ↦ l ⟨n + r, by omega⟩) = fun r ↦ l (Fin.natAdd n r) := by
      funext r
      exact congrArg l (Fin.ext (by simp))
    rw [hleft, hright]
  simp only [e_mul_e, hl, ite_and]

/-- Concatenating the two blocks of a colour sequence gives its sequence idempotent. -/
@[simp↓]
theorem concat_e_comp_castAdd_tmul_e_comp_natAdd {n m : ℕ} (f : Fin (n + m) → I) :
    concat P n m (e (f ∘ Fin.castAdd m) ⊗ₜ[k] e (f ∘ Fin.natAdd n)) = e f := by
  rw [concat_e_tmul_e]
  congr 1
  exact Fin.append_castAdd_natAdd (f := f)

/-- Lift a diagonal element to the tensor product by splitting its sequence idempotents
at the block boundary. -/
def splitDiagonal (P : Parameters A k) {n m : ℕ} (f : (Fin (n + m) → I) → k) :
    QuiverHeckeAlgebra P n ⊗[k] QuiverHeckeAlgebra P m :=
  ∑ i, f i • (e (i ∘ Fin.castAdd m) ⊗ₜ[k] e (i ∘ Fin.natAdd n))

/-- Each summand of the split diagonal uses the idempotents of the two blocks of its sequence. -/
theorem splitDiagonal_def {n m : ℕ} (f : (Fin (n + m) → I) → k) :
    splitDiagonal P f = ∑ i, f i • (e (i ∘ Fin.castAdd m) ⊗ₜ[k] e (i ∘ Fin.natAdd n)) := (rfl)

/-- The split diagonal is additive in its weights. -/
theorem splitDiagonal_add {n m : ℕ} (f g : (Fin (n + m) → I) → k) :
    splitDiagonal P (f + g) = splitDiagonal P f + splitDiagonal P g := by
  simp [splitDiagonal, add_smul, Finset.sum_add_distrib]

/-- The split diagonal commutes with scalar multiplication of its weights. -/
theorem splitDiagonal_smul {n m : ℕ} (c : k) (f : (Fin (n + m) → I) → k) :
    splitDiagonal P (c • f) = c • splitDiagonal P f := by
  simp [splitDiagonal, Finset.smul_sum, smul_smul]

/-- Concatenation sends the split diagonal to the diagonal in the full algebra. -/
@[simp]
theorem concat_splitDiagonal {n m : ℕ} (f : (Fin (n + m) → I) → k) :
    concat P n m (splitDiagonal P f) = diagonal f := by
  simp only [splitDiagonal, map_sum, map_smul, concat_e_comp_castAdd_tmul_e_comp_natAdd,
    diagonal_def]

open _root_.MvPolynomial in
/-- **Concatenation of normal forms.** Concatenation sends `ψ_ω y^a e(i) ⊗ ψ_ω′ y^b e(j)` to the
normal form `ψ_(ω ω′) y^(a b) e(i j)`, where `ω` acts on the first `n` strands, `ω′` on the last
`m` strands, and exponents and colour sequences are concatenated. It is a `simp↓` lemma so that it
fires before `concat_tmul` and the simplification of the factors destroy its pattern. -/
@[simp↓]
theorem concat_tmul_psi_mul_monomial_mul_e {n m : ℕ} (ω₁ : List (Fin (n - 1))) (a : Fin n →₀ ℕ)
    (i : Fin n → I) (ω₂ : List (Fin (m - 1))) (b : Fin m →₀ ℕ) (j : Fin m → I) :
    concat P n m ((((ω₁.map psi).prod * orderedProdEval y (monomial a (1 : k)) * e i) ⊗ₜ
        ((ω₂.map psi).prod * orderedProdEval y (monomial b (1 : k)) * e j))) =
      ((ω₁.map (fun r : Fin (n - 1) ↦ (⟨r, by omega⟩ : Fin (n + m - 1))) ++
          ω₂.map (fun r : Fin (m - 1) ↦ (⟨n + r, by omega⟩ : Fin (n + m - 1)))).map psi).prod *
        orderedProdEval y
          (monomial ((a.sumElim b).mapDomain finSumFinEquiv) (1 : k)) *
        e (Fin.append i j) := by
  have hcross : concat P n m ((ω₁.map psi).prod ⊗ₜ[k] (ω₂.map psi).prod) =
      ((ω₁.map (fun r : Fin (n - 1) ↦ (⟨r, by omega⟩ : Fin (n + m - 1))) ++
        ω₂.map (fun r : Fin (m - 1) ↦ (⟨n + r, by omega⟩ : Fin (n + m - 1)))).map psi).prod := by
    rw [concat_tmul, map_list_prod, map_list_prod, List.map_append, List.prod_append]
    apply congrArg₂ (· * ·)
    · apply congrArg List.prod
      simp only [List.map_map]
      exact List.map_congr_left fun r _ ↦
        (blockMap_psi r).trans (congrArg psi (Fin.ext (by simp)))
    · apply congrArg List.prod
      simp only [List.map_map]
      exact List.map_congr_left fun r _ ↦
        (blockMap_psi r).trans (congrArg psi (Fin.ext (by simp)))
  have hpoly : concat P n m
      (orderedProdEval y (monomial a (1 : k)) ⊗ₜ[k]
        orderedProdEval y (monomial b (1 : k))) =
      orderedProdEval y (monomial ((a.sumElim b).mapDomain finSumFinEquiv) (1 : k)) := by
    have hy₁ : blockMap P 0 n (n + m) (by omega) ∘ y = y ∘ Fin.castAdd m :=
      funext fun r ↦ by
        rw [Function.comp_apply, blockMap_y]
        exact congrArg y (Fin.ext (by simp))
    have hy₂ : blockMap P n m (n + m) (by omega) ∘ y = y ∘ Fin.natAdd n :=
      funext fun r ↦ by
        rw [Function.comp_apply, blockMap_y]
        exact congrArg y (Fin.ext (by simp))
    have hexp : (a.sumElim b).mapDomain finSumFinEquiv =
        a.mapDomain (Fin.castAdd m) + b.mapDomain (Fin.natAdd n) := by
      rw [Finsupp.sumElim_eq_add, Finsupp.mapDomain_add, ← Finsupp.mapDomain_comp,
        ← Finsupp.mapDomain_comp]
      simp only [Function.comp_def, finSumFinEquiv_apply_left, finSumFinEquiv_apply_right]
    simp only [concat_tmul, AlgHom.map_orderedProdEval, hy₁, hy₂,
      ← orderedProdEval_y_rename]
    rw [← orderedProdEval_y_mul]
    simp [hexp, rename_monomial]
  rw [← Algebra.TensorProduct.tmul_mul_tmul, ← Algebra.TensorProduct.tmul_mul_tmul,
    map_mul, map_mul, hcross, hpoly, concat_e_tmul_e]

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

/-- Concatenation with an empty left block is scalar multiplication. -/
theorem concat_zeroStrand_tmul_left (n : ℕ) (z : QuiverHeckeAlgebra P 0)
    (w : QuiverHeckeAlgebra P n) :
    blockMap P 0 (0 + n) n (by omega) (concat P 0 n (z ⊗ₜ[k] w)) =
      algebraMap k _ (zeroStrandAlgEquiv P z) * w := by
  rw [blockMap_concat_tmul]
  simp

/-- Concatenation with an empty right block is scalar multiplication. -/
@[simp]
theorem concat_zeroStrand_tmul_right (n : ℕ) (z : QuiverHeckeAlgebra P n)
    (w : QuiverHeckeAlgebra P 0) :
    concat P n 0 (z ⊗ₜ[k] w) = z * algebraMap k _ (zeroStrandAlgEquiv P w) := by
  rw [concat_tmul]
  simp

/-- Horizontal reflection commutes with concatenation as an identity of algebra maps. -/
theorem reverseOpEquiv_comp_concat {n m : ℕ} :
    (reverseOpEquiv P (n + m)).toAlgHom.comp (concat P n m) =
      (AlgHom.op (concat P n m)).comp (tensorReverseOpEquiv P n m).toAlgHom := by
  apply Algebra.TensorProduct.ext'
  intro z w
  apply MulOpposite.unop_injective
  simp only [AlgHom.comp_apply, AlgEquiv.coe_toAlgHom, AlgHom.op_apply_apply,
    tensorReverseOpEquiv_tmul, MulOpposite.unop_op, concat_tmul,
    map_mul, MulOpposite.unop_mul, unop_reverseOpEquiv_blockMap]
  exact (commute_blockMap (P := P) (a := 0) (b := n) (n := n) (n' := m) (m := n + m) (by omega)
    (by omega) (by omega) _ _).eq.symm

/-- Horizontal reflection of a concatenation is the concatenation of the reflected tensor.
It fires before simplification expands concatenation on pure tensors. -/
@[simp↓]
theorem unop_reverseOpEquiv_concat {n m : ℕ}
    (x : QuiverHeckeAlgebra P n ⊗[k] QuiverHeckeAlgebra P m) :
    MulOpposite.unop (reverseOpEquiv P (n + m) (concat P n m x)) =
      concat P n m (tensorReverse P n m x) := by
  simpa only [AlgHom.comp_apply, AlgEquiv.coe_toAlgHom, AlgHom.op_apply_apply,
    ← tensorReverse_apply, MulOpposite.unop_op] using
    congrArg MulOpposite.unop (AlgHom.congr_fun (reverseOpEquiv_comp_concat (P := P)) x)

/-- Horizontal reflection preserves the image of concatenation. -/
theorem unop_reverseOpEquiv_mem_range_concat {n m : ℕ} {c : QuiverHeckeAlgebra P (n + m)}
    (hc : c ∈ (concat P n m).range) :
    MulOpposite.unop (reverseOpEquiv P (n + m) c) ∈ (concat P n m).range := by
  obtain ⟨x, rfl⟩ := (AlgHom.mem_range _).mp hc
  exact ⟨_, (unop_reverseOpEquiv_concat x).symm⟩

/-- Placements on the last strand commute with the image of `Rₙ ⊗ R₁`, since `R₁` is
commutative. -/
theorem commute_blockMap_last_of_mem_range_concat {n : ℕ} (b : QuiverHeckeAlgebra P 1)
    {c : QuiverHeckeAlgebra P (n + 1)} (hc : c ∈ (concat P n 1).range) :
    Commute (blockMap P n 1 (n + 1) (by omega) b) c := by
  obtain ⟨x, rfl⟩ := (AlgHom.mem_range _).mp hc
  clear hc
  induction x using TensorProduct.inductionOn with
  | tmul z w =>
    rw [concat_tmul]
    refine Commute.mul_right (commute_blockMap _ _ (by omega) z b).symm ?_
    rw [commute_iff_eq, ← map_mul, ← map_mul, (commute_oneStrand b w).eq]
  | add x x' hx hx' =>
    rw [map_add]
    exact hx.add_right hx'

/-- A last-colour idempotent commutes with the image of `Rₙ ⊗ R₁`. -/
theorem commute_lastColorIdempotent_of_mem_range_concat {n : ℕ} (i : I)
    {c : QuiverHeckeAlgebra P (n + 1)} (hc : c ∈ (concat P n 1).range) :
    Commute (lastColorIdempotent P n i) c := by
  rw [lastColorIdempotent_def]
  exact commute_blockMap_last_of_mem_range_concat _ hc


end Concat

end TauCeti.KLR.QuiverHeckeAlgebra
