/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Topology.Connected.PathConnected
public import TauCeti.LinearAlgebra.Matrix.GeneralLinearGroup.Stable
import Mathlib.Algebra.Ring.GeomSum
import Mathlib.Topology.Instances.Matrix

/-!
# Companion pencils

Let `B` be a ring, not necessarily commutative, let `a₀, …, a_d` and `z` be elements of `B`, and let
`q = a₀ + a₁ z + ⋯ + a_d z^d`. The **companion pencil** `Matrix.companionPencil a z d` is the
`(d + 1) × (d + 1)` matrix

```
  a₀  a₁  a₂  ⋯  a_d
  -z   1
      -z   1
           ⋱   ⋱
               -z   1
```

whose entries have degree at most one in `z`. It is a linearization of the polynomial `q`: there
are Horner tails `q_j = ∑ₖ a_{j+k} zᵏ` with

`companionPencil a z d = (1 + E) * diag(q, 1, …, 1) * (1 - zN)`,

where `E` has the entries `q₁, …, q_d` in the first row, to the right of the diagonal, and
`N` is the lower shift matrix, so that `E` and `zN` are nilpotent
(`Matrix.exists_isNilpotent_companionPencil_eq_mul`). No commutation of `z` with the coefficients is
needed.

Hence the companion pencil of a unit `q` is invertible. When `B` is a topological real algebra it
is moreover joined to `diag(q, 1, …, 1)` by a path of invertible matrices, obtained by scaling the
two nilpotent matrices to zero (`TauCeti.exists_joined_stabilizeGL_companionPencil`). Applied to a
ring of loops, this replaces an invertible polynomial loop, up to stabilization and homotopy, by a
loop of degree one; it is the linearization step in the proof of Bott periodicity.

## Main definitions

* `Matrix.companionPencil`: the companion pencil.

## Main statements

* `Matrix.exists_isNilpotent_companionPencil_eq_mul`: the factorization of the companion pencil.
* `Matrix.isUnit_companionPencil`: the companion pencil of a unit is invertible.
* `IsNilpotent.exists_unit_joined_one`: in a topological real algebra, `1 + x` is joined to `1` by
  a path of units when `x` is nilpotent.
* `TauCeti.exists_joined_stabilizeGL_companionPencil`: `diag(q, 1, …, 1)` is joined to the companion
  pencil by a path of invertible matrices.
-/

public section

open Finset Matrix

section Nilpotent

variable {B : Type*} [Ring B] [TopologicalSpace B] [IsTopologicalRing B] [Algebra ℝ B]
  [ContinuousSMul ℝ B]

/-- In a topological real algebra, `1 + x` is a unit joined to `1` by a path of units when `x` is
nilpotent: the path is `t ↦ 1 + t x`, whose inverse is a polynomial in `t`. -/
theorem IsNilpotent.exists_unit_joined_one {x : B} (hx : IsNilpotent x) :
    ∃ u : Bˣ, (u : B) = 1 + x ∧ Joined 1 u := by
  obtain ⟨n, hn⟩ := hx
  have hpow (t : ℝ) : (-(t • x)) ^ n = 0 := by
    rw [neg_pow, smul_pow, hn, smul_zero, mul_zero]
  let w (t : unitInterval) : Bˣ :=
    ⟨1 + (t : ℝ) • x, ∑ i ∈ range n, (-((t : ℝ) • x)) ^ i,
      by simpa [hpow] using mul_neg_geom_sum (-((t : ℝ) • x)) n,
      by simpa [hpow] using geom_sum_mul_neg (-((t : ℝ) • x)) n⟩
  have hw : Continuous w := Units.continuous_iff.2 ⟨by
    change Continuous fun t : unitInterval ↦ 1 + (t : ℝ) • x
    fun_prop, by
    change Continuous fun t : unitInterval ↦ ∑ i ∈ range n, (-((t : ℝ) • x)) ^ i
    fun_prop⟩
  exact ⟨w 1, by simp [w], ⟨⟨⟨w, hw⟩, Units.ext (by simp [w]), rfl⟩⟩⟩

end Nilpotent

namespace Matrix

variable {B : Type*} [Ring B] (a : ℕ → B) (z : B) (d : ℕ)

/-- The **companion pencil** of the polynomial `a₀ + a₁ z + ⋯ + a_d z^d`: the square matrix of size
`d + 1` with first row `a₀, …, a_d`, with `1` in the other diagonal entries, with `-z` just below
the diagonal, and zero elsewhere. -/
def companionPencil : Matrix (Fin (d + 1)) (Fin (d + 1)) B :=
  of fun i j ↦ if i = 0 then a j else if i = j then 1 else if (i : ℕ) = j + 1 then -z else 0

theorem companionPencil_apply (i j : Fin (d + 1)) :
    companionPencil a z d i j =
      if i = 0 then a j else if i = j then 1 else if (i : ℕ) = j + 1 then -z else 0 :=
  (rfl)

/-- The companion pencil commutes with ring homomorphisms. -/
theorem companionPencil_map {C : Type*} [Ring C] (f : B →+* C) :
    (companionPencil a z d).map f = companionPencil (f ∘ a) (f z) d := by
  ext i j
  simp only [map_apply, companionPencil_apply, Function.comp_apply]
  split_ifs <;> simp

/-- The matrix with `z` just below the diagonal. -/
private def lowerShift : Matrix (Fin (d + 1)) (Fin (d + 1)) B :=
  of fun i j ↦ if (i : ℕ) = j + 1 then z else 0

private theorem lowerShift_pow (k : ℕ) (i j : Fin (d + 1)) :
    (lowerShift z d ^ k) i j = if (i : ℕ) = j + k then z ^ k else 0 := by
  induction k generalizing i with
  | zero => simp [Matrix.one_apply, Fin.ext_iff]
  | succ k ih =>
    have hz (b : Fin (d + 1)) : lowerShift z d i b = if (i : ℕ) = b + 1 then z else 0 := rfl
    rw [pow_succ', Matrix.mul_apply]
    simp only [ih, hz, ite_mul, zero_mul, mul_ite, mul_zero, ← pow_succ']
    split_ifs with h
    · rw [Finset.sum_eq_single ⟨j + k, by lia⟩]
      · simp [h, add_assoc]
      · intro b _ hb
        rw [ite_eq_right fun h' ↦ hb (Fin.ext h')]
      · simp
    · exact Finset.sum_eq_zero fun b _ ↦ by split_ifs <;> first | rfl | lia

private theorem isNilpotent_lowerShift : IsNilpotent (lowerShift z d) :=
  ⟨d + 1, ext fun i j ↦ by rw [lowerShift_pow, ite_eq_right (by lia), Matrix.zero_apply]⟩

/-- The Horner tail `∑ₖ a_{j+k} zᵏ` of the polynomial of degree `d` with coefficients `a`. -/
private def hornerTail (j : ℕ) : B := ∑ k ∈ range (d + 1 - j), a (j + k) * z ^ k

private theorem hornerTail_zero : hornerTail a z d 0 = ∑ k ∈ range (d + 1), a k * z ^ k := by
  simp [hornerTail]

private theorem hornerTail_eq {j : ℕ} (hj : j ≤ d) :
    hornerTail a z d j = a j + hornerTail a z d (j + 1) * z := by
  rw [hornerTail, hornerTail, show d + 1 - j = (d + 1 - (j + 1)) + 1 by lia, sum_range_succ',
    add_comm, sum_mul]
  simp [pow_succ, mul_assoc, add_assoc, add_comm 1]

/-- The strictly upper triangular matrix whose first row consists of the Horner tails. -/
private def tailRow : Matrix (Fin (d + 1)) (Fin (d + 1)) B :=
  of fun i j ↦ if i = 0 ∧ j ≠ 0 then hornerTail a z d j else 0

private theorem isNilpotent_tailRow : IsNilpotent (tailRow a z d) := by
  refine ⟨2, ext fun i j ↦ ?_⟩
  rw [pow_two, Matrix.mul_apply, Matrix.zero_apply]
  refine Finset.sum_eq_zero fun k _ ↦ ?_
  rcases eq_or_ne k 0 with rfl | hk <;> simp [tailRow, *]

private theorem one_add_tailRow_mul_diagonal (i j : Fin (d + 1)) :
    ((1 + tailRow a z d) * diagonal (fun i ↦ if i = 0 then hornerTail a z d 0 else 1) :
      Matrix (Fin (d + 1)) (Fin (d + 1)) B) i j =
      if i = 0 then hornerTail a z d j else if i = j then 1 else 0 := by
  rw [mul_diagonal, Matrix.add_apply, Matrix.one_apply, tailRow, of_apply]
  by_cases hi : i = 0 <;> by_cases hj : j = 0 <;> simp [hi, hj, eq_comm]

/-- **Factorization of the companion pencil**: for `q = a₀ + a₁ z + ⋯ + a_d z^d`, the companion
pencil is `diag(q, 1, …, 1)`, multiplied on both sides by unipotent matrices. -/
theorem exists_isNilpotent_companionPencil_eq_mul :
    ∃ E F : Matrix (Fin (d + 1)) (Fin (d + 1)) B, IsNilpotent E ∧ IsNilpotent F ∧
      companionPencil a z d = (1 + E) *
        diagonal (fun i ↦ if i = 0 then ∑ k ∈ range (d + 1), a k * z ^ k else 1) * (1 + F) := by
  refine ⟨tailRow a z d, -lowerShift z d, isNilpotent_tailRow a z d,
    (isNilpotent_lowerShift z d).neg, ext fun i j ↦ ?_⟩
  rw [← hornerTail_zero, mul_add, mul_one, Matrix.mul_neg, ← sub_eq_add_neg, Matrix.sub_apply,
    one_add_tailRow_mul_diagonal, Matrix.mul_apply, companionPencil_apply]
  simp only [one_add_tailRow_mul_diagonal, lowerShift, of_apply, mul_ite, mul_zero]
  by_cases hi : i = 0
  · -- the first row is the recursion of the Horner tails
    simp only [hi, ite_true]
    rw [hornerTail_eq a z d (Nat.lt_succ_iff.1 j.isLt)]
    rcases Nat.lt_or_ge (j : ℕ) d with hj | hj
    · rw [Finset.sum_eq_single ⟨j + 1, by lia⟩ (fun b _ hb ↦ ite_eq_right fun h ↦ hb (Fin.ext h))
        (by simp)]
      simp
    · rw [Finset.sum_eq_zero fun b _ ↦ ite_eq_right (by lia)]
      simp [hornerTail, show d + 1 - (j + 1 : ℕ) = 0 by lia]
  · simp only [hi, ite_false, ite_mul, one_mul, zero_mul]
    rw [Finset.sum_eq_single i (fun b _ hb ↦ by simp [hb.symm]) (by simp)]
    by_cases hij : i = j
    · simp [hij]
    · simp only [hij, ite_false, ite_true]
      split_ifs <;> simp

variable {a z d}

/-- The companion pencil of a polynomial `a₀ + a₁ z + ⋯ + a_d z^d` whose value is a unit is an
invertible matrix. -/
theorem isUnit_companionPencil (h : IsUnit (∑ k ∈ range (d + 1), a k * z ^ k)) :
    IsUnit (companionPencil a z d) := by
  obtain ⟨E, F, hE, hF, hEF⟩ := exists_isNilpotent_companionPencil_eq_mul a z d
  rw [hEF]
  refine (hE.isUnit_one_add.mul ?_).mul hF.isUnit_one_add
  obtain ⟨u, hu⟩ := h
  rw [← hu]
  refine isUnit_iff_exists.2 ⟨diagonal fun i ↦ if i = 0 then ((u⁻¹ : Bˣ) : B) else 1, ?_, ?_⟩ <;>
  · rw [diagonal_mul_diagonal, ← diagonal_one]
    congr 1
    ext i
    split_ifs <;> simp

end Matrix

namespace TauCeti

variable {B : Type*} [Ring B] [TopologicalSpace B] [IsTopologicalRing B] [Algebra ℝ B]
  [ContinuousSMul ℝ B]

/-- **Linearization of a polynomial by its companion pencil**: if the value `q` of a polynomial
`a₀ + a₁ z + ⋯ + a_d z^d` over a topological real algebra is a unit, then the invertible matrix
`diag(q, 1, …, 1)` is joined to the companion pencil by a path of invertible matrices. -/
theorem exists_joined_stabilizeGL_companionPencil {a : ℕ → B} {z : B} {d : ℕ} (q : Bˣ)
    (hq : (q : B) = ∑ k ∈ range (d + 1), a k * z ^ k) :
    ∃ P : GL (Fin (d + 1)) B,
      (P : Matrix (Fin (d + 1)) (Fin (d + 1)) B) = companionPencil a z d ∧
        Joined (stabilizeGL B (Nat.le_add_left 1 d) (GeneralLinearGroup.scalar (Fin 1) q)) P := by
  obtain ⟨E, F, hE, hF, hEF⟩ := exists_isNilpotent_companionPencil_eq_mul a z d
  obtain ⟨u, hu, hu'⟩ := hE.exists_unit_joined_one
  obtain ⟨v, hv, hv'⟩ := hF.exists_unit_joined_one
  refine ⟨u * stabilizeGL B (Nat.le_add_left 1 d) (GeneralLinearGroup.scalar (Fin 1) q) * v, ?_,
    by simpa using (hu'.mul (Joined.refl _)).mul hv'⟩
  rw [Units.val_mul, Units.val_mul, hu, hv, hEF, ← hq]
  congr 2
  ext i j
  rw [coe_stabilizeGL_apply, diagonal_apply]
  rcases eq_or_ne i j with rfl | hij
  · by_cases hi : i = 0
    · subst hi
      simp [GeneralLinearGroup.scalar]
    · have : ¬ (i : ℕ) < 1 := fun h ↦ hi (Fin.ext (Nat.lt_one_iff.1 h))
      simp [hi, this]
  · have : (i : ℕ) ≠ j := fun h ↦ hij (Fin.ext h)
    simp [hij, this]

end TauCeti
