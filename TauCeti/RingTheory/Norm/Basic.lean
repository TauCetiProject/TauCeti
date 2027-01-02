/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.RingTheory.Norm.Basic
import Mathlib.GroupTheory.Perm.Fin
import Mathlib.LinearAlgebra.Matrix.Block
import Mathlib.LinearAlgebra.Matrix.Charpoly.Minpoly
import Mathlib.RingTheory.Norm.Transitivity

/-!
# Norms of negatives and of shifted power-basis generators

Elementary evaluations of the algebra norm `Algebra.norm R` of a finite free `R`-algebra `S`.

* `Algebra.norm_neg`: `N(-x) = (-1) ^ [S : R] * N(x)`. It converts between the two sign
  conventions `ζ - 1` and `1 - ζ` for norms of cyclotomic elements. Its special case
  `Algebra.norm_neg_one` is `N(-1) = (-1) ^ [S : R]`.
* `PowerBasis.norm_algebraMap_sub_gen`: for a power basis with generator `x`,
  `N(r - x) = f(r)`, where `f` is the minimal polynomial of `x` over `R`. This is the
  characteristic-polynomial form of Mathlib's `Algebra.PowerBasis.norm_gen_eq_coeff_zero_minpoly`,
  which is the case `r = 0` up to the sign `(-1) ^ deg f`.
* `PowerBasis.norm_one_sub_gen_mul_algebraMap`: in the same situation `N(1 - x u) = u ^ d f(u⁻¹)`
  for a unit `u` of `R`, where `d = deg f`.
* `Algebra.norm_eq_neg_one_pow_mul_det_of_basis_prod`: if multiplication by `x` shifts the blocks
  of a basis indexed by `Fin (m + 1) × ι`, then `N(x)` is the sign `(-1) ^ (m * #ι)` times the
  determinant of a square matrix of size `#ι`.

For an algebra `L` over a field `K` that is a division ring, `Algebra.norm_div` says that the norm
is multiplicative on quotients: `N(x / y) = N(x) / N(y)`, the counterpart of Mathlib's
`Algebra.norm_inv`.

For a finite extension of fields `L / K`, `Algebra.mem_map_unitsMap_norm_of_norm_eq` says that a
unit of `K` which is the norm of an element of `L` lying in a subgroup `H` of `Lˣ` lies in the image
of `H` under the norm on units.

For a tower of fields `L / E / F`, `Algebra.norm_surjective_tower_bot` says that the norm from `E`
to `F` is surjective if the norm from `L` to `F` is.
-/

public section

open Polynomial

variable {R S : Type*} [CommRing R] [Ring S] [Algebra R S]

/-- The norm of `-x` is `(-1) ^ [S : R]` times the norm of `x`. -/
theorem Algebra.norm_neg [Module.Free R S] (x : S) :
    Algebra.norm R (-x) = (-1) ^ Module.finrank R S * Algebra.norm R x := by
  rw [← neg_one_mul, ← map_one (algebraMap R S), ← map_neg, map_mul, Algebra.norm_algebraMap]

/-- The norm of `-1` is `(-1) ^ [S : R]`. -/
theorem Algebra.norm_neg_one [Module.Free R S] :
    Algebra.norm R (-1 : S) = (-1) ^ Module.finrank R S := by
  rw [Algebra.norm_neg, map_one, mul_one]

/-- For a power basis with generator `x`, the norm of `r - x` is the value at `r` of the minimal
polynomial of `x`: the matrix of multiplication by `x` has the minimal polynomial as its
characteristic polynomial. -/
theorem PowerBasis.norm_algebraMap_sub_gen (pb : PowerBasis R S) (r : R) :
    Algebra.norm R (algebraMap R S r - pb.gen) = (minpoly R pb.gen).eval r := by
  rw [Algebra.norm_eq_matrix_det pb.basis, map_sub, AlgHom.commutes, ← charpoly_leftMulMatrix,
    Matrix.eval_charpoly]
  simp [Matrix.algebraMap_eq_diagonal, Pi.algebraMap_def]

/-- For a power basis with generator `x` and a unit `u` of `R`, the norm of `1 - x u` is
`u ^ d f(u⁻¹)`, where `f` is the minimal polynomial of `x` and `d` is its degree. -/
theorem PowerBasis.norm_one_sub_gen_mul_algebraMap (pb : PowerBasis R S) (u : Rˣ) :
    Algebra.norm R (1 - pb.gen * algebraMap R S u) =
      u ^ (minpoly R pb.gen).natDegree * (minpoly R pb.gen).eval ((u⁻¹ : Rˣ) : R) := by
  nontriviality R
  have := Module.Free.of_basis pb.basis
  rw [← pb.norm_algebraMap_sub_gen, pb.natDegree_minpoly, ← pb.finrank,
    ← Algebra.norm_algebraMap (S := S), ← map_mul, mul_sub, ← map_mul, Units.mul_inv, map_one,
    Algebra.commutes]

open Matrix in
/-- **The norm of an element which shifts the blocks of a basis.** Let `S` have an `R`-basis
`b (i, j)`, for `i ≤ m` and `j` in a finite type of cardinality `f`, such that `x * b (i, j) =
b (i + 1, j)` for `i < m`. Then `N(x) = (-1) ^ (m f) det A`, where the column `j` of `A` consists of
the coordinates of `x * b (m, j)` on the block `i = 0`. For `f = 1` and `b i = x ^ i` this is the
formula for `N(x)` by the constant coefficient of the polynomial relation of degree `m + 1`
satisfied by `x`. -/
theorem Algebra.norm_eq_neg_one_pow_mul_det_of_basis_prod {ι : Type*} [Fintype ι]
    [DecidableEq ι] {m : ℕ} (b : Module.Basis (Fin (m + 1) × ι) R S) {x : S}
    (hb : ∀ (i : Fin m) (j : ι), x * b (i.castSucc, j) = b (i.succ, j)) :
    Algebra.norm R x = (-1) ^ (m * Fintype.card ι) *
      (Matrix.of fun i j ↦ b.repr (x * b (Fin.last m, j)) (0, i)).det := by
  -- `M` has the columns of the matrix of `x`, permuted by the cyclic shift `σ` of the blocks.
  let σ : Equiv.Perm (Fin (m + 1) × ι) := (finRotate (m + 1)).prodCongr (Equiv.refl ι)
  let M : Matrix (Fin (m + 1) × ι) (Fin (m + 1) × ι) R :=
    .of fun p q ↦ b.repr (x * b (σ.symm q)) p
  have hσ : Algebra.leftMulMatrix b x = M.submatrix _root_.id σ := by
    ext p q
    simp only [M, Algebra.leftMulMatrix_eq_repr_mul, submatrix_apply, of_apply,
      Equiv.symm_apply_apply, _root_.id]
  have hsign : Equiv.Perm.sign σ = (-1) ^ (m * Fintype.card ι) := by
    simp [σ, Equiv.prodCongr_refl_right, Equiv.Perm.sign_prodCongrLeft, ← pow_mul]
  have hσsucc (i : Fin m) (j : ι) : σ.symm (i.succ, j) = (i.castSucc, j) := by
    rw [Equiv.symm_apply_eq]
    simp [σ]
  have hσ0 (j : ι) : σ.symm (0, j) = (Fin.last m, j) := by
    rw [Equiv.symm_apply_eq]
    simp [σ]
  have hM (p : Fin (m + 1) × ι) {q : Fin (m + 1) × ι} (hq : q.1 ≠ 0) :
      M p q = (1 : Matrix _ _ R) p q := by
    obtain ⟨i, j⟩ := q
    obtain ⟨i, rfl⟩ := Fin.exists_succ_eq.2 hq
    simp only [M, of_apply, hσsucc, hb, b.repr_self, Finsupp.coe_single, one_eq_pi_single,
      Pi.single_comm]
  have h₁ : M.toBlock (¬·.1 = 0) (¬·.1 = 0) = 1 := by
    rw [← toBlock_one_self]
    ext p q
    exact hM _ q.property
  let ε : ι ≃ {p : Fin (m + 1) × ι // p.1 = 0} :=
    { toFun j := ⟨(0, j), rfl⟩
      invFun p := p.val.2
      left_inv _ := rfl
      right_inv p := Subtype.ext (Prod.ext p.property.symm rfl) }
  have h₀ : (M.toBlock (·.1 = 0) (·.1 = 0)).submatrix ε ε =
      .of fun i j ↦ b.repr (x * b (Fin.last m, j)) (0, i) := by
    ext i j
    simp only [M, ε, submatrix_apply, of_apply, Equiv.coe_fn_mk, hσ0]
  rw [Algebra.norm_eq_matrix_det b, hσ, det_permute', hsign,
    M.twoBlockTriangular_det' (·.1 = 0) fun p hp q hq ↦ by
      rw [hM p hq, one_apply_ne (by rintro rfl; exact hq hp)],
    h₁, det_one, mul_one, ← det_submatrix_equiv_self ε, h₀]
  simp

/-- The norm of a quotient is the quotient of the norms. When `L` is not finite over `K` both sides
are `1`. -/
theorem Algebra.norm_div {K L : Type*} [Field K] [DivisionRing L] [Algebra K L] (x y : L) :
    Algebra.norm K (x / y) = Algebra.norm K x / Algebra.norm K y := by
  by_cases h : Module.Finite K L
  · exact map_div' _ Algebra.norm_inv x y
  · simp [Algebra.norm_eq_one_of_not_module_finite h]

/-- Let `L / K` be a finite extension of fields and `H` a subgroup of `Lˣ`. If `x ∈ L` has norm a
unit `u` of `K` and every unit of `L` with value `x` lies in `H`, then `u` lies in the image of `H`
under the norm on units. -/
theorem Algebra.mem_map_unitsMap_norm_of_norm_eq {K L : Type*} [Field K] [Field L] [Algebra K L]
    [FiniteDimensional K L] {H : Subgroup Lˣ} {x : L} (hx : ∀ v : Lˣ, (v : L) = x → v ∈ H)
    {u : Kˣ} (hu : Algebra.norm K x = u) :
    u ∈ H.map (Units.map (Algebra.norm K : L →* K)) := by
  have hx0 : x ≠ 0 := Algebra.norm_ne_zero_iff.1 (hu ▸ u.ne_zero)
  exact ⟨Units.mk0 x hx0, hx _ rfl, Units.ext (by simp [hu])⟩

/-- **Surjectivity of the norm in a tower.** Let `F ⊆ E ⊆ L` be a tower of fields. If the norm from
`L` to `F` is surjective, then so is the norm from `E` to `F`. -/
theorem Algebra.norm_surjective_tower_bot {F E L : Type*} [Field F] [Field E] [Field L]
    [Algebra F E] [Algebra E L] [Algebra F L] [IsScalarTower F E L]
    (h : Function.Surjective (Algebra.norm F : L → F)) :
    Function.Surjective (Algebra.norm F : E → F) := by
  -- The norm of an infinite extension is constant, so `L / F` is finite.
  have : Module.Finite F L := by
    by_contra hfin
    obtain ⟨y, hy⟩ := h 0
    exact one_ne_zero ((Algebra.norm_eq_one_of_not_module_finite hfin y).symm.trans hy)
  have : Module.Finite F E := .of_injective (IsScalarTower.toAlgHom F E L).toLinearMap
    (algebraMap E L).injective
  have : Module.Finite E L := .of_restrictScalars_finite F E L
  exact fun x ↦ (h x).imp' (Algebra.norm E) fun _ hy ↦ Algebra.norm_norm.trans hy
