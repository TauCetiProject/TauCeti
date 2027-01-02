/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.BigOperators.Field
public import Mathlib.LinearAlgebra.Matrix.ToLinearEquiv
public import TauCeti.RingTheory.Derivation.Basic
import Mathlib.LinearAlgebra.Matrix.Block
import Mathlib.LinearAlgebra.LinearIndependent.Lemmas

/-!
# Wronskians and linear independence

The Wronskian of a finite family is the determinant whose rows are its successive
derivatives. In a differential field, it is nonzero exactly when the family is linearly independent
over the constant field of the derivation when the scalars act faithfully. The constant-field
hypothesis is explicit: every element killed by the derivation must come from the scalars.
No characteristic assumption is needed with this hypothesis.

Scalar changes of generators multiply the Wronskian by the determinant of the coefficient
matrix, so an invertible change of basis preserves its nonvanishing. This law holds over
commutative rings. A Wronskian that is a non-zero-divisor implies linear independence over any
faithfully acting scalar semiring. In an integral domain, nonvanishing suffices; the converse
requires an ambient differential field.

This criterion supplies the nonvanishing required to define ramification divisors of linear
series by Wronskians. The differential-field argument follows the Wronskian method in
D. M. Goldschmidt, *Algebraic Functions and Projective Curves*, GTM 215, Springer, 2003.

The criterion also shows that, in a differential field, a linear differential equation with `n`
linearly independent solutions over the constant field has order at least `n`, unless all its
coefficients are zero (`Derivation.eq_zero_of_sum_mul_iterate_eq_zero`). Hence `n` solutions of a
linear differential equation of order at most `n`, whose coefficients are not all zero, span all its
solutions over the constant field if they are linearly independent over it
(`Derivation.mem_span_range_of_sum_mul_iterate_eq_zero`). If the equation and these `n` solutions
are defined over a differential subfield that contains the constants, then every solution in the
larger field lies in the subfield (`Derivation.mem_range_of_sum_mul_iterate_eq_zero`).
-/

public section

noncomputable section

namespace Derivation

open Matrix

variable {k F : Type*}

section

variable [CommSemiring k] [CommRing F] [Algebra k F]

/-- The Wronskian of `f`: row `i` consists of its `i`-th derivatives. The empty
family has Wronskian `1`. -/
def wronskian (D : Derivation k F F) {n : ℕ} (f : Fin n → F) : F :=
  Matrix.det (Matrix.of fun i j : Fin n ↦ (D : F → F)^[i.val] (f j))

/-- The determinant characterizing the Wronskian. -/
theorem wronskian_def (D : Derivation k F F) {n : ℕ} (f : Fin n → F) :
    D.wronskian f = Matrix.det (Matrix.of fun i j : Fin n ↦ (D : F → F)^[i.val] (f j)) :=
  (rfl)

/-- A triangular change from plain derivation iterates to operators `E i` multiplies the
Wronskian by the product of its diagonal coefficients. The expansions are only needed
on the chosen family, and coefficients above the diagonal are ignored. -/
theorem det_eq_prod_mul_wronskian_of_triangular_expansion (D : Derivation k F F)
    {n : ℕ} (f : Fin n → F) (E : ℕ → F → F) (c : ℕ → ℕ → F)
    (hE : ∀ i j : Fin n, E i.val (f j) =
      ∑ q ∈ Finset.range (i.val + 1), c i.val q * (D : F → F)^[q] (f j)) :
    Matrix.det (Matrix.of fun i j : Fin n ↦ E i.val (f j)) =
      (∏ i : Fin n, c i.val i.val) * D.wronskian f := by
  let C : Matrix (Fin n) (Fin n) F := Matrix.of fun i j ↦ if j.val ≤ i.val then c i.val j.val else 0
  have htri : C.IsLowerTriangular := by
    intro i j hij
    have hij' : i < j := OrderDual.toDual_lt_toDual.mp hij
    simp only [C, Matrix.of_apply]
    rw [ite_eq_right (not_le_of_gt (Fin.lt_def.mp hij'))]
  have hmatrix :
      (Matrix.of fun i j : Fin n ↦ E i.val (f j)) =
        C * Matrix.of fun i j : Fin n ↦ (D : F → F)^[i.val] (f j) := by
    ext i j
    rw [Matrix.mul_apply]
    simp only [Matrix.of_apply, C]
    rw [hE, Fin.sum_univ_eq_sum_range
      (fun q ↦ (if q ≤ i.val then c i.val q else 0) * (D : F → F)^[q] (f j)) n]
    calc
      _ = ∑ q ∈ Finset.range (i.val + 1),
          (if q ≤ i.val then c i.val q else 0) * (D : F → F)^[q] (f j) :=
        Finset.sum_congr rfl fun q hq ↦ by
          rw [ite_eq_left (Nat.le_of_lt_succ (Finset.mem_range.mp hq))]
      _ = _ := Finset.sum_subset (Finset.range_mono i.isLt) fun q _ hq ↦ by
        have hqi : ¬ q ≤ i.val := fun h ↦ hq (Finset.mem_range.mpr (Nat.lt_succ_of_le h))
        rw [ite_eq_right hqi, zero_mul]
  rw [hmatrix, Matrix.det_mul, Matrix.det_of_isLowerTriangular C htri, wronskian_def]
  simp [C]

@[simp]
theorem wronskian_empty (D : Derivation k F F) (f : Fin 0 → F) : D.wronskian f = 1 := by
  rw [wronskian_def]
  exact Matrix.det_fin_zero

@[simp]
theorem wronskian_singleton (D : Derivation k F F) (f : Fin 1 → F) :
    D.wronskian f = f 0 := by
  rw [wronskian_def, Matrix.det_fin_one]
  simp

end

section

variable [CommRing k] [CommRing F] [Algebra k F]

/-- A scalar change of generators multiplies the Wronskian by the determinant of its
coefficient matrix. The columns of `A` give the coefficients of the new family. -/
theorem wronskian_sum_smul (D : Derivation k F F) {n : ℕ} (f : Fin n → F)
    (A : Matrix (Fin n) (Fin n) k) :
    D.wronskian (fun j ↦ ∑ i, A i j • f i) =
      D.wronskian f * algebraMap k F A.det := by
  classical
  have hmatrix :
      (Matrix.of fun i j : Fin n ↦ (D : F → F)^[i.val] (∑ l, A l j • f l)) =
        (Matrix.of fun i j : Fin n ↦ (D : F → F)^[i.val] (f j)) *
          (algebraMap k F).mapMatrix A := by
    ext i j
    simp only [Matrix.of_apply]
    rw [D.iterate_sum_smul]
    simp [Matrix.mul_apply, Algebra.smul_def, mul_comm]
  rw [wronskian_def, hmatrix, Matrix.det_mul, ← RingHom.map_det, ← wronskian_def]

/-- An invertible scalar change of generators preserves nonvanishing of the Wronskian.
This does not require the scalars to contain every constant of the derivation. -/
theorem wronskian_sum_smul_ne_zero_iff (D : Derivation k F F) {n : ℕ} (f : Fin n → F)
    (A : Matrix (Fin n) (Fin n) k) (hA : IsUnit A.det) :
    D.wronskian (fun j ↦ ∑ i, A i j • f i) ≠ 0 ↔ D.wronskian f ≠ 0 := by
  rw [D.wronskian_sum_smul]
  simpa using ((hA.map (algebraMap k F)).mul_left_inj (b := D.wronskian f) (c := 0)).not

end

/-- A Wronskian that is a non-zero-divisor implies linear independence over any faithfully
acting scalar semiring, even if the derivation has additional constants. -/
theorem linearIndependent_of_wronskian_mem_nonZeroDivisors [CommSemiring k] [CommRing F]
    [Algebra k F] [FaithfulSMul k F] (D : Derivation k F F)
    {n : ℕ} {f : Fin n → F} (hw : D.wronskian f ∈ nonZeroDivisors F) :
    LinearIndependent k f := by
  classical
  rw [wronskian_def] at hw
  apply Fintype.linearIndependent_iffₛ.mpr
  intro a b hab j
  apply FaithfulSMul.algebraMap_injective k F
  have hjets :
      (Matrix.of fun i j : Fin n ↦ (D : F → F)^[i.val] (f j)) *ᵥ
          (fun j ↦ algebraMap k F (a j)) =
        (Matrix.of fun i j : Fin n ↦ (D : F → F)^[i.val] (f j)) *ᵥ
          (fun j ↦ algebraMap k F (b j)) := by
    ext i
    have h := congrArg (D : F → F)^[i.val] hab
    simp only [D.iterate_sum_smul] at h
    simpa [Matrix.mulVec, dotProduct, Algebra.smul_def, mul_comm] using h
  exact congrFun (Matrix.mulVec_injective_of_det_mem_nonZeroDivisors hw hjets) j

/-- Nonzero Wronskian implies linear independence over any faithfully acting scalar
semiring, even if the derivation has additional constants. -/
theorem linearIndependent_of_wronskian_ne_zero [CommSemiring k] [CommRing F]
    [NoZeroDivisors F] [Algebra k F] [FaithfulSMul k F] (D : Derivation k F F)
    {n : ℕ} {f : Fin n → F} (hw : D.wronskian f ≠ 0) : LinearIndependent k f :=
  D.linearIndependent_of_wronskian_mem_nonZeroDivisors (mem_nonZeroDivisors_of_ne_zero hw)

/-- If the Wronskian matrix of `f` is singular while that of its first `n` members is not, and
every constant of the derivation comes from the scalars, then there is a `k`-linear relation
among the `f j` whose last coefficient maps to `1`. -/
private theorem exists_smul_eq_zero_of_wronskian_eq_zero [CommSemiring k] [Field F] [Algebra k F]
    (D : Derivation k F F) (hconst : ∀ y : F, D y = 0 → ∃ a : k, algebraMap k F a = y) {n : ℕ}
    {f : Fin (n + 1) → F}
    (hN : (Matrix.of fun i j : Fin n ↦ (D : F → F)^[i.val] (f j.castSucc)).det ≠ 0)
    (hdet : (Matrix.of fun i j : Fin (n + 1) ↦ (D : F → F)^[i.val] (f j)).det = 0) :
    ∃ a : Fin (n + 1) → k, ∑ j, a j • f j = 0 ∧ algebraMap k F (a (Fin.last n)) = 1 := by
  classical
  let M : Matrix (Fin (n + 1)) (Fin (n + 1)) F :=
    Matrix.of fun i j ↦ (D : F → F)^[i.val] (f j)
  let N : Matrix (Fin n) (Fin n) F :=
    Matrix.of fun i j ↦ (D : F → F)^[i.val] (f j.castSucc)
  obtain ⟨c, hc, hMc⟩ := Matrix.exists_mulVec_eq_zero_iff.mpr hdet
  have hrow (i : Fin (n + 1)) : ∑ j, M i j * c j = 0 :=
    congrFun hMc i
  -- The independent initial family makes the last kernel coefficient nonzero.
  have hlast : c (Fin.last n) ≠ 0 := by
    intro hz
    have hNc : N *ᵥ (fun j ↦ c j.castSucc) = 0 := by
      ext i
      have h := hrow i.castSucc
      simpa [Fin.sum_univ_castSucc, hz, M, N, Matrix.mulVec, dotProduct] using h
    have hzero := Matrix.eq_zero_of_mulVec_eq_zero hN hNc
    apply hc
    ext j
    refine Fin.lastCases ?_ (fun i ↦ ?_) j
    · exact hz
    · exact congrFun hzero i
  let b : Fin (n + 1) → F := fun j ↦ c j / c (Fin.last n)
  have hb : b (Fin.last n) = 1 := div_self hlast
  have hMb (i : Fin (n + 1)) : ∑ j, M i j * b j = 0 := by
    simp only [b, ← mul_div_assoc, ← Finset.sum_div, hrow, zero_div]
  -- Normalize that coefficient to one, then differentiate and subtract the next row.
  have hDb : N *ᵥ (fun j ↦ D (b j.castSucc)) = 0 := by
    ext i
    have hd := congrArg D (hMb i.castSucc)
    have hnext := hMb i.succ
    have hshift (j : Fin (n + 1)) : D (M i.castSucc j) = M i.succ j := by
      simp [M, Function.iterate_succ_apply']
    have hsum : ∑ j, M i.castSucc j * D (b j) = 0 := by
      simpa only [map_sum, D.leibniz, smul_eq_mul, hshift, mul_comm (b _),
        Finset.sum_add_distrib, hnext, zero_add, add_zero, D.map_zero] using hd
    simpa [Fin.sum_univ_castSucc, hb, M, N, Matrix.mulVec, dotProduct] using hsum
  have hDbzero := Matrix.eq_zero_of_mulVec_eq_zero hN hDb
  -- The resulting kernel vector vanishes, so the original relation has constant coefficients.
  have hkill (j : Fin (n + 1)) : D (b j) = 0 := by
    refine Fin.lastCases ?_ (fun i ↦ ?_) j
    · simp [hb]
    · exact congrFun hDbzero i
  choose a ha using fun j ↦ hconst (b j) (hkill j)
  have hrel : ∑ j, a j • f j = 0 := by
    simpa [M, ← ha, Algebra.smul_def, mul_comm] using hMb 0
  exact ⟨a, hrel, by rw [ha, hb]⟩

/-- A linearly independent family has nonzero Wronskian if every constant of the
derivation comes from the scalars. -/
theorem wronskian_ne_zero_of_linearIndependent [CommSemiring k] [Field F] [Algebra k F]
    (D : Derivation k F F)
    (hconst : ∀ y : F, D y = 0 → ∃ a : k, algebraMap k F a = y)
    {n : ℕ} {f : Fin n → F} (hf : LinearIndependent k f) : D.wronskian f ≠ 0 := by
  classical
  induction n with
  | zero => simp
  | succ n ih =>
    intro hdet
    rw [wronskian_def] at hdet
    obtain ⟨a, hrel, hlast⟩ := exists_smul_eq_zero_of_wronskian_eq_zero D hconst
      (by
        simpa only [wronskian_def, Function.comp_def] using
          ih (hf.comp Fin.castSucc (Fin.castSucc_injective n))) hdet
    have hazero := Fintype.linearIndependent_iffₛ.mp hf a 0 (by simpa using hrel) (Fin.last n)
    simp [hazero] at hlast

/-- The Wronskian detects linear independence when the scalars embed faithfully and
contain every constant of the derivation. -/
theorem wronskian_ne_zero_iff [CommSemiring k] [Field F] [Algebra k F]
    [FaithfulSMul k F] (D : Derivation k F F)
    (hconst : ∀ y : F, D y = 0 → ∃ a : k, algebraMap k F a = y)
    {n : ℕ} (f : Fin n → F) : D.wronskian f ≠ 0 ↔ LinearIndependent k f :=
  ⟨D.linearIndependent_of_wronskian_ne_zero,
    D.wronskian_ne_zero_of_linearIndependent hconst⟩

/-! ### Solutions of linear differential equations -/

/-- **Independent solutions bound the order.** In a differential field whose constants all come from
`k`, a linear differential equation `∑ i < n, aᵢ y⁽ⁱ⁾ = 0` with `n` linearly independent solutions
over `k` has only zero coefficients. -/
theorem eq_zero_of_sum_mul_iterate_eq_zero [CommSemiring k] [Field F] [Algebra k F]
    (D : Derivation k F F) (hconst : ∀ y : F, D y = 0 → ∃ a : k, algebraMap k F a = y) {n : ℕ}
    {a f : Fin n → F} (hf : LinearIndependent k f) (hfa : ∀ j, ∑ i, a i * D^[i] (f j) = 0) :
    a = 0 := by
  by_contra ha
  -- Otherwise `a` is a nonzero vector in the left kernel of the Wronskian matrix.
  refine D.wronskian_ne_zero_of_linearIndependent hconst hf ?_
  rw [wronskian_def, ← Matrix.exists_vecMul_eq_zero_iff]
  exact ⟨a, ha, funext fun j ↦ by simpa [Matrix.vecMul, dotProduct] using hfa j⟩

section Solutions

variable [Field k] [Field F] [Algebra k F] {n : ℕ}

/-- **Independent solutions span.** In a differential field whose constants all come from `k`, let
`f₁, …, fₙ` be `k`-linearly independent solutions of the linear differential equation
`∑ i ≤ n, aᵢ y⁽ⁱ⁾ = 0`, whose coefficients are not all zero. Then every solution is a `k`-linear
combination of `f₁, …, fₙ`. -/
theorem mem_span_range_of_sum_mul_iterate_eq_zero (D : Derivation k F F)
    (hconst : ∀ y : F, D y = 0 → ∃ a : k, algebraMap k F a = y) {a : Fin (n + 1) → F} (ha : a ≠ 0)
    {f : Fin n → F} (hf : LinearIndependent k f) (hfa : ∀ j, ∑ i, a i * D^[i] (f j) = 0) {g : F}
    (hg : ∑ i, a i * D^[i] g = 0) : g ∈ Submodule.span k (Set.range f) := by
  by_contra h
  -- Otherwise `f₁, …, fₙ, g` are `n + 1` independent solutions.
  refine ha <| D.eq_zero_of_sum_mul_iterate_eq_zero hconst (hf.finSnoc h) <|
    Fin.lastCases ?_ fun j ↦ ?_
  · simpa using hg
  · simpa using hfa j

/-- **A full solution basis in a subfield contains all solutions.** Let `L : E → F` be a map of
differential fields, where the constants of `F` all come from `k`. If a linear differential equation
of order at most `n` over `E`, whose coefficients are not all zero, has `n` linearly independent
solutions in `E`, then each of its solutions in `F` comes from `E`. -/
theorem mem_range_of_sum_mul_iterate_eq_zero {E : Type*} [Field E] [Algebra k E]
    (D : Derivation k F F) (δ : Derivation k E E) (L : E →ₐ[k] F) (hL : ∀ x, L (δ x) = D (L x))
    (hconst : ∀ y : F, D y = 0 → ∃ a : k, algebraMap k F a = y) {a : Fin (n + 1) → E} (ha : a ≠ 0)
    {f : Fin n → E} (hf : LinearIndependent k f) (hfa : ∀ j, ∑ i, a i * δ^[i] (f j) = 0) {g : F}
    (hg : ∑ i, L (a i) * D^[i] g = 0) : g ∈ L.range := by
  have hLi (i : ℕ) (x : E) : L (δ^[i] x) = D^[i] (L x) :=
    Function.Semiconj.iterate_right (f := L) hL i x
  have hinj : Function.Injective L := (L : E →+* F).injective
  refine (Submodule.span_le (p := Subalgebra.toSubmodule L.range)).2 ?_ <|
    D.mem_span_range_of_sum_mul_iterate_eq_zero hconst (a := L ∘ a)
      ((hinj.comp_left.ne_iff' (by ext; simp)).2 ha)
      (hf.map' L.toLinearMap (LinearMap.ker_eq_bot.2 hinj)) (fun j ↦ ?_) hg
  · rintro _ ⟨j, rfl⟩
    exact ⟨f j, rfl⟩
  · simpa [hLi] using congrArg L (hfa j)

end Solutions

end Derivation
