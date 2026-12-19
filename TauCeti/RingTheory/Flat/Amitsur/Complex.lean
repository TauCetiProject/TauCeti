/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Homology.ShortComplex.ModuleCat
public import Mathlib.Algebra.Homology.ShortComplex.HomologicalComplex
public import TauCeti.RingTheory.Flat.Amitsur.Basic

/-!
# Faithfully flat Amitsur exactness

The degree-`n` term is an iterated tensor product of `n + 1` copies of the algebra
with the coefficient module. Its differential is the alternating sum of the unit
insertions. Tensoring once more with the algebra gives a contraction by
multiplication of the two leftmost factors. Faithfully flat descent reflects
exactness back to the original complex.

See the Stacks Project, Lemma 35.3.6, Tag 023M.
-/

public section

open TensorProduct CategoryTheory

namespace TauCeti.Amitsur

universe u v w

variable {R : Type u} [CommRing R] (S : Type v) (M : Type w) [Ring S] [Algebra R S]
  [AddCommGroup M] [Module R M]

/-- The unaugmented Amitsur term in degree `n`. -/
noncomputable abbrev cochain : ℕ → ModuleCat.{max v w} R
  | 0 => ModuleCat.of R (S ⊗[R] M)
  | n + 1 => ModuleCat.of R (S ⊗[R] cochain n)

/-- An alternating sum with the leftmost insertion positive.
In degree zero this is the negative of the existing descent differential. -/
noncomputable def differential : (n : ℕ) → cochain (R := R) S M n →ₗ[R] cochain (R := R) S M (n + 1)
  | 0 => -d₀ (R := R) S M
  | n + 1 =>
    let insert : S ⊗[R] cochain (R := R) S M n →ₗ[R]
        S ⊗[R] cochain (R := R) S M (n + 1) :=
      TensorProduct.mk R S (cochain (R := R) S M (n + 1)) 1
    insert - (differential n).lTensor S

@[simp]
theorem differential_zero : differential (R := R) S M 0 = -d₀ (R := R) S M := (rfl)

@[simp]
theorem differential_succ_tmul (n : ℕ) (s : S) (x : cochain (R := R) S M n) :
    differential (R := R) S M (n + 1) (s ⊗ₜ[R] x) =
      1 ⊗ₜ[R] (s ⊗ₜ[R] x) - s ⊗ₜ[R] differential (R := R) S M n x := by
  simp [differential]

@[simp]
theorem differential_comp (n : ℕ) :
    differential (R := R) S M (n + 1) ∘ₗ differential (R := R) S M n = 0 := by
  induction n with
  | zero =>
    ext s m
    simp [differential, d₀_def, tmul_sub]
  | succ n ih =>
    apply TensorProduct.ext'
    intro s x
    have hx : differential (R := R) S M (n + 1) (differential (R := R) S M n x) = 0 :=
      DFunLike.congr_fun ih x
    erw [LinearMap.comp_apply, LinearMap.zero_apply, differential_succ_tmul S M n s x,
      map_sub, differential_succ_tmul S M (n + 1) 1 (s ⊗ₜ[R] x),
      differential_succ_tmul S M (n + 1) s (differential (R := R) S M n x),
      differential_succ_tmul S M n s x, hx]
    simp [tmul_sub]

/-- Multiplying the two leftmost factors contracts the base-changed differential. -/
theorem tensorProductMulLeft_comp_lTensor_differential_succ (n : ℕ) :
    tensorProductMulLeft (R := R) S (cochain (R := R) S M (n + 1)) ∘ₗ
        (differential (R := R) S M (n + 1)).lTensor S =
      LinearMap.id - (differential (R := R) S M n).lTensor S ∘ₗ
        tensorProductMulLeft (R := R) S (cochain (R := R) S M n) := by
  ext s t x
  -- Tensor extensionality curries twice, so evaluate both linear maps on the pure tensor.
  change (tensorProductMulLeft (R := R) S (cochain (R := R) S M (n + 1)) ∘ₗ
      (differential (R := R) S M (n + 1)).lTensor S) (s ⊗ₜ[R] (t ⊗ₜ[R] x)) =
    (LinearMap.id (R := R) (M := S ⊗[R] cochain (R := R) S M (n + 1)) -
      (differential (R := R) S M n).lTensor S ∘ₗ
      tensorProductMulLeft (R := R) S (cochain (R := R) S M n)) (s ⊗ₜ[R] (t ⊗ₜ[R] x))
  simp only [LinearMap.comp_apply, LinearMap.sub_apply, LinearMap.id_apply,
    LinearMap.lTensor_tmul, tensorProductMulLeft_tmul]
  erw [differential_succ_tmul S M n t x]
  simp [tmul_sub]

/-- In every positive degree, each cocycle of a faithfully flat Amitsur complex is
a coboundary. -/
theorem exact_differential [Module.FaithfullyFlat R S] (n : ℕ) :
    Function.Exact (differential (R := R) S M n) (differential (R := R) S M (n + 1)) := by
  apply Module.FaithfullyFlat.lTensor_reflects_exact R S
  refine LinearMap.exact_of_comp_of_mem_range ?_ fun y hy ↦ ?_
  · rw [← LinearMap.lTensor_comp, differential_comp, LinearMap.lTensor_zero]
  · let h := tensorProductMulLeft (R := R) S (cochain (R := R) S M n)
    refine ⟨h y, ?_⟩
    have hk := DFunLike.congr_fun
      (tensorProductMulLeft_comp_lTensor_differential_succ S M n) y
    simp only [LinearMap.comp_apply, hy, map_zero, LinearMap.sub_apply,
      LinearMap.id_apply] at hk
    exact (sub_eq_zero.mp hk.symm).symm

/-- At the augmentation, every cocycle is the image of a coefficient. -/
theorem exact_augmentation [Module.FaithfullyFlat R S] :
    Function.Exact (TensorProduct.mk R S M 1) (differential (R := R) S M 0) := by
  intro x
  rw [differential_zero, LinearMap.neg_apply, neg_eq_zero]
  exact Module.FaithfullyFlat.exact_mk_one_lTensor_sub_mk_one S M x

/-- The unaugmented Amitsur cochain complex of an algebra with module coefficients. -/
noncomputable abbrev complex : CochainComplex (ModuleCat.{max v w} R) ℕ :=
  CochainComplex.of (cochain (R := R) S M)
    (fun n ↦ ModuleCat.ofHom (differential (R := R) S M n)) fun n ↦ by
      ext x
      exact DFunLike.congr_fun (differential_comp (R := R) S M n) x

/-- The differential between adjacent degrees is the alternating unit-insertion map. -/
theorem complex_d (n : ℕ) :
    (complex (R := R) S M).d n (n + 1) =
      ModuleCat.ofHom (differential (R := R) S M n) :=
  CochainComplex.of_d (cochain (R := R) S M)
    (fun j ↦ ModuleCat.ofHom (differential (R := R) S M j)) n

/-- The Amitsur cochain complex is exact in positive degrees for faithfully flat algebras. -/
theorem exactAt_complex_succ [Module.FaithfullyFlat R S] (n : ℕ) :
    (complex (R := R) S M).ExactAt (n + 1) := by
  rw [HomologicalComplex.exactAt_iff' _ n (n + 1) (n + 1 + 1)
    ((ComplexShape.up _).prev_eq' (by rfl)) ((ComplexShape.up _).next_eq' (by rfl)),
    ShortComplex.ShortExact.moduleCat_exact_iff_function_exact]
  -- The two arrows of the short complex are the adjacent cochain differentials.
  change Function.Exact ((complex (R := R) S M).d n (n + 1))
    ((complex (R := R) S M).d (n + 1) (n + 1 + 1))
  rw [complex_d, complex_d]
  exact exact_differential (R := R) S M n

end TauCeti.Amitsur
