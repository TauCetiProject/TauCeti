/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Data.Matrix.Mul
public import TauCeti.RingTheory.GradedAlgebra.FreeGradedCommutative
import Mathlib.Tactic.FinCases

/-!
# Extending twisted Leibniz maps from free generators

Given two algebra maps `φ ψ : A →ₐ[K] B`, a linear map with the rule
`D (a * b) = φ a * D b + D a * ψ b` is determined by the free generators.
The values `b i` extend precisely when they satisfy the differentiated Koszul
relations. The existence argument applies the native free-algebra lift to the
upper triangular matrices with diagonal entries `φ (x i), ψ (x i)` and upper
right entry `b i`, then reads off that entry.

No new derivation carrier is defined. The two algebra maps may be different;
the construction does not assume graded, commutative or finite-dimensional `B`.
This supplies an algebraic extension step for the differential constructions in
RationalHomotopyModels §1.3; degree and square-zero conditions are separate.
-/

public section

namespace TauCeti

section Uniqueness

variable {K A B : Type*} [CommRing K] [Ring A] [Algebra K A]
  [Ring B] [Algebra K B]

private theorem twisted_map_one (φ ψ : A →ₐ[K] B) (D : A →ₗ[K] B)
    (hl : ∀ a c, D (a * c) = φ a * D c + D a * ψ c) : D 1 = 0 := by
  have h : D 1 + 0 = D 1 + D 1 := by simpa using hl 1 1
  exact (add_left_cancel h).symm

private theorem twisted_ext (φ ψ : A →ₐ[K] B) {D E : A →ₗ[K] B}
    (hD : ∀ a c, D (a * c) = φ a * D c + D a * ψ c)
    (hE : ∀ a c, E (a * c) = φ a * E c + E a * ψ c)
    {S : Set A} (hS : Algebra.adjoin K S = ⊤) (hgen : ∀ a ∈ S, D a = E a) : D = E := by
  apply LinearMap.ext
  intro a
  suffices ∀ a ∈ Algebra.adjoin K S, D a = E a from this a (hS ▸ Algebra.mem_top)
  intro a ha
  induction ha using Algebra.adjoin_induction with
  | mem a ha => exact hgen a ha
  | algebraMap r =>
    rw [Algebra.algebraMap_eq_smul_one, map_smul, map_smul,
      twisted_map_one φ ψ D hD, twisted_map_one φ ψ E hE]
  | add a c _ _ ha hc => rw [map_add, map_add, ha, hc]
  | mul a c _ _ ha hc => rw [hD, hE, ha, hc]

private def upper (a b c : B) : Matrix (Fin 2) (Fin 2) B :=
  Matrix.of fun i j => if i = 0 then if j = 0 then a else b else if j = 0 then 0 else c

private theorem lower_left_zero (F : A →ₐ[K] Matrix (Fin 2) (Fin 2) B)
    {S : Set A} (hS : Algebra.adjoin K S = ⊤) (hgen : ∀ a ∈ S, F a 1 0 = 0) :
    ∀ a, F a 1 0 = 0 := by
  suffices ∀ a ∈ Algebra.adjoin K S, F a 1 0 = 0 from fun a => this a (hS ▸ Algebra.mem_top)
  intro a ha
  induction ha using Algebra.adjoin_induction with
  | mem a ha => exact hgen a ha
  | algebraMap r => simp [Algebra.algebraMap_eq_smul_one]
  | add a c _ _ ha hc => simp [map_add, ha, hc]
  | mul a c _ _ ha hc => simp [map_mul, Matrix.mul_apply, Fin.sum_univ_two, ha, hc]

private def diagonalHom (F : A →ₐ[K] Matrix (Fin 2) (Fin 2) B)
    (hF : ∀ a, F a 1 0 = 0) (i : Fin 2) : A →ₐ[K] B where
  toFun a := F a i i
  map_one' := by simp
  map_mul' a c := by
    fin_cases i <;> simp [map_mul, Matrix.mul_apply, Fin.sum_univ_two, hF]
  map_zero' := by simp
  map_add' a c := by simp
  commutes' r := by
    calc
      F (algebraMap K A r) i i = (r • F 1) i i := by
        rw [Algebra.algebraMap_eq_smul_one, map_smul]
      _ = r • (1 : B) := by simp
      _ = algebraMap K B r := (Algebra.algebraMap_eq_smul_one r).symm

end Uniqueness

namespace IsFreeGradedCommutative

variable {K A B ι : Type*} [CommRing K] [Invertible (2 : K)]
  [Ring A] [Algebra K A] [Ring B] [Algebra K B] [LinearOrder ι]
  {𝒜 : ℤ → Submodule K A} {x : ι → A} {deg : ι → ℕ}

omit [Invertible (2 : K)] in
private theorem upper_comm (hx : IsFreeGradedCommutative 𝒜 x deg)
    (φ ψ : A →ₐ[K] B) (b : ι → B)
    (hb : ∀ i j, φ (x i) * b j + b i * ψ (x j) =
      ((deg i : ℤ) * deg j).negOnePow • (φ (x j) * b i + b j * ψ (x i))) (i j : ι) :
    upper (φ (x i)) (b i) (ψ (x i)) * upper (φ (x j)) (b j) (ψ (x j)) =
      ((deg i : ℤ) * deg j).negOnePow •
        (upper (φ (x j)) (b j) (ψ (x j)) * upper (φ (x i)) (b i) (ψ (x i))) := by
  have hφ : φ (x i) * φ (x j) =
      ((deg i : ℤ) * deg j).negOnePow • (φ (x j) * φ (x i)) := by
    simpa only [map_mul, Units.smul_def, map_zsmul] using congrArg φ (hx.mul_comm i j)
  have hψ : ψ (x i) * ψ (x j) =
      ((deg i : ℤ) * deg j).negOnePow • (ψ (x j) * ψ (x i)) := by
    simpa only [map_mul, Units.smul_def, map_zsmul] using congrArg ψ (hx.mul_comm i j)
  ext r c
  fin_cases r <;> fin_cases c <;>
    simp [upper, Matrix.mul_apply, Fin.sum_univ_two, hφ, hψ, hb i j]

/-- Compatible generator values extend uniquely to a twisted Leibniz map between two algebra maps.
The compatibility is the differentiated Koszul relation; no degree condition on `b` is required. -/
theorem existsUnique_twistedLeibniz (hx : IsFreeGradedCommutative 𝒜 x deg)
    (φ ψ : A →ₐ[K] B) (b : ι → B)
    (hb : ∀ i j, φ (x i) * b j + b i * ψ (x j) =
      ((deg i : ℤ) * deg j).negOnePow • (φ (x j) * b i + b j * ψ (x i))) :
    ∃! D : A →ₗ[K] B, (∀ i, D (x i) = b i) ∧
      ∀ a c, D (a * c) = φ a * D c + D a * ψ c := by
  let u i := upper (φ (x i)) (b i) (ψ (x i))
  let F := hx.lift u (upper_comm hx φ ψ b hb)
  have hFx (i : ι) : F (x i) = u i := hx.lift_x u _ i
  have hF : ∀ a, F a 1 0 = 0 := lower_left_zero F hx.adjoin_range_eq_top (by
    rintro a ⟨i, rfl⟩
    simp [hFx, u, upper])
  have hφ : diagonalHom F hF 0 = φ := hx.algHom_ext fun i => by
    simp [diagonalHom, hFx, u, upper]
  have hψ : diagonalHom F hF 1 = ψ := hx.algHom_ext fun i => by
    simp [diagonalHom, hFx, u, upper]
  have hφa (a : A) : F a 0 0 = φ a := AlgHom.congr_fun hφ a
  have hψa (a : A) : F a 1 1 = ψ a := AlgHom.congr_fun hψ a
  let D : A →ₗ[K] B :=
    { toFun a := F a 0 1
      map_add' a c := by simp
      map_smul' r a := by simp }
  have hDx (i : ι) : D (x i) = b i := by simp [D, hFx, u, upper]
  have hD (a c : A) : D (a * c) = φ a * D c + D a * ψ c := by
    -- Evaluate the matrix product at its upper-right entry.
    change F (a * c) 0 1 = φ a * F c 0 1 + F a 0 1 * ψ c
    simp only [map_mul, Matrix.mul_apply, Fin.sum_univ_two, hφa, hψa]
  refine ⟨D, ⟨hDx, hD⟩, fun E hE => ?_⟩
  exact twisted_ext φ ψ hE.2 hD hx.adjoin_range_eq_top (by
    rintro a ⟨i, rfl⟩
    exact (hE.1 i).trans (hDx i).symm)

/-- The differentiated generator relations are also necessary for such an extension. -/
theorem existsUnique_twistedLeibniz_iff (hx : IsFreeGradedCommutative 𝒜 x deg)
    (φ ψ : A →ₐ[K] B) (b : ι → B) :
    (∃! D : A →ₗ[K] B, (∀ i, D (x i) = b i) ∧
      ∀ a c, D (a * c) = φ a * D c + D a * ψ c) ↔
    ∀ i j, φ (x i) * b j + b i * ψ (x j) =
      ((deg i : ℤ) * deg j).negOnePow • (φ (x j) * b i + b j * ψ (x i)) := by
  refine ⟨?_, hx.existsUnique_twistedLeibniz φ ψ b⟩
  rintro ⟨D, ⟨hDx, hD⟩, _⟩ i j
  have h := congrArg D (hx.mul_comm i j)
  simpa only [Units.smul_def, map_zsmul, hD, hDx] using h

/-- Every scalar assignment to the generators extends uniquely to a derivation at the augmentation.
The generator compatibility is automatic because the augmentation kills every generator. -/
theorem existsUnique_augmentationDerivation (hx : IsFreeGradedCommutative 𝒜 x deg)
    (b : ι → K) :
    ∃! D : A →ₗ[K] K, (∀ i, D (x i) = b i) ∧
      ∀ a c, D (a * c) = hx.augmentation a * D c + D a * hx.augmentation c :=
  hx.existsUnique_twistedLeibniz hx.augmentation hx.augmentation b (by
    intro i j
    simp only [augmentation_x, zero_mul, mul_zero, add_zero, smul_zero])

end IsFreeGradedCommutative

end TauCeti
