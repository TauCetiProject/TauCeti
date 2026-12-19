/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Data.Matrix.Basic
public import TauCeti.RingTheory.Derivation.TwistedLeibniz
public import TauCeti.RingTheory.GradedAlgebra.FreeGradedCommutative
import Mathlib.Tactic.FinCases
import TauCeti.LinearAlgebra.Matrix.Triangular

/-!
# Extending twisted Leibniz maps from free generators

Given two algebra maps `φ ψ : A →ₐ[K] B`, a linear map with the rule
`D (a * b) = φ a * D b + D a * ψ b` is determined by the free generators.
The values `b i` extend precisely when they satisfy the differentiated Koszul
relations. The existence argument applies the native free-algebra lift to the
upper triangular matrices with diagonal entries `φ (x i), ψ (x i)` and upper
right entry `b i`, then reads off that entry.

The two algebra maps may be different and the target algebra may be noncommutative.
This file gives existence and uniqueness of twisted Leibniz maps from their values on
free generators. Degree and square-zero conditions are not addressed here.
-/

public section

open scoped Matrix

namespace TauCeti

namespace IsFreeGradedCommutative

variable {K A B ι : Type*} [CommRing K] [Invertible (2 : K)]
  [Ring A] [Algebra K A] [Ring B] [Algebra K B] [LinearOrder ι]
  {𝒜 : ℤ → Submodule K A} {x : ι → A} {deg : ι → ℕ}

omit [Invertible (2 : K)] in
private theorem map_x_mul_x (hx : IsFreeGradedCommutative 𝒜 x deg)
    (f : A →ₐ[K] B) (i j : ι) :
    f (x i) * f (x j) = ((deg i : ℤ) * deg j).negOnePow • (f (x j) * f (x i)) := by
  simpa only [map_mul, Units.smul_def, map_zsmul] using congrArg f (hx.mul_comm i j)

omit [Invertible (2 : K)] in
private theorem upper_comm (hx : IsFreeGradedCommutative 𝒜 x deg)
    (φ ψ : A →ₐ[K] B) (b : ι → B)
    (hb : ∀ i j, φ (x i) * b j + b i * ψ (x j) =
      ((deg i : ℤ) * deg j).negOnePow • (φ (x j) * b i + b j * ψ (x i))) (i j : ι) :
    !![φ (x i), b i; 0, ψ (x i)] * !![φ (x j), b j; 0, ψ (x j)] =
      ((deg i : ℤ) * deg j).negOnePow •
        (!![φ (x j), b j; 0, ψ (x j)] * !![φ (x i), b i; 0, ψ (x i)]) := by
  have hφ := map_x_mul_x hx φ i j
  have hψ := map_x_mul_x hx ψ i j
  rw [Matrix.mul_fin_two, Matrix.mul_fin_two]
  ext r c
  fin_cases r <;> fin_cases c <;> simp [hφ, hψ, hb i j]

/-- Compatible generator values extend uniquely to a twisted Leibniz map between two algebra maps.
The compatibility is the differentiated Koszul relation; no degree condition on `b` is required. -/
theorem existsUnique_twistedLeibniz (hx : IsFreeGradedCommutative 𝒜 x deg)
    (φ ψ : A →ₐ[K] B) (b : ι → B)
    (hb : ∀ i j, φ (x i) * b j + b i * ψ (x j) =
      ((deg i : ℤ) * deg j).negOnePow • (φ (x j) * b i + b j * ψ (x i))) :
    ∃! D : A →ₗ[K] B, (∀ i, D (x i) = b i) ∧
      ∀ a c, D (a * c) = φ a * D c + D a * ψ c := by
  let u : ι → Matrix (Fin 2) (Fin 2) B := fun i => !![φ (x i), b i; 0, ψ (x i)]
  let F := hx.lift u (upper_comm hx φ ψ b hb)
  have hFx (i : ι) : F (x i) = u i := hx.lift_x u _ i
  have htri : (⊤ : Subalgebra K A).map F ≤
      Matrix.blockTriangularSubalgebra K B (id : Fin 2 → Fin 2) := by
    rw [← hx.adjoin_range_eq_top, AlgHom.map_adjoin]
    refine Algebra.adjoin_le ?_
    rintro _ ⟨_, ⟨i, rfl⟩, rfl⟩
    apply Matrix.mem_blockTriangularSubalgebra.mpr
    intro r c hrc
    fin_cases r <;> fin_cases c <;> simp_all [u]
  let U := Matrix.blockTriangularSubalgebra K B (id : Fin 2 → Fin 2)
  let F' : A →ₐ[K] U := F.codRestrict U fun a => htri ⟨a, Algebra.mem_top, rfl⟩
  have hφ : (Matrix.upperTriangularDiagonalAlgHom K B (Fin 2) 0).comp F' = φ :=
    hx.algHom_ext fun i => by simp [F', hFx, u]
  have hψ : (Matrix.upperTriangularDiagonalAlgHom K B (Fin 2) 1).comp F' = ψ :=
    hx.algHom_ext fun i => by simp [F', hFx, u]
  have hF'a (a : A) : (F' a : Matrix (Fin 2) (Fin 2) B) = F a := by
    simpa only [F'] using
      AlgHom.coe_codRestrict F U (fun a => htri ⟨a, Algebra.mem_top, rfl⟩) a
  have hφa (a : A) : F a 0 0 = φ a := by
    calc
      F a 0 0 = (F' a).val 0 0 := congrArg (fun M => M 0 0) (hF'a a).symm
      _ = φ a := by
        simpa only [AlgHom.comp_apply, Matrix.upperTriangularDiagonalAlgHom_apply] using
          AlgHom.congr_fun hφ a
  have hψa (a : A) : F a 1 1 = ψ a := by
    calc
      F a 1 1 = (F' a).val 1 1 := congrArg (fun M => M 1 1) (hF'a a).symm
      _ = ψ a := by
        simpa only [AlgHom.comp_apply, Matrix.upperTriangularDiagonalAlgHom_apply] using
          AlgHom.congr_fun hψ a
  let D : A →ₗ[K] B := (Matrix.entryLinearMap K B 0 1) ∘ₗ F.toLinearMap
  have hDx (i : ι) : D (x i) = b i := by
    simp [D, hFx, u]
  have hD (a c : A) : D (a * c) = φ a * D c + D a * ψ c := by
    exact matrixEntry_twistedLeibniz F φ ψ hφa hψa a c
  refine ⟨D, ⟨hDx, hD⟩, fun E hE => ?_⟩
  exact eq_of_twistedLeibniz_of_adjoin_eq_top φ ψ hE.2 hD hx.adjoin_range_eq_top (by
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
