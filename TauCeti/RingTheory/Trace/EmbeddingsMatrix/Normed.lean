/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.Normed.Module.Basic
public import TauCeti.RingTheory.Trace.EmbeddingsMatrix.Basic

/-!
# Small invertible matrices of algebra homomorphism values

For a full family of distinct algebra homomorphisms from a finite-dimensional seminormed
commutative algebra over a nontrivially normed field to an extension field,
`TauCeti.exists_basis_norm_lt_and_isUnit_embeddingsMatrix` gives a basis of arbitrarily
small vectors whose matrix of homomorphism values is invertible. The strengthened
`TauCeti.exists_bounded_embeddingsMatrix` also provides bounds for its entries after mapping
to a normed algebra, using a bound on a ball in the source.
-/

public section

namespace TauCeti

/-- For a full family of distinct algebra homomorphisms to a field, there is an invertible matrix
of their values on a basis whose elements have norm less than any given positive bound. -/
theorem exists_basis_norm_lt_and_isUnit_embeddingsMatrix {F K Ω : Type*} [NontriviallyNormedField F]
    [SeminormedCommRing K] [NormedAlgebra F K] [FiniteDimensional F K] [Field Ω] [Algebra F Ω]
    {k : ℕ} (σ : Fin k → K →ₐ[F] Ω) (hσ : Function.Injective σ)
    (hk : Module.finrank F K = k) {ε : ℝ} (hε : 0 < ε) :
    ∃ b : Module.Basis (Fin k) F K, (∀ j, ‖b j‖ < ε) ∧
      IsUnit ((Algebra.embeddingsMatrix F Ω (b : Fin k → K)).submatrix id σ) := by
  let b := Module.finBasisOfFinrankEq F K hk
  have h (j : Fin k) : ∃ c : F, 0 < ‖c‖ ∧ ‖c‖ * ‖b j‖ < ε := by
    have hpos : 0 < ‖b j‖ + 1 := by positivity
    obtain ⟨c, hc, hc'⟩ := NormedField.exists_norm_lt F (div_pos hε hpos)
    refine ⟨c, hc, ?_⟩
    exact (mul_le_mul_of_nonneg_left (by simp) hc.le).trans_lt ((lt_div_iff₀ hpos).mp hc')
  choose c hc hc' using h
  let e := b.unitsSMul (fun j ↦ Units.mk0 (c j) (norm_pos_iff.mp (hc j)))
  refine ⟨e, fun j ↦ ?_, ?_⟩
  · simpa [e, Module.Basis.unitsSMul_apply, Units.smul_def, norm_smul] using hc' j
  · rw [← Matrix.linearIndependent_col_iff_isUnit]
    have h := (linearIndependent_algHom_toLinearMap F K Ω).comp σ hσ
    have hcoord : ((Algebra.embeddingsMatrix F Ω (e : Fin k → K)).submatrix id σ).col =
        (e.constr Ω).symm.toLinearMap ∘ (fun i ↦ (σ i).toLinearMap) := by
      funext i j
      simp only [Matrix.col_apply, Matrix.submatrix_apply, id_eq,
        Algebra.embeddingsMatrix_apply, Function.comp_apply, LinearEquiv.coe_coe,
        Module.Basis.constr_symm_apply, AlgHom.coe_toLinearMap]
    rw [hcoord]
    exact h.map' (e.constr Ω).symm.toLinearMap
      (LinearMap.ker_eq_bot.mpr (e.constr Ω).symm.injective)

/-- A basis can be chosen so that its embedding matrix remains invertible and its mapped
entries satisfy a prescribed extra scalar bound, provided evaluation on a ball satisfies the
original bounds. -/
theorem exists_bounded_embeddingsMatrix {𝕜 F K R : Type*} [NontriviallyNormedField 𝕜]
    [SeminormedCommRing F] [NormedAlgebra 𝕜 F] [FiniteDimensional 𝕜 F]
    [Field K] [Algebra 𝕜 K] [SeminormedCommRing R] [Algebra K R]
    [NormedSpace 𝕜 R] [IsScalarTower 𝕜 K R] {k : ℕ} {r : Fin k → ℝ}
    (σ : Fin k → F →ₐ[𝕜] K) (hσ : Function.Injective σ)
    (hk : Module.finrank 𝕜 F = k) {ε C : ℝ} (hε : 0 < ε)
    (hbound : ∀ y : F, ‖y‖ ≤ ε → ∀ i, ‖algebraMap K R (σ i y)‖ ≤ r i) :
    ∃ b : Module.Basis (Fin k) 𝕜 F, (∀ j, ‖b j‖ ≤ ε) ∧
      IsUnit ((Algebra.embeddingsMatrix 𝕜 K (b : Fin k → F)).submatrix id σ) ∧
      ∀ i j, ‖algebraMap K R (σ i (b j))‖ * C ≤ r i := by
  obtain ⟨t, ht⟩ := NormedField.exists_lt_norm 𝕜 (max 1 C)
  have htone : 1 ≤ ‖t‖ := (le_max_left _ _).trans ht.le
  have htC : C ≤ ‖t‖ := (le_max_right _ _).trans ht.le
  have htpos : 0 < ‖t‖ := zero_lt_one.trans_le htone
  obtain ⟨b, hb, hu⟩ :=
    exists_basis_norm_lt_and_isUnit_embeddingsMatrix σ hσ hk (div_pos hε htpos)
  refine ⟨b, fun j ↦ (hb j).le.trans (div_le_self hε.le htone), hu, ?_⟩
  intro i j
  have htb : ‖t • b j‖ ≤ ε := by
    rw [norm_smul]
    simpa [mul_comm] using ((lt_div_iff₀ htpos).mp (hb j)).le
  have hscaled := hbound (t • b j) htb i
  rw [map_smul, ← Algebra.ofId_apply (R := K) R, (Algebra.ofId K R).map_smul_of_tower,
    norm_smul] at hscaled
  exact (mul_le_mul_of_nonneg_left htC (norm_nonneg _)).trans
    (by simpa [mul_comm] using hscaled)

end TauCeti
