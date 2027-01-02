/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.RepresentationTheory.Coinduced
import Mathlib.Topology.Algebra.Group.Matrix
public import TauCeti.LinearAlgebra.Matrix.GeneralLinearGroup.UpperTriangular.Basic
public import TauCeti.RepresentationTheory.Langlands.SatakeParameter.FiniteAdeleRing
public import TauCeti.RepresentationTheory.Smooth.Basic
import TauCeti.Analysis.Complex.Sqrt
import TauCeti.Data.Fintype.Fin
import TauCeti.NumberTheory.HeckeRing.GL2.CoinducedCharacter
import TauCeti.NumberTheory.HeckeRing.GLn.Topology
import TauCeti.NumberTheory.HeckeRing.GLn.DiscreteValuationRing.Inversion
import TauCeti.NumberTheory.HeckeRing.GLn.ValuationSubring
import TauCeti.RepresentationTheory.HeckeAlgebra.Spherical.Coinduced
import TauCeti.RepresentationTheory.Smooth.Induction.LocalFactor
import TauCeti.RingTheory.DedekindDomain.FiniteAdeleRing.CongruenceLevel.NhdsBasis

/-!
# Satake parameters of coinduced representations

Two results compute the Satake parameters of a representation induced from the upper triangular
matrices.

Let `K` be the fraction field of a discrete valuation ring `R` with `q` elements in its residue
field, and let `σ` be a character of the upper triangular subgroup of `GL₂(K)` that is trivial on
the integral matrices and has the value `q ^ (-1/2) z₀` at `diag(ϖ, 1)` and `q ^ (1/2) z₁` at
`diag(1, ϖ)`. In other words, `σ` is the product of the square root of the modulus character with
the unramified character whose values at `diag(ϖ, 1)` and `diag(1, ϖ)` are `z₀` and `z₁`. The
coinduction of `σ` to `GL₂(K)` has the Satake parameter `diag(z₀, z₁)`.

Let `P` be a subgroup of `GL_n(𝔸ᶠ)`, for the finite adeles `𝔸ᶠ` of a Dedekind domain, with component
`Q ≤ GL_n(F_v)` at a place `v`. The Satake parameter at `v` of the smooth coinduction from `P` of a
smooth representation `σ` is that of the coinduction from `Q` of the restriction of `σ` to `Q`.

## Main results

* `Representation.hasSatakeParameter_coind_diagonal`: the Satake parameter of an unramified
  principal series of `GL₂`.
* `Representation.HasSatakeParameter.hasSatakeParameterAt_smoothVectors_coind`: the passage from
  one place to the finite adeles.

## References

* D. Bump, *Automorphic Forms and Representations*, §4.6.
* W. Casselman, *The unramified principal series of `p`-adic groups. I. The spherical function*,
  Compositio Math. **40** (1980), 387–406.
-/

public section

open HeckeRing.GLn IsDedekindDomain IsLocalRing Matrix Subgroup.HeckeFunctionAlgebra TauCeti

namespace Representation

section DiscreteValuationRing

variable {R K : Type*} [CommRing R] [IsDomain R] [IsDiscreteValuationRing R]
  [Finite (ResidueField R)] [Field K] [Algebra R K] [IsFractionRing R K] {ϖ : R} {π : Kˣ}

/-- **The Satake parameter of an unramified principal series of `GL₂`.** Let `σ` be a character of
the upper triangular matrices that is trivial on the integral ones, with the value `q ^ (-1/2) z₀`
at `diag(ϖ, 1)` and `q ^ (1/2) z₁` at `diag(1, ϖ)`. Then the coinduction of `σ` has the Satake
parameter `diag(z₀, z₁)`. -/
theorem hasSatakeParameter_coind_diagonal (hϖ : Irreducible ϖ) (hπ : algebraMap R K ϖ = π)
    {σ : Representation ℂ (upperTriangularGroup (Fin 2) K) ℂ}
    (hσ : ∀ b : upperTriangularGroup (Fin 2) K,
      (b : GL (Fin 2) K) ∈ integralGL R K (Fin 2) → σ b = 1)
    {z : Fin 2 → ℂˣ}
    (h₁ : σ (UpperTriangularGroup.diagonalHom ![π, 1]) 1 =
      (√(Nat.card (ResidueField R)) : ℂ)⁻¹ * z 0)
    (h₂ : σ (UpperTriangularGroup.diagonalHom ![1, π]) 1 =
      (√(Nat.card (ResidueField R)) : ℂ) * z 1) :
    (σ.coind (upperTriangularGroup (Fin 2) K).subtype).HasSatakeParameter R
      (GeneralLinearGroup.diagonal z) := by
  have hBK (g : GL (Fin 2) K) : ∃ b ∈ upperTriangularGroup (Fin 2) K,
      ∃ k ∈ integralGL R K (Fin 2), g = b * k := by
    obtain ⟨k, hk, b, hb, h⟩ := exists_mem_integralGL_mul_mem_blockTriangularGroup R id g⁻¹
    rw [blockTriangularGroup_eq_upperTriangularGroup_of_strictMono strictMono_id] at hb
    exact ⟨b⁻¹, inv_mem hb, k⁻¹, inv_mem hk, by rw [← inv_inv g, h, _root_.mul_inv_rev]⟩
  have hq : (√(Nat.card (ResidueField R)) : ℂ) ≠ 0 :=
    Complex.ofReal_sqrt_ne_zero (Nat.cast_pos.2 Nat.card_pos)
  refine (hasSatakeParameter_diagonal_iff hϖ hπ z).2
    ⟨_, σ.hasSphericalCharacter_coind hBK hσ, fun i ↦ ?_⟩
  rw [show Finset.univ.val.map (fun j ↦ (z j : ℂ)) = {(z 0 : ℂ), (z 1 : ℂ)} from
    Fin.univ_val_map_eq_pair_iff.2 (.inl (by simp [funext_iff, Fin.forall_fin_two]))]
  fin_cases i
  · simp
  · -- the double coset of `diag(ϖ, 1)`
    have hmax : Ideal.span {ϖ} = maximalIdeal R := hϖ.maximalIdeal_eq.symm
    have := PrincipalIdealRing.isMaximal_of_irreducible hϖ
    have hη : minusculeDiag π 2 1 = GeneralLinearGroup.diagonal ![π, 1] := by
      rw [minusculeDiag_def]
      congr 1
      ext i
      fin_cases i <;> simp
    have hdiag (t : Fin 2 → Kˣ) : (⟨_, diagGL_mem_upperTriangularGroup t⟩ :
        upperTriangularGroup (Fin 2) K) = UpperTriangularGroup.diagonalHom t :=
      Subtype.ext (UpperTriangularGroup.coe_diagonalHom t).symm
    have h := σ.coindHeckeCharacter_indicatorDoubleCoset_diagGL_of_eq_sq hBK hσ hπ
      (Units.mk0 _ hq) (z 0) (z 1)
      -- the residue field of `R` is by definition the quotient by the maximal ideal
      (by rw [hmax, Units.val_mk0, Complex.sq_ofReal_sqrt (Nat.cast_nonneg _),
        Complex.ofReal_natCast]; rfl)
      (by simpa [hdiag] using h₁) (by simpa [hdiag] using h₂)
    simpa [hη] using h
  · -- the central double coset of the scalar matrix `ϖ`
    let b₁ : upperTriangularGroup (Fin 2) K := UpperTriangularGroup.diagonalHom ![π, 1]
    let b₂ : upperTriangularGroup (Fin 2) K := UpperTriangularGroup.diagonalHom ![1, π]
    have hs : minusculeDiag π 2 2 = (b₁ * b₂ : upperTriangularGroup (Fin 2) K) := by
      rw [minusculeDiag_of_le π le_rfl]
      ext i j
      fin_cases i <;> fin_cases j <;> simp [b₁, b₂, Matrix.mul_apply]
    have hb : σ (b₁ * b₂) 1 = z 0 * z 1 := by
      have h := map_smul (σ b₁) (σ b₂ 1) 1
      rw [smul_eq_mul, mul_one, smul_eq_mul, h₁] at h
      rw [map_mul, mul_apply_eq_comp, h, h₂]
      field_simp
    have h := σ.coindHeckeCharacter_indicatorDoubleCoset_of_mem_normalizer hBK hσ (b := b₁ * b₂)
      (Subgroup.center_le_normalizer _ (hs ▸ minusculeDiag_self_mem_center π 2))
    rw [hb, ← hs] at h
    simpa using h

end DiscreteValuationRing

section FiniteAdeleRing

variable {O F W : Type*} [CommRing O] [IsDedekindDomain O] [Ring.HasFiniteQuotients O] [Field F]
  [Algebra O F] [IsFractionRing O F] [AddCommGroup W] [Module ℂ W] {n : ℕ}
  {v : HeightOneSpectrum O} {t : GL (Fin n) ℂ} {P : Subgroup (GL (Fin n) (FiniteAdeleRing O F))}
  {Q : Subgroup (GL (Fin n) (v.adicCompletion F))}

/-- **The Satake parameter of a smooth coinduction at a place.** Let the subgroup `P` of
`GL_n(𝔸ᶠ)` have the component `Q` at `v`: the inclusion of `GL_n(F_v)` maps `Q` to `P`, and the
projection to `GL_n(F_v)` maps `P` to `Q`. Let `σ` be a smooth representation of `P`, and let `τ` be
its restriction to `Q`. A Satake parameter of the coinduction of `τ` from `Q` to `GL_n(F_v)` is a
Satake parameter at `v` of the smooth coinduction of `σ` from `P` to `GL_n(𝔸ᶠ)`. -/
theorem HasSatakeParameter.hasSatakeParameterAt_smoothVectors_coind {σ : Representation ℂ P W}
    [σ.IsSmooth] {τ : Representation ℂ Q W}
    (h : (τ.coind Q.subtype).HasSatakeParameter (v.adicCompletionIntegers F) t)
    (hQ : Q ≤ P.comap (FiniteAdeleRing.ofAdicCompletionGL F v))
    (hP : P ≤ Q.comap
      (GeneralLinearGroup.map (FiniteAdeleRing.proj F v : _ →+* v.adicCompletion F)))
    (hτ : ∀ x : Q, τ x = σ ⟨FiniteAdeleRing.ofAdicCompletionGL F v x, hQ x.property⟩) :
    HasSatakeParameterAt (V := (σ.coind P.subtype).smoothVectors.toSubmodule)
      (σ.coind P.subtype).smoothVectors.toRepresentation v t := by
  obtain ⟨hs, θ, hθ, hp⟩ := h
  refine hasSatakeParameterAt_iff.2 ⟨hs, θ, ?_, hp⟩
  refine hθ.smoothVectors_coind hQ hτ hP ?_ (FiniteAdeleRing.continuous_ofAdicCompletionGL v)
    (FiniteAdeleRing.map_proj_ofAdicCompletionGL_self v) (fun h hh g ↦ ?_)
    (isOpen_integralGL (Fin n) (Valued.isOpen_valuationSubring _).isOpenEmbedding_subtypeVal)
  · exact Continuous.generalLinearGroup_map (map_continuous (FiniteAdeleRing.proj F v))
  · refine FiniteAdeleRing.commute_of_forall_map_proj_eq_one_or fun u ↦ ?_
    obtain rfl | hu := eq_or_ne u v
    · exact .inl hh
    · exact .inr (FiniteAdeleRing.map_proj_ofAdicCompletionGL_of_ne hu g)

end FiniteAdeleRing

end Representation
