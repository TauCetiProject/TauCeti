/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.Quaternion.Matching.Basic
public import TauCeti.RepresentationTheory.DiscreteSeries.GL2.Character
public import TauCeti.RepresentationTheory.DiscreteSeries.GL2.Twist
public import TauCeti.RepresentationTheory.HamiltonUnits.SymmetricPower
import TauCeti.Analysis.SpecialFunctions.Trigonometric.LevelSet
import TauCeti.RepresentationTheory.GL2.Classification.Isomorphism
import TauCeti.RepresentationTheory.HamiltonUnits.Classification

/-!
# The Jacquet--Langlands correspondence at the real place

The groups `ℍˣ` of nonzero Hamilton quaternions and `GL₂(ℝ)` are the real points of inner forms of
each other. The correspondence sends the irreducible representation `Symⁿ ⊗ Nrdˢ` of `ℍˣ`, of
dimension `n + 1`, to the `(𝔤𝔩₂(ℂ), O(2))`-module `D_{n + 2}(n + 2s)`, which is the twist of
`D_{n + 2}(0)` by `|det| ^ ((n + 2s) / 2)`
(`TauCeti.exists_bijective_twist_discreteSeriesGKModule_zero`). In terms of `k = n + 2 ≥ 2` and an
integer `s = m`, the algebraic representation `Sym^{k - 2} ⊗ detᵐ` goes to
`D_k(0) ⊗ |det| ^ ((k - 2 + 2m) / 2)`.

We prove three properties of it.

* The two sides have the same central character `t ↦ |t| ^ (k - 2 + 2s) * sgn(t) ^ k` of `ℝˣ`. On
  `D_k(μ)` this is the action of `-1 ∈ O(2)` and of the identity matrix in `𝔤𝔩₂(ℂ)`.
* Their characters are opposite on matching elliptic elements: a quaternion `q` and a
  matrix `r • r_θ`, for `r > 0` and a rotation `r_θ`, whose reduced trace and norm are the trace
  and determinant of the matrix.
* The correspondence is injective on isomorphism classes.

The limit `D_1` of the discrete series corresponds to no representation of `ℍˣ`.

## Main results

* `QuaternionAlgebra.IsMatching.norm_eq_and_re_eq`: a Hamilton quaternion that matches `r • r_θ`
  has norm `r` and real part `r cos θ`.
* `TauCeti.hamiltonSymPower_map_algebraMap_apply_of_two_le` and
  `TauCeti.discreteSeriesGKModule_ρ_neg_one_eq_realUnitsCharacter`: the central characters.
* `TauCeti.hasSum_discreteSeriesGKModule_neg_integral_character_hamiltonSymPower`: the character
  identity.
* `TauCeti.exists_bijective_discreteSeriesGKModuleHom_iff_nonempty_equiv_hamiltonSymPower`: the
  correspondence is well defined and injective on isomorphism classes.

## References

* H. Jacquet and R. P. Langlands, *Automorphic Forms on GL(2)*, Lecture Notes in Mathematics 114,
  Springer, 1970, §§5–6.
-/

public section

open MeasureTheory Matrix Quaternion TauCeti
open scoped TensorProduct

attribute [local instance 100] LieRing.ofAssociativeRing

/-- A Hamilton quaternion that matches the matrix `r • r_θ`, with `r ≥ 0` and `r_θ` a rotation, has
norm `r` and real part `r cos θ`. -/
theorem QuaternionAlgebra.IsMatching.norm_eq_and_re_eq {q : ℍ[ℝ]} {r θ : ℝ} (hr : 0 ≤ r)
    (h : QuaternionAlgebra.IsMatching q
      (r • (orthogonalRotation θ : Matrix (Fin 2) (Fin 2) ℝ))) :
    ‖q‖ = r ∧ q.re = r * Real.cos θ := by
  obtain ⟨htr, hdet⟩ := QuaternionAlgebra.isMatching_iff.1 h
  rw [← normSq_eq_normForm, normSq_eq_norm_mul_self, det_smul, det_orthogonalRotation,
    Fintype.card_fin, mul_one, sq] at hdet
  rw [QuaternionAlgebra.reducedTrace_apply, trace_smul, coe_orthogonalRotation,
    trace_fin_two_of, smul_eq_mul] at htr
  exact ⟨(mul_self_inj (norm_nonneg q) hr).1 hdet.symm, by linear_combination -htr / 2⟩

namespace TauCeti

variable {k : ℕ}

/-- **The central character of `Sym^{k - 2} ⊗ Nrdˢ`** is `t ↦ |t| ^ (k - 2 + 2s) * sgn(t) ^ k`. -/
theorem hamiltonSymPower_map_algebraMap_apply_of_two_le (hk : 2 ≤ k) (s : ℂ) (t : ℝˣ)
    (v : Sym[ℂ]^(k - 2)(Fin 2 → ℂ)) :
    hamiltonSymPower (k - 2) s (Units.map (algebraMap ℝ ℍ[ℝ]) t) v =
      (realUnitsCharacter (k - 2 + 2 * s) k t : ℂ) • v := by
  have h2 : (2 : ZMod 2) = 0 := rfl
  rw [hamiltonSymPower_map_algebraMap_apply, Nat.cast_sub hk, Nat.cast_sub hk, Nat.cast_ofNat,
    Nat.cast_ofNat, h2, sub_zero]

/-- **The sign of the central character of `D_k(μ)`**: the element `-1` acts by the value at `-1` of
the character `t ↦ |t| ^ μ * sgn(t) ^ k`. The derivative of this character along the positive
scalars is `μ`, the scalar by which the identity matrix acts (`TauCeti.one_lie_discreteSeries`). -/
theorem discreteSeriesGKModule_ρ_neg_one_eq_realUnitsCharacter (k : ℕ) (μ : ℂ)
    (v : discreteSeries k μ) :
    (discreteSeriesGKModule k μ).ρ (-1) v = (realUnitsCharacter μ k (-1) : ℂ) • v := by
  rw [discreteSeriesGKModule_ρ_neg_one, realUnitsCharacter_neg_one, ZMod.val_natCast,
    ← neg_one_pow_eq_pow_mod_two]

/-- **The character identity of the Jacquet--Langlands correspondence at the real place.** Let
`k ≥ 2` and `s : ℂ`, and let the quaternion `q θ` match the elliptic matrix `r • r_θ`. The
element `r • r_θ` acts on the weight `ℓ` vectors of `D_k(k - 2 + 2s)` by
`r ^ (k - 2 + 2s) * e^{iℓθ}`. For every `f` with `f / sin` integrable, the symmetric sum over the
weights `ℓ`, with multiplicity, of the integrals of `f` against these functions is the *negative* of
the integral of `f` against the character of `Sym^{k - 2} ⊗ Nrdˢ` at `q`. -/
theorem hasSum_discreteSeriesGKModule_neg_integral_character_hamiltonSymPower (hk : 2 ≤ k) (s : ℂ)
    {r : ℝ} (hr : 0 ≤ r) {f : ℝ → ℂ} {a b : ℝ} {q : ℝ → ℍ[ℝ]ˣ}
    (hq : ∀ θ ∈ Set.uIoc a b, QuaternionAlgebra.IsMatching (q θ : ℍ[ℝ])
      (r • (orthogonalRotation θ : Matrix (Fin 2) (Fin 2) ℝ)))
    (hf : IntervalIntegrable (fun θ ↦ f θ / Real.sin θ) volume a b) :
    HasSum (fun ℓ : ℤ ↦
        (Module.finrank ℂ
          ((discreteSeriesGKModule k (k - 2 + 2 * s)).compactWeightSpace ℓ) : ℂ) *
          ∫ θ in a..b, f θ * ((r : ℂ) ^ (k - 2 + 2 * s) * Complex.exp (ℓ * (θ * Complex.I))))
      (-∫ θ in a..b, f θ * (hamiltonSymPower (k - 2) s).character (q θ))
      (SummationFilter.symmetricIcc ℤ) := by
  have h := (hasSum_finrank_compactWeightSpace_discreteSeriesGKModule_mul_integral
    (one_le_two.trans hk) (k - 2 + 2 * s) hf).mul_left ((r : ℂ) ^ (k - 2 + 2 * s))
  convert! h using 1
  · refine funext fun ℓ ↦ ?_
    simp only [mul_left_comm (f _)]
    rw [intervalIntegral.integral_const_mul, mul_left_comm]
  · rw [mul_neg, ← intervalIntegral.integral_const_mul]
    refine congrArg _ (intervalIntegral.integral_congr_ae ?_)
    filter_upwards [Real.ae_sin_ne 0] with θ hθ hab
    obtain ⟨hnorm, hre⟩ := (hq θ hab).norm_eq_and_re_eq hr
    rw [character_hamiltonSymPower_eq_sin_div_sin _ _ (hnorm ▸ hre) hθ, hnorm, Nat.cast_sub hk,
      Nat.cast_sub hk, Nat.cast_ofNat, Nat.cast_ofNat, mul_left_comm]
    ring_nf

/-- **The correspondence is well defined and injective on isomorphism classes**: the modules
`D_{n + 2}(n + 2s)` attached to two representations `Symⁿ ⊗ Nrdˢ` of `ℍˣ` are isomorphic exactly
when the representations are. -/
theorem exists_bijective_discreteSeriesGKModuleHom_iff_nonempty_equiv_hamiltonSymPower {n n' : ℕ}
    {s s' : ℂ} :
    (∃ φ : GKModule.Hom (discreteSeriesGKModule (n + 2) (n + 2 * s))
        (discreteSeriesGKModule (n' + 2) (n' + 2 * s')), Function.Bijective φ) ↔
      Nonempty ((hamiltonSymPower n s).Equiv (hamiltonSymPower n' s')) := by
  rw [GKModule.exists_bijective_discreteSeriesGKModuleHom_iff, nonempty_equiv_hamiltonSymPower_iff,
    Nat.add_right_cancel_iff]
  refine and_congr_right fun h ↦ ?_
  rw [h, add_right_inj, mul_right_inj' two_ne_zero]

end TauCeti
