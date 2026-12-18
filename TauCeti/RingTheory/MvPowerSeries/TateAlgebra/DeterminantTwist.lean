/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RingTheory.DiscreteValuationRing.NormalizedChar
public import TauCeti.RingTheory.MvPowerSeries.TateAlgebra.DiscSlash

/-!
# The determinant character of an analytic weight

Let `O` be a discrete valuation ring with uniformizer `ϖ` (the integers `𝒪_v` of a local field),
`I` an ideal of `O` inside its Jacobson radical, and `R` a complete ultrametric normed commutative
ring with `‖1‖ = 1`. An analytic weight at `v` is a pair `(n, ν₀)` of characters of `Oˣ`: the
character `n`, with its analytic expansion (`TauCeti.MvPowerSeries.AnalyticWeight`), and a
determinant character `ν₀ : Oˣ →* R`. The latter enters the action of `γ ∈ Σ₀(I)` through the
normalized determinant character `ν(ϖᵉ u) = ν₀(u)`
(`IsDiscreteValuationRing.normalizedChar`), so the full factor is

`j(γ) = n(d) · N(σ(c/d) z) · ν(det γ)`,

the automorphy factor of `n` twisted by `γ ↦ ν(det γ)`
(`TauCeti.MvPowerSeries.RestrictedAutomorphyFactor.twist`). Its slash operators form a right action
of `Σ₀(I)` on the unit Tate algebra `R⟨z₁, …, z_k⟩`. This file computes the operators that see
`ν₀` on their own:

* the chart `!![π, x; 0, 1]` acts by `ν(π)` times the affine substitution `z = x + π w`; in
  particular `diag(u, 1)`, for a unit `u`, multiplies the constant function by `ν₀(u)`, although
  `c z + d = 1`;
* a scalar `u I` acts by the constant `n(u) ν₀(u)²`; for the algebraic weights `n(u) = ∏ᵢ σᵢ(u)^mᵢ`
  and `ν₀(u) = ∏ᵢ σᵢ(u)^sᵢ` this is `∏ᵢ σᵢ(u)^(mᵢ + 2 sᵢ)`.

It also compares the normalized convention with an arbitrary character `χ` of the multiplicative
monoid of `O` in place of `ν`, such as the algebraic determinant `x ↦ ∏ᵢ σᵢ(x)^sᵢ`: on an element
whose determinant has valuation `e`, the slash operator twisted by `χ(det γ)` is `χ(ϖ)ᵉ` times the
one twisted by the normalized character of the restriction of `χ` to `Oˣ`
(`TauCeti.MvPowerSeries.RestrictedAutomorphyFactor.twist_slash_apply_eq_pow_smul`). The untwisted
action is the one with `ν₀ = 1`, on elements of nonzero determinant
(`TauCeti.MvPowerSeries.RestrictedAutomorphyFactor.twist_normalizedChar_one_slash_apply`).

## Main results

* `TauCeti.MvPowerSeries.RestrictedAutomorphyFactor.twist_slash_apply_eq_pow_smul`: comparison of
  the twist by `χ(det γ)` with the normalized twist.
* `TauCeti.MvPowerSeries.AnalyticWeight.automorphyFactor_twist_slash_sigma0Chart_apply`: the slash
  of a chart.
* `TauCeti.MvPowerSeries.AnalyticWeight.automorphyFactor_twist_slash_apply_of_eq_scalar`: a scalar
  `u I` acts by `n(u) ν₀(u)²`.
* `TauCeti.MvPowerSeries.AnalyticWeight.algebraic_automorphyFactor_twist_slash_apply_of_eq_scalar`:
  for algebraic weights, a scalar `u I` acts by `∏ᵢ σᵢ(u)^(mᵢ + 2 sᵢ)`.

## References

* K. Buzzard, *Eigenvarieties*, in *L-functions and Galois representations*, LMS Lecture Note
  Ser. 320 (2007), 59–120, §§9–10.
-/

public section

open MvPowerSeries MulOpposite TauCeti.Matrix IsDiscreteValuationRing

namespace TauCeti.MvPowerSeries

variable {R : Type*} [NormedCommRing R] [NormOneClass R] [IsUltrametricDist R] [CompleteSpace R]
  {k : ℕ}

namespace RestrictedAutomorphyFactor

variable {M : Type*} [Monoid M] (A : RestrictedAutomorphyFactor M R k)
  {O : Type*} [CommRing O] [IsDomain O] [IsDiscreteValuationRing O] {ϖ : O} (hϖ : Irreducible ϖ)

/-- **Normalizing a determinant character.** Let `M` map to the multiplicative monoid of a discrete
valuation ring by `φ` (for instance by the determinant) and let `χ` be a character of that monoid.
At `γ` with `ord φ(γ) = e`, the slash operator twisted by `χ(φ γ)` is `χ(ϖ)ᵉ` times the one twisted
by `ν(φ γ)`, where `ν` is the normalized character of the restriction of `χ` to the units. -/
theorem twist_slash_apply_eq_pow_smul (φ : M →* O) (χ : O →* R) {γ : M} {e : ℕ}
    (hγ : addVal O (φ γ) = e) (f : IsRestricted.subring (R := R) fun _ : Fin k ↦ (1 : ℝ)) :
    (A.twist (χ.comp φ)).slash (op γ) f =
      χ ϖ ^ e • (A.twist ((normalizedChar hϖ (χ.comp (Units.coeHom O)) : O →* R).comp φ)).slash
        (op γ) f := by
  rw [twist_slash_apply, twist_slash_apply, smul_smul, MonoidHom.comp_apply, MonoidHom.comp_apply,
    map_eq_pow_mul_normalizedChar hϖ χ hγ, MonoidHom.coe_ofClass]

/-- **The untwisted weights are those with `ν₀ = 1`**: twisting by the normalized character of the
trivial character does not change the slash operator of an element `γ` with `φ γ ≠ 0`. -/
theorem twist_normalizedChar_one_slash_apply (φ : M →* O) {γ : M} (hγ : φ γ ≠ 0)
    (f : IsRestricted.subring (R := R) fun _ : Fin k ↦ (1 : ℝ)) :
    (A.twist ((normalizedChar hϖ (1 : Oˣ →* R) : O →* R).comp φ)).slash (op γ) f =
      A.slash (op γ) f := by
  rw [twist_slash_apply, MonoidHom.comp_apply, MonoidHom.coe_ofClass, normalizedChar_one_apply hϖ hγ,
    one_smul]

end RestrictedAutomorphyFactor

namespace AnalyticWeight

variable {r : Fin k → ℝ} [∀ i, Fact (0 < r i)] {O : Type*} [CommRing O] {I : Ideal O}
  {hI : I ≤ Ring.jacobson O} {σ : Fin k → O →+* R} (κ : AnalyticWeight R σ r)
  (hσ : ∀ i x, ‖σ i x‖ ≤ 1) (hσI : ∀ i, ∀ y ∈ I, ‖σ i y‖ ≤ r i) (hr : ∀ i, r i < 1)

/-- The Möbius substitution of a scalar matrix `u I`, for a unit `u`, is the identity. -/
theorem automorphyFactor_subst_of_eq_scalar {γ : sigma0Submonoid I hI} {u : Oˣ}
    (hγ : (γ : Matrix (Fin 2) (Fin 2) O) = Matrix.scalar (Fin 2) (u : O)) (i : Fin k) :
    (κ.automorphyFactor hσ hσI hr).subst γ i =
      ⟨X i, isRestricted_monomial _ (Finsupp.single i 1) 1⟩ := by
  have hg := mapMatrix_mem_moebiusSubmonoid σ hσ hσI hr γ i
  -- both sides times the unit denominator `σᵢ(u)` are the numerator `σᵢ(u) zᵢ`
  rw [automorphyFactor_subst, ← (isUnit_moebiusDenom (i := i) hg).mul_left_inj,
    moebius_mul_moebiusDenom hg]
  simp [moebiusNum_def, moebiusDenom_def, hγ, Algebra.smul_def, mul_comm]

/-- A scalar matrix `u I`, for a unit `u`, acts through the character alone: `f | u I = n(u) f`. -/
theorem automorphyFactor_slash_apply_of_eq_scalar {γ : sigma0Submonoid I hI} {u : Oˣ}
    (hγ : (γ : Matrix (Fin 2) (Fin 2) O) = Matrix.scalar (Fin 2) (u : O))
    (f : IsRestricted.subring (R := R) fun _ : Fin k ↦ (1 : ℝ)) :
    (κ.automorphyFactor hσ hσI hr).slash (op γ) f = κ.char u • f := by
  have hd : sigma0LowerRightUnit γ = u := Units.ext (by simp [hγ])
  rw [RestrictedAutomorphyFactor.slash_apply, automorphyFactor_factor,
    κ.factor_eq_algebraMap_of_lowerLeft_eq_zero hσI (by simp [hγ]), hd,
    restrictedAnalyticSubst_congr (hg' := fun i ↦ (norm_X i).le)
      (funext (κ.automorphyFactor_subst_of_eq_scalar hσ hσI hr hγ)),
    restrictedAnalyticSubst_self, AlgHom.id_apply, Algebra.smul_def]

variable [IsDomain O] [IsDiscreteValuationRing O] {ϖ : O} (hϖ : Irreducible ϖ) (ν₀ : Oˣ →* R)

/-- **The slash of a chart for the weight `(n, ν₀)`**: the chart `!![π, x; 0, 1]` acts by `ν(π)`
times the affine substitution `zᵢ = σᵢ(x) + σᵢ(π) wᵢ`, where `ν` is the normalized determinant
character of `ν₀`. -/
theorem automorphyFactor_twist_slash_sigma0Chart_apply (π x : O)
    (f : IsRestricted.subring (R := R) fun _ : Fin k ↦ (1 : ℝ)) :
    ((κ.automorphyFactor hσ hσI hr).twist ((normalizedChar hϖ ν₀ : O →* R).comp
        (Matrix.detMonoidHom.comp (sigma0Submonoid I hI).subtype))).slash
          (op (sigma0Chart (hI := hI) π x)) f =
      normalizedChar hϖ ν₀ π • restrictedAffine (fun i ↦ σ i x) (fun i ↦ σ i π)
        (fun i ↦ hσ i x) (fun i ↦ by simpa using hσ i π) f := by
  rw [RestrictedAutomorphyFactor.twist_slash_apply, automorphyFactor_slash_sigma0Chart_apply]
  simp [Matrix.det_fin_two_of]

/-- **`ν₀` is seen by `diag(u, 1)`**: for a unit `u`, the weight `(n, ν₀)` multiplies the constant
function by `ν₀(u)`, although the denominator `c z + d` is `1`. -/
theorem automorphyFactor_twist_slash_sigma0Chart_units_zero_one (u : Oˣ) :
    ((κ.automorphyFactor hσ hσI hr).twist ((normalizedChar hϖ ν₀ : O →* R).comp
        (Matrix.detMonoidHom.comp (sigma0Submonoid I hI).subtype))).slash
          (op (sigma0Chart (hI := hI) (u : O) 0)) 1 =
      algebraMap R _ (ν₀ u) := by
  rw [automorphyFactor_twist_slash_sigma0Chart_apply, map_one, normalizedChar_units,
    Algebra.smul_def, mul_one]

/-- **Scalars for the weight `(n, ν₀)`**: a scalar matrix `u I`, for a unit `u`, acts by the
constant `n(u) ν₀(u)²`. -/
theorem automorphyFactor_twist_slash_apply_of_eq_scalar {γ : sigma0Submonoid I hI} {u : Oˣ}
    (hγ : (γ : Matrix (Fin 2) (Fin 2) O) = Matrix.scalar (Fin 2) (u : O))
    (f : IsRestricted.subring (R := R) fun _ : Fin k ↦ (1 : ℝ)) :
    ((κ.automorphyFactor hσ hσI hr).twist ((normalizedChar hϖ ν₀ : O →* R).comp
        (Matrix.detMonoidHom.comp (sigma0Submonoid I hI).subtype))).slash (op γ) f =
      (κ.char u * ν₀ u ^ 2) • f := by
  have hdet : (γ : Matrix (Fin 2) (Fin 2) O).det = ↑(u ^ 2) := by
    rw [hγ, Matrix.det_fin_two]
    simp [sq]
  rw [RestrictedAutomorphyFactor.twist_slash_apply,
    κ.automorphyFactor_slash_apply_of_eq_scalar hσ hσI hr hγ, smul_smul]
  simp [hdet, mul_comm]

/-- **Scalars for algebraic weights**: for `n(u) = ∏ᵢ σᵢ(u)^mᵢ` and `ν₀(u) = ∏ᵢ σᵢ(u)^sᵢ`, a scalar
matrix `u I`, for a unit `u`, acts by `∏ᵢ σᵢ(u)^(mᵢ + 2 sᵢ)`. -/
theorem algebraic_automorphyFactor_twist_slash_apply_of_eq_scalar (m s : Fin k → ℕ)
    {γ : sigma0Submonoid I hI} {u : Oˣ}
    (hγ : (γ : Matrix (Fin 2) (Fin 2) O) = Matrix.scalar (Fin 2) (u : O))
    (f : IsRestricted.subring (R := R) fun _ : Fin k ↦ (1 : ℝ)) :
    (((algebraic σ r m).automorphyFactor hσ hσI hr).twist
        ((normalizedChar hϖ (algebraic σ r s).char : O →* R).comp
          (Matrix.detMonoidHom.comp (sigma0Submonoid I hI).subtype))).slash (op γ) f =
      (∏ i, σ i u ^ (m i + 2 * s i)) • f := by
  rw [automorphyFactor_twist_slash_apply_of_eq_scalar _ hσ hσI hr hϖ _ hγ, algebraic_char_apply,
    algebraic_char_apply, ← Finset.prod_pow, ← Finset.prod_mul_distrib]
  simp only [← pow_mul, ← pow_add, mul_comm 2]

end AnalyticWeight

end TauCeti.MvPowerSeries
