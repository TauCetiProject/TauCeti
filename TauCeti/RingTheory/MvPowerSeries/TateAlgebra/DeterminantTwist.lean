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
(`TauCeti.MvPowerSeries.AnalyticWeight.twistedAutomorphyFactor`, built from
`TauCeti.MvPowerSeries.RestrictedAutomorphyFactor.twist`). Its slash operators form a right action
of `Σ₀(I)` on the unit Tate algebra `R⟨z₁, …, z_k⟩`. This file computes the operators that see
the determinant character on their own, first for an arbitrary character `ψ` of the
multiplicative monoid of `O` in place of `ν`:

* the chart `!![π, x; 0, 1]` acts by `ψ(π)` times the affine substitution `z = x + π w`; in
  particular, for `ψ = ν`, `diag(u, 1)` with `u` a unit multiplies the constant function by
  `ν₀(u)`, although `c z + d = 1`;
* a scalar `u I` acts by the constant `n(u) ψ(u)²`, that is `n(u) ν₀(u)²` for `ψ = ν`; for the
  algebraic weights `n(u) = ∏ᵢ σᵢ(u)^mᵢ` and `ν₀(u) = ∏ᵢ σᵢ(u)^sᵢ` this is `∏ᵢ σᵢ(u)^(mᵢ + 2 sᵢ)`.

It also compares the normalized convention with an arbitrary character `χ` of the multiplicative
monoid of `O` in place of `ν`, such as the algebraic determinant `x ↦ ∏ᵢ σᵢ(x)^sᵢ`: on an element
whose determinant has valuation `e`, the slash operator twisted by `χ(det γ)` is `χ(ϖ)ᵉ` times the
one twisted by the normalized character of the restriction of `χ` to `Oˣ`
(`TauCeti.MvPowerSeries.RestrictedAutomorphyFactor.twist_slash_apply_eq_pow_smul`). The untwisted
action is the one with `ν₀ = 1`, on elements of nonzero determinant
(`TauCeti.MvPowerSeries.RestrictedAutomorphyFactor.twist_normalizedChar_one_slash_apply`).

## Main definitions

* `TauCeti.MvPowerSeries.AnalyticWeight.twistedAutomorphyFactor`: the automorphy factor of an
  analytic weight twisted by a character of the determinant.

## Main results

* `TauCeti.MvPowerSeries.RestrictedAutomorphyFactor.twist_slash_apply_eq_pow_smul`: comparison of
  the twist by `χ(det γ)` with the normalized twist.
* `TauCeti.MvPowerSeries.AnalyticWeight.twistedAutomorphyFactor_slash_sigma0Chart_apply`: the
  slash of a chart.
* `TauCeti.MvPowerSeries.AnalyticWeight.twistedAutomorphyFactor_slash_apply_of_eq_scalar`: a
  scalar `u I` acts by `n(u) ψ(u)²`.
* `AnalyticWeight.twistedAutomorphyFactor_normalizedChar_slash_apply_of_eq_scalar`:
  for the weight `(n, ν₀)`, a scalar `u I` acts by `n(u) ν₀(u)²`.
* `TauCeti.MvPowerSeries.AnalyticWeight.algebraic_twistedAutomorphyFactor_slash_apply_of_eq_scalar`:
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
  rw [twist_slash_apply, MonoidHom.comp_apply, MonoidHom.coe_ofClass,
    normalizedChar_one_apply hϖ hγ, one_smul]

end RestrictedAutomorphyFactor

namespace AnalyticWeight

variable {r : Fin k → ℝ} [∀ i, Fact (0 < r i)] {O : Type*} [CommRing O] {I : Ideal O}
  {hI : I ≤ Ring.jacobson O} {σ : Fin k → O →+* R} (κ : AnalyticWeight R σ r)
  (hσ : ∀ i x, ‖σ i x‖ ≤ 1) (hσI : ∀ i, ∀ y ∈ I, ‖σ i y‖ ≤ r i) (hr : ∀ i, r i < 1)

/-- The automorphy factor of an analytic weight `n` **twisted by a determinant character**: for a
character `ψ` of the multiplicative monoid of `O`, the factor `γ ↦ n(d) · N(σ(c/d) z) · ψ(det γ)`.
For `ψ` the normalized character `ν` of a determinant character `ν₀`
(`IsDiscreteValuationRing.normalizedChar`), this is the factor `j_κ` of the weight `κ = (n, ν₀)`. -/
noncomputable def twistedAutomorphyFactor (ψ : O →* R) :
    RestrictedAutomorphyFactor (sigma0Submonoid I hI) R k :=
  (κ.automorphyFactor hσ hσI hr).twist
    (ψ.comp (Matrix.detMonoidHom.comp (sigma0Submonoid I hI).subtype))

theorem twistedAutomorphyFactor_def (ψ : O →* R) :
    κ.twistedAutomorphyFactor (hI := hI) hσ hσI hr ψ = (κ.automorphyFactor hσ hσI hr).twist
      (ψ.comp (Matrix.detMonoidHom.comp (sigma0Submonoid I hI).subtype)) :=
  (rfl)

/-- The slash operators of the twisted factor are those of the analytic weight, scaled by
`ψ(det γ)`. -/
theorem twistedAutomorphyFactor_slash_apply (ψ : O →* R) (γ : sigma0Submonoid I hI)
    (f : IsRestricted.subring (R := R) fun _ : Fin k ↦ (1 : ℝ)) :
    (κ.twistedAutomorphyFactor hσ hσI hr ψ).slash (op γ) f =
      ψ (γ : Matrix (Fin 2) (Fin 2) O).det • (κ.automorphyFactor hσ hσI hr).slash (op γ) f :=
  RestrictedAutomorphyFactor.twist_slash_apply _ _ γ f

/-- **The slash of a chart for a twisted weight**: the chart `!![π, x; 0, 1]` acts by `ψ(π)` times
the affine substitution `zᵢ = σᵢ(x) + σᵢ(π) wᵢ`. -/
theorem twistedAutomorphyFactor_slash_sigma0Chart_apply (ψ : O →* R) (π x : O)
    (f : IsRestricted.subring (R := R) fun _ : Fin k ↦ (1 : ℝ)) :
    (κ.twistedAutomorphyFactor hσ hσI hr ψ).slash (op (sigma0Chart (hI := hI) π x)) f =
      ψ π • restrictedAffine (fun i ↦ σ i x) (fun i ↦ σ i π)
        (fun i ↦ hσ i x) (fun i ↦ by simpa using hσ i π) f := by
  rw [twistedAutomorphyFactor_slash_apply, automorphyFactor_slash_sigma0Chart_apply]
  simp [Matrix.det_fin_two_of]

/-- **Scalars for a twisted weight**: a scalar matrix `u I`, for a unit `u`, acts by the constant
`n(u) ψ(u)²`. -/
theorem twistedAutomorphyFactor_slash_apply_of_eq_scalar (ψ : O →* R) {γ : sigma0Submonoid I hI}
    {u : Oˣ} (hγ : (γ : Matrix (Fin 2) (Fin 2) O) = Matrix.scalar (Fin 2) (u : O))
    (f : IsRestricted.subring (R := R) fun _ : Fin k ↦ (1 : ℝ)) :
    (κ.twistedAutomorphyFactor hσ hσI hr ψ).slash (op γ) f = (κ.char u * ψ u ^ 2) • f := by
  have hdet : (γ : Matrix (Fin 2) (Fin 2) O).det = (u : O) ^ 2 := by
    rw [hγ, Matrix.det_fin_two]
    simp [sq]
  rw [twistedAutomorphyFactor_slash_apply,
    κ.automorphyFactor_slash_apply_of_eq_scalar hσ hσI hr hγ, smul_smul, hdet, map_pow, mul_comm]

variable [IsDomain O] [IsDiscreteValuationRing O] {ϖ : O} (hϖ : Irreducible ϖ) (ν₀ : Oˣ →* R)

/-- **`ν₀` is seen by `diag(u, 1)`**: for a unit `u`, the weight `(n, ν₀)` multiplies the constant
function by `ν₀(u)`, although the denominator `c z + d` is `1`. -/
theorem twistedAutomorphyFactor_normalizedChar_slash_sigma0Chart_units_zero_one (u : Oˣ) :
    (κ.twistedAutomorphyFactor hσ hσI hr (normalizedChar hϖ ν₀)).slash
        (op (sigma0Chart (hI := hI) (u : O) 0)) 1 =
      algebraMap R _ (ν₀ u) := by
  rw [twistedAutomorphyFactor_slash_sigma0Chart_apply, map_one, MonoidHom.coe_ofClass,
    normalizedChar_units, Algebra.smul_def, mul_one]

/-- **Scalars for the weight `(n, ν₀)`**: a scalar matrix `u I`, for a unit `u`, acts by the
constant `n(u) ν₀(u)²`. -/
theorem twistedAutomorphyFactor_normalizedChar_slash_apply_of_eq_scalar {γ : sigma0Submonoid I hI}
    {u : Oˣ} (hγ : (γ : Matrix (Fin 2) (Fin 2) O) = Matrix.scalar (Fin 2) (u : O))
    (f : IsRestricted.subring (R := R) fun _ : Fin k ↦ (1 : ℝ)) :
    (κ.twistedAutomorphyFactor hσ hσI hr (normalizedChar hϖ ν₀)).slash (op γ) f =
      (κ.char u * ν₀ u ^ 2) • f := by
  rw [twistedAutomorphyFactor_slash_apply_of_eq_scalar _ hσ hσI hr _ hγ, MonoidHom.coe_ofClass,
    normalizedChar_units]

/-- **Scalars for algebraic weights**: for `n(u) = ∏ᵢ σᵢ(u)^mᵢ` and `ν₀(u) = ∏ᵢ σᵢ(u)^sᵢ`, a scalar
matrix `u I`, for a unit `u`, acts by `∏ᵢ σᵢ(u)^(mᵢ + 2 sᵢ)`. -/
theorem algebraic_twistedAutomorphyFactor_slash_apply_of_eq_scalar (m s : Fin k → ℕ)
    {γ : sigma0Submonoid I hI} {u : Oˣ}
    (hγ : (γ : Matrix (Fin 2) (Fin 2) O) = Matrix.scalar (Fin 2) (u : O))
    (f : IsRestricted.subring (R := R) fun _ : Fin k ↦ (1 : ℝ)) :
    ((algebraic σ r m).twistedAutomorphyFactor hσ hσI hr
        (normalizedChar hϖ (algebraic σ r s).char)).slash (op γ) f =
      (∏ i, σ i u ^ (m i + 2 * s i)) • f := by
  rw [twistedAutomorphyFactor_normalizedChar_slash_apply_of_eq_scalar _ hσ hσI hr hϖ _ hγ,
    algebraic_char_apply, algebraic_char_apply, ← Finset.prod_pow, ← Finset.prod_mul_distrib]
  simp only [← pow_mul, ← pow_add, mul_comm 2]

end AnalyticWeight

end TauCeti.MvPowerSeries
