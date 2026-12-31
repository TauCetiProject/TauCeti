/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RingTheory.DifferentialPolynomial.LambdaBracket.Basic
public import TauCeti.RingTheory.DifferentialPolynomial.Mode
public import TauCeti.RingTheory.LaurentSeries.CoordinateAlgebra.CompletedLaurentSeries.Derivation
public import TauCeti.RingTheory.Poisson.LaurentCoordinateAlgebra
import TauCeti.RingTheory.LaurentSeries.CoordinateAlgebra.CompletedLaurentSeries.Topology

/-!
# λ-brackets and Poisson brackets of modes

Let `{a_λ b} = ∑ pᵣ λʳ` be the λ-bracket on differential polynomials over `k` in the indeterminates
`yᵢ` which is determined by a matrix `H i j = {yᵢ_λ yⱼ}`. The modes of differential polynomials are
the functions `a[m] : q ↦ Res tᵐ a(q) dt` on tuples `q` of Laurent series, elements of the
topological algebra `TauCeti.LaurentCoordinateAlgebra ι k`. Suppose that this algebra has a Poisson
bracket, continuous in each variable, with

`{a[m], b[n]} = ∑ᵣ m (m - 1) ⋯ (m - r + 1) pᵣ[m + n - r]`

whenever `a` and `b` are indeterminates. This file proves that the formula then holds for all
differential polynomials `a` and `b`. So the λ-bracket computes the Poisson bracket of all modes.

The sum over `r` is the coefficient of `t^(-n-1)` in `∑ pᵣ(q) (d/dt)ʳ tᵐ`. This is the value at `tᵐ`
of the differential operator which corresponds to `{a_λ b}`, with coefficients evaluated at the
universal tuple `q` (`TauCeti.DifferentialPolynomial.universalOperator`). In this form the formula
holds more generally for the functions `q ↦ Res g(t) a(q) dt` and the Laurent series `g` in place
of `tᵐ`.

The hypotheses do not include the skew-symmetry or the Jacobi identity of the λ-bracket, and the
existence of the Poisson bracket is not proved here.

## Main definitions

* `TauCeti.DifferentialPolynomial.IsModeBracket H ρ`: the Poisson bracket `ρ` is continuous in each
  variable and satisfies the formula for the indeterminates.

## Main results

* `TauCeti.DifferentialPolynomial.IsModeBracket.residue_coeff`: the brackets of the functions
  `q ↦ Res g(t) a(q) dt` with the coefficients of `b(q)`.
* `TauCeti.DifferentialPolynomial.IsModeBracket.mapDerivation_mode`,
  `TauCeti.DifferentialPolynomial.IsModeBracket.mode_mode`: the brackets of a mode with the
  generating series of the modes and with a mode.
* `TauCeti.DifferentialPolynomial.IsModeBracket.unique`: a matrix `H` has at most one such `ρ`.

## References

* A. Barakat, A. De Sole and V. G. Kac, *Poisson vertex algebras in the theory of Hamiltonian
  equations*, Jpn. J. Math. **4** (2009), 141–252, for λ-brackets.
* E. Frenkel, *Langlands Correspondence for Loop Groups*, Cambridge Studies in Advanced
  Mathematics 103 (2007), §§2.2.4 and 8.1, for the modes of a commutative vertex algebra as
  functions on tuples of Laurent series.
-/

public section

noncomputable section

open HahnSeries (single)
open MvPolynomial (C X)
open scoped LaurentSeries

namespace TauCeti.DifferentialPolynomial

open Derivation.OperatorRing LaurentCoordinateAlgebra
open LaurentCoordinateAlgebra.CompletedLaurentSeries

variable {k ι : Type*} [CommRing k]

local notation "𝒜" => LaurentCoordinateAlgebra ι k
local notation "ℱ" => CompletedLaurentSeries ι k

variable {H : Matrix ι ι (deriv k ι).OperatorRing}

/-- A derivation of the coefficients which acts on the universal tuple like `{yᵢ_λ ·}` applied to a
series `x` acts in this way on the values of all differential polynomials. -/
private theorem mapDerivation_universalValue {δ : Derivation k 𝒜 𝒜} (hδ : Continuous δ) {i : ι}
    {x : ℱ} (h : ∀ j, mapDerivation δ hδ (universalTuple k j) = universalOperator k ι (H i j) • x)
    (b : DifferentialPolynomial k ι) :
    mapDerivation δ hδ (universalValue k ι b) =
      universalOperator k ι (lambdaBracket H (X (i, 0)) b) • x := by
  induction b using induction_on_deriv with
  | C r => simp [MvPolynomial.algHom_C]
  | X j => simp [h]
  | add b c hb hc => rw [map_add, map_add, hb, hc, map_add, map_add, add_smul]
  | mul b c hb hc =>
    rw [map_mul, Derivation.leibniz, hb, hc, lambdaBracket_mul_right]
    simp [add_smul, mul_smul]
  | deriv b hb =>
    rw [universalValue_deriv, mapDerivation_derivative, hb, lambdaBracket_deriv_right]
    simp [mul_smul]

/-- A Poisson bracket `ρ` on the functions on Laurent tuples is the **mode bracket** of the matrix
`H i j = {yᵢ_λ yⱼ}` of a λ-bracket if it is continuous in each variable and the brackets of the
coordinates are given by `H`. In terms of the universal tuple `q`, the second condition is

`{yᵢ[m], qⱼ(t)} = ∑ pᵣ(q) (d/dt)ʳ tᵐ` for `H i j = ∑ pᵣ λʳ`,

where the bracket on the left is taken with every coefficient of `qⱼ`, and the mode `yᵢ[m]` is the
coordinate `q_(i, -m-1)`. The brackets of the modes of all differential polynomials follow:
see `TauCeti.DifferentialPolynomial.IsModeBracket.mode_mode`. -/
structure IsModeBracket (H : Matrix ι ι (deriv k ι).OperatorRing)
    (ρ : PoissonBracket k (LaurentCoordinateAlgebra ι k)) : Prop where
  /-- The bracket is continuous in the second variable, hence by skew-symmetry in each one. -/
  continuous_apply (f : LaurentCoordinateAlgebra ι k) : Continuous (ρ f)
  /-- The brackets of the coordinates. -/
  coord_coord (i j : ι) (m n : ℤ) : ρ (coord i (-1 - m)) (coord j n) =
    coeff n (universalOperator k ι (H i j) • ofLaurentSeries ι k (single m 1))

namespace IsModeBracket

variable {ρ : PoissonBracket k (LaurentCoordinateAlgebra ι k)} (h : IsModeBracket H ρ)
include h

/-- **The bracket of a residue with a coefficient.** For differential polynomials `a` and `b` and a
Laurent series `g` over `k`, the brackets of the function `Res g a(q) dt` with the coefficients of
the series `b(q)` are the coefficients of `∑ pᵣ(q) (d/dt)ʳ g`, where `{a_λ b} = ∑ pᵣ λʳ`. -/
theorem residue_coeff (a b : DifferentialPolynomial k ι) (g : k⸨X⸩) (n : ℤ) :
    ρ (coeff (-1) (ofLaurentSeries ι k g * universalValue k ι a)) (coeff n (universalValue k ι b)) =
      coeff n (universalOperator k ι (lambdaBracket H a b) • ofLaurentSeries ι k g) := by
  -- `δ` is the derivation `{·, c}` for the coefficient `c` of the second argument
  set c := coeff n (universalValue k ι b) with hc
  have hδ : Continuous (-ρ c) := (h.continuous_apply c).neg
  -- It suffices to prove a formula for the residues of all products `x · δ a(q)`.
  suffices key : ∀ x : ℱ, coeff (-1) (x * mapDerivation (-ρ c) hδ (universalValue k ι a)) =
      coeff n (universalOperator k ι (lambdaBracket H a b) • x) by
    rw [← key, ← ρ.apply_skew, ← neg_apply, ← coeff_mapDerivation _ hδ, Derivation.leibniz]
    simp
  induction a using induction_on_deriv with
  | C r => simp [MvPolynomial.algHom_C]
  | X i =>
    -- Both sides are linear and continuous in `x`, so we may take a monomial for `x`.
    let φ : ℱ →ₗ[𝒜] 𝒜 := coeff (-1) ∘ₗ
      LinearMap.mulRight 𝒜 (mapDerivation (-ρ c) hδ (universalValue k ι (X (i, 0))))
    let P := universalOperator k ι (lambdaBracket H (X (i, 0)) b)
    let ψ : ℱ →ₗ[𝒜] 𝒜 := coeff n ∘ₗ DistribSMul.toLinearMap 𝒜 ℱ P
    have hφ : Continuous φ := (continuous_coeff _).comp (continuous_mul_const _)
    have hψ : Continuous ψ := (continuous_coeff _).comp (continuous_const_smul P)
    refine LinearMap.congr_fun (linearMap_ext_of_continuous hφ hψ fun m ↦ ?_)
    have hi := mapDerivation_universalValue (H := H) (h.continuous_apply (coord i (-1 - m)))
      (fun j ↦ CompletedLaurentSeries.ext fun n ↦ by
        rw [coeff_mapDerivation, coeff_universalTuple, h.coord_coord]) b
    simp only [φ, ψ, P, LinearMap.comp_apply, LinearMap.mulRight_apply,
      DistribSMul.toLinearMap_apply]
    rw [coeff_ofLaurentSeries_single_mul, one_smul, ← hi]
    simp [ρ.apply_skew, hc]
  | add a a' ha ha' => intro x; simp [mul_add, add_smul, ha, ha']
  | mul a a' ha ha' =>
    intro x
    have hx : x * mapDerivation (-ρ c) hδ (universalValue k ι (a * a')) =
        universalValue k ι a' • x * mapDerivation (-ρ c) hδ (universalValue k ι a) +
          universalValue k ι a • x * mapDerivation (-ρ c) hδ (universalValue k ι a') := by
      rw [map_mul, Derivation.leibniz]
      simp only [smul_eq_mul]
      ring
    rw [hx, map_add, ha, ha', ← map_add, lambdaBracket_mul_left]
    simp [add_smul, mul_smul]
  | deriv a ha =>
    intro x
    rw [universalValue_deriv, mapDerivation_derivative, coeff_neg_one_mul_derivative, ha,
      lambdaBracket_deriv_left]
    simp [neg_smul, mul_smul]

/-- **The bracket of a mode with a field**: `{a[m], b(q)} = ∑ pᵣ(q) (d/dt)ʳ tᵐ` for
`{a_λ b} = ∑ pᵣ λʳ`, where the bracket on the left is taken with every coefficient. -/
theorem mapDerivation_mode (m : ℤ) (a b : DifferentialPolynomial k ι) :
    mapDerivation (ρ (mode m a)) (h.continuous_apply _) (universalValue k ι b) =
      universalOperator k ι (lambdaBracket H a b) • ofLaurentSeries ι k (single m 1) :=
  CompletedLaurentSeries.ext fun n ↦ by
    rw [← h.residue_coeff, coeff_mapDerivation, coeff_ofLaurentSeries_single_mul, one_smul,
      mode_apply]

/-- **The bracket of two modes** is given by the λ-bracket `{a_λ b} = ∑ pᵣ λʳ`:
`{a[m], b[n]} = ∑ᵣ m (m - 1) ⋯ (m - r + 1) pᵣ[m + n - r]`. -/
theorem mode_mode (m n : ℤ) (a b : DifferentialPolynomial k ι) :
    ρ (mode m a) (mode n b) = ∑ r ∈ (lambdaBracket H a b).toFinsupp.support,
      (descPochhammer ℤ r).eval m •
        mode (m + n - r) (OreExtension.coeff (lambdaBracket H a b) r) := by
  simpa only [one_smul, ← h.mapDerivation_mode, coeff_mapDerivation, ← mode_apply] using
    coeff_universalOperator_smul_single (lambdaBracket H a b) m n 1

/-- The bracket of the zeroth mode `a[0] = Res a(q) dt` with a mode of `b` is the mode of the
constant term of `{a_λ b}`. -/
theorem mode_zero_mode (n : ℤ) (a b : DifferentialPolynomial k ι) :
    ρ (mode 0 a) (mode n b) = mode n (OreExtension.coeff (lambdaBracket H a b) 0) := by
  rw [h.mode_mode, Finset.sum_eq_single 0]
  · simp
  · intro r _ hr
    rw [descPochhammer_ne_zero_eval_zero ℤ hr, zero_smul]
  · intro hr
    rw [Finsupp.notMem_support_iff, ← OreExtension.coeff_def] at hr
    rw [hr, map_zero, smul_zero]

/-- A matrix `H` has at most one mode bracket. -/
theorem unique {ρ' : PoissonBracket k (LaurentCoordinateAlgebra ι k)} (h' : IsModeBracket H ρ') :
    ρ = ρ' :=
  poissonBracket_ext h.continuous_apply h'.continuous_apply fun p q ↦ by
    simpa only [sub_sub_cancel] using
      (h.coord_coord p.1 q.1 (-1 - p.2) q.2).trans (h'.coord_coord p.1 q.1 (-1 - p.2) q.2).symm

end IsModeBracket

end TauCeti.DifferentialPolynomial
