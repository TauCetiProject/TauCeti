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
import TauCeti.Algebra.BigOperators.Finsupp.Basic
import TauCeti.RingTheory.Derivation.Basic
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
existence of the Poisson bracket is not proved here. If the abelian group `k` is torsion-free, then
the λ-bracket is determined by the Poisson brackets of the modes, and it inherits the Jacobi
identity from the Poisson bracket.

## Main definitions

* `TauCeti.DifferentialPolynomial.IsModeBracket H ρ`: the Poisson bracket `ρ` is continuous in each
  variable and satisfies the formula for the indeterminates.

## Main results

* `TauCeti.DifferentialPolynomial.IsModeBracket.residue_coeff`: the brackets of the functions
  `q ↦ Res g(t) a(q) dt` with the coefficients of `b(q)`.
* `TauCeti.DifferentialPolynomial.IsModeBracket.mapDerivation_mode`,
  `TauCeti.DifferentialPolynomial.IsModeBracket.mode_mode`: the brackets of a mode with the
  generating series of the modes and with a mode.
* `TauCeti.DifferentialPolynomial.IsModeBracket.unique`,
  `TauCeti.DifferentialPolynomial.IsModeBracket.matrix_unique`: a matrix `H` has at most one such
  `ρ`, and `ρ` comes from at most one matrix if `k` is torsion-free.
* `TauCeti.DifferentialPolynomial.IsModeBracket.map_lambdaBracket`: a homomorphism which preserves
  the Poisson brackets of the modes of `a` and `b` preserves `{a_λ b}`, if the constants of the
  target are torsion-free.
* `TauCeti.DifferentialPolynomial.IsModeBracket.coeff_lambdaBracket_jacobi`: the Jacobi identity for
  a λ-bracket which has a mode bracket, if `k` is torsion-free.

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

/-- The coefficients of the values of `{a_λ b}` at the monomials are brackets of modes: the
coefficient of `tⁿ` in `∑ pᵣ(q) (d/dt)ʳ tᵐ`, for `{a_λ b} = ∑ pᵣ λʳ`, is `{a[m], b[-n-1]}`. -/
theorem coeff_universalOperator_lambdaBracket_smul_single (m n : ℤ)
    (a b : DifferentialPolynomial k ι) :
    coeff n (universalOperator k ι (lambdaBracket H a b) • ofLaurentSeries ι k (single m 1)) =
      ρ (mode m a) (mode (-1 - n) b) := by
  rw [← h.mapDerivation_mode, coeff_mapDerivation, coeff_universalValue]

/-- **The bracket of two modes** is given by the λ-bracket `{a_λ b} = ∑ pᵣ λʳ`:
`{a[m], b[n]} = ∑ᵣ m (m - 1) ⋯ (m - r + 1) pᵣ[m + n - r]`. -/
theorem mode_mode (m n : ℤ) (a b : DifferentialPolynomial k ι) :
    ρ (mode m a) (mode n b) = ∑ r ∈ (lambdaBracket H a b).toFinsupp.support,
      (descPochhammer ℤ r).eval m •
        mode (m + n - r) (OreExtension.coeff (lambdaBracket H a b) r) := by
  simpa only [one_smul, h.coeff_universalOperator_lambdaBracket_smul_single, sub_sub_cancel] using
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

/-- A multiple of a mode bracket is the mode bracket of the multiple of the matrix. -/
theorem smul (r : k) : IsModeBracket (r • H) (r • ρ) where
  continuous_apply f := by
    simpa only [PoissonBracket.smul_apply, FunLike.coe_smul] using
      (h.continuous_apply f).const_smul r
  coord_coord i j m n := by
    rw [PoissonBracket.smul_apply, _root_.smul_apply, h.coord_coord, Matrix.smul_apply,
      map_smul (universalOperator k ι), smul_assoc, (coeff n).map_smul_of_tower r]

/-- A matrix `H` has at most one mode bracket. -/
theorem unique {ρ' : PoissonBracket k (LaurentCoordinateAlgebra ι k)} (h' : IsModeBracket H ρ') :
    ρ = ρ' :=
  poissonBracket_ext h.continuous_apply h'.continuous_apply fun p q ↦ by
    simpa only [sub_sub_cancel] using
      (h.coord_coord p.1 q.1 (-1 - p.2) q.2).trans (h'.coord_coord p.1 q.1 (-1 - p.2) q.2).symm

end IsModeBracket

/-! ### Consequences for the λ-bracket

If `k` is torsion-free as an abelian group, then a differential operator with differential
polynomials as coefficients is determined by its values at the monomials, so identities for the
Poisson bracket of the modes imply identities for the λ-bracket. -/

namespace IsModeBracket

variable {ρ : PoissonBracket k (LaurentCoordinateAlgebra ι k)}

/-- If `k` is torsion-free as an abelian group, then a Poisson bracket is the mode bracket of at
most one matrix `H`. -/
theorem matrix_unique [HasUniqueDiv k] {H' : Matrix ι ι (deriv k ι).OperatorRing}
    (h : IsModeBracket H ρ) (h' : IsModeBracket H' ρ) : H = H' :=
  Matrix.ext fun i j ↦ universalOperator_ext fun m _ ↦ CompletedLaurentSeries.ext fun n ↦
    (h.coord_coord i j m n).symm.trans (h'.coord_coord i j m n)

/-- **From brackets of modes to λ-brackets.** Let `φ` be a homomorphism of differential algebras
between differential polynomials and `Φ` the corresponding homomorphism between the algebras of
functions. The rings of constants `k` and `K` may differ; the abelian group `K` has to be
torsion-free, and `Φ` only has to be additive. If `Φ` maps the brackets of the modes of `a` and `b`
to those of the modes of `a'` and `b'`, then `φ` maps the λ-bracket of `a` and `b` to that of `a'`
and `b'`. For the modes of `a` it suffices to consider the powers of `λ` which occur in the
difference of the two λ-brackets. Neither `Φ` nor `φ` has to preserve the brackets of other
elements. Usually `a'` is `φ a` and `b'` is `φ b`. -/
theorem map_lambdaBracket {K κ F : Type*} [CommRing K] [HasUniqueDiv K]
    {G : Matrix κ κ (deriv K κ).OperatorRing}
    {σ : PoissonBracket K (LaurentCoordinateAlgebra κ K)} (h : IsModeBracket H ρ)
    (h' : IsModeBracket G σ) {φ : DifferentialPolynomial k ι →+* DifferentialPolynomial K κ}
    (hφ : ∀ P, φ (deriv k ι P) = deriv K κ (φ P))
    [FunLike F (LaurentCoordinateAlgebra ι k) (LaurentCoordinateAlgebra κ K)]
    [AddMonoidHomClass F (LaurentCoordinateAlgebra ι k) (LaurentCoordinateAlgebra κ K)] {Φ : F}
    (hΦ : ∀ m P, Φ (mode m P) = mode m (φ P)) {a b : DifferentialPolynomial k ι}
    {a' b' : DifferentialPolynomial K κ}
    (hab : ∀ m ∈ (map φ hφ (lambdaBracket H a b) - lambdaBracket G a' b').toFinsupp.support,
      ∀ n, Φ (ρ (mode m a) (mode n b)) = σ (mode m a') (mode n b')) :
    map φ hφ (lambdaBracket H a b) = lambdaBracket G a' b' :=
  universalOperator_ext fun m hm ↦ CompletedLaurentSeries.ext fun n ↦ by
    rw [← map_coeff_universalOperator_smul_single hφ hΦ,
      h.coeff_universalOperator_lambdaBracket_smul_single,
      h'.coeff_universalOperator_lambdaBracket_smul_single, hab m hm]

end IsModeBracket

section Jacobi

open Finset.HasAntidiagonal (antidiagonal mem_antidiagonal)

variable {ρ : PoissonBracket k (LaurentCoordinateAlgebra ι k)}

namespace IsModeBracket

variable (h : IsModeBracket H ρ)
include h

/-- The value of `{a_λ {b_μ c}}` at `x = tᵐ` and `y = tⁿ` is `{a[m], {b[n], c(q)}}`. -/
private theorem universalBidifferential_nested (m n : ℤ) (a b c : DifferentialPolynomial k ι) :
    universalBidifferential (ofLaurentSeries ι k (single m 1)) (ofLaurentSeries ι k (single n 1))
      ((lambdaBracket H b c).toFinsupp.sum fun s g ↦ (lambdaBracket H a g).toFinsupp.sum fun r p ↦
        .single (r, s) p) =
    mapDerivation (ρ (mode m a)) (h.continuous_apply _)
      (mapDerivation (ρ (mode n b)) (h.continuous_apply _) (universalValue k ι c)) := by
  have hy (s : ℕ) : mapDerivation (ρ (mode m a)) (h.continuous_apply _)
      ((derivative ι k)^[s] (ofLaurentSeries ι k (single n 1))) = 0 := by
    rw [Function.Commute.iterate_right (f := mapDerivation (ρ (mode m a)) (h.continuous_apply _))
      (fun x ↦ by simp) s, mapDerivation_ofLaurentSeries, iterate_map_zero]
  rw [h.mapDerivation_mode n b c, universalOperator_smul_eq_sum, map_finsuppSum, map_finsuppSum]
  refine Finsupp.sum_congr fun s _ ↦ ?_
  rw [Derivation.leibniz, hy, smul_zero, zero_add, h.mapDerivation_mode, map_finsuppSum,
    universalOperator_smul_eq_sum, smul_eq_mul, Finsupp.mul_sum]
  refine Finsupp.sum_congr fun r _ ↦ ?_
  rw [universalBidifferential_single]
  ring

/-- The value of `{b_μ {a_λ c}}` at `x = tᵐ` and `y = tⁿ` is `{b[n], {a[m], c(q)}}`. -/
private theorem universalBidifferential_nested' (m n : ℤ) (a b c : DifferentialPolynomial k ι) :
    universalBidifferential (ofLaurentSeries ι k (single m 1)) (ofLaurentSeries ι k (single n 1))
      ((lambdaBracket H a c).toFinsupp.sum fun r g ↦ (lambdaBracket H b g).toFinsupp.sum fun s p ↦
        .single (r, s) p) =
    mapDerivation (ρ (mode n b)) (h.continuous_apply _)
      (mapDerivation (ρ (mode m a)) (h.continuous_apply _) (universalValue k ι c)) := by
  rw [← h.universalBidifferential_nested]
  simp only [map_finsuppSum, universalBidifferential_single, mul_comm]

/-- The value of `{{a_λ b}_{λ+μ} c}` at `x = tᵐ` and `y = tⁿ` is `{{a[m], b[n]}, c(q)}`: the
operator `(λ + μ)ʲ` stands for the `j`-th derivative of a product, by the Leibniz rule. -/
private theorem universalBidifferential_comp (m n : ℤ) (a b c : DifferentialPolynomial k ι) :
    universalBidifferential (ofLaurentSeries ι k (single m 1)) (ofLaurentSeries ι k (single n 1))
      ((lambdaBracket H a b).toFinsupp.sum fun i g ↦ (lambdaBracket H g c).toFinsupp.sum fun j p ↦
        ∑ q ∈ antidiagonal j, .single (i + q.1, q.2) (j.choose q.1 • p)) =
    mapDerivation (ρ (ρ (mode m a) (mode n b))) (h.continuous_apply _) (universalValue k ι c) := by
  have hD (r : ℕ) (f : k⸨X⸩) : (derivative ι k)^[r] (ofLaurentSeries ι k f) =
      ofLaurentSeries ι k ((LaurentSeries.derivative k)^[r] f) :=
    (Function.Semiconj.iterate_right (f := ofLaurentSeries ι k) (fun f ↦ by simp) r f).symm
  refine CompletedLaurentSeries.ext fun l ↦ ?_
  have hab : ρ (mode m a) (mode n b) = (lambdaBracket H a b).toFinsupp.sum fun i g ↦
      coeff (-1) (ofLaurentSeries ι k ((LaurentSeries.derivative k)^[i] (single m 1) * single n 1) *
        universalValue k ι g) := by
    calc
      ρ (mode m a) (mode n b) = coeff (-1) (ofLaurentSeries ι k (single n 1) *
          (universalOperator k ι (lambdaBracket H a b) • ofLaurentSeries ι k (single m 1))) := by
        simp only [coeff_ofLaurentSeries_single_mul, one_smul,
          h.coeff_universalOperator_lambdaBracket_smul_single, sub_sub_cancel]
      _ = _ := by
        rw [universalOperator_smul_eq_sum, Finsupp.mul_sum, map_finsuppSum]
        refine Finsupp.sum_congr fun i _ ↦ ?_
        rw [map_mul (ofLaurentSeries ι k), ← hD]
        ring_nf
  rw [coeff_mapDerivation, hab]
  simp only [Finsupp.sum, map_sum, sum_apply, h.residue_coeff]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [universalOperator_smul_eq_sum, Finsupp.sum, map_sum]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [map_mul (ofLaurentSeries ι k), ← hD, Derivation.iterate_apply_mul, Finset.mul_sum, map_sum]
  refine Finset.sum_congr rfl fun q _ ↦ ?_
  rw [universalBidifferential_single, ← Function.iterate_add_apply, add_comm q.1, map_nsmul,
    mul_smul_comm, smul_mul_assoc]

/-- **The Jacobi identity for a λ-bracket with a mode bracket.** Let the λ-bracket be given by any
matrix `H`, whose entries may have nonconstant coefficients. If it computes the brackets of modes
for a Poisson bracket on the functions on tuples of Laurent series, and if `k` is torsion-free as an
abelian group, then it satisfies the identity
`{a_λ {b_μ c}} - {b_μ {a_λ c}} = {{a_λ b}_{λ+μ} c}`. The statement compares the coefficients of
`λᵐ μⁿ`, as in `TauCeti.DifferentialPolynomial.coeff_lambdaBracket_jacobi`, which is the case of a
skew-adjoint matrix with constant coefficients, and needs no hypothesis on `k`. -/
theorem coeff_lambdaBracket_jacobi [HasUniqueDiv k] (m n : ℕ)
    (a b c : DifferentialPolynomial k ι) :
    OreExtension.coeff (lambdaBracket H a (OreExtension.coeff (lambdaBracket H b c) n)) m -
        OreExtension.coeff (lambdaBracket H b (OreExtension.coeff (lambdaBracket H a c) m)) n =
      ∑ p ∈ antidiagonal (m + n),
        p.2.choose n • OreExtension.coeff
          (lambdaBracket H (OreExtension.coeff (lambdaBracket H a b) p.1) c) p.2 := by
  have key := universalBidifferential_ext (k := k) (ι := ι) (Z :=
    ((lambdaBracket H b c).toFinsupp.sum fun s g ↦ (lambdaBracket H a g).toFinsupp.sum fun r p ↦
        .single (r, s) p) -
    ((lambdaBracket H a c).toFinsupp.sum fun r g ↦ (lambdaBracket H b g).toFinsupp.sum fun s p ↦
        .single (r, s) p)) (W :=
    (lambdaBracket H a b).toFinsupp.sum fun i g ↦ (lambdaBracket H g c).toFinsupp.sum fun j p ↦
        ∑ q ∈ antidiagonal j, .single (i + q.1, q.2) (j.choose q.1 • p)) fun m _ n _ ↦ by
    rw [map_sub, h.universalBidifferential_nested, h.universalBidifferential_nested',
      h.universalBidifferential_comp]
    refine CompletedLaurentSeries.ext fun l ↦ ?_
    simp [ρ.map_apply, Derivation.commutator_apply]
  replace key := DFunLike.congr_fun key (m, n)
  -- The conditions on the pairs of exponents are written as membership in finite sets, in the order
  -- of summation.
  have h₁ (r s : ℕ) (p : DifferentialPolynomial k ι) : Finsupp.single (r, s) p (m, n) =
      if (s, r) ∈ ({(n, m)} : Finset (ℕ × ℕ)) then p else 0 := by
    simp [Finsupp.single_apply, and_comm, eq_comm]
  have h₂ (r s : ℕ) (p : DifferentialPolynomial k ι) : Finsupp.single (r, s) p (m, n) =
      if (r, s) ∈ ({(m, n)} : Finset (ℕ × ℕ)) then p else 0 := by
    simp [Finsupp.single_apply, eq_comm]
  have h₃ (i j : ℕ) : i + j = m + n ↔ (i, j) ∈ antidiagonal (m + n) := by rw [mem_antidiagonal]
  have hs {P : ℕ →₀ DifferentialPolynomial k ι} {Q : ℕ → ℕ →₀ DifferentialPolynomial k ι} :=
    Finsupp.sum_sum_ite_mem (N := DifferentialPolynomial k ι) (f := P) (g := Q)
  simp only [Finsupp.sum] at hs
  simp only [sub_apply, Finsupp.sum, sum_apply, Finsupp.sum_single_antidiagonal_apply, h₃] at key
  simp only [h₁ _ _ ((lambdaBracket H a _).toFinsupp _),
    h₂ _ _ ((lambdaBracket H b _).toFinsupp _)] at key
  rw [hs (Q := fun i ↦ (lambdaBracket H ((lambdaBracket H a b).toFinsupp i) c).toFinsupp)
      (by simp +contextual) _ (h := fun _ j q ↦ j.choose n • q) (by simp),
    hs (Q := fun i ↦ (lambdaBracket H a ((lambdaBracket H b c).toFinsupp i)).toFinsupp)
      (by simp +contextual) _ (h := fun _ _ q ↦ q) (by simp),
    hs (Q := fun i ↦ (lambdaBracket H b ((lambdaBracket H a c).toFinsupp i)).toFinsupp)
      (by simp +contextual) _ (h := fun _ _ q ↦ q) (by simp)] at key
  simpa only [Finset.sum_singleton, ← OreExtension.coeff_def] using key

end IsModeBracket

end Jacobi

end TauCeti.DifferentialPolynomial
