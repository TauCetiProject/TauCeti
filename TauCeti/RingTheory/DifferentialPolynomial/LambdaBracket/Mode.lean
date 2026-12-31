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
import TauCeti.RingTheory.Derivation.Leibniz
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
  the Poisson brackets of the modes of `a` and `b` preserves `{a_λ b}`.
* `TauCeti.DifferentialPolynomial.IsModeBracket.coeff_lambdaBracket_jacobi`: the Jacobi identity for
  a λ-bracket which has a mode bracket.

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

variable [HasUniqueDiv k] {ρ : PoissonBracket k (LaurentCoordinateAlgebra ι k)}

/-- A Poisson bracket is the mode bracket of at most one matrix `H`. -/
theorem matrix_unique {H' : Matrix ι ι (deriv k ι).OperatorRing} (h : IsModeBracket H ρ)
    (h' : IsModeBracket H' ρ) : H = H' :=
  Matrix.ext fun i j ↦ universalOperator_ext fun m ↦ CompletedLaurentSeries.ext fun n ↦
    (h.coord_coord i j m n).symm.trans (h'.coord_coord i j m n)

/-- **From brackets of modes to λ-brackets.** Let `φ` be a homomorphism of differential algebras
between differential polynomials and `Φ` the corresponding homomorphism between the algebras of
functions. If `Φ` maps the brackets of the modes of `a` and `b` to those of the modes of `a'` and
`b'`, then `φ` maps the λ-bracket of `a` and `b` to that of `a'` and `b'`. Neither `Φ` nor `φ` has
to preserve the brackets of other elements. Usually `a'` is `φ a` and `b'` is `φ b`. -/
theorem map_lambdaBracket {κ : Type*} {G : Matrix κ κ (deriv k κ).OperatorRing}
    {σ : PoissonBracket k (LaurentCoordinateAlgebra κ k)} (h : IsModeBracket H ρ)
    (h' : IsModeBracket G σ) {φ : DifferentialPolynomial k ι →+* DifferentialPolynomial k κ}
    (hφ : ∀ P, φ (deriv k ι P) = deriv k κ (φ P))
    {Φ : LaurentCoordinateAlgebra ι k →ₐ[k] LaurentCoordinateAlgebra κ k}
    (hΦ : ∀ m P, Φ (mode m P) = mode m (φ P)) {a b : DifferentialPolynomial k ι}
    {a' b' : DifferentialPolynomial k κ}
    (hab : ∀ m n, Φ (ρ (mode m a) (mode n b)) = σ (mode m a') (mode n b')) :
    map φ hφ (lambdaBracket H a b) = lambdaBracket G a' b' := by
  refine universalOperator_ext fun m ↦ CompletedLaurentSeries.ext fun n ↦ ?_
  obtain ⟨n, rfl⟩ : ∃ n', n = -1 - n' := ⟨-1 - n, (sub_sub_cancel _ _).symm⟩
  rw [← map_coeff_universalOperator_smul_single hφ hΦ, ← h.mapDerivation_mode,
    ← h'.mapDerivation_mode, coeff_mapDerivation, coeff_mapDerivation, ← mode_apply, ← mode_apply,
    hab]

end IsModeBracket

section Jacobi

open Finset.HasAntidiagonal (antidiagonal mem_antidiagonal)

variable {ρ : PoissonBracket k (LaurentCoordinateAlgebra ι k)}

/-- The value `∑ p_(r,s)(q) x⁽ʳ⁾ y⁽ˢ⁾` at the universal tuple `q` and two completed Laurent series
`x` and `y` of a polynomial `∑ p_(r,s) λʳ μˢ` in two variables, given by its coefficients. -/
private def pairSum (x y : ℱ) : (ℕ × ℕ →₀ DifferentialPolynomial k ι) →+ ℱ :=
  Finsupp.liftAddHom fun p ↦ (AddMonoidHom.mulRight
    ((derivative ι k)^[p.1] x * (derivative ι k)^[p.2] y)).comp
      (universalValue k ι : DifferentialPolynomial k ι →+ ℱ)

private theorem pairSum_single (x y : ℱ) (p : ℕ × ℕ) (a : DifferentialPolynomial k ι) :
    pairSum x y (.single p a) =
      universalValue k ι a * ((derivative ι k)^[p.1] x * (derivative ι k)^[p.2] y) := by
  simp [pairSum]

/-- The polynomial in `λ` and `μ` is determined by its values at the monomials `tᵐ` and `tⁿ`. -/
private theorem eq_zero_of_pairSum [HasUniqueDiv k] {Z : ℕ × ℕ →₀ DifferentialPolynomial k ι}
    (h : ∀ m n : ℤ,
      pairSum (ofLaurentSeries ι k (single m 1)) (ofLaurentSeries ι k (single n 1)) Z = 0) :
    Z = 0 := by
  classical
  have h' (m n : ℤ) : ∑ s ∈ Z.support.image Prod.snd, (∑ r ∈ Z.support.image Prod.fst,
      universalValue k ι (Z (r, s)) * (derivative ι k)^[r] (ofLaurentSeries ι k (single m 1))) *
        (derivative ι k)^[s] (ofLaurentSeries ι k (single n 1)) = 0 := by
    rw [← h m n, pairSum, Finsupp.liftAddHom_apply, Finsupp.sum_of_support_subset Z
      (s := Z.support.image Prod.fst ×ˢ Z.support.image Prod.snd) Finset.subset_product _ (by simp),
      Finset.sum_product_right]
    simp [Finset.sum_mul, mul_assoc]
  ext1 ⟨r, s⟩
  by_contra hZ
  have hmem : (r, s) ∈ Z.support := Finsupp.mem_support_iff.2 hZ
  refine hZ (universalValue_injective k ι ?_)
  rw [zero_apply, map_zero]
  -- The differential operators in `y`, and then those in `x`, are determined by these values.
  exact eq_zero_of_forall_sum_mul_iterate_derivative_single
    (x := fun r ↦ universalValue k ι (Z (r, s))) (fun m ↦
      eq_zero_of_forall_sum_mul_iterate_derivative_single (h' m) (Finset.mem_image_of_mem _ hmem))
    (Finset.mem_image_of_mem _ hmem)

/-- The coefficient of `λᵐ μⁿ` in `p λⁱ (λ + μ)ʲ`. -/
private theorem sum_single_antidiagonal_apply {M : Type*} [AddCommMonoid M] (i j m n : ℕ) (p : M) :
    ∑ q ∈ antidiagonal j, Finsupp.single (i + q.1, q.2) (j.choose q.1 • p) (m, n) =
      if (i, j) ∈ antidiagonal (m + n) then j.choose n • p else 0 := by
  classical
  simp only [Finsupp.single_apply, Prod.mk.injEq, mem_antidiagonal]
  split_ifs with h
  · rcases le_or_gt n j with hn | hn
    · rw [Finset.sum_eq_single_of_mem (j - n, n) (by simp [hn]) fun q hq hne ↦
          ite_eq_right fun h' ↦ hne ?_,
        ite_eq_left ⟨by dsimp only; omega, rfl⟩, Nat.choose_symm hn]
      rw [mem_antidiagonal] at hq
      ext <;> dsimp only <;> omega
    · rw [Nat.choose_eq_zero_of_lt hn, zero_smul]
      refine Finset.sum_eq_zero fun q hq ↦ ite_eq_right ?_
      rw [mem_antidiagonal] at hq
      omega
  · refine Finset.sum_eq_zero fun q hq ↦ ite_eq_right ?_
    rw [mem_antidiagonal] at hq
    omega

namespace IsModeBracket

variable (h : IsModeBracket H ρ)
include h

/-- The value of `{a_λ {b_μ c}}` at `x = tᵐ` and `y = tⁿ` is `{a[m], {b[n], c(q)}}`. -/
private theorem pairSum_nested (m n : ℤ) (a b c : DifferentialPolynomial k ι) :
    pairSum (ofLaurentSeries ι k (single m 1)) (ofLaurentSeries ι k (single n 1))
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
  rw [pairSum_single]
  ring

/-- The value of `{b_μ {a_λ c}}` at `x = tᵐ` and `y = tⁿ` is `{b[n], {a[m], c(q)}}`. -/
private theorem pairSum_nested' (m n : ℤ) (a b c : DifferentialPolynomial k ι) :
    pairSum (ofLaurentSeries ι k (single m 1)) (ofLaurentSeries ι k (single n 1))
      ((lambdaBracket H a c).toFinsupp.sum fun r g ↦ (lambdaBracket H b g).toFinsupp.sum fun s p ↦
        .single (r, s) p) =
    mapDerivation (ρ (mode n b)) (h.continuous_apply _)
      (mapDerivation (ρ (mode m a)) (h.continuous_apply _) (universalValue k ι c)) := by
  rw [← h.pairSum_nested]
  simp only [map_finsuppSum, pairSum_single, mul_comm]

/-- The value of `{{a_λ b}_{λ+μ} c}` at `x = tᵐ` and `y = tⁿ` is `{{a[m], b[n]}, c(q)}`: the
operator `(λ + μ)ʲ` stands for the `j`-th derivative of a product, by the Leibniz rule. -/
private theorem pairSum_comp (m n : ℤ) (a b c : DifferentialPolynomial k ι) :
    pairSum (ofLaurentSeries ι k (single m 1)) (ofLaurentSeries ι k (single n 1))
      ((lambdaBracket H a b).toFinsupp.sum fun i g ↦ (lambdaBracket H g c).toFinsupp.sum fun j p ↦
        ∑ q ∈ antidiagonal j, .single (i + q.1, q.2) (j.choose q.1 • p)) =
    mapDerivation (ρ (ρ (mode m a) (mode n b))) (h.continuous_apply _) (universalValue k ι c) := by
  have hD (r : ℕ) (f : k⸨X⸩) : (derivative ι k)^[r] (ofLaurentSeries ι k f) =
      ofLaurentSeries ι k ((LaurentSeries.derivative k)^[r] f) :=
    (Function.Semiconj.iterate_right (f := ofLaurentSeries ι k) (fun f ↦ by simp) r f).symm
  have hL (r : ℕ) (x y : ℱ) : (derivative ι k)^[r] (x * y) = ∑ q ∈ antidiagonal r,
      r.choose q.1 • ((derivative ι k)^[q.1] x * (derivative ι k)^[q.2] y) := by
    simpa [pow_apply_eq_iterate] using
      Module.End.pow_apply_mul_of_leibniz (derivative ι k).leibniz_toLinearMap r x y
  refine CompletedLaurentSeries.ext fun l ↦ ?_
  have hab : ρ (mode m a) (mode n b) = (lambdaBracket H a b).toFinsupp.sum fun i g ↦
      coeff (-1) (ofLaurentSeries ι k ((LaurentSeries.derivative k)^[i] (single m 1) * single n 1) *
        universalValue k ι g) := by
    rw [mode_apply n, ← coeff_mapDerivation _ (h.continuous_apply _), h.mapDerivation_mode,
      ← one_smul k (coeff (-1 - n) _), ← coeff_ofLaurentSeries_single_mul,
      universalOperator_smul_eq_sum, Finsupp.mul_sum, map_finsuppSum]
    refine Finsupp.sum_congr fun i _ ↦ ?_
    rw [map_mul (ofLaurentSeries ι k), ← hD]
    ring_nf
  rw [coeff_mapDerivation, hab]
  simp only [Finsupp.sum, map_sum, sum_apply, h.residue_coeff]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [universalOperator_smul_eq_sum, Finsupp.sum, map_sum]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [map_mul (ofLaurentSeries ι k), ← hD, hL, Finset.mul_sum, map_sum]
  refine Finset.sum_congr rfl fun q _ ↦ ?_
  rw [pairSum_single, ← Function.iterate_add_apply, add_comm q.1, map_nsmul, mul_smul_comm,
    smul_mul_assoc]

/-- **The Jacobi identity for a λ-bracket with a mode bracket.** Let the λ-bracket be given by any
matrix `H`, whose entries may have nonconstant coefficients. If it computes the brackets of modes
for a Poisson bracket on the functions on tuples of Laurent series, then it satisfies the identity
`{a_λ {b_μ c}} - {b_μ {a_λ c}} = {{a_λ b}_{λ+μ} c}`. The statement compares the coefficients of
`λᵐ μⁿ`, as in `TauCeti.DifferentialPolynomial.coeff_lambdaBracket_jacobi`, which is the case of a
skew-adjoint matrix with constant coefficients, over any ring `k`. -/
theorem coeff_lambdaBracket_jacobi [HasUniqueDiv k] (m n : ℕ)
    (a b c : DifferentialPolynomial k ι) :
    OreExtension.coeff (lambdaBracket H a (OreExtension.coeff (lambdaBracket H b c) n)) m -
        OreExtension.coeff (lambdaBracket H b (OreExtension.coeff (lambdaBracket H a c) m)) n =
      ∑ p ∈ antidiagonal (m + n),
        p.2.choose n • OreExtension.coeff
          (lambdaBracket H (OreExtension.coeff (lambdaBracket H a b) p.1) c) p.2 := by
  have key := eq_zero_of_pairSum (k := k) (ι := ι) (Z :=
    ((lambdaBracket H b c).toFinsupp.sum fun s g ↦ (lambdaBracket H a g).toFinsupp.sum fun r p ↦
        .single (r, s) p) -
    ((lambdaBracket H a c).toFinsupp.sum fun r g ↦ (lambdaBracket H b g).toFinsupp.sum fun s p ↦
        .single (r, s) p) -
    ((lambdaBracket H a b).toFinsupp.sum fun i g ↦ (lambdaBracket H g c).toFinsupp.sum fun j p ↦
        ∑ q ∈ antidiagonal j, .single (i + q.1, q.2) (j.choose q.1 • p))) fun m n ↦ by
    rw [map_sub, map_sub, h.pairSum_nested, h.pairSum_nested', h.pairSum_comp]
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
  have hs {P : ℕ →₀ DifferentialPolynomial k ι} {Q : ℕ → ℕ →₀ DifferentialPolynomial k ι} :=
    Finsupp.sum_sum_ite_mem (N := DifferentialPolynomial k ι) (f := P) (g := Q)
  simp only [Finsupp.sum] at hs
  simp only [sub_apply, zero_apply, Finsupp.sum, sum_apply, sum_single_antidiagonal_apply] at key
  simp only [h₁ _ _ ((lambdaBracket H a _).toFinsupp _),
    h₂ _ _ ((lambdaBracket H b _).toFinsupp _)] at key
  rw [hs (Q := fun i ↦ (lambdaBracket H ((lambdaBracket H a b).toFinsupp i) c).toFinsupp)
      (by simp +contextual) _ (h := fun _ j q ↦ j.choose n • q) (by simp),
    hs (Q := fun i ↦ (lambdaBracket H a ((lambdaBracket H b c).toFinsupp i)).toFinsupp)
      (by simp +contextual) _ (h := fun _ _ q ↦ q) (by simp),
    hs (Q := fun i ↦ (lambdaBracket H b ((lambdaBracket H a c).toFinsupp i)).toFinsupp)
      (by simp +contextual) _ (h := fun _ _ q ↦ q) (by simp), sub_eq_zero] at key
  simpa only [Finset.sum_singleton, ← OreExtension.coeff_def] using key

end IsModeBracket

end Jacobi

end TauCeti.DifferentialPolynomial
