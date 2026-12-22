/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RingTheory.GradedAlgebra.GradeInvolution
public import TauCeti.RingTheory.SuperMvPowerSeries.Derivative
import TauCeti.Algebra.DirectSum.Internal
import TauCeti.Algebra.Module.GradedModule.Coarsen
import TauCeti.Data.ZMod.Two

/-!
# The parity grading of power series in supercommuting variables

Let `Q` be an `R`-algebra graded by parity, `𝒬 : ZMod 2 → Submodule R Q`, and let the variables
`p_γ` pass coefficients through its grade involution `TauCeti.gradeInvolution 𝒬`, which is `1` on
even and `-1` on odd elements. A monomial `a p^J` with `a` of parity `i` then has total parity
`i + |J|₁`, where `|J|₁` (`TauCeti.oddDegree`) counts the odd variables of `J`. This file makes the
power series ring `TauCeti.SuperMvPowerSeries par (gradeInvolution 𝒬)` a `ZMod 2`-graded algebra:
its parity-`i` piece `TauCeti.SuperMvPowerSeries.parityPiece par 𝒬 i` consists of the series whose
coefficient at each `p^J` has parity `i - |J|₁`. The pieces form a direct sum decomposition even
though a series may have infinitely many monomials, since the decomposition is taken coefficient
by coefficient.

When the coefficients supercommute, so does the power series ring: for `x` of parity `i` and `y`
of parity `j`,

`x * y = (-1) ^ (i * j) • (y * x)`

(`TauCeti.SuperMvPowerSeries.mul_eq_uzpow_smul_mul`). Combinatorially, normal-ordering `p^L p^K`
instead of `p^K p^L` changes the Koszul exponent by the product of the odd degrees
(`TauCeti.koszulExponent_add_koszulExponent_swap`), which is the sign for exchanging the odd
variables of the two monomials; the remaining signs come from moving coefficients past variables
and past each other. The parity twist `TauCeti.SuperMvPowerSeries.twist` is the grade involution
of this grading (`TauCeti.SuperMvPowerSeries.twist_eq_gradeInvolution`), so the Leibniz rule of the
right derivative in an odd variable takes its familiar signed form
(`TauCeti.SuperMvPowerSeries.pderiv_mul_of_odd_of_mem`).

In rational symplectic field theory the coefficients are the free supercommutative algebra on the
variables `q_γ` of the good Reeb orbits: `TauCeti.SignedSym G` for a parity grading `G` of the
module they span, graded by `TauCeti.signedSymPiece G`. The power series ring is then the
normal-ordered carrier of formal `p`-series with polynomial `q`-coefficients. Its coefficients
supercommute by `TauCeti.SignedSym.mul_eq_uzpow_smul_mul G`, so
`TauCeti.SuperMvPowerSeries.mul_eq_uzpow_smul_mul (TauCeti.SignedSym.mul_eq_uzpow_smul_mul G)`
makes the carrier supercommutative, with the `p_γ` and the `q_η` supercommuting among themselves
and with each other. This is the parity grading with respect to which the Poisson bracket is to be
graded antisymmetric and the Weyl product a deformation of the supercommutative product
(Eliashberg–Givental–Hofer, §2.2; Latschev, §2.1).

## Main definitions

* `TauCeti.SuperMvPowerSeries.parityPiece par 𝒬 i`: the series of parity `i`.
* The `GradedAlgebra (parityPiece par 𝒬)` instance.

## Main results

* `TauCeti.SuperMvPowerSeries.isInternal_parityPiece`: the parity pieces form an internal direct
  sum, and `TauCeti.SuperMvPowerSeries.mul_mem_parityPiece`: parities add under multiplication.
* `TauCeti.SuperMvPowerSeries.coeff_decompose_parityPiece`: the parity components of a series are
  computed coefficientwise.
* `TauCeti.SuperMvPowerSeries.monomial_mem_parityPiece`,
  `TauCeti.SuperMvPowerSeries.C_mem_parityPiece`, `TauCeti.SuperMvPowerSeries.X_mem_parityPiece`:
  the parities of monomials, constants and variables.
* `TauCeti.SuperMvPowerSeries.twist_eq_gradeInvolution`: the parity twist is the grade involution.
* `TauCeti.SuperMvPowerSeries.pderiv_mem_parityPiece`: the derivative in `p_γ` shifts parity by
  `par γ`, and `TauCeti.SuperMvPowerSeries.pderiv_mul_of_mem` is its signed Leibniz rule
  (`TauCeti.SuperMvPowerSeries.pderiv_mul_of_odd_of_mem` for odd `γ`).
* `TauCeti.SuperMvPowerSeries.mul_eq_uzpow_smul_mul`: the power series ring over a supercommutative
  coefficient algebra is supercommutative.

## References

* Y. Eliashberg, A. Givental and H. Hofer, *Introduction to symplectic field theory*, Geom. Funct.
  Anal. (2000), Special Volume, Part II, 560–673, §2.2.
* J. Latschev, *Remarks on the rational SFT formalism*, arXiv:2212.01814, §2.1.
-/

public section

noncomputable section

open Finset DirectSum

namespace TauCeti

namespace SuperMvPowerSeries

variable {Γ : Type*} (par : Γ → ZMod 2) {R Q : Type*} [CommSemiring R] [Ring Q] [Algebra R Q]
  (𝒬 : ZMod 2 → Submodule R Q) [GradedAlgebra 𝒬]

/-! ### The parity pieces -/

/-- The power series of parity `i`: those whose coefficient at each monomial `p^J` has parity
`i - |J|₁`, where `|J|₁` is the number of odd variables of `J`. -/
def parityPiece (i : ZMod 2) :
    Submodule R (SuperMvPowerSeries par (gradeInvolution 𝒬 : Q →ₐ[R] Q)) where
  carrier := {x | ∀ J, x.coeff J ∈ 𝒬 (i - oddDegree par J)}
  add_mem' hx hy J := add_mem (hx J) (hy J)
  zero_mem' _ := zero_mem _
  smul_mem' r _ hx J := Submodule.smul_mem _ r (hx J)

variable {par 𝒬}

theorem mem_parityPiece_iff {i : ZMod 2}
    {x : SuperMvPowerSeries par (gradeInvolution 𝒬 : Q →ₐ[R] Q)} :
    x ∈ parityPiece par 𝒬 i ↔ ∀ J, x.coeff J ∈ 𝒬 (i - oddDegree par J) :=
  Iff.rfl

/-- The monomial `a p^J` has parity `i + |J|₁` when `a` has parity `i`. -/
theorem monomial_mem_parityPiece {i : ZMod 2} {a : Q} (ha : a ∈ 𝒬 i) (J : Γ →₀ ℕ) :
    monomial par (gradeInvolution 𝒬 : Q →ₐ[R] Q) J a ∈ parityPiece par 𝒬 (i + oddDegree par J) := by
  intro K
  rcases eq_or_ne K J with rfl | hK
  · by_cases hsq : OddSquarefree par K
    · simpa [coeff_monomial_same hsq] using ha
    · simp [coeff_eq_zero_of_not_oddSquarefree _ hsq]
  · simp [coeff_monomial_ne hK]

/-- A constant has the parity of its value. -/
theorem C_mem_parityPiece [LinearOrder Γ] {i : ZMod 2} {a : Q} (ha : a ∈ 𝒬 i) :
    C par (gradeInvolution 𝒬 : Q →ₐ[R] Q) a ∈ parityPiece par 𝒬 i := by
  have h := monomial_mem_parityPiece (par := par) ha 0
  rwa [map_zero, Nat.cast_zero, add_zero, ← C_apply] at h

/-- The variable `p_γ` has parity `par γ`. -/
theorem X_mem_parityPiece (γ : Γ) :
    X par (gradeInvolution 𝒬 : Q →ₐ[R] Q) γ ∈ parityPiece par 𝒬 (par γ) := by
  have h := monomial_mem_parityPiece (par := par) (SetLike.GradedOne.one_mem (A := 𝒬))
    (Finsupp.single γ 1)
  rw [X_def]
  rcases (par γ).eq_zero_or_eq_one with hγ | hγ <;> simpa [hγ] using h

/-- Parities add under multiplication. -/
theorem mul_mem_parityPiece [LinearOrder Γ] {i j : ZMod 2}
    {x y : SuperMvPowerSeries par (gradeInvolution 𝒬 : Q →ₐ[R] Q)}
    (hx : x ∈ parityPiece par 𝒬 i) (hy : y ∈ parityPiece par 𝒬 j) :
    x * y ∈ parityPiece par 𝒬 (i + j) := by
  intro J
  by_cases hJ : OddSquarefree par J
  · rw [coeff_mul _ _ hJ]
    refine sum_mem fun p hp => ?_
    rw [mem_antidiagonal] at hp
    have hσy : ((gradeInvolution 𝒬 : Q →ₐ[R] Q) ^ oddDegree par p.1) (y.coeff p.2) ∈
        𝒬 (j - oddDegree par p.2) := by
      rw [gradeInvolution_pow_apply_of_mem (hy p.2), Units.smul_def]
      exact Decomposition.zsmul_mem (hy p.2) _
    have hmem := SetLike.GradedMul.mul_mem (hx p.1) hσy
    rw [← hp, map_add, Nat.cast_add, show i + j - (oddDegree par p.1 + oddDegree par p.2 : ZMod 2) =
      i - oddDegree par p.1 + (j - oddDegree par p.2) by ring, Units.smul_def]
    exact Decomposition.zsmul_mem hmem _
  · rw [coeff_eq_zero_of_not_oddSquarefree _ hJ]
    exact zero_mem _

instance [LinearOrder Γ] : SetLike.GradedMonoid (parityPiece par 𝒬) where
  one_mem := map_one (C par (gradeInvolution 𝒬 : Q →ₐ[R] Q)) ▸
    C_mem_parityPiece (SetLike.GradedOne.one_mem (A := 𝒬))
  mul_mem _ _ _ _ := mul_mem_parityPiece

/-! ### The parity decomposition -/

variable (par 𝒬) in
/-- The parity-`i` component of a power series, taken coefficientwise: the coefficient at `p^J` is
the parity-`(i - |J|₁)` component of the original coefficient. -/
private def parityProj (i : ZMod 2) :
    SuperMvPowerSeries par (gradeInvolution 𝒬 : Q →ₐ[R] Q) →ₗ[R]
      SuperMvPowerSeries par (gradeInvolution 𝒬 : Q →ₐ[R] Q) where
  toFun x := ⟨fun J => (decompose 𝒬 (x.coeff J) (i - oddDegree par J) : Q), fun hJ => by
    rw [x.coeff_eq_zero_of_not_oddSquarefree hJ, decompose_zero, DirectSum.zero_apply,
      ZeroMemClass.coe_zero]⟩
  map_add' x y := by
    ext J
    simp
  map_smul' r x := by
    ext J
    simp [DirectSum.smul_apply]

private theorem coeff_parityProj (i : ZMod 2)
    (x : SuperMvPowerSeries par (gradeInvolution 𝒬 : Q →ₐ[R] Q)) (J : Γ →₀ ℕ) :
    (parityProj par 𝒬 i x).coeff J = (decompose 𝒬 (x.coeff J) (i - oddDegree par J) : Q) :=
  (rfl)

private theorem parityProj_mem (i : ZMod 2)
    (x : SuperMvPowerSeries par (gradeInvolution 𝒬 : Q →ₐ[R] Q)) :
    parityProj par 𝒬 i x ∈ parityPiece par 𝒬 i :=
  fun J => by
    rw [coeff_parityProj]
    exact SetLike.coe_mem _

private theorem parityProj_of_mem {i j : ZMod 2}
    {x : SuperMvPowerSeries par (gradeInvolution 𝒬 : Q →ₐ[R] Q)} (hx : x ∈ parityPiece par 𝒬 i) :
    parityProj par 𝒬 j x = if i = j then x else 0 := by
  ext J
  rw [coeff_parityProj]
  split_ifs with hij
  · rw [hij] at hx
    exact decompose_of_mem_same 𝒬 (hx J)
  · exact decompose_of_mem_ne 𝒬 (hx J) fun h => hij (by simpa using h)

private theorem parityProj_zero_add_parityProj_one
    (x : SuperMvPowerSeries par (gradeInvolution 𝒬 : Q →ₐ[R] Q)) :
    parityProj par 𝒬 0 x + parityProj par 𝒬 1 x = x := by
  ext J
  rw [coeff_add, coeff_parityProj, coeff_parityProj]
  rcases (oddDegree par J : ZMod 2).eq_zero_or_eq_one with h | h <;> rw [h]
  · rw [sub_zero, sub_zero]
    exact coe_decompose_zero_add_coe_decompose_one 𝒬 (x.coeff J)
  · rw [show (0 : ZMod 2) - 1 = 1 by decide, show (1 : ZMod 2) - 1 = 0 by decide, add_comm]
    exact coe_decompose_zero_add_coe_decompose_one 𝒬 (x.coeff J)

variable (par 𝒬) in
/-- The decomposition of a power series into its parity components. -/
private def parityDecompose :
    SuperMvPowerSeries par (gradeInvolution 𝒬 : Q →ₐ[R] Q) →ₗ[R] ⨁ i, parityPiece par 𝒬 i :=
  ∑ i, lof R (ZMod 2) (fun i => parityPiece par 𝒬 i) i ∘ₗ
    (parityProj par 𝒬 i).codRestrict (parityPiece par 𝒬 i) (parityProj_mem i)

private theorem coeLinearMap_comp_parityDecompose :
    coeLinearMap (parityPiece par 𝒬) ∘ₗ parityDecompose par 𝒬 = .id := by
  ext x : 1
  simp only [parityDecompose, ZMod.sum_univ_two, LinearMap.add_apply, LinearMap.comp_apply, map_add,
    coeLinearMap_lof, LinearMap.codRestrict_apply, LinearMap.id_apply]
  exact parityProj_zero_add_parityProj_one x

private theorem parityDecompose_comp_coeLinearMap :
    parityDecompose par 𝒬 ∘ₗ coeLinearMap (parityPiece par 𝒬) = .id := by
  refine linearMap_ext R fun i => LinearMap.ext fun x => ?_
  simp only [parityDecompose, LinearMap.comp_apply, LinearMap.sum_apply, coeLinearMap_lof,
    LinearMap.id_apply]
  rw [Finset.sum_eq_single i]
  · congr 1
    ext1
    simp [parityProj_of_mem x.property]
  · intro j _ hj
    have : (parityProj par 𝒬 j).codRestrict (parityPiece par 𝒬 j) (parityProj_mem j) x = 0 := by
      ext1
      simp [parityProj_of_mem x.property, Ne.symm hj]
    rw [this, map_zero]
  · simp

variable (par 𝒬) in
/-- **The parity pieces form an internal direct sum**: every power series is uniquely the sum of an
even and an odd one, obtained by splitting each coefficient into its parity components. -/
theorem isInternal_parityPiece : IsInternal (parityPiece par 𝒬) :=
  (Decomposition.ofLinearMap _ (parityDecompose par 𝒬) coeLinearMap_comp_parityDecompose
    parityDecompose_comp_coeLinearMap).isInternal

instance [LinearOrder Γ] : GradedAlgebra (parityPiece par 𝒬) :=
  { (inferInstance : SetLike.GradedMonoid (parityPiece par 𝒬)),
    (isInternal_parityPiece par 𝒬).chooseDecomposition with }

/-- The parity components of a power series are its coefficientwise projections. -/
private theorem coe_decompose_parityPiece [LinearOrder Γ]
    (x : SuperMvPowerSeries par (gradeInvolution 𝒬 : Q →ₐ[R] Q)) (i : ZMod 2) :
    (decompose (parityPiece par 𝒬) x i : SuperMvPowerSeries par (gradeInvolution 𝒬 : Q →ₐ[R] Q)) =
      parityProj par 𝒬 i x := by
  conv_lhs => rw [← parityProj_zero_add_parityProj_one x]
  rw [decompose_add, DirectSum.add_apply, Submodule.coe_add]
  rcases i.eq_zero_or_eq_one with rfl | rfl
  · rw [decompose_of_mem_same _ (parityProj_mem 0 x),
      decompose_of_mem_ne _ (parityProj_mem 1 x) (by decide), add_zero]
  · rw [decompose_of_mem_ne _ (parityProj_mem 0 x) (by decide),
      decompose_of_mem_same _ (parityProj_mem 1 x), zero_add]

/-- The parity components of a power series are computed coefficientwise: the coefficient of the
parity-`i` component at `p^J` is the parity-`(i - |J|₁)` component of the coefficient at `p^J`. -/
@[simp]
theorem coeff_decompose_parityPiece [LinearOrder Γ]
    (x : SuperMvPowerSeries par (gradeInvolution 𝒬 : Q →ₐ[R] Q)) (i : ZMod 2) (J : Γ →₀ ℕ) :
    (decompose (parityPiece par 𝒬) x i :
        SuperMvPowerSeries par (gradeInvolution 𝒬 : Q →ₐ[R] Q)).coeff J =
      (decompose 𝒬 (x.coeff J) (i - oddDegree par J) : Q) := by
  rw [coe_decompose_parityPiece, coeff_parityProj]

/-! ### The parity twist is the grade involution -/

/-- On a power series of parity `i`, the parity twist acts by the sign `(-1) ^ i`. -/
theorem twist_apply_of_mem [LinearOrder Γ] {i : ZMod 2}
    {x : SuperMvPowerSeries par (gradeInvolution 𝒬 : Q →ₐ[R] Q)} (hx : x ∈ parityPiece par 𝒬 i) :
    twist par (gradeInvolution 𝒬 : Q →ₐ[R] Q) x = ((-1 : ℤˣ) ^ i) • x := by
  ext J
  rw [coeff_twist, coeff_smul, AlgEquiv.coe_toAlgHom, gradeInvolution_apply_of_mem (hx J),
    smul_smul, ← uzpow_natCast (R := ZMod 2), ← uzpow_add, add_sub_cancel]

/-- **The parity twist is the grade involution** of the parity grading. -/
theorem twist_eq_gradeInvolution [LinearOrder Γ] :
    twist par (gradeInvolution 𝒬 : Q →ₐ[R] Q) =
      (gradeInvolution (parityPiece par 𝒬) :
        SuperMvPowerSeries par (gradeInvolution 𝒬 : Q →ₐ[R] Q) →ₐ[R] _) := by
  refine AlgHom.ext fun x => ?_
  induction x using Decomposition.inductionOn (parityPiece par 𝒬) with
  | zero => simp
  | homogeneous x =>
    rw [twist_apply_of_mem x.property, AlgEquiv.coe_toAlgHom,
      gradeInvolution_apply_of_mem x.property]
  | add x y hx hy => rw [map_add, map_add, hx, hy]

/-! ### Partial derivatives -/

/-- The right derivative in `p_γ` shifts parity by `par γ`. -/
theorem pderiv_mem_parityPiece [LinearOrder Γ] (γ : Γ) {i : ZMod 2}
    {x : SuperMvPowerSeries par (gradeInvolution 𝒬 : Q →ₐ[R] Q)} (hx : x ∈ parityPiece par 𝒬 i) :
    pderiv par (gradeInvolution 𝒬 : Q →ₐ[R] Q) γ x ∈ parityPiece par 𝒬 (i + par γ) := by
  intro J
  have hmem := hx (J + Finsupp.single γ 1)
  have hdeg : i - oddDegree par (J + Finsupp.single γ 1) = i + par γ - oddDegree par J := by
    rcases (par γ).eq_zero_or_eq_one with hγ | hγ
    · simp [hγ]
    · simp only [map_add, oddDegree_single, hγ, ite_true, Nat.cast_add, Nat.cast_one]
      have key : ∀ i k : ZMod 2, i - (k + 1) = i + 1 - k := by decide
      exact key i _
  rw [hdeg] at hmem
  rw [coeff_pderiv, Units.smul_def, mul_smul_comm, ← Nat.cast_add_one, ← nsmul_eq_mul]
  exact Decomposition.zsmul_mem (nsmul_mem hmem _) _

/-- **The signed Leibniz rule in an odd variable**: for `y` of parity `j`,
`∂(x y) = x ∂y + (-1) ^ j • ∂x y`. -/
theorem pderiv_mul_of_odd_of_mem [LinearOrder Γ] {γ : Γ} (hγ : par γ = 1) {j : ZMod 2}
    (x : SuperMvPowerSeries par (gradeInvolution 𝒬 : Q →ₐ[R] Q))
    {y : SuperMvPowerSeries par (gradeInvolution 𝒬 : Q →ₐ[R] Q)} (hy : y ∈ parityPiece par 𝒬 j) :
    pderiv par (gradeInvolution 𝒬 : Q →ₐ[R] Q) γ (x * y) =
      x * pderiv par (gradeInvolution 𝒬 : Q →ₐ[R] Q) γ y +
        ((-1 : ℤˣ) ^ j) • (pderiv par (gradeInvolution 𝒬 : Q →ₐ[R] Q) γ x * y) := by
  rw [pderiv_mul_of_odd hγ, twist_apply_of_mem hy, mul_smul_comm]

/-- **The signed Leibniz rule**: for `y` of parity `j`,
`∂(x y) = x ∂y + (-1) ^ (par γ * j) • ∂x y`. -/
theorem pderiv_mul_of_mem [LinearOrder Γ] (γ : Γ) {j : ZMod 2}
    (x : SuperMvPowerSeries par (gradeInvolution 𝒬 : Q →ₐ[R] Q))
    {y : SuperMvPowerSeries par (gradeInvolution 𝒬 : Q →ₐ[R] Q)} (hy : y ∈ parityPiece par 𝒬 j) :
    pderiv par (gradeInvolution 𝒬 : Q →ₐ[R] Q) γ (x * y) =
      x * pderiv par (gradeInvolution 𝒬 : Q →ₐ[R] Q) γ y +
        ((-1 : ℤˣ) ^ (par γ * j)) • (pderiv par (gradeInvolution 𝒬 : Q →ₐ[R] Q) γ x * y) := by
  rcases (par γ).eq_zero_or_eq_one with hγ | hγ
  · rw [pderiv_mul_of_even hγ, hγ, zero_mul, uzpow_zero, one_smul]
  · rw [pderiv_mul_of_odd_of_mem hγ x hy, hγ, one_mul]

/-! ### Supercommutativity -/

/-- The summands of `x * y` and of `y * x` at the same pair of monomials `K` and `L` differ by the
Koszul sign of the parities of `x` and `y`. -/
private theorem uzpow_smul_mul_pow_gradeInvolution [LinearOrder Γ]
    (h𝒬 : ∀ {i j : ZMod 2} {a b : Q}, a ∈ 𝒬 i → b ∈ 𝒬 j → a * b = ((-1 : ℤˣ) ^ (i * j)) • (b * a))
    {i j : ZMod 2} {K L : Γ →₀ ℕ} (hKL : OddSquarefree par (K + L)) {a b : Q}
    (ha : a ∈ 𝒬 (i - oddDegree par K)) (hb : b ∈ 𝒬 (j - oddDegree par L)) :
    ((-1 : ℤˣ) ^ koszulExponent par K L) •
        (a * ((gradeInvolution 𝒬 : Q →ₐ[R] Q) ^ oddDegree par K) b) =
      ((-1 : ℤˣ) ^ (i * j)) • (((-1 : ℤˣ) ^ koszulExponent par L K) •
        (b * ((gradeInvolution 𝒬 : Q →ₐ[R] Q) ^ oddDegree par L) a)) := by
  rw [gradeInvolution_pow_apply_of_mem hb, gradeInvolution_pow_apply_of_mem ha, mul_smul_comm,
    mul_smul_comm, h𝒬 ha hb, smul_smul, smul_smul, smul_smul, smul_smul]
  congr 1
  have hε := congrArg (fun n : ℕ => (n : ZMod 2)) (koszulExponent_add_koszulExponent_swap hKL)
  simp only [Nat.cast_add, Nat.cast_mul] at hε
  simp only [← uzpow_natCast (R := ZMod 2), ← uzpow_add]
  congr 1
  -- An identity in `ZMod 2` between the exponents, using `hε` for the Koszul exponents.
  have key : ∀ e₁ e₂ k l i j : ZMod 2, e₁ + e₂ = k * l →
      e₁ + (j - l) * k + (i - k) * (j - l) = i * j + e₂ + (i - k) * l := by
    decide
  exact key _ _ _ _ i j hε

/-- **The power series ring over a supercommutative coefficient algebra is supercommutative**: if
the coefficients satisfy `a * b = (-1) ^ (i * j) • (b * a)` for `a` of parity `i` and `b` of parity
`j`, then so do the power series. -/
theorem mul_eq_uzpow_smul_mul [LinearOrder Γ]
    (h𝒬 : ∀ {i j : ZMod 2} {a b : Q}, a ∈ 𝒬 i → b ∈ 𝒬 j → a * b = ((-1 : ℤˣ) ^ (i * j)) • (b * a))
    {i j : ZMod 2} {x y : SuperMvPowerSeries par (gradeInvolution 𝒬 : Q →ₐ[R] Q)}
    (hx : x ∈ parityPiece par 𝒬 i) (hy : y ∈ parityPiece par 𝒬 j) :
    x * y = ((-1 : ℤˣ) ^ (i * j)) • (y * x) := by
  refine ext_of_oddSquarefree fun J hJ => ?_
  rw [coeff_smul, coeff_mul _ _ hJ, coeff_mul _ _ hJ, smul_sum]
  -- Match the summand at `(K, L)` of `x * y` with the summand at `(L, K)` of `y * x`.
  refine sum_equiv (Equiv.prodComm _ _) (fun p => by simp [add_comm]) fun p hp => ?_
  rw [mem_antidiagonal] at hp
  exact uzpow_smul_mul_pow_gradeInvolution h𝒬 (hp ▸ hJ) (hx p.1) (hy p.2)

end SuperMvPowerSeries

end TauCeti
