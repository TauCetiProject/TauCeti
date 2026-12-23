/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.Lie.GeneralLinear.TwoRho
public import TauCeti.LinearAlgebra.Matrix.GeneralLinearGroup.UpperTriangular.Basic
public import TauCeti.LinearAlgebra.Matrix.IndefiniteUnitaryGroup.KDominant
public import TauCeti.LinearAlgebra.Matrix.PrincipalMinorProd
import TauCeti.LinearAlgebra.Matrix.Block
import TauCeti.LinearAlgebra.Matrix.Triangular

/-!
# Densities on flags

Let `o : n → ℤ` be an injective order and `B = TauCeti.blockTriangularGroup ℂ o` the group of
invertible matrices upper triangular for `o`. A function `F` on matrices is a *density on flags*
(`TauCeti.DiscreteSeries.IsFlagDensity o F`) if `F (y b) = |∏ i, b i i ^ (2ρ) i| ^ 2 • F y` for
`y` invertible and `b ∈ B`, where `2ρ = twoRhoOn o ⊤`. These are the functions on `GL_n(ℂ)`
integrated over unitary groups through the unitary factor of `G B`
(`TauCeti.DiscreteSeries.openFlagOrbit`), whose Jacobian is
`TauCeti.DiscreteSeries.abs_det_comp_flagTangentMap_comp`.

## Main definitions and results

* `TauCeti.DiscreteSeries.IsFlagDensity`: the transformation rule under `B`, with
  `isFlagDensity_def` and `isFlagDensity_zero_iff`.
* Closure under sums, scalar multiples, left translation (`IsFlagDensity.comp_mul_left`) and
  real linear maps (`IsFlagDensity.linearMap_comp`).
* `TauCeti.DiscreteSeries.isFlagDensity_principalMinorProd_div`: for an injective order `o`, a
  weight `w` antitone along `o` and `w' = w - 2ρ`, the quotients
  `y ↦ m_w(yᴴ M y) / m_w'(yᴴ A y)` of products of principal minors are densities on flags. This
  follows from the equivariance of `y ↦ m_w(yᴴ M y)` under `B` for `w` antitone along `o`,
  `TauCeti.DiscreteSeries.principalMinorProd_conjTranspose_mul_mul_of_mem_blockTriangularGroup`.

## Attribution

Adapted from `New.IsFlagDensity` in `src/Lib/DiscreteSeries/FlenstedJensen/FlagDensities.lean` of
[lsernau/grh-lean][grh] at `72fead1` (Apache 2.0, Copyright 2026 Anthropic, PBC).

The equivariance of products of principal minors and their quotients are adapted from
`New.weightMinors_conjTranspose_mul_mul_borel` and `New.diagChar_div_diagChar_eq_twoRho` in
`src/Lib/DiscreteSeries/Character/OpenOrbitIntegral.lean` of
https://github.com/leanprover-community/riemann-hypothesis at commit `bc0e48a9c6` (Apache 2.0,
Copyright 2026 Anthropic, PBC). Here the weights and matrices are general.

[grh]: https://github.com/lsernau/grh-lean/blob/72fead102f663d5c7a407964a13dc0cf9d977207/grh/src/Lib/DiscreteSeries/FlenstedJensen/FlagDensities.lean
-/

public section

open Matrix

namespace TauCeti.DiscreteSeries

variable {n : Type*} [Fintype n] [DecidableEq n] {o : n → ℤ} {E : Type*}

variable (o) in
/-- A function `F` on matrices is a **density on the flags** of the injective order `o` if
`F (y b) = |∏ i, b i i ^ (2ρ) i| ^ 2 • F y` for `y` invertible and `b` invertible and upper
triangular for `o`, where `2ρ = twoRhoOn o ⊤`. The matrices `b` are upper triangular in the order
of increasing `o`, so this `2ρ` is minus the sum of the roots of the triangular group. -/
def IsFlagDensity [SMul ℝ E] (F : Matrix n n ℂ → E) : Prop :=
  o.Injective ∧ ∀ (y : GL n ℂ), ∀ b ∈ blockTriangularGroup ℂ o,
    F ((y * b : GL n ℂ) : Matrix n n ℂ) =
      ‖diagChar (twoRhoOn o fun _ _ ↦ True) (b : Matrix n n ℂ)‖ ^ 2 • F y

theorem isFlagDensity_def [SMul ℝ E] {F : Matrix n n ℂ → E} :
    IsFlagDensity o F ↔ o.Injective ∧ ∀ (y : GL n ℂ), ∀ b ∈ blockTriangularGroup ℂ o,
      F ((y * b : GL n ℂ) : Matrix n n ℂ) =
        ‖diagChar (twoRhoOn o fun _ _ ↦ True) (b : Matrix n n ℂ)‖ ^ 2 • F y :=
  Iff.rfl

/-- The order of a density on flags is injective. -/
theorem IsFlagDensity.order_injective [SMul ℝ E] {F : Matrix n n ℂ → E}
    (hF : IsFlagDensity o F) : o.Injective :=
  hF.1

/-- The transformation rule of a density on flags. -/
theorem IsFlagDensity.apply_mul [SMul ℝ E] {F : Matrix n n ℂ → E} (hF : IsFlagDensity o F)
    (y : GL n ℂ) {b : GL n ℂ} (hb : b ∈ blockTriangularGroup ℂ o) :
    F ((y * b : GL n ℂ) : Matrix n n ℂ) =
      ‖diagChar (twoRhoOn o fun _ _ ↦ True) (b : Matrix n n ℂ)‖ ^ 2 • F y :=
  hF.2 y b hb

/-- For an injective order, the zero function is a density on flags. -/
theorem isFlagDensity_zero [Zero E] [SMulZeroClass ℝ E] (ho : o.Injective) :
    IsFlagDensity o (0 : Matrix n n ℂ → E) :=
  ⟨ho, fun _ _ _ ↦ by simp⟩

/-- The zero function is a density on the flags of `o` exactly when `o` is injective. -/
@[simp]
theorem isFlagDensity_zero_iff [Zero E] [SMulZeroClass ℝ E] :
    IsFlagDensity o (0 : Matrix n n ℂ → E) ↔ o.Injective :=
  ⟨IsFlagDensity.order_injective, isFlagDensity_zero⟩

/-- A sum of densities on flags is a density on flags. -/
theorem IsFlagDensity.add [AddZeroClass E] [DistribSMul ℝ E] {F F' : Matrix n n ℂ → E}
    (hF : IsFlagDensity o F) (hF' : IsFlagDensity o F') : IsFlagDensity o (F + F') :=
  ⟨hF.1, fun y b hb ↦ by rw [Pi.add_apply, Pi.add_apply, hF.2 y b hb, hF'.2 y b hb, smul_add]⟩

/-- A scalar multiple of a density on flags is a density on flags. -/
theorem IsFlagDensity.const_smul {R : Type*} [SMul ℝ E] [SMul R E] [SMulCommClass R ℝ E]
    {F : Matrix n n ℂ → E} (hF : IsFlagDensity o F) (a : R) : IsFlagDensity o (a • F) :=
  ⟨hF.1, fun y b hb ↦ by rw [Pi.smul_apply, Pi.smul_apply, hF.2 y b hb, smul_comm]⟩

/-- A real linear map applied to a density on flags is a density on flags. -/
theorem IsFlagDensity.linearMap_comp {E' : Type*} [AddCommMonoid E] [Module ℝ E]
    [AddCommMonoid E'] [Module ℝ E'] {F : Matrix n n ℂ → E} (hF : IsFlagDensity o F)
    (f : E →ₗ[ℝ] E') : IsFlagDensity o (f ∘ F) :=
  ⟨hF.1, fun y b hb ↦ by rw [Function.comp_apply, Function.comp_apply, hF.2 y b hb, map_smul]⟩

/-- A left translate `y ↦ F (x y)` of a density on flags is a density on flags. -/
theorem IsFlagDensity.comp_mul_left [SMul ℝ E] {F : Matrix n n ℂ → E} (hF : IsFlagDensity o F)
    (x : GL n ℂ) : IsFlagDensity o fun y ↦ F ((x : Matrix n n ℂ) * y) :=
  ⟨hF.1, fun y b hb ↦ by simpa [Matrix.mul_assoc] using hF.2 (x * y) b hb⟩

/-- For `b` upper triangular for the injective order `o` and a weight `w` antitone along `o`,
`m_w((y b)ᴴ M (y b)) = |∏ i, b i i ^ w i| ^ 2 * m_w(yᴴ M y)`. -/
theorem principalMinorProd_conjTranspose_mul_mul_of_mem_blockTriangularGroup {w : n → ℤ}
    (ho : o.Injective) (hw : IsKDominant (1 : n → ℤˣ) o w) (M y : Matrix n n ℂ) {b : GL n ℂ}
    (hb : b ∈ blockTriangularGroup ℂ o) :
    ((y * (b : Matrix n n ℂ))ᴴ * M * (y * (b : Matrix n n ℂ))).principalMinorProd w =
      (‖diagChar w (b : Matrix n n ℂ)‖ ^ 2 : ℝ) * (yᴴ * M * y).principalMinorProd w := by
  have hd := apply_self_ne_zero_of_mem_blockTriangularGroup ℂ hb ho
  have hbt : (b : Matrix n n ℂ).BlockTriangular o := mem_blockTriangularGroup_iff.1 hb
  have hstar : diagChar w (b : Matrix n n ℂ)ᴴ = star (diagChar w (b : Matrix n n ℂ)) := by
    simp [diagChar_def]
  have h : (y * (b : Matrix n n ℂ))ᴴ * M * (y * (b : Matrix n n ℂ)) =
      (b : Matrix n n ℂ)ᴴ * (yᴴ * M * y * (b : Matrix n n ℂ)) := by
    simp only [conjTranspose_mul, Matrix.mul_assoc]
  rw [h, hw.principalMinorProd_mul_left ho (by simp) hbt.conjTranspose (by simpa using hd),
    hw.principalMinorProd_mul_right ho (by simp) hbt hd, hstar, Complex.star_def,
    Complex.ofReal_pow, ← Complex.conj_mul']
  ring

/-- **Quotients of principal minors as densities on flags.** Let `o` be injective, `w` a
weight antitone along `o` and `w' = w - 2ρ` with `2ρ = twoRhoOn o ⊤`; then `w'` is antitone along
`o` too. For all matrices `M` and `A`, `y ↦ m_w(yᴴ M y) / m_w'(yᴴ A y)` is a density on the flags
of `o`. -/
theorem isFlagDensity_principalMinorProd_div {w w' : n → ℤ} (ho : o.Injective)
    (hw : IsKDominant (1 : n → ℤˣ) o w)
    (hρ : w = w' + twoRhoOn o fun _ _ ↦ True) (M A : Matrix n n ℂ) :
    IsFlagDensity o fun y ↦
      (yᴴ * M * y).principalMinorProd w / (yᴴ * A * y).principalMinorProd w' := by
  -- `w' = w - 2ρ` is antitone along `o`, as `w` is and `2ρ` is monotone along `o`.
  have hw' : IsKDominant (1 : n → ℤˣ) o w' := isKDominant_iff.2 fun i j hij hlt ↦ by
    have h := twoRhoOn_sub_twoRhoOn o (fun _ _ ↦ True) (fun _ ↦ Iff.rfl) hlt.le
    have hle := isKDominant_iff.1 hw i j hij hlt
    simp only [hρ, Pi.add_apply] at hle
    omega
  refine isFlagDensity_def.2 ⟨ho, fun y b hb ↦ ?_⟩
  have hd := apply_self_ne_zero_of_mem_blockTriangularGroup ℂ hb ho
  have h0 : (‖diagChar w' (b : Matrix n n ℂ)‖ : ℂ) ≠ 0 := by
    simpa [diagChar_def, Finset.prod_eq_zero_iff] using fun i ↦ zpow_ne_zero _ (hd i)
  have hadd : ‖diagChar w (b : Matrix n n ℂ)‖ = ‖diagChar w' (b : Matrix n n ℂ)‖ *
      ‖diagChar (twoRhoOn o fun _ _ ↦ True) (b : Matrix n n ℂ)‖ := by
    rw [hρ, diagChar_add hd, norm_mul]
  rw [Units.val_mul,
    principalMinorProd_conjTranspose_mul_mul_of_mem_blockTriangularGroup ho hw M _ hb,
    principalMinorProd_conjTranspose_mul_mul_of_mem_blockTriangularGroup ho hw' A _ hb,
    hadd, Complex.real_smul]
  push_cast
  field_simp

/- A nonzero density on flags: on two indices with the increasing order,
`y ↦ ‖det y‖ ^ 2 / ‖y e₀‖ ^ 4`, with the sup norm on `Fin 2 → ℂ`, transforms with `2ρ = (-1, 1)`
and takes the value `1` at `y = 1`. -/
example : IsFlagDensity (fun i : Fin 2 ↦ (i : ℤ)) fun y : Matrix (Fin 2) (Fin 2) ℂ ↦
    ‖y.det‖ ^ 2 / ‖y *ᵥ Pi.single 0 1‖ ^ 4 := by
  have ho : Function.Injective fun i : Fin 2 ↦ (i : ℤ) := fun i j h ↦ Fin.ext (by simpa using h)
  refine ⟨ho, fun y b hb ↦ ?_⟩
  have h10 : (b : Matrix (Fin 2) (Fin 2) ℂ) 1 0 = 0 :=
    mem_blockTriangularGroup_iff.1 hb (by decide)
  have hdet : (b : Matrix (Fin 2) (Fin 2) ℂ).det =
      (b : Matrix (Fin 2) (Fin 2) ℂ) 0 0 * (b : Matrix (Fin 2) (Fin 2) ℂ) 1 1 := by
    simpa only [Fin.prod_univ_two] using (mem_blockTriangularGroup_iff.mp hb).det_eq_prod_diag ho
  have h00 := apply_self_ne_zero_of_mem_blockTriangularGroup ℂ hb ho 0
  -- `b e₀ = b₀₀ e₀`, as `b` is upper triangular.
  have hv : (b : Matrix (Fin 2) (Fin 2) ℂ) *ᵥ Pi.single 0 1 =
      (b : Matrix (Fin 2) (Fin 2) ℂ) 0 0 • Pi.single 0 1 := by
    ext i
    fin_cases i <;> simp [mulVec_single, h10]
  have hρ0 : twoRhoOn (fun i : Fin 2 ↦ (i : ℤ)) (fun _ _ ↦ True) 0 = -1 := by
    rw [twoRhoOn_def]
    decide
  have hρ1 : twoRhoOn (fun i : Fin 2 ↦ (i : ℤ)) (fun _ _ ↦ True) 1 = 1 := by
    rw [twoRhoOn_def]
    decide
  simp only [Units.val_mul, det_mul, ← mulVec_mulVec, hv, mulVec_smul, norm_smul, hdet,
    diagChar_def, Fin.prod_univ_two, hρ0, hρ1, _root_.zpow_neg, zpow_one, norm_mul, smul_eq_mul]
  rw [norm_inv]
  have h00' : ‖(b : Matrix (Fin 2) (Fin 2) ℂ) 0 0‖ ≠ 0 := norm_ne_zero_iff.2 h00
  field_simp

end TauCeti.DiscreteSeries
