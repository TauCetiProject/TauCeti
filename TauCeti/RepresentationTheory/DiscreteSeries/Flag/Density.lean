/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.Lie.GeneralLinear.TwoRho
public import TauCeti.LinearAlgebra.Matrix.GeneralLinearGroup.UpperTriangular.Basic
public import TauCeti.LinearAlgebra.Matrix.PrincipalMinorProd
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

## Attribution

Adapted from `New.IsFlagDensity` in `src/Lib/DiscreteSeries/FlenstedJensen/FlagDensities.lean` of
[lsernau/grh-lean][grh] at `72fead1` (Apache 2.0, Copyright 2026 Anthropic, PBC).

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
