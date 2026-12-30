/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RepresentationTheory.DiscreteSeries.LowerLiePart
public import TauCeti.Analysis.Matrix.Exponential.Unitary.GroupOf
public import TauCeti.Analysis.HeisenbergModel.Fock.Basic
import Mathlib.Analysis.Calculus.FDeriv.Mul
import TauCeti.LinearAlgebra.Matrix.GeneralLinearGroup.QR
import TauCeti.LinearAlgebra.Matrix.GeneralLinearGroup.UpperTriangular.Unitary.GroupOf

/-!
# The open orbit of `U(diag ε)` on flags

Let `ε : n → ℤˣ` be a sign vector, `G = U(diag ε)` (`TauCeti.Fock.unitaryGroup ε`) and, for an
injective order `o : n → ℤ`, let `B = TauCeti.blockTriangularGroup ℂ o` be the group of invertible
matrices upper triangular for `o`. The set `G B` of products `g * b`
(`TauCeti.DiscreteSeries.openFlagOrbit ε o`) is the preimage in `GL_n(ℂ)` of an open orbit of `G`
on the flags `GL_n(ℂ) / B`. This file proves:

* `G B` is invariant under `G` on the left and `B` on the right, and each of its points is
  `g * b` with `b` having positive diagonal entries, a factorisation that is unique by
  `TauCeti.unitaryFactor_eq_of_mul_eq_mul_of_posDiag`;
* `G B` is open, and the unitary factor `y ↦ g` of this factorisation is differentiable on it,
  with derivative `Z ↦ g * L (g⁻¹ * Z * b⁻¹)` for `L = lowerLiePart ε 1 o 2⁻¹`;
* for `ε = 1` the set `G B = U(n) B` contains every invertible matrix (Gram–Schmidt).

## Main definitions and results

* `TauCeti.DiscreteSeries.openFlagOrbit ε o`: the set `G B` of matrices, with
  `TauCeti.DiscreteSeries.mem_openFlagOrbit_iff` and
  `TauCeti.DiscreteSeries.coe_mul_mem_openFlagOrbit` and
  `TauCeti.DiscreteSeries.coe_mem_openFlagOrbit`.
* `TauCeti.DiscreteSeries.forall_mem_openFlagOrbit_iff`: a family lies in the orbit exactly
  when it admits a componentwise factorization.
* `TauCeti.DiscreteSeries.mul_mem_openFlagOrbit_cancel_left`,
  `TauCeti.DiscreteSeries.mul_mem_openFlagOrbit_cancel_right`: `G B` is invariant under left
  multiplication by `G` and right multiplication by `B`.
* `TauCeti.DiscreteSeries.exists_eq_mul_of_mem_openFlagOrbit`: each point of `G B` is `g * b`
  with `b` of positive diagonal; the factor `g` is unique by
  `TauCeti.unitaryFactor_eq_of_mul_eq_mul_of_posDiag`.
* `TauCeti.DiscreteSeries.exists_eventually_eq_exp_lowerLiePart_mul`: a chart for the
  factorisation at `1`.
* `TauCeti.DiscreteSeries.isOpen_openFlagOrbit`: `G B` is open.
* `TauCeti.DiscreteSeries.hasFDerivAt_unitaryFactor`: the derivative of the unitary factor.
* `TauCeti.DiscreteSeries.star_mul_mul_fderiv_unitaryFactor_comp`: for `c` with values in
  `U(diag ε')` and a matrix `x`, the logarithmic derivative `(Φ p)ᴴ J d(z ↦ Φ (x c z))_y` at
  `p = x c y`, in terms of that of `c`.
* `TauCeti.DiscreteSeries.coe_mem_openFlagOrbit_one`: every invertible matrix lies in `U(n) B`.

## Provenance

Ported from leanprover-community/riemann-hypothesis at `bc0e48a9c6`
(https://github.com/leanprover-community/riemann-hypothesis, Apache 2.0, descended from
lsernau/grh-lean), file `src/Lib/DiscreteSeries/FlenstedJensen/FlagDensities.lean`:
`New.openOrbit` (here `openFlagOrbit`), `New.exists_mul_isBorelMatrix_of_mem_openOrbit`,
`New.exists_chart_exp_lowerLiePart_mul_borel`, `New.openOrbit_mem_nhds`, `New.isOpen_openOrbit`,
`New.hasFDerivAt_unitary_factor_of_mem_openOrbit` and `New.mem_openOrbit_one`; the uniqueness
`New.IsBorelMatrix.unitary_eq_of_mul_eq` is ported in
`TauCeti/LinearAlgebra/Matrix/GeneralLinearGroup/UpperTriangular/Unitary/GroupOf.lean`. There the
factors are matrices satisfying `New.IsBorelMatrix`; here they are elements of
`TauCeti.Fock.unitaryGroup ε` and `TauCeti.blockTriangularGroup ℂ o`, the chart comes from
`TauCeti.DiscreteSeries.exists_eventually_eq_mul_blockTriangularGroup`, and the unitary factor
of the chart is `TauCeti.expU` of a value of `lowerLiePart`.

The logarithmic derivative `star_mul_mul_fderiv_unitaryFactor_comp` is adapted from the proof of
`New.abs_det_logDerivU_unitary_factor` in the same file of [lsernau/grh-lean][grh] at `72fead1`
(Apache 2.0, Copyright 2026 Anthropic, PBC).

[grh]: https://github.com/lsernau/grh-lean/blob/72fead102f663d5c7a407964a13dc0cf9d977207/grh/src/Lib/DiscreteSeries/FlenstedJensen/FlagDensities.lean
-/

public section

open Matrix Filter Topology
open scoped ComplexOrder Matrix.Norms.L2Operator

namespace TauCeti.DiscreteSeries

variable {n : Type*} [Fintype n] [DecidableEq n] {ε : n → ℤˣ} {o : n → ℤ}

/-- The set `G B` of the products `g * b` of an element `g` of `G = U(diag ε)` and an invertible
matrix `b` upper triangular for the order `o`, as a set of matrices. -/
def openFlagOrbit (ε : n → ℤˣ) (o : n → ℤ) : Set (Matrix n n ℂ) :=
  {y | ∃ g ∈ Fock.unitaryGroup ε, ∃ b ∈ blockTriangularGroup ℂ o,
    y = ((g * b : GL n ℂ) : Matrix n n ℂ)}

/-- A matrix lies in `G B` if and only if it is `g * b` with `g` in `U(diag ε)` and `b` invertible
and upper triangular for `o`. -/
@[simp]
theorem mem_openFlagOrbit_iff {y : Matrix n n ℂ} :
    y ∈ openFlagOrbit ε o ↔ ∃ g ∈ Fock.unitaryGroup ε, ∃ b ∈ blockTriangularGroup ℂ o,
      y = ((g * b : GL n ℂ) : Matrix n n ℂ) :=
  Iff.rfl

/-- The product of an element of `U(diag ε)` and an invertible matrix upper triangular for `o`
lies in `G B`. -/
theorem coe_mul_mem_openFlagOrbit {g b : GL n ℂ} (hg : g ∈ Fock.unitaryGroup ε)
    (hb : b ∈ blockTriangularGroup ℂ o) : ((g * b : GL n ℂ) : Matrix n n ℂ) ∈ openFlagOrbit ε o :=
  ⟨g, hg, b, hb, rfl⟩

/-- Every element of the unitary group lies in its open flag orbit. -/
theorem coe_mem_openFlagOrbit {g : GL n ℂ} (hg : g ∈ Fock.unitaryGroup ε) :
    (g : Matrix n n ℂ) ∈ openFlagOrbit ε o := by
  simpa using coe_mul_mem_openFlagOrbit (b := 1) hg (one_mem (blockTriangularGroup ℂ o))

/-- A family of matrices lies in the open flag orbit exactly when each matrix factors as a
unitary matrix times an invertible block upper triangular matrix for the ranking `o`. -/
theorem forall_mem_openFlagOrbit_iff {Φ : Type*} {z : Φ → Matrix n n ℂ} :
    (∀ τ, z τ ∈ openFlagOrbit ε o) ↔
      ∃ (g : Φ → Fock.unitaryGroup ε) (b : Φ → blockTriangularGroup ℂ o),
        z = fun τ ↦ ((g τ : GL n ℂ) : Matrix n n ℂ) *
          ((b τ : GL n ℂ) : Matrix n n ℂ) := by
  constructor
  · intro hz
    choose g hg b hb heq using fun τ ↦ mem_openFlagOrbit_iff.mp (hz τ)
    refine ⟨fun τ ↦ ⟨g τ, hg τ⟩, fun τ ↦ ⟨b τ, hb τ⟩, funext fun τ ↦ ?_⟩
    simpa only [Units.val_mul] using heq τ
  · rintro ⟨g, b, rfl⟩ τ
    simpa only [Units.val_mul] using coe_mul_mem_openFlagOrbit (g τ).property (b τ).property

/-- Left multiplication by an element of `U(diag ε)` preserves `G B` and its complement. -/
theorem mul_mem_openFlagOrbit_cancel_left {g : GL n ℂ} (hg : g ∈ Fock.unitaryGroup ε)
    {y : Matrix n n ℂ} : (g : Matrix n n ℂ) * y ∈ openFlagOrbit ε o ↔ y ∈ openFlagOrbit ε o := by
  refine ⟨fun ⟨g', hg', b, hb, h⟩ ↦ ⟨g⁻¹ * g', mul_mem (inv_mem hg) hg', b, hb, ?_⟩,
    fun ⟨g', hg', b, hb, h⟩ ↦ ⟨g * g', mul_mem hg hg', b, hb, by simp [h, mul_assoc]⟩⟩
  calc y = (↑g⁻¹ : Matrix n n ℂ) * ((g : Matrix n n ℂ) * y) := by simp [← Matrix.mul_assoc]
    _ = _ := by simp [h, mul_assoc]

/-- Right multiplication by an invertible matrix upper triangular for `o` preserves `G B` and its
complement. -/
theorem mul_mem_openFlagOrbit_cancel_right {b : GL n ℂ} (hb : b ∈ blockTriangularGroup ℂ o)
    {y : Matrix n n ℂ} : y * (b : Matrix n n ℂ) ∈ openFlagOrbit ε o ↔ y ∈ openFlagOrbit ε o := by
  refine ⟨fun ⟨g, hg, c, hc, h⟩ ↦ ⟨g, hg, c * b⁻¹, mul_mem hc (inv_mem hb), ?_⟩,
    fun ⟨g, hg, c, hc, h⟩ ↦ ⟨g, hg, c * b, mul_mem hc hb, by simp [h, mul_assoc]⟩⟩
  calc y = y * (b : Matrix n n ℂ) * (↑b⁻¹ : Matrix n n ℂ) := by simp [Matrix.mul_assoc]
    _ = _ := by simp [h, mul_assoc]

/-- Let `o` be injective. Every point of `G B` is a product `g * b` with `g` in `U(diag ε)` and `b`
upper triangular for `o` with positive diagonal entries. -/
theorem exists_eq_mul_of_mem_openFlagOrbit (ho : o.Injective) {y : Matrix n n ℂ}
    (hy : y ∈ openFlagOrbit ε o) :
    ∃ g ∈ Fock.unitaryGroup ε, ∃ b ∈ blockTriangularGroup ℂ o,
      (∀ i, 0 < (b : Matrix n n ℂ) i i) ∧ y = ((g * b : GL n ℂ) : Matrix n n ℂ) := by
  obtain ⟨g, hg, b, hb, rfl⟩ := mem_openFlagOrbit_iff.1 hy
  have hb0 := apply_self_ne_zero_of_mem_blockTriangularGroup ℂ hb ho
  -- Move the phases of the diagonal entries of `b` into `g`.
  let t : n → Circle := fun i ↦
    ⟨‖(b : Matrix n n ℂ) i i‖ / (b : Matrix n n ℂ) i i, by simp [Submonoid.unitSphere, hb0]⟩
  let v : GL n ℂ := Fock.diagTorus ε t
  have hv : (v : Matrix n n ℂ) = diagonal fun i ↦ (t i : ℂ) := Fock.val_diagTorus ε t
  have hv_G : v ∈ Fock.unitaryGroup ε := (Fock.diagTorus ε t).property
  have hv_B : v ∈ blockTriangularGroup ℂ o := by
    rw [mem_blockTriangularGroup_iff, hv]
    exact blockTriangular_diagonal _
  refine ⟨g * v⁻¹, mul_mem hg (inv_mem hv_G), v * b, mul_mem hv_B hb, fun i ↦ ?_, by
    simp [mul_assoc]⟩
  have hdiag := congrFun ((mem_blockTriangularGroup_iff.1 hv_B).diag_mul ho
    (mem_blockTriangularGroup_iff.1 hb)) i
  simp only [Pi.mul_apply, diag_apply] at hdiag
  rw [Units.val_mul, hdiag, hv, diagonal_apply_eq]
  simp [t, hb0]

/-- **A chart for the factorisation `x = g * b` at `1`.** There is a map `ψ` with `ψ 1 = 0` and
derivative the identity at `1` such that every matrix `x` near `1` is `exp (L (ψ x)) * b`, where
`L = lowerLiePart ε 1 o 2⁻¹` takes values in the Lie algebra of `U(diag ε)` and `b` is upper
triangular for `o` with positive diagonal entries. -/
theorem exists_eventually_eq_exp_lowerLiePart_mul (ε : n → ℤˣ) (o : n → ℤ) :
    ∃ ψ : Matrix n n ℂ → Matrix n n ℂ,
      HasFDerivAt ψ (ContinuousLinearMap.id ℝ (Matrix n n ℂ)) 1 ∧ ψ 1 = 0 ∧
      ∀ᶠ x in 𝓝 1, ∃ b ∈ blockTriangularGroup ℂ o, (∀ i, 0 < (b : Matrix n n ℂ) i i) ∧
        x = NormedSpace.exp (lowerLiePart ε 1 o 2⁻¹ (ψ x)) * b := by
  -- The scoped operator norm induces the native topology and module structure of the matrices,
  -- so the derivative of `exp` is accepted for the latter up to definitional unfolding.
  obtain ⟨ψ, ⟨ψ_deriv, ψ_one⟩, chart⟩ := exists_eventually_eq_mul_blockTriangularGroup 1 o
    (lowerLiePart ε 1 o 2⁻¹) (hasStrictFDerivAt_exp_zero (𝕂 := ℝ) (𝔸 := Matrix n n ℂ))
    NormedSpace.exp_zero (fun Z ↦ by simp [Fock.blockDiagonalSubalgebra_one])
    (lowerMask_lowerLiePart ε 1 o 2⁻¹)
  -- Near `1`, the diagonal entries `1 + re (ψ x i i)` of the triangular factor are positive.
  have h_pos : ∀ᶠ x in 𝓝 (1 : Matrix n n ℂ), ∀ i, 0 < 1 + (ψ x i i).re := by
    have h_open : IsOpen {X : Matrix n n ℂ | ∀ i, 0 < 1 + (X i i).re} := by
      simp only [Set.ofPred_forall]
      exact isOpen_iInter_of_finite fun i ↦ isOpen_lt continuous_const (by fun_prop)
    exact ψ_deriv.continuousAt.eventually_mem (h_open.mem_nhds (by simp [ψ_one]))
  refine ⟨ψ, ψ_deriv.hasFDerivAt, ψ_one, (chart.and h_pos).mono fun x ⟨hx, x_pos⟩ ↦ ?_⟩
  obtain ⟨b, hb_eq, hb, -, -, x_eq⟩ := hx (by simp [Fock.blockDiagonalSubalgebra_one])
  refine ⟨b, hb, fun i ↦ ?_, x_eq⟩
  have h_diag : (b : Matrix n n ℂ) i i = ((1 + (ψ x i i).re : ℝ) : ℂ) := by
    rw [hb_eq, Matrix.add_apply, sub_apply, one_apply_eq_self,
      sub_lowerLiePart_apply_self]
    simp
  rw [h_diag]
  exact_mod_cast x_pos i

/-- **The chart at `1` carried to `g * c`.** Let `ψ` be a chart for the factorisation at `1` as
in `exists_eventually_eq_exp_lowerLiePart_mul`. Then every matrix `x` near `g * c` is
`(g * u) * (b * c)`, where `u = expU (L (ψ (g⁻¹ * x * c⁻¹)))` lies in `U(diag ε)` for
`L = lowerLiePart ε 1 o 2⁻¹`, and `b` is upper triangular for `o` with positive diagonal
entries. -/
private theorem eventually_exists_eq_mul_expU_lowerLiePart_mul {ψ : Matrix n n ℂ → Matrix n n ℂ}
    (chart : ∀ᶠ x in 𝓝 1, ∃ b ∈ blockTriangularGroup ℂ o, (∀ i, 0 < (b : Matrix n n ℂ) i i) ∧
      x = NormedSpace.exp (lowerLiePart ε 1 o 2⁻¹ (ψ x)) * b)
    (g c : GL n ℂ) :
    ∀ᶠ x in 𝓝 ((g * c : GL n ℂ) : Matrix n n ℂ), ∃ b ∈ blockTriangularGroup ℂ o,
      (∀ i, 0 < (b : Matrix n n ℂ) i i) ∧
      x = ((g * (expU ⟨_, lowerLiePart_mem_unitaryLieAlgebraOf ε 1 o 2⁻¹
        (ψ ((↑g⁻¹ : Matrix n n ℂ) * x * (↑c⁻¹ : Matrix n n ℂ)))⟩ : GL n ℂ) * (b * c) :
        GL n ℂ) : Matrix n n ℂ) := by
  -- The map `x ↦ g⁻¹ * x * c⁻¹` takes `g * c` to `1`.
  have h_tendsto : Tendsto
      (fun x : Matrix n n ℂ ↦ (↑g⁻¹ : Matrix n n ℂ) * x * (↑c⁻¹ : Matrix n n ℂ))
      (𝓝 ((g * c : GL n ℂ) : Matrix n n ℂ)) (𝓝 1) := by
    refine ((continuous_const.mul continuous_id).mul continuous_const).tendsto' _ _ ?_
    simp
  filter_upwards [h_tendsto.eventually chart] with x ⟨b, hb, hb_pos, h_eq⟩
  refine ⟨b, hb, hb_pos, ?_⟩
  calc x = g * ((↑g⁻¹ : Matrix n n ℂ) * x * (↑c⁻¹ : Matrix n n ℂ)) * c := by
        simp [← mul_assoc]
    _ = _ := by
        conv_lhs => rw [h_eq]
        simp [mul_assoc]

/-- The set `G B` is a neighbourhood of each of its points. -/
theorem openFlagOrbit_mem_nhds {y : Matrix n n ℂ} (hy : y ∈ openFlagOrbit ε o) :
    openFlagOrbit ε o ∈ 𝓝 y := by
  obtain ⟨g, hg, c, hc, rfl⟩ := mem_openFlagOrbit_iff.1 hy
  obtain ⟨ψ, -, -, chart⟩ := exists_eventually_eq_exp_lowerLiePart_mul ε o
  filter_upwards [eventually_exists_eq_mul_expU_lowerLiePart_mul chart g c]
    with x ⟨b, hb, _, hx⟩
  rw [hx]
  exact coe_mul_mem_openFlagOrbit (mul_mem hg (expU _).property) (mul_mem hb hc)

/-- The set `G B` is open. -/
theorem isOpen_openFlagOrbit (ε : n → ℤˣ) (o : n → ℤ) : IsOpen (openFlagOrbit ε o) :=
  isOpen_iff_mem_nhds.2 fun _ ↦ openFlagOrbit_mem_nhds

/-- **Gram–Schmidt**: every invertible matrix is a unitary matrix times an invertible matrix upper
triangular for `o`, that is, lies in `U(n) B`. -/
theorem coe_mem_openFlagOrbit_one (o : n → ℤ) (y : GL n ℂ) :
    (y : Matrix n n ℂ) ∈ openFlagOrbit 1 o := by
  obtain ⟨U, b, hb, h⟩ := GeneralLinearGroup.exists_mem_blockTriangularGroup_toUnits_mul_eq y o
  have hU : Unitary.toUnits U ∈ Fock.unitaryGroup (1 : n → ℤˣ) := by
    simp [Fock.unitaryGroup_one]
  exact h ▸ coe_mul_mem_openFlagOrbit hU hb

/-- **The derivative of the unitary factor.** Let `o` be injective and write each `y` of `G B` as
`y = Φ y * B y` with `Φ y` in `U(diag ε)` and `B y` upper triangular for `o` with positive diagonal
entries. At each point `y` of `G B`, the map `Φ` has derivative
`Z ↦ Φ y * L ((Φ y)⁻¹ * Z * (B y)⁻¹)`, where `L = lowerLiePart ε 1 o 2⁻¹`. -/
theorem hasFDerivAt_unitaryFactor (ho : o.Injective) {Φ B : Matrix n n ℂ → GL n ℂ}
    (hΦ : ∀ y ∈ openFlagOrbit ε o, Φ y ∈ Fock.unitaryGroup ε)
    (hB : ∀ y ∈ openFlagOrbit ε o, B y ∈ blockTriangularGroup ℂ o)
    (h_pos : ∀ y ∈ openFlagOrbit ε o, ∀ i, 0 < (B y : Matrix n n ℂ) i i)
    (h_factor : ∀ y ∈ openFlagOrbit ε o, ((Φ y * B y : GL n ℂ) : Matrix n n ℂ) = y)
    {y : Matrix n n ℂ} (hy : y ∈ openFlagOrbit ε o) :
    HasFDerivAt (fun x ↦ (Φ x : Matrix n n ℂ))
      ((Φ y : Matrix n n ℂ) • (lowerLiePart ε 1 o 2⁻¹).comp
        (.mulLeftRight ℝ _ (↑(Φ y)⁻¹ : Matrix n n ℂ) (↑(B y)⁻¹ : Matrix n n ℂ))) y := by
  obtain ⟨ψ, ψ_deriv, ψ_one, chart⟩ := exists_eventually_eq_exp_lowerLiePart_mul ε o
  set L : Matrix n n ℂ →L[ℝ] Matrix n n ℂ := lowerLiePart ε 1 o 2⁻¹
  -- Carry the chart at `1` to `y` by the map `A` that takes `y` to `1`.
  let A : Matrix n n ℂ →L[ℝ] Matrix n n ℂ :=
    .mulLeftRight ℝ _ (↑(Φ y)⁻¹ : Matrix n n ℂ) (↑(B y)⁻¹ : Matrix n n ℂ)
  have A_apply (x : Matrix n n ℂ) :
      A x = (↑(Φ y)⁻¹ : Matrix n n ℂ) * x * (↑(B y)⁻¹ : Matrix n n ℂ) :=
    ContinuousLinearMap.mulLeftRight_apply _ _ _ _ _
  have A_y : A y = 1 := by
    have key (z : Matrix n n ℂ) (hz : ((Φ y * B y : GL n ℂ) : Matrix n n ℂ) = z) :
        (↑(Φ y)⁻¹ : Matrix n n ℂ) * z * (↑(B y)⁻¹ : Matrix n n ℂ) = 1 := by
      subst hz
      simp
    rw [A_apply, key y (h_factor y hy)]
  -- Near `y`, `Φ x = Φ y * exp (L (ψ (A x)))`, by uniqueness of the factorisation.
  have near : ∀ᶠ x in 𝓝 y, (Φ x : Matrix n n ℂ) = Φ y * NormedSpace.exp (L (ψ (A x))) := by
    have chart_y := eventually_exists_eq_mul_expU_lowerLiePart_mul chart (Φ y) (B y)
    rw [h_factor y hy] at chart_y
    filter_upwards [chart_y, openFlagOrbit_mem_nhds hy] with x ⟨b, hb, hb_pos, x_eq⟩ hx_mem
    have h_pos_prod (i : n) : 0 < ((b * B y : GL n ℂ) : Matrix n n ℂ) i i := by
      have hdiag := congrFun ((mem_blockTriangularGroup_iff.1 hb).diag_mul ho
        (mem_blockTriangularGroup_iff.1 (hB y hy))) i
      simp only [Pi.mul_apply, diag_apply] at hdiag
      rw [Units.val_mul, hdiag]
      exact mul_pos (hb_pos i) (h_pos y hy i)
    -- `Fock.unitaryGroup ε` is `unitaryGroupOf (diagonal w)` for the signs `w` of `ε`.
    have h_mem {g : GL n ℂ} (hg : g ∈ Fock.unitaryGroup ε) :
        g ∈ unitaryGroupOf (diagonal fun i ↦ ((ε i : ℤ) : ℂ)) := by
      rwa [Fock.unitaryGroup, Fock.signMatrix_eq_diagonal] at hg
    rw [unitaryFactor_eq_of_mul_eq_mul_of_posDiag
      (fun i ↦ left_ne_zero_of_mul_eq_one (Fock.sign_mul_sign i)) ho (h_mem (hΦ x hx_mem))
      (h_mem (mul_mem (hΦ y hy) (expU _).property)) (hB x hx_mem) (mul_mem hb (hB y hy))
      (h_pos x hx_mem) h_pos_prod (Units.ext ((h_factor x hx_mem).trans x_eq))]
    simp [L, A_apply]
  -- Differentiate `x ↦ Φ y * exp (L (ψ (A x)))`.
  have exp_deriv : HasFDerivAt (fun x ↦ NormedSpace.exp (L (ψ x))) L (A y) := by
    rw [A_y]
    have h_exp : HasFDerivAt (NormedSpace.exp : Matrix n n ℂ → Matrix n n ℂ)
        (ContinuousLinearMap.id ℝ (Matrix n n ℂ)) (L (ψ 1)) := by
      rw [ψ_one, map_zero]
      exact (hasStrictFDerivAt_exp_zero (𝕂 := ℝ) (𝔸 := Matrix n n ℂ)).hasFDerivAt
    -- The composite is stated for the operator norm, the goal for the native structure of the
    -- matrices; they agree up to definitional unfolding.
    exact h_exp.comp 1 (L.hasFDerivAt.comp 1 ψ_deriv)
  exact (HasFDerivAt.const_mul (exp_deriv.comp y A.hasFDerivAt)
    (Φ y : Matrix n n ℂ)).congr_of_eventuallyEq near

section LogDeriv

variable {ε' : n → ℤˣ} {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
  {Φ B : Matrix n n ℂ → GL n ℂ}

/-- **The logarithmic derivative of the unitary factor.** Let `o` be injective and write each `y`
of `G B` as `Φ y * B y` with `Φ y ∈ U(diag ε)` and `B y ∈ B` of positive diagonal. Let `c` have
derivative `dc` at `y` with `(c y)ᴴ J' (c y) = J'`, and let `p = x c y` lie in `G B`. Then
`(Φ p)ᴴ J d(z ↦ Φ (x c z))_y v = J L (B p (J' ((c y)ᴴ J' dc v)) (B p)⁻¹)`, where `J = diag ε`,
`J' = diag ε'` and `L = lowerLiePart ε 1 o 2⁻¹`. -/
theorem star_mul_mul_fderiv_unitaryFactor_comp (ho : o.Injective)
    (hΦ : ∀ y ∈ openFlagOrbit ε o, Φ y ∈ Fock.unitaryGroup ε)
    (hB : ∀ y ∈ openFlagOrbit ε o, B y ∈ blockTriangularGroup ℂ o)
    (h_pos : ∀ y ∈ openFlagOrbit ε o, ∀ i, 0 < (B y : Matrix n n ℂ) i i)
    (h_factor : ∀ y ∈ openFlagOrbit ε o, ((Φ y * B y : GL n ℂ) : Matrix n n ℂ) = y)
    (x : Matrix n n ℂ) {c : V → Matrix n n ℂ} {dc : V →L[ℝ] Matrix n n ℂ} {y : V}
    (hc : star (c y) * Fock.signMatrix ε' * c y = Fock.signMatrix ε')
    (hdc : HasFDerivAt c dc y)
    (hy : x * c y ∈ openFlagOrbit ε o) (v : V) :
    star (Φ (x * c y) : Matrix n n ℂ) * Fock.signMatrix ε *
        fderiv ℝ (fun z ↦ (Φ (x * c z) : Matrix n n ℂ)) y v =
      Fock.signMatrix ε * lowerLiePart ε 1 o 2⁻¹
        ((B (x * c y) : Matrix n n ℂ) *
          (Fock.signMatrix ε' * (star (c y) * Fock.signMatrix ε' * dc v)) *
            (↑(B (x * c y))⁻¹ : Matrix n n ℂ)) := by
  set p : Matrix n n ℂ := x * c y
  set u := Φ p
  set b := B p
  set J' := Fock.signMatrix ε'
  have hd : HasFDerivAt (fun z ↦ (Φ (x * c z) : Matrix n n ℂ)) _ y :=
    HasFDerivAt.comp (f := fun z ↦ x * c z) y
      (hasFDerivAt_unitaryFactor ho hΦ hB h_pos h_factor hy) (hdc.const_mul x)
  rw [hd.fderiv]
  -- `c y` lies in `U(J')`, with inverse `J' (c y)ᴴ J'`, so `x = u b J' (c y)ᴴ J'` from
  -- `u b = x (c y)`.
  have hw : c y * (J' * star (c y) * J') = 1 := by
    have h := Units.mul_inv (unitaryGroupOf.ofMatrix Fock.isUnit_signMatrix (c y) hc : GL n ℂ)
    rwa [← Subgroup.coe_inv, Fock.val_inv_unitaryGroup, unitaryGroupOf.val_ofMatrix,
      ← star_eq_conjTranspose] at h
  have hux : (↑u⁻¹ : Matrix n n ℂ) * x = (b : Matrix n n ℂ) * (J' * star (c y) * J') := by
    have hx : x = (u : Matrix n n ℂ) * b * (J' * star (c y) * J') := by
      rw [← Units.val_mul, h_factor p hy, Matrix.mul_assoc, hw, Matrix.mul_one]
    rw [hx]
    simp only [← Matrix.mul_assoc, Units.inv_mul, Matrix.one_mul]
  have hstar : star (u : Matrix n n ℂ) * Fock.signMatrix ε * u = Fock.signMatrix ε :=
    mem_unitaryGroupOf_iff.mp (hΦ p hy)
  simp only [ContinuousLinearMap.comp_apply, FunLike.coe_smul, Pi.smul_apply,
    ContinuousLinearMap.mulLeftRight_apply, smul_eq_mul]
  rw [← Matrix.mul_assoc (star (u : Matrix n n ℂ) * Fock.signMatrix ε), hstar,
    ← Matrix.mul_assoc (↑u⁻¹ : Matrix n n ℂ), hux]
  simp only [Matrix.mul_assoc]
  rfl -- `b` abbreviates `B p`

end LogDeriv

end TauCeti.DiscreteSeries
