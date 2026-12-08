/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RepresentationTheory.DiscreteSeries.LowerLiePart
public import TauCeti.Analysis.Matrix.Exponential.UnitaryGroupOf
import Mathlib.Analysis.Calculus.FDeriv.Mul
import TauCeti.Analysis.InnerProductSpace.GramSchmidt.BlockTriangular
import TauCeti.LinearAlgebra.Matrix.Triangular

/-!
# The open orbit of `U(diag ε)` on flags

Let `ε : n → ℤˣ` be a sign vector, `G = U(diag ε)` (`TauCeti.Fock.unitaryGroup ε`) and, for an
injective order `o : n → ℤ`, let `B = TauCeti.blockTriangularGroup ℂ o` be the group of invertible
matrices upper triangular for `o`. The set `G B` of products `g * b`
(`TauCeti.DiscreteSeries.openFlagOrbit ε o`) is the preimage in `GL_n(ℂ)` of an open orbit of `G`
on the flags `GL_n(ℂ) / B`. This file proves:

* each point of `G B` is `g * b` with `b` having positive diagonal entries, and this factorisation
  is unique;
* `G B` is open, and the unitary factor `y ↦ g` of this factorisation is differentiable on it,
  with derivative `Z ↦ g * L (g⁻¹ * Z * b⁻¹)` for `L = lowerLiePart ε 1 o 2⁻¹`;
* for `ε = 1` the set `G B = U(n) B` contains every invertible matrix (Gram–Schmidt).

## Main definitions and results

* `TauCeti.DiscreteSeries.openFlagOrbit ε o`: the set `G B` of matrices, with
  `TauCeti.DiscreteSeries.mem_openFlagOrbit_iff` and
  `TauCeti.DiscreteSeries.coe_mul_mem_openFlagOrbit`.
* `TauCeti.DiscreteSeries.eq_of_mul_eq_mul_of_mem_unitaryGroup_of_mem_blockTriangularGroup`:
  uniqueness of the factorisation `g * b` with `b` of positive diagonal.
* `TauCeti.DiscreteSeries.exists_eq_mul_of_mem_openFlagOrbit`: existence of such a factorisation.
* `TauCeti.DiscreteSeries.exists_eventually_eq_exp_lowerLiePart_mul`: a chart for the
  factorisation at `1`, carried to a point `g * c` by
  `TauCeti.DiscreteSeries.eventually_exists_eq_mul_expU_lowerLiePart_mul`.
* `TauCeti.DiscreteSeries.isOpen_openFlagOrbit`: `G B` is open.
* `TauCeti.DiscreteSeries.hasFDerivAt_unitaryFactor`: the derivative of the unitary factor.
* `TauCeti.DiscreteSeries.coe_mem_openFlagOrbit_one`: every invertible matrix lies in `U(n) B`.

## Provenance

Ported from leanprover-community/riemann-hypothesis at `bc0e48a9c6`
(https://github.com/leanprover-community/riemann-hypothesis, Apache 2.0, descended from
lsernau/grh-lean), file `src/Lib/DiscreteSeries/FlenstedJensen/FlagDensities.lean`:
`New.openOrbit` (here `openFlagOrbit`), `New.IsBorelMatrix.unitary_eq_of_mul_eq`,
`New.exists_mul_isBorelMatrix_of_mem_openOrbit`, `New.exists_chart_exp_lowerLiePart_mul_borel`,
`New.openOrbit_mem_nhds`, `New.isOpen_openOrbit`,
`New.hasFDerivAt_unitary_factor_of_mem_openOrbit` and `New.mem_openOrbit_one`. There the factors
are matrices satisfying `New.IsBorelMatrix`; here they are elements of
`TauCeti.Fock.unitaryGroup ε` and `TauCeti.blockTriangularGroup ℂ o`, the chart comes from
`TauCeti.DiscreteSeries.exists_eventually_eq_mul_blockTriangularGroup`, and the unitary factor
of the chart is `TauCeti.expU` of a value of `lowerLiePart`.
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

/-- For an injective order `o`, an element of `U(diag ε)` that is upper triangular for `o` is
diagonal. -/
theorem apply_eq_zero_of_mem_unitaryGroup_of_mem_blockTriangularGroup (ho : o.Injective)
    {g : GL n ℂ} (hg : g ∈ Fock.unitaryGroup ε) (hb : g ∈ blockTriangularGroup ℂ o) {i j : n}
    (hij : i ≠ j) : (g : Matrix n n ℂ) i j = 0 := by
  rcases lt_or_gt_of_ne (ho.ne hij) with h | h
  · -- The inverse `J gᴴ J` is also triangular, and its entry `(j, i)` is `± conj (g i j)`.
    have h_inv := mem_blockTriangularGroup_iff.1 (inv_mem hb) h
    rw [val_inv_of_mem_unitaryGroupOf Fock.isUnit_signMatrix hg, Fock.inv_signMatrix] at h_inv
    simpa [Fock.signMatrix_eq_diagonal, star_eq_conjTranspose] using h_inv
  · exact mem_blockTriangularGroup_iff.1 hb h

/-- For an injective order `o`, the diagonal entries of an element of `U(diag ε)` that is upper
triangular for `o` have norm one. -/
theorem norm_apply_self_of_mem_unitaryGroup_of_mem_blockTriangularGroup (ho : o.Injective)
    {g : GL n ℂ} (hg : g ∈ Fock.unitaryGroup ε) (hb : g ∈ blockTriangularGroup ℂ o) (i : n) :
    ‖(g : Matrix n n ℂ) i i‖ = 1 := by
  -- The entry `(i, i)` of `gᴴ J g = J` is `conj (g i i) * ε i * g i i = ε i`.
  have h := congrFun₂ (mem_unitaryGroupOf_iff.1 hg) i i
  rw [Matrix.mul_apply, Finset.sum_eq_single i (fun k _ hk ↦ by
      simp [apply_eq_zero_of_mem_unitaryGroup_of_mem_blockTriangularGroup ho hg hb hk])
      (by simp)] at h
  simp only [Fock.signMatrix_eq_diagonal, mul_diagonal, star_apply, diagonal_apply_eq,
    Complex.star_def] at h
  have h_sq : ((‖(g : Matrix n n ℂ) i i‖ ^ 2 : ℝ) : ℂ) = 1 := by
    rw [Complex.ofReal_pow, ← Complex.conj_mul']
    exact mul_right_cancel₀ (b := ((ε i : ℤ) : ℂ)) (by simp) (by linear_combination h)
  exact (pow_eq_one_iff_of_nonneg (norm_nonneg _) two_ne_zero).1 (by exact_mod_cast h_sq)

/-- **Uniqueness of the factorisation `y = g * b`.** Let `o` be injective. If `g * b = g' * c`
with `g`, `g'` in `U(diag ε)` and `b`, `c` invertible, upper triangular for `o` and with positive
diagonal entries, then `g = g'`. -/
theorem eq_of_mul_eq_mul_of_mem_unitaryGroup_of_mem_blockTriangularGroup (ho : o.Injective)
    {g g' b c : GL n ℂ} (hg : g ∈ Fock.unitaryGroup ε) (hg' : g' ∈ Fock.unitaryGroup ε)
    (hb : b ∈ blockTriangularGroup ℂ o) (hc : c ∈ blockTriangularGroup ℂ o)
    (h_pos_b : ∀ i, 0 < (b : Matrix n n ℂ) i i)
    (h_pos_c : ∀ i, 0 < (c : Matrix n n ℂ) i i) (h : g * b = g' * c) : g = g' := by
  -- `t = g'⁻¹ g = c b⁻¹` is unitary and triangular, so diagonal with entries of norm one; its
  -- entries `c i i / b i i` are positive, hence equal to one.
  set t : GL n ℂ := g'⁻¹ * g with ht_def
  have ht_eq : t = c * b⁻¹ := by
    rw [ht_def, eq_mul_inv_iff_mul_eq, mul_assoc, h, inv_mul_cancel_left]
  have ht_G : t ∈ Fock.unitaryGroup ε := mul_mem (inv_mem hg') hg
  have ht_B : t ∈ blockTriangularGroup ℂ o := by
    rw [ht_eq]
    exact mul_mem hc (inv_mem hb)
  have h_diag (i : n) : (t : Matrix n n ℂ) i i = 1 := by
    have h_inv : (↑b⁻¹ : Matrix n n ℂ) i i = ((b : Matrix n n ℂ) i i)⁻¹ := by
      refine eq_inv_of_mul_eq_one_right ?_
      rw [← (mem_blockTriangularGroup_iff.1 hb).mul_apply_self
        (mem_blockTriangularGroup_iff.1 (inv_mem hb)) ho]
      simp
    have h_t_pos : 0 < (t : Matrix n n ℂ) i i := by
      rw [ht_eq, Units.val_mul, (mem_blockTriangularGroup_iff.1 hc).mul_apply_self
        (mem_blockTriangularGroup_iff.1 (inv_mem hb)) ho, h_inv]
      exact mul_pos (h_pos_c i) (inv_pos.2 (h_pos_b i))
    rw [Complex.eq_coe_norm_of_nonneg h_t_pos.le,
      norm_apply_self_of_mem_unitaryGroup_of_mem_blockTriangularGroup ho ht_G ht_B,
      Complex.ofReal_one]
  have ht_one : t = 1 := Units.ext <| Matrix.ext fun i j ↦ by
    rcases eq_or_ne i j with rfl | hij
    · simp [h_diag]
    · simp [apply_eq_zero_of_mem_unitaryGroup_of_mem_blockTriangularGroup ho ht_G ht_B hij, hij]
  rwa [ht_def, inv_mul_eq_one, eq_comm] at ht_one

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
  rw [Units.val_mul, (mem_blockTriangularGroup_iff.1 hv_B).mul_apply_self
    (mem_blockTriangularGroup_iff.1 hb) ho, hv, diagonal_apply_eq]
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
  set L : Matrix n n ℂ →L[ℝ] Matrix n n ℂ := lowerLiePart ε 1 o 2⁻¹
  have L_lower (Z : Matrix n n ℂ) : lowerMask 1 o (L Z) = lowerMask 1 o Z := by
    ext i j
    by_cases h : o j < o i
    · have h_ne : i ≠ j := fun h_eq ↦ h.ne (by rw [h_eq])
      simp [L, lowerLiePart_apply, h, h.not_gt, h_ne, h_ne.symm, Fock.signMatrix_eq_diagonal,
        mul_diagonal, diagonal_mul]
    · simp [h]
  -- The scoped operator norm induces the native topology and module structure of the matrices,
  -- so the derivative of `exp` is accepted for the latter up to definitional unfolding.
  obtain ⟨ψ, ⟨ψ_deriv, ψ_one⟩, chart⟩ := exists_eventually_eq_mul_blockTriangularGroup 1 o L
    (hasStrictFDerivAt_exp_zero (𝕂 := ℝ) (𝔸 := Matrix n n ℂ))
    NormedSpace.exp_zero (fun Z ↦ by simp [Fock.blockDiagonalSubalgebra_one]) L_lower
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
theorem eventually_exists_eq_mul_expU_lowerLiePart_mul {ψ : Matrix n n ℂ → Matrix n n ℂ}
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
  obtain ⟨b, hb, hb_unit⟩ := exists_blockTriangular_conjTranspose_mul_self_eq_one_of_injective o
    (X := (y : Matrix n n ℂ)) (mulVec_injective_iff_isUnit.2 y.isUnit)
  have h_G : y * b ∈ Fock.unitaryGroup (1 : n → ℤˣ) := by
    rw [mem_unitaryGroupOf_iff, Fock.signMatrix_eq_diagonal]
    simpa [star_eq_conjTranspose] using hb_unit
  simpa using coe_mul_mem_openFlagOrbit h_G (inv_mem (mem_blockTriangularGroup_iff.2 hb))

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
      rw [Units.val_mul, (mem_blockTriangularGroup_iff.1 hb).mul_apply_self
        (mem_blockTriangularGroup_iff.1 (hB y hy)) ho]
      exact mul_pos (hb_pos i) (h_pos y hy i)
    rw [eq_of_mul_eq_mul_of_mem_unitaryGroup_of_mem_blockTriangularGroup ho (hΦ x hx_mem)
      (mul_mem (hΦ y hy) (expU _).property) (hB x hx_mem) (mul_mem hb (hB y hy))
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

end TauCeti.DiscreteSeries
