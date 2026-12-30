/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.Calculus.DiffContOnCl
public import Mathlib.Analysis.Fourier.AddCircle
public import TauCeti.RepresentationTheory.DiscreteSeries.HolomorphicWeight
public import TauCeti.RepresentationTheory.DiscreteSeries.LowerLiePart
public import TauCeti.RepresentationTheory.DiscreteSeries.MaximalCompact
import Mathlib.Analysis.Analytic.Uniqueness
import TauCeti.Analysis.Calculus.ContDiff.Matrix
import TauCeti.Analysis.Complex.CauchyIntegralPolydisc
import TauCeti.Analysis.Complex.Circle.BigOperators
import TauCeti.Analysis.Matrix.PrincipalMinorProd
import TauCeti.MeasureTheory.Integral.Circle.Haar
import TauCeti.MeasureTheory.Integral.ContinuousMap
import TauCeti.MeasureTheory.Integral.Prod.Basic
import TauCeti.RepresentationTheory.DiscreteSeries.Unitary.Exp

/-!
# Circle means and reproducing formulas for holomorphic functions of a weight

Let `n` and `Φ` be finite index types, `ε, ε' : n → ℤˣ` sign vectors, `o : n → ℤ` an injective
ordering of `n`, and `u : Φ → n → ℤ` a family of weights. Write
`χ_u(s) = ∏ τ, ∏ i, ((s : ℂ) ^ o i) ^ u τ i` for the torus character attached to `o` and `u` at
`s : Circle`. This file develops circle-mean identities and reproducing formulas for functions `F`
on `U(ε)^Φ` that are holomorphic of weight `u` (`TauCeti.DiscreteSeries.IsHolOfWeight`):

* **Local circle mean**: for an `ε'`-block-diagonal tuple `g` admitting local circle factorizations
  `IsCircleFactorization ε' o (u τ) (g τ) (A τ) (b τ)` (which exist near `1` when each `u τ` is
  `K`-dominant for `ε'` and `o`, with `A τ` mapping `closedBall 0 1` into any prescribed
  neighbourhood of `1`, by `TauCeti.DiscreteSeries.eventually_exists_isCircleFactorization`), if
  `s ↦ F' (fun τ ↦ A τ s)` and `q` lie in `DiffContOnCl ℂ · (ball 0 1)`, then averaging
  `F (diag (θ ^ o) * g) * (χ_u(θ)⁻¹ * q θ)` over `UnitAddCircle` with respect to Haar probability
  measure equals `q 0 * (∏ τ, m_{u τ}(g τ)) * F 1`
  (`integral_haarAddCircle_eq_mul_prod_principalMinorProd_mul_of_isCircleFactorization`).
* **Global circle mean**: for arbitrary `ε'`, `K`-dominant weights `u τ`, an `ε'`-block-diagonal
  tuple `g`, and `q` in `DiffContOnCl ℂ · (ball 0 1)`, averaging
  `F (diag (θ ^ o) * g) * (χ_u(θ)⁻¹ * q θ)` over `UnitAddCircle` with respect to Haar probability
  measure equals `q 0 * (∏ τ, m_{u τ}(g τ)) * F 1`
  (`TauCeti.DiscreteSeries.IsHolOfWeight.integral_haarAddCircle_eq_mul_prod_principalMinorProd_mul`)
  in the global setting.
* **Reproducing formula on `K_ε`**: for `F` on `Unit → U(ε)` holomorphic of `K`-dominant weight `w`
  (with `ε' = ε`), averaging over the circle yields Schur orthogonality on the maximal compact
  subgroup with respect to its Haar probability measure
  `TauCeti.haarProb (TauCeti.Fock.maxCompact ε)`:
  `∫ k : K_ε, F k * conj (m_w k) = kTypeNormSq ε w * F 1`
  (`TauCeti.DiscreteSeries.IsHolOfWeight.integral_mul_conj_principalMinorProd`), without requiring
  an external continuity hypothesis on `F`.
* **Model function circle mean, reproducing formula, and uniqueness**: for positive-first `o` and
  `K`-dominant `u τ`, averaging `F (diag (θ ^ o) * h) * χ_u(θ)⁻¹` over `UnitAddCircle` with respect
  to Haar probability measure yields `holMinorsPi ε u h * F 1`
  (`TauCeti.DiscreteSeries.IsHolOfWeight.integral_haarAddCircle_eq_holMinorsPi_mul`). For any
  s-finite left-invariant measure `μ` on `U(ε)^Φ` such that `F * conj (holMinorsPi ε u)` is
  `μ`-integrable, this gives the reproducing formula `∫ F * conj m = (∫ ‖m‖²) * F 1`
  (`TauCeti.DiscreteSeries.IsHolOfWeight.integral_mul_conj_holMinorsPi`). Finally, left
  diagonal-torus equivariance implies `F h = holMinorsPi ε u h * F 1`
  (`TauCeti.DiscreteSeries.IsHolOfWeight.eq_holMinorsPi_mul_of_diagTorus_mul`), yielding uniqueness
  under Hermitian symmetry `F g⁻¹ = conj (F g)`
  (`TauCeti.DiscreteSeries.IsHolOfWeight.eq_holMinorsPi_mul`).

## Main results

All declarations below live in the `TauCeti.DiscreteSeries` namespace.

* `integral_haarAddCircle_eq_mul_prod_principalMinorProd_mul_of_isCircleFactorization`:
  weighted circle mean along a local circle factorization.
* `TauCeti.DiscreteSeries.IsHolOfWeight.integral_haarAddCircle_eq_mul_prod_principalMinorProd_mul`:
  global weighted circle mean for arbitrary `ε' : n → ℤˣ`.
* `TauCeti.DiscreteSeries.IsHolOfWeight.integral_mul_conj_principalMinorProd`: reproducing formula
  on `TauCeti.Fock.maxCompact ε` for Haar probability measure.
* `TauCeti.DiscreteSeries.IsHolOfWeight.integral_haarAddCircle_eq_holMinorsPi_mul`,
  `TauCeti.DiscreteSeries.IsHolOfWeight.integral_mul_conj_holMinorsPi`,
  `TauCeti.DiscreteSeries.IsHolOfWeight.eq_holMinorsPi_mul_of_diagTorus_mul`,
  `TauCeti.DiscreteSeries.IsHolOfWeight.eq_holMinorsPi_mul`: model-function circle mean,
  reproducing formula, and uniqueness from left-torus equivariance or Hermitian symmetry.
* `TauCeti.DiscreteSeries.integral_prod_maxCompact_eq_of_circle_mean`: averaging the second
  factor of an integrable function on `K_ε × K_ε` over the circle subgroup `diagTorusK ε (θ ^ o)`
  preserves its product Haar integral.
* `TauCeti.DiscreteSeries.integral_circle_principalMinorProd_div`: circle average splitting a
  product of principal minors against a circle factorization on `K_ε`.

## Provenance

Adapted from `New.circle_mean_of_isCircleFactorization`,
`New.IsHolOfWeight.circle_mean_weightMinors`, `New.integral_eq_of_circle_mean` (generalized to
arbitrary probability measures in `MeasureTheory.integral_eq_of_probability_mean`), and
`New.IsHolOfWeight.integral_mul_conj_weightMinors` in
`src/Lib/DiscreteSeries/Holomorphic/HighestVectorExtension.lean`, together with
`New.IsHolOfWeight.circle_mean_holMinorsPi`, `New.IsHolOfWeight.integral_mul_conj_holMinorsPi`,
and `New.IsHolOfWeight.eq_holMinorsPi_mul` in
`src/Lib/DiscreteSeries/Holomorphic/ModelFunction.lean` of `grh-lean`
(https://github.com/lsernau/grh-lean, commit `72fead1`, Apache 2.0, Copyright 2026 Anthropic, PBC),
with five generalizations: `integral_haarAddCircle_eq_mul_prod_principalMinorProd_mul` drops
`ε' = 1 ∨ ε' = ε` via `TauCeti.DiscreteSeries.exists_analytic_path` and relaxes `q` to
`DiffContOnCl ℂ q (ball 0 1)`;
`integral_haarAddCircle_eq_mul_prod_principalMinorProd_mul_of_isCircleFactorization` takes
`DiffContOnCl` along the curve; `integral_mul_conj_principalMinorProd` drops external `Continuous F`
and `HCParam`;
`integral_mul_conj_holMinorsPi` holds for any s-finite left-invariant measure `μ` with
`F * conj (holMinorsPi ε u)` `μ`-integrable; and uniqueness is factored through left-torus
equivariance (`eq_holMinorsPi_mul_of_diagTorus_mul`).

## References

* Harish-Chandra, *Representations of semisimple Lie groups IV–VI*, Amer. J. Math. 77 (1955),
  78 (1956).
* A. Knapp, *Representation theory of semisimple groups*, Princeton Univ. Press (1986), Ch. VI.
* A. Korányi, *A simplified approach to the holomorphic discrete series*, §4, arXiv:2312.16350.
-/

public section

open Filter Finset Matrix MeasureTheory Metric Topology
open scoped ComplexConjugate

namespace TauCeti.DiscreteSeries

variable {n Φ : Type*} [Fintype n] [DecidableEq n] [Fintype Φ]

/-! ### Shared circle-character and rotation helpers -/

section CircleChar

omit [DecidableEq n] in
/-- The torus character `∏ τ, ∏ i, ((s : ℂ) ^ o i) ^ u τ i` is nonzero for `s : Circle`. -/
private theorem torusChar_ne_zero (s : Circle) (o : n → ℤ) (u : Φ → n → ℤ) :
    (∏ τ : Φ, ∏ i : n, ((s : ℂ) ^ o i) ^ u τ i) ≠ 0 := by
  simpa only [Circle.coe_prod, Circle.coe_zpow] using
    Circle.coe_ne_zero (∏ τ : Φ, ∏ i : n, (s ^ o i) ^ u τ i)

omit [Fintype Φ] in
/-- Left multiplication of a matrix `M` by the circle diagonal matrix `diag (t i)` multiplies
`M.principalMinorProd w` by `∏ i, (t i : ℂ) ^ w i`. -/
private theorem principalMinorProd_diagonal_circle_mul (t : n → Circle) (w : n → ℤ)
    (M : Matrix n n ℂ) :
    (Matrix.diagonal (fun i : n ↦ (t i : ℂ)) * M).principalMinorProd w =
      (∏ i : n, (t i : ℂ) ^ w i) * M.principalMinorProd w := by
  rw [(Matrix.blockTriangular_diagonal _).principalMinorProd_mul_left,
    Matrix.principalMinorProd_diagonal fun i ↦ Circle.coe_ne_zero (t i)]

omit [Fintype Φ] in
/-- The one-parameter circle subgroup `θ ↦ diagTorus ε (fun i ↦ θ.toCircle ^ o i)` is continuous
into `U(ε)`. -/
private theorem continuous_circle_diagTorus (ε : n → ℤˣ) (o : n → ℤ) :
    Continuous fun θ : UnitAddCircle ↦
      TauCeti.Fock.diagTorus ε fun i : n ↦ θ.toCircle ^ o i := by
  fun_prop

omit [Fintype Φ] in
/-- The one-parameter circle subgroup `θ ↦ diagTorusK ε (fun i ↦ θ.toCircle ^ o i)` is continuous
into `K_ε`. -/
private theorem continuous_circle_diagTorusK (ε : n → ℤˣ) (o : n → ℤ) :
    Continuous fun θ : UnitAddCircle ↦
      TauCeti.Fock.diagTorusK ε fun i : n ↦ θ.toCircle ^ o i := by
  fun_prop

end CircleChar

/-! ### Local circle mean along a circle factorization -/

/-- Evaluating a Borel-equivariant extension `F'` along a circle factorization `A` at `s : Circle`
recovers `F (diag (s ^ o) * g)` up to the diagonal characters of `b` and `diag (s ^ o)`. -/
private theorem apply_isCircleFactorization_on_circle {ε ε' : n → ℤˣ} {o : n → ℤ}
    {u : Φ → n → ℤ} {F : (Φ → TauCeti.Fock.unitaryGroup ε) → ℂ} {F' : (Φ → Matrix n n ℂ) → ℂ}
    (ho : Function.Injective o)
    (hF' : ∀ (h : Φ → TauCeti.Fock.unitaryGroup ε) (b : Φ → TauCeti.blockTriangularGroup ℂ o),
      (∀ τ : Φ, ((h τ : GL n ℂ) : Matrix n n ℂ) ∈ TauCeti.Fock.blockDiagonalSubalgebra ε' ∧
        ((b τ : GL n ℂ) : Matrix n n ℂ) ∈ TauCeti.Fock.blockDiagonalSubalgebra ε') →
      F' (fun τ ↦ ((h τ : GL n ℂ) : Matrix n n ℂ) * ((b τ : GL n ℂ) : Matrix n n ℂ)) =
        (∏ τ : Φ, Matrix.diagChar (u τ) ((b τ : GL n ℂ) : Matrix n n ℂ)) * F h)
    {g : Φ → TauCeti.Fock.unitaryGroup ε}
    (hg : ∀ τ : Φ, ((g τ : GL n ℂ) : Matrix n n ℂ) ∈ TauCeti.Fock.blockDiagonalSubalgebra ε')
    {A : Φ → ℂ → Matrix n n ℂ} {b : Φ → GL n ℂ}
    (hfac : ∀ τ : Φ, IsCircleFactorization ε' o (u τ) ((g τ : GL n ℂ) : Matrix n n ℂ) (A τ) (b τ))
    (s : Circle) :
    F' (fun τ ↦ A τ s) =
      (∏ τ : Φ, Matrix.diagChar (u τ) (b τ : Matrix n n ℂ))⁻¹ *
        (∏ τ : Φ, ∏ i : n, ((s : ℂ) ^ o i) ^ u τ i)⁻¹ *
        F (fun τ ↦ TauCeti.Fock.diagTorus ε (fun i ↦ s ^ o i) * g τ) := by
  let d : TauCeti.Fock.unitaryGroup ε := TauCeti.Fock.diagTorus ε fun i ↦ s ^ o i
  let dg (τ : Φ) : TauCeti.Fock.unitaryGroup ε := d * g τ
  have hd_tri : (d : GL n ℂ) ∈ TauCeti.blockTriangularGroup ℂ o := by
    rw [TauCeti.mem_blockTriangularGroup_iff, TauCeti.Fock.val_diagTorus]
    exact Matrix.blockTriangular_diagonal _
  let db (τ : Φ) : TauCeti.blockTriangularGroup ℂ o :=
    ⟨(d : GL n ℂ) * b τ, mul_mem hd_tri (hfac τ).mem_blockTriangularGroup⟩
  have hdg_mem (τ : Φ) :
      ((dg τ : GL n ℂ) : Matrix n n ℂ) ∈ TauCeti.Fock.blockDiagonalSubalgebra ε' := by
    simp only [dg, d, Subgroup.coe_mul, Units.val_mul, TauCeti.Fock.val_diagTorus]
    exact mul_mem (TauCeti.Fock.diagonal_mem_blockDiagonalSubalgebra ε' _) (hg τ)
  have hdb_inv_mem (τ : Φ) :
      ((((db τ)⁻¹ : TauCeti.blockTriangularGroup ℂ o) : GL n ℂ) : Matrix n n ℂ) ∈
        TauCeti.Fock.blockDiagonalSubalgebra ε' := by
    have hdb_mem : ((db τ : GL n ℂ) : Matrix n n ℂ) ∈ TauCeti.Fock.blockDiagonalSubalgebra ε' := by
      simp only [db, d, Units.val_mul, TauCeti.Fock.val_diagTorus]
      exact mul_mem (TauCeti.Fock.diagonal_mem_blockDiagonalSubalgebra ε' _)
        (hfac τ).mem_blockDiagonalSubalgebra
    rw [Subgroup.coe_inv]
    exact TauCeti.Fock.mem_blockDiagonalSubalgebra.2
      (TauCeti.Fock.mem_blockDiagonalSubalgebra.1 hdb_mem).units_inv_left
  have hA_eq (τ : Φ) :
      ((dg τ : GL n ℂ) : Matrix n n ℂ) *
        ((((db τ)⁻¹ : TauCeti.blockTriangularGroup ℂ o) : GL n ℂ) : Matrix n n ℂ) = A τ s := by
    have hmul : ((dg τ : GL n ℂ) : Matrix n n ℂ) = A τ s * ((db τ : GL n ℂ) : Matrix n n ℂ) := by
      simpa [dg, db, d, TauCeti.Fock.val_diagTorus] using (hfac τ).diagonal_mul_eq s
    rw [hmul, Matrix.mul_assoc, Subgroup.coe_inv, ← Units.val_mul, mul_inv_cancel, Units.val_one,
      Matrix.mul_one]
  have hchar (τ : Φ) :
      Matrix.diagChar (u τ)
          ((((db τ)⁻¹ : TauCeti.blockTriangularGroup ℂ o) : GL n ℂ) : Matrix n n ℂ) =
        (Matrix.diagChar (u τ) (b τ : Matrix n n ℂ))⁻¹ *
          (∏ i : n, ((s : ℂ) ^ o i) ^ u τ i)⁻¹ := by
    rw [Subgroup.coe_inv, Matrix.coe_units_inv,
      (TauCeti.mem_blockTriangularGroup_iff.1 (db τ).property).diagChar_inv ho
        (Matrix.GeneralLinearGroup.det_ne_zero _) (u τ)]
    simp only [db, Units.val_mul]
    rw [(TauCeti.mem_blockTriangularGroup_iff.1 hd_tri).diagChar_mul
      (TauCeti.mem_blockTriangularGroup_iff.1 (hfac τ).mem_blockTriangularGroup) ho,
      mul_inv, mul_comm]
    simp [d, Matrix.diagChar_def, Circle.coe_zpow]
  have heval := hF' dg (fun τ ↦ (db τ)⁻¹) fun τ ↦ ⟨hdg_mem τ, hdb_inv_mem τ⟩
  simpa only [hA_eq, hchar, Finset.prod_mul_distrib, Finset.prod_inv_distrib, dg, d] using heval

/-- **Circle mean at a point admitting a circle factorization.** Let `o` be injective, `g τ` be
`ε'`-block-diagonal with circle factorization `(A τ, b τ)`, and `F'` satisfy the weight-`u`
transformation law on `ε'`-block-diagonal products `h * b`. If both `s ↦ F' (fun τ ↦ A τ s)` and
`q` belong to `DiffContOnCl ℂ · (ball 0 1)`, then the Haar-probability average over `UnitAddCircle`
of `F (diag (θ ^ o) * g) * (χ_u(θ)⁻¹ * q θ)` (with `χ_u(s) = ∏ τ, ∏ i, ((s : ℂ) ^ o i) ^ u τ i`)
equals `q 0 * (∏ τ, m_{u τ}(g τ)) * F 1`. -/
theorem integral_haarAddCircle_eq_mul_prod_principalMinorProd_mul_of_isCircleFactorization
    {ε ε' : n → ℤˣ} {o : n → ℤ} {u : Φ → n → ℤ}
    {F : (Φ → TauCeti.Fock.unitaryGroup ε) → ℂ} {F' : (Φ → Matrix n n ℂ) → ℂ}
    (ho : Function.Injective o)
    (hF' : ∀ (h : Φ → TauCeti.Fock.unitaryGroup ε) (b : Φ → TauCeti.blockTriangularGroup ℂ o),
      (∀ τ : Φ, ((h τ : GL n ℂ) : Matrix n n ℂ) ∈ TauCeti.Fock.blockDiagonalSubalgebra ε' ∧
        ((b τ : GL n ℂ) : Matrix n n ℂ) ∈ TauCeti.Fock.blockDiagonalSubalgebra ε') →
      F' (fun τ ↦ ((h τ : GL n ℂ) : Matrix n n ℂ) * ((b τ : GL n ℂ) : Matrix n n ℂ)) =
        (∏ τ : Φ, Matrix.diagChar (u τ) ((b τ : GL n ℂ) : Matrix n n ℂ)) * F h)
    {g : Φ → TauCeti.Fock.unitaryGroup ε}
    (hg : ∀ τ : Φ, ((g τ : GL n ℂ) : Matrix n n ℂ) ∈ TauCeti.Fock.blockDiagonalSubalgebra ε')
    {A : Φ → ℂ → Matrix n n ℂ} {b : Φ → GL n ℂ}
    (hfac : ∀ τ : Φ, IsCircleFactorization ε' o (u τ) ((g τ : GL n ℂ) : Matrix n n ℂ) (A τ) (b τ))
    (hA : DiffContOnCl ℂ (fun s : ℂ ↦ F' (fun τ ↦ A τ s)) (ball 0 1))
    {q : ℂ → ℂ} (hq : DiffContOnCl ℂ q (ball 0 1)) :
    ∫ θ : UnitAddCircle,
        F (fun τ : Φ ↦ TauCeti.Fock.diagTorus ε (fun i : n ↦ θ.toCircle ^ o i) * g τ) *
          ((∏ τ : Φ, ∏ i : n, ((θ.toCircle : ℂ) ^ o i) ^ u τ i)⁻¹ * q θ.toCircle)
        ∂AddCircle.haarAddCircle =
      q 0 * (∏ τ : Φ, ((g τ : GL n ℂ) : Matrix n n ℂ).principalMinorProd (u τ)) * F 1 := by
  let β : ℂ := ∏ τ : Φ, Matrix.diagChar (u τ) (b τ : Matrix n n ℂ)
  have hβ_ne : β ≠ 0 := Finset.prod_ne_zero_iff.2 fun τ _ ↦ by
    rw [Matrix.diagChar_def]
    exact Finset.prod_ne_zero_iff.2 fun i _ ↦ zpow_ne_zero _
      (TauCeti.apply_self_ne_zero_of_mem_blockTriangularGroup (R := ℂ)
        (hfac τ).mem_blockTriangularGroup ho i)
  have hcentre : F' (fun τ ↦ A τ 0) = F 1 := by
    have h1 := hF' 1 1 fun _ ↦ ⟨one_mem _, one_mem _⟩
    simpa [Matrix.diagChar_one, (hfac _).apply_zero] using h1
  have hmean :
      ∫ θ : UnitAddCircle, q θ.toCircle * β * F' (fun τ ↦ A τ θ.toCircle)
          ∂AddCircle.haarAddCircle =
        q 0 * β * F' (fun τ ↦ A τ 0) := by
    have hprod : DiffContOnCl ℂ (fun s ↦ q s * β * F' (fun τ ↦ A τ s)) (ball 0 1) :=
      ⟨(hq.differentiableOn.mul_const β).mul hA.differentiableOn,
        (hq.continuousOn.mul continuousOn_const).mul hA.continuousOn⟩
    simpa only [Complex.ofReal_one, one_mul, add_zero] using
      AddCircle.integral_haarAddCircle_comp_toCircle_eq_apply (T := (1 : ℝ))
        (f := fun s ↦ q s * β * F' (fun τ ↦ A τ s)) (c := 0) (R := 1)
        (by simpa only [abs_one] using hprod)
  have hint : ∀ θ : UnitAddCircle,
      F (fun τ : Φ ↦ TauCeti.Fock.diagTorus ε (fun i : n ↦ θ.toCircle ^ o i) * g τ) *
        ((∏ τ : Φ, ∏ i : n, ((θ.toCircle : ℂ) ^ o i) ^ u τ i)⁻¹ * q θ.toCircle) =
        q θ.toCircle * β * F' (fun τ ↦ A τ θ.toCircle) := fun θ ↦ by
    rw [apply_isCircleFactorization_on_circle ho hF' hg hfac θ.toCircle]
    have hcancel : q θ.toCircle * β * (β⁻¹ *
        (∏ τ : Φ, ∏ i : n, ((θ.toCircle : ℂ) ^ o i) ^ u τ i)⁻¹ *
        F (fun τ ↦ TauCeti.Fock.diagTorus ε (fun i ↦ θ.toCircle ^ o i) * g τ)) =
      q θ.toCircle * (β * β⁻¹) *
        (∏ τ : Φ, ∏ i : n, ((θ.toCircle : ℂ) ^ o i) ^ u τ i)⁻¹ *
        F (fun τ ↦ TauCeti.Fock.diagTorus ε (fun i ↦ θ.toCircle ^ o i) * g τ) := by ring
    rw [hcancel, mul_inv_cancel₀ hβ_ne, mul_one]
    ring
  calc ∫ θ : UnitAddCircle,
          F (fun τ : Φ ↦ TauCeti.Fock.diagTorus ε (fun i : n ↦ θ.toCircle ^ o i) * g τ) *
            ((∏ τ : Φ, ∏ i : n, ((θ.toCircle : ℂ) ^ o i) ^ u τ i)⁻¹ * q θ.toCircle)
          ∂AddCircle.haarAddCircle
      = ∫ θ : UnitAddCircle, q θ.toCircle * β * F' (fun τ ↦ A τ θ.toCircle)
          ∂AddCircle.haarAddCircle := integral_congr_ae (ae_of_all _ hint)
    _ = q 0 * β * F' (fun τ ↦ A τ 0) := hmean
    _ = q 0 * (∏ τ : Φ, ((g τ : GL n ℂ) : Matrix n n ℂ).principalMinorProd (u τ)) * F 1 := by
        rw [hcentre]
        congr 2
        exact Finset.prod_congr rfl fun τ _ ↦ (hfac τ).principalMinorProd_eq.symm

/-! ### Global circle mean along analytic paths -/

omit [DecidableEq n] in
/-- The circle weight `θ ↦ χ_u(θ)⁻¹ * q θ` is continuous on `UnitAddCircle` whenever `q` is
continuous on `closedBall 0 1` (in particular, `DiffContOnCl ℂ q (ball 0 1)`). -/
private theorem continuous_circle_weight {o : n → ℤ} {u : Φ → n → ℤ} {q : ℂ → ℂ}
    (hq : DiffContOnCl ℂ q (ball 0 1)) :
    Continuous fun θ : UnitAddCircle ↦
      (∏ τ : Φ, ∏ i : n, ((θ.toCircle : ℂ) ^ o i) ^ u τ i)⁻¹ * q θ.toCircle := by
  let χC (θ : UnitAddCircle) : Circle := ∏ τ : Φ, ∏ i : n, (θ.toCircle ^ o i) ^ u τ i
  have hχC : Continuous χC := continuous_finsetProd univ fun τ _ ↦
    continuous_finsetProd univ fun i _ ↦ (AddCircle.continuous_toCircle.zpow (o i)).zpow (u τ i)
  have hcoe : Continuous fun z : Circle ↦ (z : ℂ) := continuous_subtypeVal
  have hinv : Continuous fun θ : UnitAddCircle ↦
      (∏ τ : Φ, ∏ i : n, ((θ.toCircle : ℂ) ^ o i) ^ u τ i)⁻¹ :=
    (hcoe.comp (continuous_inv.comp hχC)).congr fun θ ↦ by
      simp only [Function.comp_apply, Circle.coe_inv, χC, Circle.coe_prod, Circle.coe_zpow]
  have hq_cont : Continuous fun θ : UnitAddCircle ↦ q θ.toCircle :=
    hq.continuousOn.comp_continuous (continuous_subtypeVal.comp AddCircle.continuous_toCircle)
      fun θ ↦ by rw [closure_ball (0 : ℂ) one_ne_zero, mem_closedBall_zero_iff, Circle.norm_coe]
  exact hinv.mul hq_cont

/-- Along real-analytic matrix paths `c τ`, the weighted circle mean of `F'` is real-analytic on
`ℝ`. -/
private theorem analyticOnNhd_circle_mean_along_path {o : n → ℤ} {u : Φ → n → ℤ} {q : ℂ → ℂ}
    (hq : DiffContOnCl ℂ q (ball 0 1)) {F' : (Φ → Matrix n n ℂ) → ℂ}
    {c : Φ → ℝ → n → n → ℂ} (hc : ∀ τ i j t, AnalyticAt ℝ (fun s ↦ c τ s i j) t)
    (hF' : ∀ (s : Circle) (t : ℝ),
      AnalyticAt ℂ (F' ∘ fun w τ ↦ Matrix.of (w τ))
        (fun τ i j ↦ (Matrix.diagonal (fun a ↦ (s : ℂ) ^ o a) * Matrix.of (c τ t)) i j)) :
    AnalyticOnNhd ℝ (fun t : ℝ ↦ ∫ θ : UnitAddCircle,
      F' (fun τ ↦ Matrix.diagonal (fun a ↦ (θ.toCircle : ℂ) ^ o a) * Matrix.of (c τ t)) *
        ((∏ τ : Φ, ∏ i : n, ((θ.toCircle : ℂ) ^ o i) ^ u τ i)⁻¹ * q θ.toCircle)
      ∂AddCircle.haarAddCircle) Set.univ := by
  open scoped Matrix.Norms.L2Operator in
  let e : (Φ → n → n → ℂ) ≃L[ℂ] (Φ → Matrix n n ℂ) :=
    (LinearEquiv.piCongrRight fun _ : Φ ↦ Matrix.ofLinearEquiv ℂ).toContinuousLinearEquiv
  let φ : UnitAddCircle → (Φ → Matrix n n ℂ) :=
    fun θ _ ↦ Matrix.diagonal fun a : n ↦ (θ.toCircle : ℂ) ^ o a
  have hφ : Continuous φ :=
    continuous_pi fun _ ↦ Continuous.matrix_diagonal <| continuous_pi fun a ↦
      (continuous_subtypeVal.comp (AddCircle.continuous_toCircle.zpow (o a))).congr fun θ ↦
        Circle.coe_zpow θ.toCircle (o a)
  let g : UnitAddCircle → ℂ :=
    fun θ ↦ (∏ τ : Φ, ∏ i : n, ((θ.toCircle : ℂ) ^ o i) ^ u τ i)⁻¹ * q θ.toCircle
  have hg : Integrable g AddCircle.haarAddCircle :=
    (continuous_circle_weight hq).integrable_of_hasCompactSupport
      (HasCompactSupport.of_compactSpace _)
  intro t _
  have hF'_mat : ∀ y ∈ Set.range φ, AnalyticAt ℂ F' (y * fun τ ↦ Matrix.of (c τ t)) := by
    rintro _ ⟨θ, rfl⟩
    have hcomp := (hF' θ.toCircle t).comp (e.symm.toContinuousLinearMap.analyticAt
      (φ θ * fun τ ↦ Matrix.of (c τ t)))
    refine hcomp.congr (Eventually.of_forall fun M ↦ ?_)
    exact congrArg F' (funext fun τ ↦ by ext i j; simp [e])
  have hint : AnalyticAt ℂ (fun M : Φ → Matrix n n ℂ ↦ ∫ θ : UnitAddCircle,
      g θ • F' (φ θ * M) ∂AddCircle.haarAddCircle) (fun τ ↦ Matrix.of (c τ t)) :=
    TauCeti.analyticAt_integral_smul (μ := AddCircle.haarAddCircle)
      (f := fun xy : (Φ → Matrix n n ℂ) × (Φ → Matrix n n ℂ) ↦ F' (xy.2 * xy.1))
      (isCompact_range hφ) hφ Set.mem_range_self
      (fun y hy ↦ (hF'_mat y hy).comp (f := fun xy : _ × _ ↦ xy.2 * xy.1)
        (analyticAt_snd.mul analyticAt_fst)) hg
  have hpath : AnalyticAt ℝ (fun s : ℝ ↦ fun τ : Φ ↦ Matrix.of (c τ s)) t :=
    (e.toContinuousLinearMap.analyticAt _).restrictScalars.comp
      (AnalyticAt.pi fun τ ↦ AnalyticAt.pi fun i ↦ AnalyticAt.pi fun j ↦ hc τ i j t)
  refine (hint.restrictScalars.comp hpath).congr (Eventually.of_forall fun s ↦ ?_)
  exact integral_congr_ae (ae_of_all _ fun θ ↦ by
    simp only [smul_eq_mul, mul_comm (g θ), φ, g, Pi.mul_def])

/-- Along an entrywise real-analytic path in `U(ε)`, the product of principal minors is
real-analytic. -/
private theorem analyticAt_principalMinorProd_along_path {ε : n → ℤˣ}
    {c : ℝ → TauCeti.Fock.unitaryGroup ε}
    (hc : ∀ (i j : n) (t : ℝ), AnalyticAt ℝ (fun s : ℝ ↦ ((c s : GL n ℂ) : Matrix n n ℂ) i j) t)
    (w : n → ℤ) (t : ℝ) :
    AnalyticAt ℝ (fun s : ℝ ↦ ((c s : GL n ℂ) : Matrix n n ℂ).principalMinorProd w) t := by
  have han : AnalyticAt ℂ (fun M : n → n → ℂ ↦ (Matrix.of M).principalMinorProd w)
      (fun i j ↦ ((c t : GL n ℂ) : Matrix n n ℂ) i j) :=
    Matrix.analyticAt_principalMinorProd
      (fun a b ↦ ContinuousLinearMap.analyticAt
        ((ContinuousLinearMap.proj b).comp (ContinuousLinearMap.proj a :
          (n → n → ℂ) →L[ℂ] (n → ℂ))) _)
      (Matrix.GeneralLinearGroup.det_ne_zero (c t : GL n ℂ)) w
  exact han.restrictScalars.comp (f := fun s i j ↦ ((c s : GL n ℂ) : Matrix n n ℂ) i j)
    (AnalyticAt.pi fun i ↦ AnalyticAt.pi fun j ↦ hc i j t)

/-- Near `t = 0`, the circle mean identity holds along entrywise real-analytic paths starting at
`1`, by local circle factorizations (`eventually_exists_isCircleFactorization`). -/
private theorem eventually_circle_mean_along_path {ε ε' : n → ℤˣ} {o : n → ℤ} {u : Φ → n → ℤ}
    {F : (Φ → TauCeti.Fock.unitaryGroup ε) → ℂ} {F' : (Φ → Matrix n n ℂ) → ℂ}
    (ho : Function.Injective o)
    (hF' : ∀ (h : Φ → TauCeti.Fock.unitaryGroup ε) (b : Φ → TauCeti.blockTriangularGroup ℂ o),
      (∀ τ : Φ, ((h τ : GL n ℂ) : Matrix n n ℂ) ∈ TauCeti.Fock.blockDiagonalSubalgebra ε' ∧
        ((b τ : GL n ℂ) : Matrix n n ℂ) ∈ TauCeti.Fock.blockDiagonalSubalgebra ε') →
      let z : Φ → Matrix n n ℂ := fun τ ↦ ((h τ : GL n ℂ) : Matrix n n ℂ) *
        ((b τ : GL n ℂ) : Matrix n n ℂ)
      AnalyticAt ℂ (F' ∘ fun w τ ↦ Matrix.of (w τ)) (fun τ i j ↦ z τ i j) ∧
        F' z = (∏ τ : Φ, Matrix.diagChar (u τ) ((b τ : GL n ℂ) : Matrix n n ℂ)) * F h)
    (hu : ∀ τ : Φ, TauCeti.IsKDominant ε' o (u τ))
    {c : Φ → ℝ → TauCeti.Fock.unitaryGroup ε}
    (hc0 : ∀ τ, c τ 0 = 1)
    (hcan : ∀ τ i j t, AnalyticAt ℝ (fun s ↦ ((c τ s : GL n ℂ) : Matrix n n ℂ) i j) t)
    (hcmem : ∀ τ t, ((c τ t : GL n ℂ) : Matrix n n ℂ) ∈ TauCeti.Fock.blockDiagonalSubalgebra ε')
    {q : ℂ → ℂ} (hq : DiffContOnCl ℂ q (ball 0 1)) :
    ∀ᶠ t : ℝ in 𝓝 0,
      ∫ θ : UnitAddCircle,
          F (fun τ : Φ ↦ TauCeti.Fock.diagTorus ε (fun i : n ↦ θ.toCircle ^ o i) * c τ t) *
            ((∏ τ : Φ, ∏ i : n, ((θ.toCircle : ℂ) ^ o i) ^ u τ i)⁻¹ * q θ.toCircle)
          ∂AddCircle.haarAddCircle =
        q 0 * (∏ τ : Φ, ((c τ t : GL n ℂ) : Matrix n n ℂ).principalMinorProd (u τ)) * F 1 := by
  have hat1 :
      AnalyticAt ℂ (F' ∘ fun w τ ↦ Matrix.of (w τ)) (fun _ i j ↦ (1 : Matrix n n ℂ) i j) := by
    simpa using (hF' 1 1 fun _ ↦ ⟨one_mem _, one_mem _⟩).1
  obtain ⟨T, V, hV, hVan⟩ :
      ∃ (T : Finset Φ) (V : Φ → Set (n → n → ℂ)),
        (∀ τ, V τ ∈ 𝓝 (fun i j ↦ (1 : Matrix n n ℂ) i j)) ∧
        Set.pi (T : Set Φ) V ⊆ {w | AnalyticAt ℂ (F' ∘ fun z τ ↦ Matrix.of (z τ)) w} :=
    mem_pi'.1 (nhds_pi.ge hat1.eventually_analyticAt)
  have hfac_near (τ : Φ) : ∀ᶠ t in 𝓝 (0 : ℝ),
      ∃ (A : ℂ → Matrix n n ℂ) (b : GL n ℂ),
        IsCircleFactorization ε' o (u τ) ((c τ t : GL n ℂ) : Matrix n n ℂ) A b ∧
        ∀ s ∈ closedBall (0 : ℂ) 1, (fun i j ↦ A s i j) ∈ V τ := by
    have hVmat : (fun M : Matrix n n ℂ ↦ fun i j ↦ M i j) ⁻¹' V τ ∈ 𝓝 (1 : Matrix n n ℂ) :=
      (continuous_pi fun i ↦ continuous_pi fun j ↦
        continuous_apply_apply i j).continuousAt.preimage_mem_nhds (hV τ)
    have hct : Tendsto (fun t : ℝ ↦ ((c τ t : GL n ℂ) : Matrix n n ℂ)) (𝓝 0) (𝓝 1) := by
      rw [Matrix.tendsto_iff_tendsto_apply]
      intro i j
      simpa [hc0 τ] using (hcan τ i j 0).continuousAt.tendsto
    filter_upwards [hct.eventually (eventually_exists_isCircleFactorization ho (hu τ) hVmat)]
      with t ht using ht (hcmem τ t)
  filter_upwards [eventually_all.2 hfac_near] with t ht
  choose A b hfac hAmem using ht
  have hA_an : AnalyticOnNhd ℂ (fun s ↦ F' (fun τ ↦ A τ s)) (closedBall 0 1) := fun s hs ↦
    (hVan fun τ _ ↦ hAmem τ s hs).comp (f := fun z τ i j ↦ A τ z i j)
      (AnalyticAt.pi fun τ ↦ AnalyticAt.pi fun i ↦ AnalyticAt.pi fun j ↦ (hfac τ).analyticAt i j s)
  exact integral_haarAddCircle_eq_mul_prod_principalMinorProd_mul_of_isCircleFactorization ho
    (fun h b hmem ↦ (hF' h b hmem).2) (fun τ ↦ hcmem τ t) hfac
    (hA_an.differentiableOn.diffContOnCl_ball subset_rfl) hq

/-- **Circle mean of a holomorphic function of weight `u`.** Let `o` be injective, `ε'` an
arbitrary sign vector, `u τ` `K`-dominant for `ε'` and `o`, `F` holomorphic of weight `u` (variant
with `ε'`), `g τ` `ε'`-block-diagonal, and `q` in `DiffContOnCl ℂ q (ball 0 1)`. Writing
`χ_u(s) = ∏ τ, ∏ i, ((s : ℂ) ^ o i) ^ u τ i`, the Haar-probability average over `UnitAddCircle` of
`F (diag (θ ^ o) * g) * (χ_u(θ)⁻¹ * q θ)` equals `q 0 * (∏ τ, m_{u τ}(g τ)) * F 1`. -/
theorem IsHolOfWeight.integral_haarAddCircle_eq_mul_prod_principalMinorProd_mul {ε ε' : n → ℤˣ}
    {o : n → ℤ} {u : Φ → n → ℤ} {F : (Φ → TauCeti.Fock.unitaryGroup ε) → ℂ}
    (ho : Function.Injective o) (hF : IsHolOfWeight ε o u F ε')
    (hu : ∀ τ : Φ, TauCeti.IsKDominant ε' o (u τ))
    {g : Φ → TauCeti.Fock.unitaryGroup ε}
    (hg : ∀ τ : Φ, ((g τ : GL n ℂ) : Matrix n n ℂ) ∈ TauCeti.Fock.blockDiagonalSubalgebra ε')
    {q : ℂ → ℂ} (hq : DiffContOnCl ℂ q (ball 0 1)) :
    ∫ θ : UnitAddCircle,
        F (fun τ : Φ ↦ TauCeti.Fock.diagTorus ε (fun i : n ↦ θ.toCircle ^ o i) * g τ) *
          ((∏ τ : Φ, ∏ i : n, ((θ.toCircle : ℂ) ^ o i) ^ u τ i)⁻¹ * q θ.toCircle)
        ∂AddCircle.haarAddCircle =
      q 0 * (∏ τ : Φ, ((g τ : GL n ℂ) : Matrix n n ℂ).principalMinorProd (u τ)) * F 1 := by
  choose c hc0 hc1 hcan hcmem using fun τ : Φ ↦ exists_entrywise_analytic_path (g τ) (hg τ)
  obtain ⟨F', hF'⟩ := isHolOfWeight_iff.1 hF
  have hon (s : Circle) (t : ℝ) :
      AnalyticAt ℂ (F' ∘ fun w τ ↦ Matrix.of (w τ))
        (fun τ i j ↦ (Matrix.diagonal (fun a ↦ (s : ℂ) ^ o a) *
          ((c τ t : GL n ℂ) : Matrix n n ℂ)) i j) ∧
      F' (fun τ ↦ Matrix.diagonal (fun a ↦ (s : ℂ) ^ o a) * ((c τ t : GL n ℂ) : Matrix n n ℂ)) =
        F (fun τ ↦ TauCeti.Fock.diagTorus ε (fun i ↦ s ^ o i) * c τ t) := by
    have h1 := hF' (fun τ ↦ TauCeti.Fock.diagTorus ε (fun i ↦ s ^ o i) * c τ t) 1 fun τ ↦
      ⟨by
        simp only [Subgroup.coe_mul, Units.val_mul, TauCeti.Fock.val_diagTorus]
        exact mul_mem (TauCeti.Fock.diagonal_mem_blockDiagonalSubalgebra ε' _) (hcmem τ t),
        one_mem _⟩
    simpa [TauCeti.Fock.val_diagTorus, Matrix.diagChar_one] using h1
  let lhs (t : ℝ) : ℂ :=
    ∫ θ : UnitAddCircle,
      F' (fun τ ↦ Matrix.diagonal (fun a ↦ (θ.toCircle : ℂ) ^ o a) *
        ((c τ t : GL n ℂ) : Matrix n n ℂ)) *
        ((∏ τ : Φ, ∏ i : n, ((θ.toCircle : ℂ) ^ o i) ^ u τ i)⁻¹ * q θ.toCircle)
      ∂AddCircle.haarAddCircle
  let rhs (t : ℝ) : ℂ :=
    q 0 * (∏ τ : Φ, ((c τ t : GL n ℂ) : Matrix n n ℂ).principalMinorProd (u τ)) * F 1
  suffices hpath : lhs = rhs by
    simpa only [lhs, rhs, (hon _ _).2, hc1] using congrFun hpath 1
  have hlhs_an : AnalyticOnNhd ℝ lhs Set.univ :=
    analyticOnNhd_circle_mean_along_path hq hcan fun s t ↦ (hon s t).1
  have hrhs_an : AnalyticOnNhd ℝ rhs Set.univ := fun t _ ↦
    (analyticAt_const.mul (Finset.analyticAt_fun_prod univ fun τ _ ↦
      analyticAt_principalMinorProd_along_path (hcan τ) (u τ) t)).mul analyticAt_const
  refine hlhs_an.eq_of_eventuallyEq hrhs_an (z₀ := 0) ?_
  filter_upwards [eventually_circle_mean_along_path ho hF' hu hc0 hcan hcmem hq] with t ht
  simpa only [lhs, rhs, (hon _ _).2] using ht

/-! ### Reproducing formula on `K_ε` -/

omit [Fintype Φ] in
/-- Left multiplication by `diagTorusK ε (θ ^ o)` averages `F k * conj (m_w k)` to
`conj (m_w k) * m_w k * F 1`. -/
private theorem circle_mean_mul_conj_principalMinorProd {ε : n → ℤˣ} {o : n → ℤ} {w : n → ℤ}
    {F : (Unit → TauCeti.Fock.unitaryGroup ε) → ℂ} (ho : Function.Injective o)
    (hw : TauCeti.IsKDominant ε o w) (hF : IsHolOfWeight ε o (fun _ : Unit ↦ w) F ε)
    (k : TauCeti.Fock.maxCompact ε) :
    ∫ θ : UnitAddCircle,
        F (fun _ : Unit ↦
          ⟨((TauCeti.Fock.diagTorusK ε (fun i ↦ θ.toCircle ^ o i) * k :
              TauCeti.Fock.maxCompact ε) : GL n ℂ),
            TauCeti.Fock.maxCompact_le_unitaryGroup ε (TauCeti.Fock.diagTorusK ε _ * k).property⟩) *
          conj ((((TauCeti.Fock.diagTorusK ε (fun i ↦ θ.toCircle ^ o i) * k :
              TauCeti.Fock.maxCompact ε) : GL n ℂ) : Matrix n n ℂ).principalMinorProd w)
        ∂AddCircle.haarAddCircle =
      conj (((k : GL n ℂ) : Matrix n n ℂ).principalMinorProd w) *
        ((k : GL n ℂ) : Matrix n n ℂ).principalMinorProd w * F 1 := by
  let T (θ : UnitAddCircle) : TauCeti.Fock.maxCompact ε :=
    TauCeti.Fock.diagTorusK ε fun i ↦ θ.toCircle ^ o i
  have hk_mem : ((k : GL n ℂ) : Matrix n n ℂ) ∈ TauCeti.Fock.blockDiagonalSubalgebra ε :=
    (TauCeti.Fock.mem_maxCompact_iff_mem_blockDiagonalSubalgebra ε
      (TauCeti.Fock.maxCompact_le_unitaryGroup ε k.property)).1 k.property
  have hconj (θ : UnitAddCircle) :
      conj ((((T θ * k : TauCeti.Fock.maxCompact ε) : GL n ℂ) : Matrix n n ℂ).principalMinorProd
          w) =
        (∏ i : n, ((θ.toCircle : ℂ) ^ o i) ^ w i)⁻¹ *
          conj (((k : GL n ℂ) : Matrix n n ℂ).principalMinorProd w) := by
    have hval : (((T θ * k : TauCeti.Fock.maxCompact ε) : GL n ℂ) : Matrix n n ℂ) =
        Matrix.diagonal (fun i ↦ ((θ.toCircle ^ o i : Circle) : ℂ)) *
          ((k : GL n ℂ) : Matrix n n ℂ) := by
      simp [T, TauCeti.Fock.diagTorusK_val, Circle.coe_zpow]
    have hconj_prod :
        conj (∏ i : n, ((θ.toCircle ^ o i : Circle) : ℂ) ^ w i) =
          (∏ i : n, ((θ.toCircle ^ o i : Circle) : ℂ) ^ w i)⁻¹ := by
      simpa only [Circle.coe_zpow] using
        Circle.starRingEnd_prod_coe univ fun i : n ↦ (θ.toCircle ^ o i) ^ w i
    rw [hval, principalMinorProd_diagonal_circle_mul, map_mul, hconj_prod]
    simp only [Circle.coe_zpow]
  have hcoe (θ : UnitAddCircle) :
      (fun _ : Unit ↦
        (⟨((T θ * k : TauCeti.Fock.maxCompact ε) : GL n ℂ),
          TauCeti.Fock.maxCompact_le_unitaryGroup ε (T θ * k).property⟩ :
          TauCeti.Fock.unitaryGroup ε)) =
        fun _ : Unit ↦ TauCeti.Fock.diagTorus ε (fun i ↦ θ.toCircle ^ o i) *
          ⟨k.val, TauCeti.Fock.maxCompact_le_unitaryGroup ε k.property⟩ := by
    ext _ i j
    simp [T, TauCeti.Fock.diagTorusK_val, TauCeti.Fock.val_diagTorus]
  have hmean := hF.integral_haarAddCircle_eq_mul_prod_principalMinorProd_mul ho (fun _ ↦ hw)
    (g := fun _ ↦ ⟨k.val, TauCeti.Fock.maxCompact_le_unitaryGroup ε k.property⟩) (fun _ ↦ hk_mem)
    (q := fun _ ↦ conj (((k : GL n ℂ) : Matrix n n ℂ).principalMinorProd w)) diffContOnCl_const
  simp only [Fintype.prod_unique] at hmean
  refine (integral_congr_ae (ae_of_all _ fun θ ↦ ?_)).trans hmean
  exact congrArg₂ (· * ·) (congrArg F (hcoe θ)) (hconj θ)

/-- **Reproducing formula on `K_ε` (Schur orthogonality).** Let `o` be injective, `w : n → ℤ` be
`K`-dominant for `ε` and `o`, and `F` on `Unit → U(ε)` be holomorphic of weight `w` with block
restriction `ε`. Then the integral of `F k * conj (m_w k)` over the maximal compact subgroup
`K_ε = TauCeti.Fock.maxCompact ε` with respect to its Haar probability measure
`TauCeti.haarProb (TauCeti.Fock.maxCompact ε)` equals `TauCeti.Fock.kTypeNormSq ε w * F 1`. -/
theorem IsHolOfWeight.integral_mul_conj_principalMinorProd {ε : n → ℤˣ} {o : n → ℤ}
    {w : n → ℤ} {F : (Unit → TauCeti.Fock.unitaryGroup ε) → ℂ} (ho : Function.Injective o)
    (hw : TauCeti.IsKDominant ε o w) (hF : IsHolOfWeight ε o (fun _ : Unit ↦ w) F ε) :
    ∫ k : TauCeti.Fock.maxCompact ε,
        F (fun _ : Unit ↦ ⟨k.val, TauCeti.Fock.maxCompact_le_unitaryGroup ε k.property⟩) *
          conj (((k : GL n ℂ) : Matrix n n ℂ).principalMinorProd w)
        ∂TauCeti.haarProb (TauCeti.Fock.maxCompact ε) =
      (TauCeti.Fock.kTypeNormSq ε w : ℂ) * F 1 := by
  let ιK : TauCeti.Fock.maxCompact ε → Unit → TauCeti.Fock.unitaryGroup ε :=
    fun k _ ↦ ⟨k.val, TauCeti.Fock.maxCompact_le_unitaryGroup ε k.property⟩
  have hF_cont : Continuous (F ∘ ιK) :=
    hF.continuousOn_blockDiagonalSubalgebra.comp_continuous
      (continuous_pi fun _ ↦ continuous_subtypeVal.subtype_mk _) fun k _ ↦
        (TauCeti.Fock.mem_maxCompact_iff_mem_blockDiagonalSubalgebra ε
          (TauCeti.Fock.maxCompact_le_unitaryGroup ε k.property)).1 k.property
  let T (θ : UnitAddCircle) : TauCeti.Fock.maxCompact ε :=
    TauCeti.Fock.diagTorusK ε fun i ↦ θ.toCircle ^ o i
  have hT_cont : Continuous T := continuous_circle_diagTorusK ε o
  have hint_cont : Continuous fun k : TauCeti.Fock.maxCompact ε ↦
      F (ιK k) * conj (((k : GL n ℂ) : Matrix n n ℂ).principalMinorProd w) :=
    hF_cont.mul (Complex.continuous_conj.comp
      (TauCeti.Fock.continuous_principalMinorProd_maxCompact ε w))
  refine (MeasureTheory.integral_eq_of_probability_mean (ν := AddCircle.haarAddCircle)
    (T := fun θ k ↦ T θ * k)
    ((hT_cont.comp continuous_fst).mul continuous_snd).measurable
    (ae_of_all _ fun θ ↦ (measurePreserving_mul_left _ (T θ)).map_eq)
    (hint_cont.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _))
    (ae_of_all _ (circle_mean_mul_conj_principalMinorProd ho hw hF))).trans ?_
  rw [integral_mul_const, TauCeti.Fock.kTypeNormSq_def, ← integral_complex_ofReal]
  congr 1
  refine integral_congr_ae (ae_of_all _ fun k ↦ ?_)
  dsimp only
  rw [Complex.conj_mul', Complex.ofReal_pow]

/-! ### Model function circle mean, reproducing formula, and uniqueness -/

/-- Left translation by `diag (θ ^ o)` multiplies `∏ τ, m_{v τ}(h τ)` by the character of `v`,
cancelling against `(χ (u + v) θ)⁻¹`. -/
private theorem circle_shift_cancel {ε : n → ℤˣ} {o : n → ℤ} (u v : Φ → n → ℤ)
    (h : Φ → TauCeti.Fock.unitaryGroup ε) (θ : UnitAddCircle) :
    (∏ τ : Φ, ((((fun _ : Φ ↦ TauCeti.Fock.diagTorus ε fun i : n ↦ θ.toCircle ^ o i) * h) τ :
          GL n ℂ) : Matrix n n ℂ).principalMinorProd (v τ)) *
        (∏ τ : Φ, ∏ i : n, ((θ.toCircle : ℂ) ^ o i) ^ (u + v) τ i)⁻¹ =
      (∏ τ : Φ, ∏ i : n, ((θ.toCircle : ℂ) ^ o i) ^ u τ i)⁻¹ *
        ∏ τ : Φ, ((h τ : GL n ℂ) : Matrix n n ℂ).principalMinorProd (v τ) := by
  let d : Matrix n n ℂ := Matrix.diagonal fun i : n ↦ ((θ.toCircle ^ o i : Circle) : ℂ)
  have hd_char (w : Φ → n → ℤ) :
      ∏ τ : Φ, Matrix.diagChar (w τ) d = ∏ τ : Φ, ∏ i : n, ((θ.toCircle : ℂ) ^ o i) ^ w τ i := by
    simp [d, Matrix.diagChar_def, Circle.coe_zpow]
  have hrot :
      (∏ τ : Φ, ((((fun _ : Φ ↦ TauCeti.Fock.diagTorus ε fun i : n ↦ θ.toCircle ^ o i) * h) τ :
            GL n ℂ) : Matrix n n ℂ).principalMinorProd (v τ)) =
        (∏ τ : Φ, Matrix.diagChar (v τ) d) *
          ∏ τ : Φ, ((h τ : GL n ℂ) : Matrix n n ℂ).principalMinorProd (v τ) := by
    rw [← Finset.prod_mul_distrib]
    refine Finset.prod_congr rfl fun τ _ ↦ ?_
    have hval : ((((fun _ : Φ ↦ TauCeti.Fock.diagTorus ε fun i : n ↦ θ.toCircle ^ o i) * h) τ :
          GL n ℂ) : Matrix n n ℂ) = d * ((h τ : GL n ℂ) : Matrix n n ℂ) := by
      simp [d, TauCeti.Fock.val_diagTorus, Circle.coe_zpow]
    rw [hval, principalMinorProd_diagonal_circle_mul]
    simp [d, Matrix.diagChar_def]
  have hadd : (∏ τ : Φ, Matrix.diagChar ((u + v) τ) d) =
      (∏ τ : Φ, Matrix.diagChar (u τ) d) * (∏ τ : Φ, Matrix.diagChar (v τ) d) := by
    rw [← Finset.prod_mul_distrib]
    exact Finset.prod_congr rfl fun τ _ ↦ Matrix.diagChar_add fun i ↦ by
      simp [d, Circle.coe_ne_zero]
  have hne : (∏ τ : Φ, Matrix.diagChar (v τ) d) ≠ 0 := by
    rw [hd_char]
    exact torusChar_ne_zero θ.toCircle o v
  rw [← hd_char (u + v), ← hd_char u, hrot, hadd, mul_inv]
  calc (∏ τ : Φ, Matrix.diagChar (v τ) d) *
          (∏ τ : Φ, ((h τ : GL n ℂ) : Matrix n n ℂ).principalMinorProd (v τ)) *
          ((∏ τ : Φ, Matrix.diagChar (u τ) d)⁻¹ * (∏ τ : Φ, Matrix.diagChar (v τ) d)⁻¹)
      = ((∏ τ : Φ, Matrix.diagChar (v τ) d) * (∏ τ : Φ, Matrix.diagChar (v τ) d)⁻¹) *
          (∏ τ : Φ, Matrix.diagChar (u τ) d)⁻¹ *
          ∏ τ : Φ, ((h τ : GL n ℂ) : Matrix n n ℂ).principalMinorProd (v τ) := by ring
    _ = (∏ τ : Φ, Matrix.diagChar (u τ) d)⁻¹ *
          ∏ τ : Φ, ((h τ : GL n ℂ) : Matrix n n ℂ).principalMinorProd (v τ) := by
        rw [mul_inv_cancel₀ hne, one_mul]

/-- **Circle mean for the model function `holMinorsPi`.** Let `o` be positive-first for `ε`, let
each `u τ` be `K`-dominant for `ε` and `o`, and let `F` be holomorphic of weight `u`. Writing
`χ_u(s) = ∏ τ, ∏ i, ((s : ℂ) ^ o i) ^ u τ i`, the Haar-probability average over `UnitAddCircle` of
`F (diag (θ ^ o) * h) * χ_u(θ)⁻¹` equals `holMinorsPi ε u h * F 1`. -/
theorem IsHolOfWeight.integral_haarAddCircle_eq_holMinorsPi_mul {ε : n → ℤˣ} {o : n → ℤ}
    {u : Φ → n → ℤ} {F : (Φ → TauCeti.Fock.unitaryGroup ε) → ℂ} (ho : IsPosFirstOrder ε o)
    (hu : ∀ τ : Φ, TauCeti.IsKDominant ε o (u τ)) (hF : IsHolOfWeight ε o u F)
    (h : Φ → TauCeti.Fock.unitaryGroup ε) :
    ∫ θ : UnitAddCircle,
        F ((fun _ : Φ ↦ TauCeti.Fock.diagTorus ε fun i : n ↦ θ.toCircle ^ o i) * h) *
          (∏ τ : Φ, ∏ i : n, ((θ.toCircle : ℂ) ^ o i) ^ u τ i)⁻¹
        ∂AddCircle.haarAddCircle =
      holMinorsPi ε u h * F 1 := by
  have ho_inj : Function.Injective o := (isPosFirstOrder_iff.1 ho).1
  let c (τ : Φ) (i : n) : ℤ := if ε i = 1 then 2 * ∑ j : n, |u τ j| else 0
  let D : (Φ → TauCeti.Fock.unitaryGroup ε) → ℂ :=
    fun g ↦ ∏ τ : Φ, ((g τ : GL n ℂ) : Matrix n n ℂ).principalMinorProd (c τ)
  have hden : IsHolOfWeight ε o c D := by
    simpa only [Matrix.one_mul] using
      isHolOfWeight_principalMinorProd (ε := ε) (ε' := 1) (u := c) ho_inj
        (fun τ ↦ (ho.isKDominant_shift (hu τ)).2) isUnit_one
  let r (θ : UnitAddCircle) : Φ → TauCeti.Fock.unitaryGroup ε :=
    fun _ ↦ TauCeti.Fock.diagTorus ε fun i : n ↦ θ.toCircle ^ o i
  have hmean_raw :=
    (hF.mul ho_inj hden).integral_haarAddCircle_eq_mul_prod_principalMinorProd_mul ho_inj
      (fun τ ↦ (ho.isKDominant_shift (hu τ)).1) (g := h) (fun _ ↦ by simp) (q := fun _ ↦ 1)
      diffContOnCl_const
  have hmean :
      ∫ θ : UnitAddCircle,
          F (r θ * h) * D (r θ * h) *
            (∏ τ : Φ, ∏ i : n, ((θ.toCircle : ℂ) ^ o i) ^ (u + c) τ i)⁻¹
          ∂AddCircle.haarAddCircle =
        (∏ τ : Φ, ((h τ : GL n ℂ) : Matrix n n ℂ).principalMinorProd (u τ + c τ)) * F 1 := by
    calc ∫ θ : UnitAddCircle,
            F (r θ * h) * D (r θ * h) *
              (∏ τ : Φ, ∏ i : n, ((θ.toCircle : ℂ) ^ o i) ^ (u + c) τ i)⁻¹
            ∂AddCircle.haarAddCircle
        = ∫ θ : UnitAddCircle,
            ((F * D) fun τ ↦ TauCeti.Fock.diagTorus ε (fun i ↦ θ.toCircle ^ o i) * h τ) *
              ((∏ τ : Φ, ∏ i : n, ((θ.toCircle : ℂ) ^ o i) ^ (u + c) τ i)⁻¹ * 1)
            ∂AddCircle.haarAddCircle :=
          integral_congr_ae (ae_of_all _ fun θ ↦ by simp only [r, Pi.mul_def, mul_one])
      _ = 1 * (∏ τ : Φ, ((h τ : GL n ℂ) : Matrix n n ℂ).principalMinorProd ((u + c) τ)) *
            (F * D) 1 := hmean_raw
      _ = (∏ τ : Φ, ((h τ : GL n ℂ) : Matrix n n ℂ).principalMinorProd (u τ + c τ)) * F 1 := by
          simp [D, Pi.add_def]
  have hden_ne : D h ≠ 0 :=
    Finset.prod_ne_zero_iff.2 fun τ _ ↦ principalMinorProd_ite_ne_zero ε (h τ)
      (mul_nonneg zero_le_two (Finset.sum_nonneg fun j _ ↦ abs_nonneg (u τ j)))
  rw [holMinorsPi_eq_div, div_mul_eq_mul_div, eq_div_iff hden_ne, ← hmean, ← integral_mul_const]
  refine integral_congr_ae (ae_of_all _ fun θ ↦ ?_)
  dsimp only [D, r]
  rw [mul_assoc (F _), mul_assoc (F _), ← circle_shift_cancel u c h θ]

/-- **Reproducing formula for `holMinorsPi`.** Let `o` be positive-first for `ε`, `u τ` be
`K`-dominant for `ε` and `o`, `F` be holomorphic of weight `u`, and `μ` be any s-finite
left-invariant measure on `U(ε)^Φ`. If `F * conj (holMinorsPi ε u)` is `μ`-integrable, then its
integral equals `(∫ h, ‖holMinorsPi ε u h‖ ^ 2 ∂μ) * F 1`. -/
theorem IsHolOfWeight.integral_mul_conj_holMinorsPi {ε : n → ℤˣ} {o : n → ℤ} {u : Φ → n → ℤ}
    {F : (Φ → TauCeti.Fock.unitaryGroup ε) → ℂ}
    [MeasurableSpace (Φ → TauCeti.Fock.unitaryGroup ε)]
    [BorelSpace (Φ → TauCeti.Fock.unitaryGroup ε)]
    {μ : Measure (Φ → TauCeti.Fock.unitaryGroup ε)} [SFinite μ] [μ.IsMulLeftInvariant]
    (ho : IsPosFirstOrder ε o) (hu : ∀ τ : Φ, TauCeti.IsKDominant ε o (u τ))
    (hF : IsHolOfWeight ε o u F)
    (hF_int : Integrable (fun h ↦ F h * conj (holMinorsPi ε u h)) μ) :
    ∫ h, F h * conj (holMinorsPi ε u h) ∂μ =
      ((∫ h, ‖holMinorsPi ε u h‖ ^ 2 ∂μ : ℝ) : ℂ) * F 1 := by
  let r (θ : UnitAddCircle) : Φ → TauCeti.Fock.unitaryGroup ε :=
    fun _ ↦ TauCeti.Fock.diagTorus ε fun i : n ↦ θ.toCircle ^ o i
  have hr_cont : Continuous r := continuous_pi fun _ ↦ continuous_circle_diagTorus ε o
  rw [← integral_complex_ofReal, ← integral_mul_const]
  refine MeasureTheory.integral_eq_of_probability_mean (ν := AddCircle.haarAddCircle)
    (T := fun θ h ↦ r θ * h) ((hr_cont.comp continuous_fst).mul continuous_snd).measurable
    (ae_of_all _ fun θ ↦ (measurePreserving_mul_left μ (r θ)).map_eq) hF_int
    (ae_of_all _ fun h ↦ ?_)
  have hrot (θ : UnitAddCircle) :
      conj (holMinorsPi ε u (r θ * h)) =
        (∏ τ : Φ, ∏ i : n, ((θ.toCircle : ℂ) ^ o i) ^ u τ i)⁻¹ * conj (holMinorsPi ε u h) := by
    have hconj_chi :
        conj (∏ τ : Φ, ∏ i : n, ((θ.toCircle ^ o i : Circle) : ℂ) ^ u τ i) =
          (∏ τ : Φ, ∏ i : n, ((θ.toCircle ^ o i : Circle) : ℂ) ^ u τ i)⁻¹ := by
      simpa only [Circle.coe_prod, Circle.coe_zpow] using
        Circle.starRingEnd_prod_coe univ fun τ : Φ ↦ ∏ i : n, (θ.toCircle ^ o i) ^ u τ i
    rw [holMinorsPi_diagTorus_mul, map_mul, hconj_chi]
    simp only [Circle.coe_zpow]
  calc ∫ θ : UnitAddCircle, F (r θ * h) * conj (holMinorsPi ε u (r θ * h))
        ∂AddCircle.haarAddCircle
      = (∫ θ : UnitAddCircle, F (r θ * h) *
          (∏ τ : Φ, ∏ i : n, ((θ.toCircle : ℂ) ^ o i) ^ u τ i)⁻¹ ∂AddCircle.haarAddCircle) *
            conj (holMinorsPi ε u h) := by
        simp only [hrot, ← mul_assoc, integral_mul_const]
    _ = holMinorsPi ε u h * F 1 * conj (holMinorsPi ε u h) := by
        rw [hF.integral_haarAddCircle_eq_holMinorsPi_mul ho hu]
    _ = ((‖holMinorsPi ε u h‖ ^ 2 : ℝ) : ℂ) * F 1 := by
        rw [mul_right_comm, Complex.mul_conj', Complex.ofReal_pow]

/-- **Uniqueness under left diagonal-torus equivariance.** If `o` is positive-first for `ε`, each
`u τ` is `K`-dominant for `ε` and `o`, `F` is holomorphic of weight `u`, and left multiplication of
`h` by `diagTorus ε (t τ)` multiplies `F h` by `∏ τ, ∏ i, (t τ i : ℂ) ^ u τ i`, then
`F h = holMinorsPi ε u h * F 1`. -/
theorem IsHolOfWeight.eq_holMinorsPi_mul_of_diagTorus_mul {ε : n → ℤˣ} {o : n → ℤ} {u : Φ → n → ℤ}
    {F : (Φ → TauCeti.Fock.unitaryGroup ε) → ℂ} (ho : IsPosFirstOrder ε o)
    (hu : ∀ τ : Φ, TauCeti.IsKDominant ε o (u τ)) (hF : IsHolOfWeight ε o u F)
    {h : Φ → TauCeti.Fock.unitaryGroup ε}
    (hleft : ∀ t : Φ → n → Circle,
      F ((fun τ ↦ TauCeti.Fock.diagTorus ε (t τ)) * h) =
        (∏ τ : Φ, ∏ i : n, (t τ i : ℂ) ^ u τ i) * F h) :
    F h = holMinorsPi ε u h * F 1 := by
  have hconst (θ : UnitAddCircle) :
      F ((fun _ : Φ ↦ TauCeti.Fock.diagTorus ε fun i : n ↦ θ.toCircle ^ o i) * h) *
        (∏ τ : Φ, ∏ i : n, ((θ.toCircle : ℂ) ^ o i) ^ u τ i)⁻¹ = F h := by
    rw [hleft (fun _ i ↦ θ.toCircle ^ o i)]
    simp only [Circle.coe_zpow]
    rw [mul_right_comm, mul_inv_cancel₀ (torusChar_ne_zero θ.toCircle o u), one_mul]
  calc F h = ∫ _ : UnitAddCircle, F h ∂AddCircle.haarAddCircle := by simp
    _ = ∫ θ : UnitAddCircle,
          F ((fun _ : Φ ↦ TauCeti.Fock.diagTorus ε fun i : n ↦ θ.toCircle ^ o i) * h) *
            (∏ τ : Φ, ∏ i : n, ((θ.toCircle : ℂ) ^ o i) ^ u τ i)⁻¹
          ∂AddCircle.haarAddCircle := by
        simp only [hconst]
    _ = holMinorsPi ε u h * F 1 := hF.integral_haarAddCircle_eq_holMinorsPi_mul ho hu h

/-- **Uniqueness under Hermitian symmetry.** If `o` is positive-first for `ε`, each `u τ` is
`K`-dominant for `ε` and `o`, `F` is holomorphic of weight `u`, and `F g⁻¹ = conj (F g)` for all
`g ∈ U(ε)^Φ`, then `F h = holMinorsPi ε u h * F 1`. -/
theorem IsHolOfWeight.eq_holMinorsPi_mul {ε : n → ℤˣ} {o : n → ℤ} {u : Φ → n → ℤ}
    {F : (Φ → TauCeti.Fock.unitaryGroup ε) → ℂ} (ho : IsPosFirstOrder ε o)
    (hu : ∀ τ : Φ, TauCeti.IsKDominant ε o (u τ)) (hF : IsHolOfWeight ε o u F)
    (hF_inv : ∀ g : Φ → TauCeti.Fock.unitaryGroup ε, F g⁻¹ = conj (F g))
    (h : Φ → TauCeti.Fock.unitaryGroup ε) :
    F h = holMinorsPi ε u h * F 1 := by
  refine hF.eq_holMinorsPi_mul_of_diagTorus_mul ho hu fun t ↦ ?_
  let d : Φ → TauCeti.Fock.unitaryGroup ε := fun τ ↦ TauCeti.Fock.diagTorus ε (t τ)
  have hd_inv : d⁻¹ = fun τ ↦ TauCeti.Fock.diagTorus ε fun i ↦ (t τ i)⁻¹ := by
    ext τ i j
    simp [d, ← map_inv]
  have hconj_chi :
      conj (∏ τ : Φ, ∏ i : n, (((t τ i)⁻¹ : Circle) : ℂ) ^ u τ i) =
        ∏ τ : Φ, ∏ i : n, (t τ i : ℂ) ^ u τ i := by
    have h := Circle.starRingEnd_prod_coe univ fun τ : Φ ↦ ∏ i : n, (t τ i)⁻¹ ^ u τ i
    simp only [Circle.coe_prod, Circle.coe_zpow] at h
    rw [h]
    simp only [Circle.coe_inv, _root_.inv_zpow, ← Finset.prod_inv_distrib, inv_inv]
  calc F (d * h)
      = conj (F (h⁻¹ * d⁻¹)) := by
          rw [← hF_inv (h⁻¹ * d⁻¹), _root_.mul_inv_rev, inv_inv, inv_inv]
    _ = conj ((∏ τ : Φ, ∏ i : n, (((t τ i)⁻¹ : Circle) : ℂ) ^ u τ i) * F h⁻¹) := by
          rw [hd_inv, hF.apply_mul_diagTorus (fun _ ↦ by simp)]
    _ = (∏ τ : Φ, ∏ i : n, (t τ i : ℂ) ^ u τ i) * F h := by
          rw [map_mul, hconj_chi, hF_inv, Complex.conj_conj]

omit [Fintype Φ] in
/-- Averaging the second factor of an integrable function on `K_ε × K_ε` along the one-parameter
circle subgroup `θ ↦ diagTorusK ε (fun i ↦ θ ^ o i)` preserves the product Haar integral. -/
theorem integral_prod_maxCompact_eq_of_circle_mean {ε : n → ℤˣ} (o : n → ℤ)
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {H : TauCeti.Fock.maxCompact ε → TauCeti.Fock.maxCompact ε → E}
    {g : TauCeti.Fock.maxCompact ε × TauCeti.Fock.maxCompact ε → E}
    (hH : Integrable H.uncurry
      ((TauCeti.haarProb (TauCeti.Fock.maxCompact ε)).prod
        (TauCeti.haarProb (TauCeti.Fock.maxCompact ε))))
    (hmean : ∀ᵐ p : TauCeti.Fock.maxCompact ε × TauCeti.Fock.maxCompact ε
      ∂(TauCeti.haarProb (TauCeti.Fock.maxCompact ε)).prod
        (TauCeti.haarProb (TauCeti.Fock.maxCompact ε)),
      ∫ θ : UnitAddCircle, H p.1 (p.2 * TauCeti.Fock.diagTorusK ε fun i ↦ θ.toCircle ^ o i)
          ∂AddCircle.haarAddCircle = g p) :
    ∫ p, H.uncurry p ∂(TauCeti.haarProb (TauCeti.Fock.maxCompact ε)).prod
        (TauCeti.haarProb (TauCeti.Fock.maxCompact ε)) =
      ∫ p, g p ∂(TauCeti.haarProb (TauCeti.Fock.maxCompact ε)).prod
        (TauCeti.haarProb (TauCeti.Fock.maxCompact ε)) := by
  let τ (θ : UnitAddCircle) : TauCeti.Fock.maxCompact ε :=
    TauCeti.Fock.diagTorusK ε fun i ↦ θ.toCircle ^ o i
  have hτ_cont : Continuous τ := continuous_circle_diagTorusK ε o
  exact MeasureTheory.integral_eq_of_probability_mean (ν := AddCircle.haarAddCircle)
    (T := fun θ (p : TauCeti.Fock.maxCompact ε × TauCeti.Fock.maxCompact ε) ↦ p * (1, τ θ))
    (continuous_snd.mul (continuous_const.prodMk (hτ_cont.comp continuous_fst))).measurable
    (ae_of_all _ fun θ ↦
      (measurePreserving_mul_right
        ((TauCeti.haarProb (TauCeti.Fock.maxCompact ε)).prod
          (TauCeti.haarProb (TauCeti.Fock.maxCompact ε)))
        (1, τ θ)).map_eq)
    hH
    (hmean.mono fun ⟨j, k⟩ hjk ↦ by simpa [τ] using hjk)

omit [Fintype Φ] in
private theorem principalMinorProd_mul_circle_conj {ε : n → ℤˣ} {o μ : n → ℤ}
    (ho : Function.Injective o) (hμ : TauCeti.IsKDominant (1 : n → ℤˣ) (-o) μ)
    {w y : Matrix n n ℂ} {A : ℂ → Matrix n n ℂ} {C : GL n ℂ}
    (hy : IsCircleFactorization 1 (-o) μ y A C) (s : Circle) :
    let t : TauCeti.Fock.maxCompact ε := TauCeti.Fock.diagTorusK ε fun i ↦ s ^ o i
    Matrix.principalMinorProd
        (w * (star ((t : GL n ℂ) : Matrix n n ℂ) * y * ((t : GL n ℂ) : Matrix n n ℂ))) μ =
      (w * A s).principalMinorProd μ * Matrix.diagChar μ (C : Matrix n n ℂ) := by
  intro t
  have ht_val : ((t : GL n ℂ) : Matrix n n ℂ) = Matrix.diagonal fun i ↦ (s : ℂ) ^ o i := by
    simp [t, TauCeti.Fock.diagTorusK_val, Circle.coe_zpow]
  have ht_star : star ((t : GL n ℂ) : Matrix n n ℂ) = Matrix.diagonal fun i ↦ (s : ℂ) ^ (-o i) := by
    rw [ht_val, Matrix.star_eq_conjTranspose, Matrix.diagonal_conjTranspose]
    congr 1; ext i
    rw [Pi.star_apply, Complex.star_def, map_zpow₀, _root_.zpow_neg, ← Circle.coe_inv_eq_conj,
      Circle.coe_inv, _root_.inv_zpow]
  have h_factor : star ((t : GL n ℂ) : Matrix n n ℂ) * y =
      A s * (star ((t : GL n ℂ) : Matrix n n ℂ) * (C : Matrix n n ℂ)) := by
    simpa [ht_star] using hy.diagonal_mul_eq s
  have hC_diag : Matrix.diagChar μ (star ((t : GL n ℂ) : Matrix n n ℂ) * (C : Matrix n n ℂ) *
      ((t : GL n ℂ) : Matrix n n ℂ)) = Matrix.diagChar μ (C : Matrix n n ℂ) := by
    rw [ht_star, ht_val]
    simp only [Matrix.diagChar_def, Matrix.diagonal_mul, Matrix.mul_diagonal]
    refine Finset.prod_congr rfl fun i _ ↦ ?_
    rw [mul_comm _ ((C : Matrix n n ℂ) i i), mul_assoc, ← zpow_add₀ (Circle.coe_ne_zero s),
      neg_add_cancel, zpow_zero, mul_one]
  let D : GL n ℂ := t
  have hD : D ∈ TauCeti.blockTriangularGroup ℂ (-o) := by
    rw [TauCeti.mem_blockTriangularGroup_iff]
    simpa [D, ht_val] using Matrix.blockTriangular_diagonal (b := -o) fun i ↦ (s : ℂ) ^ o i
  have hconj_mem : D⁻¹ * C * D ∈ TauCeti.blockTriangularGroup ℂ (-o) :=
    mul_mem (mul_mem (inv_mem hD) hy.mem_blockTriangularGroup) hD
  have hconj_val : ((D⁻¹ * C * D : GL n ℂ) : Matrix n n ℂ) =
      star ((t : GL n ℂ) : Matrix n n ℂ) * (C : Matrix n n ℂ) * ((t : GL n ℂ) : Matrix n n ℂ) := by
    simp [D, TauCeti.Fock.star_maxCompact_eq_inv t, Units.val_mul]
  have htri : (star ((t : GL n ℂ) : Matrix n n ℂ) * (C : Matrix n n ℂ) *
      ((t : GL n ℂ) : Matrix n n ℂ)).BlockTriangular (-o) :=
    hconj_val ▸ TauCeti.mem_blockTriangularGroup_iff.1 hconj_mem
  have hdiag_ne : ∀ i, (star ((t : GL n ℂ) : Matrix n n ℂ) * (C : Matrix n n ℂ) *
      ((t : GL n ℂ) : Matrix n n ℂ)) i i ≠ 0 := fun i ↦
    hconj_val ▸ TauCeti.apply_self_ne_zero_of_mem_blockTriangularGroup ℂ hconj_mem
      (neg_injective.comp ho) i
  rw [h_factor, Matrix.mul_assoc (A s), ← Matrix.mul_assoc w, ← hC_diag]
  exact hμ.principalMinorProd_mul_right (neg_injective.comp ho) (fun _ _ h ↦ absurd rfl h)
    htri hdiag_ne (w * A s)

omit [Fintype Φ] in
private theorem diffContOnCl_circleFactorization_quotient {o μ : n → ℤ} {N : ℕ}
    (c : ℂ) {w y : Matrix n n ℂ} {A : ℂ → Matrix n n ℂ} {C : GL n ℂ}
    (hy : IsCircleFactorization 1 (-o) μ y A C)
    (hA_det : ∀ s : ℂ, ‖s‖ ≤ 1 → (w * A s).det ≠ 0)
    (hA_minor : ∀ s : ℂ, ‖s‖ ≤ 1 → (w * A s).principalMinorProd μ ≠ 0) :
    DiffContOnCl ℂ (fun s : ℂ ↦ s ^ N * (c / (w * A s).principalMinorProd μ) /
      Matrix.diagChar μ (C : Matrix n n ℂ)) (Metric.ball 0 1) := by
  have hq_an : AnalyticOnNhd ℂ (fun s : ℂ ↦ s ^ N * (c / (w * A s).principalMinorProd μ) /
      Matrix.diagChar μ (C : Matrix n n ℂ)) (Metric.closedBall 0 1) := fun s hs ↦ by
    have hs' : ‖s‖ ≤ 1 := by simpa using hs
    exact ((analyticAt_id.pow N).mul (analyticAt_const.div
      (Matrix.analyticAt_principalMinorProd
        (AnalyticAt.matrix_mul_apply (M := fun _ ↦ w) (fun _ _ ↦ analyticAt_const)
          fun a b ↦ hy.analyticAt a b s)
        (hA_det s hs') μ)
      (hA_minor s hs'))).div_const
  exact hq_an.differentiableOn.diffContOnCl_ball subset_rfl

omit [Fintype Φ] in
/-- **Circle average against a circle factorization.** Averaging over the circle subgroup
`θ ↦ diagTorusK ε (fun i ↦ θ ^ o i)` splits the product of principal minors
`m_ν(k t j⁻¹) · (u · conj (m_Λ(k t)) / m_μ(w · (t* y t)))` into separate `j`- and `k`-factors
when `ν = Λ`, and vanishes when `ν ≠ Λ` and `o ⬝ᵥ (ν - Λ) = N > 0`. -/
theorem integral_circle_principalMinorProd_div {ε : n → ℤˣ} {o ν Λ μ : n → ℤ} {N : ℕ}
    (ho : Function.Injective o) (hν : TauCeti.IsKDominant ε o ν)
    (hμ : TauCeti.IsKDominant (1 : n → ℤˣ) (-o) μ)
    (hN : (N : ℤ) = o ⬝ᵥ (ν - Λ)) (hN_zero : N = 0 ↔ ν = Λ)
    (j k : TauCeti.Fock.maxCompact ε) (u : ℂ)
    {w y : Matrix n n ℂ} {A : ℂ → Matrix n n ℂ} {C : GL n ℂ}
    (hy : IsCircleFactorization 1 (-o) μ y A C)
    (hA_det : ∀ s : ℂ, ‖s‖ ≤ 1 → (w * A s).det ≠ 0)
    (hA_minor : ∀ s : ℂ, ‖s‖ ≤ 1 → (w * A s).principalMinorProd μ ≠ 0) :
    ∫ θ : UnitAddCircle,
        (let t : TauCeti.Fock.maxCompact ε := TauCeti.Fock.diagTorusK ε fun i : n ↦ θ.toCircle ^ o i
        (((k * t * j⁻¹ : TauCeti.Fock.maxCompact ε) : GL n ℂ) : Matrix n n ℂ).principalMinorProd ν *
          (u * conj ((((k * t : TauCeti.Fock.maxCompact ε) : GL n ℂ) :
              Matrix n n ℂ).principalMinorProd Λ) /
            Matrix.principalMinorProd
              (w * (star ((t : GL n ℂ) : Matrix n n ℂ) * y * ((t : GL n ℂ) : Matrix n n ℂ))) μ))
        ∂AddCircle.haarAddCircle =
      u * conj (((j : GL n ℂ) : Matrix n n ℂ).principalMinorProd Λ) / w.principalMinorProd μ *
        ((((k : GL n ℂ) : Matrix n n ℂ).principalMinorProd Λ *
          conj (((k : GL n ℂ) : Matrix n n ℂ).principalMinorProd Λ)) / y.principalMinorProd μ) *
        if ν = Λ then 1 else 0 := by
  let q (s : ℂ) : ℂ :=
    s ^ N * (u * conj (((k : GL n ℂ) : Matrix n n ℂ).principalMinorProd Λ) /
      (w * A s).principalMinorProd μ) / Matrix.diagChar μ (C : Matrix n n ℂ)
  have hhol : IsHolOfWeight ε o (fun _ : Unit ↦ ν)
      (fun g ↦ ∏ _ : Unit, (((k : GL n ℂ) : Matrix n n ℂ) *
        ((g () : GL n ℂ) : Matrix n n ℂ)).principalMinorProd ν) ε :=
    isHolOfWeight_principalMinorProd ho (fun _ ↦ hν) (k : GL n ℂ).isUnit
  have hj_mem : (((j⁻¹ : TauCeti.Fock.maxCompact ε) : GL n ℂ) : Matrix n n ℂ) ∈
      TauCeti.Fock.blockDiagonalSubalgebra ε :=
    (TauCeti.Fock.mem_maxCompact_iff_mem_unitaryGroup_and_mem_blockDiagonalSubalgebra.1
      j⁻¹.property).2
  have hcircle := hhol.integral_haarAddCircle_eq_mul_prod_principalMinorProd_mul ho (fun _ ↦ hν)
    (g := fun _ ↦ ⟨(j⁻¹ : TauCeti.Fock.maxCompact ε).val,
      TauCeti.Fock.maxCompact_le_unitaryGroup ε j⁻¹.property⟩)
    (fun _ ↦ hj_mem) (q := q)
    (diffContOnCl_circleFactorization_quotient (N := N)
      (u * conj (((k : GL n ℂ) : Matrix n n ℂ).principalMinorProd Λ)) hy hA_det hA_minor)
  simp only [Fintype.prod_unique, Pi.one_apply, Subgroup.coe_one, Units.val_one,
    Matrix.mul_one] at hcircle
  refine (integral_congr_ae (ae_of_all _ fun θ ↦ ?_)).trans (hcircle.trans ?_)
  · set s : Circle := θ.toCircle
    have h_mat :
        (((k * TauCeti.Fock.diagTorusK ε (fun i ↦ s ^ o i) * j⁻¹ :
          TauCeti.Fock.maxCompact ε) : GL n ℂ) : Matrix n n ℂ) =
          ((k : GL n ℂ) : Matrix n n ℂ) * (((TauCeti.Fock.diagTorus ε (fun i ↦ s ^ o i) *
            ⟨(j⁻¹ : TauCeti.Fock.maxCompact ε).val,
              TauCeti.Fock.maxCompact_le_unitaryGroup ε j⁻¹.property⟩ :
              TauCeti.Fock.unitaryGroup ε) : GL n ℂ) : Matrix n n ℂ) := by
      simp [TauCeti.Fock.diagTorusK_val, TauCeti.Fock.val_diagTorus, Subgroup.coe_mul,
        Units.val_mul, Matrix.mul_assoc]
    have hne (v : n → ℤ) : (∏ i : n, ((s : ℂ) ^ o i) ^ v i) ≠ 0 :=
      Finset.prod_ne_zero_iff.2 fun i _ ↦ zpow_ne_zero _ (zpow_ne_zero _ (Circle.coe_ne_zero s))
    dsimp only
    rw [h_mat]
    congr 1
    dsimp only [q]
    have hpow : (s : ℂ) ^ N =
        (∏ i : n, ((s : ℂ) ^ o i) ^ ν i) / (∏ i : n, ((s : ℂ) ^ o i) ^ Λ i) := by
      rw [Circle.prod_zpow_zpow_coe, Circle.prod_zpow_zpow_coe,
        ← zpow_sub₀ (Circle.coe_ne_zero s)]
      rw [dotProduct_sub, dotProduct, dotProduct] at hN
      rw [← hN, zpow_natCast]
    rw [TauCeti.Fock.conj_principalMinorProd_mul_diagTorusK,
      principalMinorProd_mul_circle_conj (ε := ε) ho hμ hy, hpow]
    simp only [Circle.coe_zpow]
    have hne1 := hne ν
    have hne2 := hne Λ
    field_simp
  · have hj_inv : (((j⁻¹ : TauCeti.Fock.maxCompact ε) : GL n ℂ) : Matrix n n ℂ).principalMinorProd
        ν = conj (((j : GL n ℂ) : Matrix n n ℂ).principalMinorProd ν) := by
      simpa only [Subgroup.coe_inv] using
        TauCeti.Fock.principalMinorProd_inv_unitaryGroup
          ⟨j.val, TauCeti.Fock.maxCompact_le_unitaryGroup ε j.property⟩ ν
    by_cases heq : ν = Λ
    · subst heq
      simp only [q, hN_zero.2 rfl, pow_zero, one_mul, hy.apply_zero,
        ← hy.principalMinorProd_eq, hj_inv, ↓reduceIte, mul_one]
      ring
    · simp only [q, zero_pow (mt hN_zero.1 heq), zero_mul, zero_div, heq, ↓reduceIte, mul_zero]

end TauCeti.DiscreteSeries
