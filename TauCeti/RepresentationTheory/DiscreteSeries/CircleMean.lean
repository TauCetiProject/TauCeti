/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.Analytic.Basic
public import Mathlib.Analysis.Complex.Circle
public import Mathlib.Analysis.Fourier.AddCircle
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.Topology.Algebra.Group.Units
public import TauCeti.Analysis.HeisenbergModel.Fock.Basic
public import TauCeti.LinearAlgebra.Matrix.GeneralLinearGroup.UpperTriangular.Basic
public import TauCeti.LinearAlgebra.Matrix.IndefiniteUnitaryGroup.KDominant
public import TauCeti.LinearAlgebra.Matrix.PrincipalMinorProd
public import TauCeti.RepresentationTheory.DiscreteSeries.HolomorphicWeight
public import TauCeti.RepresentationTheory.DiscreteSeries.MaximalCompact
public import TauCeti.Topology.Instances.Matrix
import Mathlib.Analysis.Analytic.Uniqueness
import Mathlib.Analysis.Calculus.InverseFunctionTheorem.FDeriv
import Mathlib.Analysis.Complex.MeanValue
import TauCeti.Analysis.Complex.CauchyIntegralPolydisc
import TauCeti.Analysis.Matrix.L2OpNorm
import TauCeti.Analysis.Matrix.PrincipalMinorProd
import TauCeti.MeasureTheory.Integral.Circle.Haar
import TauCeti.MeasureTheory.Integral.Prod.Basic
import TauCeti.RepresentationTheory.DiscreteSeries.LowerLiePart
import TauCeti.RepresentationTheory.DiscreteSeries.Unitary.Exp

/-!
# Circle means and reproducing formulas for holomorphic functions of a weight

Let `n` and `Φ` be finite index types, `ε, ε' : n → ℤˣ` sign vectors, `o : n → ℤ` an injective
ordering of `n`, and `u : Φ → n → ℤ` a family of weights. This file develops the circle-mean
machinery and reproducing formulas for functions `F` on `U(ε)^Φ` that are holomorphic of weight `u`
(`TauCeti.DiscreteSeries.IsHolOfWeight`):

* **Continuity and torus equivariance**: `IsHolOfWeight.continuousOn_blockDiagonalSubalgebra`
  (and `IsHolOfWeight.continuous` when `ε' = 1`) and `IsHolOfWeight.apply_mul_diagTorus`
  (generalized to arbitrary block-diagonal restrictions `ε'` and place-varying torus elements
  `t : Φ → n → Circle`).
* **Circle factorizations**: `TauCeti.DiscreteSeries.IsCircleFactorization` packages an entire
  matrix curve `A` with `A 0 = 1` and an `ε'`-block-diagonal `o`-triangular factor `b` satisfying
  `diag (s ^ o) * x = A s * (diag (s ^ o) * b)` on the unit circle and `m_w(x) = diagChar w b`.
  Every `ε'`-block-diagonal matrix near `1` admits such a factorization with `A` staying in any
  prescribed neighbourhood of `1` (`eventually_exists_isCircleFactorization`).
* **Circle mean**: for arbitrary `ε'`, `K`-dominant weights `u τ`, an `ε'`-block-diagonal tuple `g`,
  and `q` analytic on a neighbourhood of the closed unit disc, the weighted circle average of
  `F (diag (s ^ o) * g)` over `UnitAddCircle` equals `q 0 * (∏ τ, m_{u τ}(g τ)) * F 1`
  (`TauCeti.DiscreteSeries.IsHolOfWeight.circle_mean_principalMinorProd`).
* **Reproducing formula on `K_ε`**: for `F` on `Unit → U(ε)` holomorphic of `K`-dominant weight `w`
  (with `ε' = ε`), averaging over the circle yields Schur orthogonality on the maximal compact
  subgroup: `∫ k : K_ε, F k * conj (m_w k) = kTypeNormSq ε w * F 1`
  (`TauCeti.DiscreteSeries.IsHolOfWeight.integral_mul_conj_principalMinorProd`), without requiring
  an external continuity hypothesis on `F`.
* **Model function reproducing formula and uniqueness**: for positive-first `o` and `K`-dominant
  `u τ`, the circle mean recovers `holMinorsPi ε u h * F 1`
  (`TauCeti.DiscreteSeries.IsHolOfWeight.circle_mean_holMinorsPi`), yielding the reproducing formula
  `∫ F * conj m = (∫ ‖m‖²) * F 1` for any s-finite left-invariant measure on `U(ε)^Φ`
  (`TauCeti.DiscreteSeries.IsHolOfWeight.integral_mul_conj_holMinorsPi`) and uniqueness
  `F h = holMinorsPi ε u h * F 1` under Hermitian symmetry `F g⁻¹ = conj (F g)`
  (`TauCeti.DiscreteSeries.IsHolOfWeight.eq_holMinorsPi_mul`).

## Main definitions and results

* `TauCeti.DiscreteSeries.IsHolOfWeight.continuousOn_blockDiagonalSubalgebra`,
  `TauCeti.DiscreteSeries.IsHolOfWeight.continuous`,
  `TauCeti.DiscreteSeries.IsHolOfWeight.apply_mul_diagTorus`: continuity and torus equivariance.
* `TauCeti.DiscreteSeries.IsCircleFactorization`,
  `TauCeti.DiscreteSeries.eventually_exists_isCircleFactorization`,
  `TauCeti.DiscreteSeries.circle_mean_of_isCircleFactorization`: local circle factorizations and the
  mean-value identity along them.
* `TauCeti.DiscreteSeries.IsHolOfWeight.circle_mean_principalMinorProd`: global circle mean for
  arbitrary `ε' : n → ℤˣ`.
* `TauCeti.DiscreteSeries.IsHolOfWeight.integral_mul_conj_principalMinorProd`: reproducing formula
  on `TauCeti.Fock.maxCompact ε`.
* `TauCeti.DiscreteSeries.IsHolOfWeight.circle_mean_holMinorsPi`,
  `TauCeti.DiscreteSeries.IsHolOfWeight.integral_mul_conj_holMinorsPi`,
  `TauCeti.DiscreteSeries.IsHolOfWeight.eq_holMinorsPi_mul`: circle mean, reproducing formula, and
  Hermitian-symmetry uniqueness for `TauCeti.DiscreteSeries.holMinorsPi`.

## Provenance

Adapted from `New.IsHolOfWeight.continuous`, `New.IsHolOfWeight.apply_mul_diagTorus`,
`New.IsCircleFactorization`, `New.eventually_exists_isCircleFactorization`,
`New.circle_mean_of_isCircleFactorization`, `New.IsHolOfWeight.circle_mean_weightMinors`, and
`New.IsHolOfWeight.integral_mul_conj_weightMinors` in
`src/Lib/DiscreteSeries/Holomorphic/HighestVectorExtension.lean`, together with
`New.IsHolOfWeight.circle_mean_holMinorsPi`, `New.IsHolOfWeight.integral_mul_conj_holMinorsPi`,
and `New.IsHolOfWeight.eq_holMinorsPi_mul` in
`src/Lib/DiscreteSeries/Holomorphic/ModelFunction.lean` of `grh-lean`
(https://github.com/lsernau/grh-lean, commit `72fead1`, Apache 2.0, Copyright 2026 Anthropic, PBC),
with four generalizations: `circle_mean_principalMinorProd` drops `ε' = 1 ∨ ε' = ε` via
`TauCeti.DiscreteSeries.exists_analytic_path`; `apply_mul_diagTorus` allows arbitrary `ε'` and
place-dependent `t : Φ → n → Circle`; `integral_mul_conj_principalMinorProd` drops the external
`Continuous F` and `HCParam` hypotheses; and `integral_mul_conj_holMinorsPi` holds for any
s-finite left-invariant measure `μ`.

## References

* Harish-Chandra, *Representations of semisimple Lie groups IV–VI*, Amer. J. Math. 77 (1955),
  78 (1956).
* A. Knapp, *Representation theory of semisimple groups*, Princeton Univ. Press (1986), Ch. VI.
-/

public section

open Filter Finset Matrix MeasureTheory Metric Topology
open scoped ComplexConjugate

namespace TauCeti.DiscreteSeries

variable {n Φ : Type*} [Fintype n] [DecidableEq n] [Fintype Φ]

/-! ### Continuity and torus equivariance -/

/-- A function holomorphic of weight `u` (with block-diagonal restriction `ε'`) is continuous on the
subset of `U(ε)^Φ` whose components lie in `TauCeti.Fock.blockDiagonalSubalgebra ε'`. -/
theorem IsHolOfWeight.continuousOn_blockDiagonalSubalgebra {ε ε' : n → ℤˣ} {o : n → ℤ}
    {u : Φ → n → ℤ} {F : (Φ → TauCeti.Fock.unitaryGroup ε) → ℂ} (hF : IsHolOfWeight ε o u F ε') :
    ContinuousOn F {h | ∀ τ, ((h τ : GL n ℂ) : Matrix n n ℂ) ∈
      TauCeti.Fock.blockDiagonalSubalgebra ε'} := by
  obtain ⟨F', hF'⟩ := isHolOfWeight_iff.1 hF
  let φ : (Φ → TauCeti.Fock.unitaryGroup ε) → (Φ → n → n → ℂ) :=
    fun h τ i j ↦ ((h τ : GL n ℂ) : Matrix n n ℂ) i j
  have hφ : Continuous φ :=
    continuous_pi fun τ ↦ continuous_pi fun i ↦ continuous_pi fun j ↦
      ((continuous_apply_apply i j).comp
        ((Units.continuous_val : Continuous (Units.val : GL n ℂ → Matrix n n ℂ)).comp
          continuous_subtypeVal)).comp (continuous_apply τ)
  have h_at (h : Φ → TauCeti.Fock.unitaryGroup ε)
      (hh : ∀ τ, ((h τ : GL n ℂ) : Matrix n n ℂ) ∈ TauCeti.Fock.blockDiagonalSubalgebra ε') :
      AnalyticAt ℂ (F' ∘ fun w τ ↦ Matrix.of (w τ)) (φ h) ∧
        (F' ∘ fun w τ ↦ Matrix.of (w τ)) (φ h) = F h := by
    have h1 := hF' h 1 fun τ ↦ ⟨hh τ, one_mem _⟩
    have hof : (fun τ ↦ Matrix.of fun i j ↦ ((h τ : GL n ℂ) : Matrix n n ℂ) i j) =
        fun τ ↦ ((h τ : GL n ℂ) : Matrix n n ℂ) := rfl
    simpa [φ, Matrix.diagChar_def, Function.comp_apply, hof] using h1
  intro h hh
  have hcomp : ContinuousAt (fun x ↦ (F' ∘ fun w τ ↦ Matrix.of (w τ)) (φ x)) h :=
    (h_at h hh).1.continuousAt.comp hφ.continuousAt
  refine hcomp.continuousWithinAt.congr (fun x hx ↦ (h_at x hx).2.symm) (h_at h hh).2.symm

/-- A function on `U(ε)^Φ` that is holomorphic of weight `u` (with `ε' = 1`) is continuous. -/
theorem IsHolOfWeight.continuous {ε : n → ℤˣ} {o : n → ℤ} {u : Φ → n → ℤ}
    {F : (Φ → TauCeti.Fock.unitaryGroup ε) → ℂ} (hF : IsHolOfWeight ε o u F) : Continuous F := by
  have huniv : ({h : Φ → TauCeti.Fock.unitaryGroup ε |
      ∀ τ, ((h τ : GL n ℂ) : Matrix n n ℂ) ∈ TauCeti.Fock.blockDiagonalSubalgebra 1}) =
      Set.univ := by
    ext h
    simp
  rw [← continuousOn_univ, ← huniv]
  exact hF.continuousOn_blockDiagonalSubalgebra

/-- Every diagonal matrix lies in `TauCeti.Fock.blockDiagonalSubalgebra ε'`. -/
private theorem diagonal_mem_blockDiagonalSubalgebra (ε' : n → ℤˣ) (d : n → ℂ) :
    Matrix.diagonal d ∈ TauCeti.Fock.blockDiagonalSubalgebra ε' := by
  rw [TauCeti.Fock.mem_blockDiagonalSubalgebra_iff_apply_eq_zero]
  intro i j hij
  exact Matrix.diagonal_apply_ne d fun h ↦ hij (congrArg ε' h)

/-- A function `F` holomorphic of weight `u` (with restriction `ε'`) transforms by the character
`∏ τ, ∏ i, (t τ i : ℂ) ^ u τ i` under right translation by `diagTorus ε (t τ)` at every
`ε'`-block-diagonal point `h`. -/
theorem IsHolOfWeight.apply_mul_diagTorus {ε ε' : n → ℤˣ} {o : n → ℤ} {u : Φ → n → ℤ}
    {F : (Φ → TauCeti.Fock.unitaryGroup ε) → ℂ} (hF : IsHolOfWeight ε o u F ε')
    {h : Φ → TauCeti.Fock.unitaryGroup ε}
    (hh : ∀ τ, ((h τ : GL n ℂ) : Matrix n n ℂ) ∈ TauCeti.Fock.blockDiagonalSubalgebra ε')
    (t : Φ → n → Circle) :
    F (h * fun τ ↦ TauCeti.Fock.diagTorus ε (t τ)) =
      (∏ τ : Φ, ∏ i : n, (t τ i : ℂ) ^ u τ i) * F h := by
  obtain ⟨F', hF'⟩ := isHolOfWeight_iff.1 hF
  let b (τ : Φ) : TauCeti.blockTriangularGroup ℂ o :=
    ⟨(TauCeti.Fock.diagTorus ε (t τ) : GL n ℂ),
      TauCeti.mem_blockTriangularGroup_iff.2 (by
        rw [TauCeti.Fock.val_diagTorus]
        exact Matrix.blockTriangular_diagonal _)⟩
  have hb_mem (τ : Φ) :
      ((b τ : GL n ℂ) : Matrix n n ℂ) ∈ TauCeti.Fock.blockDiagonalSubalgebra ε' := by
    change ((TauCeti.Fock.diagTorus ε (t τ) : GL n ℂ) : Matrix n n ℂ) ∈ _
    rw [TauCeti.Fock.val_diagTorus]
    exact diagonal_mem_blockDiagonalSubalgebra ε' _
  have h1 := (hF' h b fun τ ↦ ⟨hh τ, hb_mem τ⟩).2
  have h2 := (hF' (h * fun τ ↦ TauCeti.Fock.diagTorus ε (t τ)) 1 fun τ ↦
    ⟨mul_mem (hh τ) (hb_mem τ), one_mem _⟩).2
  have hz : (fun τ ↦ ((h τ : GL n ℂ) : Matrix n n ℂ) * ((b τ : GL n ℂ) : Matrix n n ℂ)) =
      fun τ ↦ ((((h * fun τ ↦ TauCeti.Fock.diagTorus ε (t τ)) τ : GL n ℂ) : Matrix n n ℂ) *
        (((1 : Φ → TauCeti.blockTriangularGroup ℂ o) τ : GL n ℂ) : Matrix n n ℂ)) := by
    ext τ i j
    simp [b]
  have hchar (τ : Φ) :
      Matrix.diagChar (u τ) ((b τ : GL n ℂ) : Matrix n n ℂ) = ∏ i : n, (t τ i : ℂ) ^ u τ i := by
    simp [b, Matrix.diagChar_def]
  rw [hz] at h1
  simpa [hchar, Matrix.diagChar_def] using h2.symm.trans h1

/-! ### Local circle factorizations -/

/-- A **circle factorization** of a matrix `x` for signs `ε'`, order `o`, and weight `w`: an entire
matrix curve `A : ℂ → Matrix n n ℂ` with `A 0 = 1` and an `ε'`-block-diagonal `o`-triangular unit
`b` such that `x.principalMinorProd w = Matrix.diagChar w b` and
`diag (s ^ o) * x = A s * (diag (s ^ o) * b)` for every `s : Circle`. -/
structure IsCircleFactorization (ε' : n → ℤˣ) (o : n → ℤ) (w : n → ℤ) (x : Matrix n n ℂ)
    (A : ℂ → Matrix n n ℂ) (b : GL n ℂ) : Prop where
  mem_blockDiagonalSubalgebra : (b : Matrix n n ℂ) ∈ TauCeti.Fock.blockDiagonalSubalgebra ε'
  mem_blockTriangularGroup : b ∈ TauCeti.blockTriangularGroup ℂ o
  analyticAt : ∀ (i j : n) (s : ℂ), AnalyticAt ℂ (fun z ↦ A z i j) s
  apply_zero : A 0 = 1
  principalMinorProd_eq : x.principalMinorProd w = Matrix.diagChar w (b : Matrix n n ℂ)
  diagonal_mul_eq : ∀ s : Circle,
    Matrix.diagonal (fun i : n ↦ (s : ℂ) ^ o i) * x =
      A s * (Matrix.diagonal (fun i : n ↦ (s : ℂ) ^ o i) * (b : Matrix n n ℂ))

/-- Every `ε'`-block-diagonal matrix `x` near `1` admits a lower-unipotent times block-triangular
factorization `x = (1 + lowerMask ε' o Z) * b` with `Z` in any neighbourhood of `0`. -/
private theorem eventually_exists_lowerMask_mul_blockTriangularGroup (ε' : n → ℤˣ) (o : n → ℤ)
    {P : Set (Matrix n n ℂ)} (hP : P ∈ 𝓝 0) :
    ∀ᶠ x : Matrix n n ℂ in 𝓝 1, x ∈ TauCeti.Fock.blockDiagonalSubalgebra ε' →
      ∃ Z ∈ P, ∃ b : GL n ℂ,
        b ∈ TauCeti.blockTriangularGroup ℂ o ∧
        (b : Matrix n n ℂ) ∈ TauCeti.Fock.blockDiagonalSubalgebra ε' ∧
        x = (1 + lowerMask ε' o Z) * (b : Matrix n n ℂ) := by
  open scoped Matrix.Norms.L2Operator in
  let L : Matrix n n ℂ →L[ℝ] Matrix n n ℂ := (lowerMask ε' o).restrictScalars ℝ
  have hL_mem (Z : Matrix n n ℂ) :
      1 + L Z ∈ TauCeti.Fock.blockDiagonalSubalgebra ε' := by
    refine add_mem (one_mem _) ?_
    rw [TauCeti.Fock.mem_blockDiagonalSubalgebra_iff_apply_eq_zero]
    intro i j hij
    simp [L, hij]
  have hL_lower (Z : Matrix n n ℂ) : lowerMask ε' o (L Z) = lowerMask ε' o Z := by
    ext i j
    by_cases h : o j < o i ∧ ε' i = ε' j <;> simp [L, h]
  open scoped Matrix.Norms.L2Operator in
  obtain ⟨ψ, ⟨hψ, hψ_one⟩, hchart⟩ :=
    exists_eventually_eq_mul_blockTriangularGroup ε' o L (E := fun Z ↦ 1 + Z)
      (.const_add 1 (hasStrictFDerivAt_id 0)) (add_zero 1) hL_mem hL_lower
  have hZ : ∀ᶠ x in 𝓝 (1 : Matrix n n ℂ), ψ x ∈ P := hψ.continuousAt (hψ_one ▸ hP)
  filter_upwards [hchart, hZ] with x hx hZx hx_mem
  obtain ⟨b, -, hb_tri, -, hb_mem, hx_eq⟩ := hx hx_mem
  exact ⟨ψ x, hZx, b, hb_tri, hb_mem, hx_eq⟩

/-- **Existence of local circle factorizations.** For an injective order `o`, a `K`-dominant weight
`w` for `ε'` and `o`, and a neighbourhood `P` of `1`, every `ε'`-block-diagonal matrix `x` near `1`
admits a circle factorization `(A, b)` whose curve `A` maps the closed unit disc into `P`. -/
theorem eventually_exists_isCircleFactorization {ε' : n → ℤˣ} {o : n → ℤ} {w : n → ℤ}
    (ho : Function.Injective o) (hw : TauCeti.IsKDominant ε' o w)
    {P : Set (Matrix n n ℂ)} (hP : P ∈ 𝓝 1) :
    ∀ᶠ x : Matrix n n ℂ in 𝓝 1, x ∈ TauCeti.Fock.blockDiagonalSubalgebra ε' →
      ∃ (A : ℂ → Matrix n n ℂ) (b : GL n ℂ),
        IsCircleFactorization ε' o w x A b ∧ ∀ s ∈ closedBall (0 : ℂ) 1, A s ∈ P := by
  let A (Z : Matrix n n ℂ) (s : ℂ) : Matrix n n ℂ :=
    1 + Matrix.of fun i j ↦ s ^ (o i - o j).toNat * lowerMask ε' o Z i j
  have hA_zero (s : ℂ) : A 0 s = 1 := by
    ext i j
    simp [A]
  have hA_cont : Continuous (Function.uncurry A) := by
    refine continuous_const.add (continuous_matrix fun i j ↦ ?_)
    have hmask : Continuous fun p : Matrix n n ℂ × ℂ ↦ lowerMask ε' o p.1 i j := by
      simp only [lowerMask_apply]
      split_ifs
      · exact (continuous_apply_apply i j).comp continuous_fst
      · exact continuous_const
    exact (continuous_snd.pow _).mul hmask
  have hnear : ∀ᶠ Z in 𝓝 (0 : Matrix n n ℂ), ∀ s ∈ closedBall (0 : ℂ) 1, A Z s ∈ P :=
    (isCompact_closedBall (0 : ℂ) 1).eventually_forall_of_forall_eventually fun s _ ↦
      hA_cont.continuousAt (x := ((0 : Matrix n n ℂ), s)) (by simpa [hA_zero] using hP)
  filter_upwards [eventually_exists_lowerMask_mul_blockTriangularGroup ε' o hnear] with x hx hx_mem
  obtain ⟨Z, hZ_near, b, hb_tri, hb_mem, hx_eq⟩ := hx hx_mem
  refine ⟨A Z, b, ⟨hb_mem, hb_tri, ?_, ?_, ?_, ?_⟩, hZ_near⟩
  · intro i j s
    simp only [A, Matrix.add_apply, Matrix.of_apply]
    exact analyticAt_const.add ((analyticAt_id.pow _).mul analyticAt_const)
  · ext i j
    simp only [A, Matrix.add_apply, Matrix.of_apply, lowerMask_apply]
    split_ifs with h
    · rw [zero_pow (by omega), zero_mul, add_zero]
    · rw [mul_zero, add_zero]
  · rw [hx_eq, principalMinorProd_one_add_lowerMask_mul hw,
      (TauCeti.mem_blockTriangularGroup_iff.1 hb_tri).principalMinorProd_eq_diagChar ho
        (TauCeti.apply_self_ne_zero_of_mem_blockTriangularGroup (R := ℂ) hb_tri ho)]
  · intro s
    rw [hx_eq, ← Matrix.mul_assoc, diagonal_mul_one_add_lowerMask ε' o (Circle.coe_ne_zero s),
      Matrix.mul_assoc]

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
    exact mul_mem (diagonal_mem_blockDiagonalSubalgebra ε' _) (hg τ)
  have hdb_inv_mem (τ : Φ) :
      ((((db τ)⁻¹ : TauCeti.blockTriangularGroup ℂ o) : GL n ℂ) : Matrix n n ℂ) ∈
        TauCeti.Fock.blockDiagonalSubalgebra ε' := by
    have hdb_mem : ((db τ : GL n ℂ) : Matrix n n ℂ) ∈ TauCeti.Fock.blockDiagonalSubalgebra ε' := by
      simp only [db, d, Units.val_mul, TauCeti.Fock.val_diagTorus]
      exact mul_mem (diagonal_mem_blockDiagonalSubalgebra ε' _)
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
    rw [Matrix.diagChar_def, Matrix.diagChar_def, ← Finset.prod_inv_distrib,
      ← Finset.prod_inv_distrib, ← Finset.prod_mul_distrib]
    refine Finset.prod_congr rfl fun i _ ↦ ?_
    rw [Subgroup.coe_inv, TauCeti.val_inv_apply_self_of_mem_blockTriangularGroup ho (db τ).property]
    simp [db, d, TauCeti.Fock.val_diagTorus, mul_zpow, mul_comm]
  have heval := hF' dg (fun τ ↦ (db τ)⁻¹) fun τ ↦ ⟨hdg_mem τ, hdb_inv_mem τ⟩
  simpa only [hA_eq, hchar, Finset.prod_mul_distrib, Finset.prod_inv_distrib, dg, d] using heval

/-- **Circle mean at a point admitting a circle factorization.** If `g τ` has circle factorization
`(A τ, b τ)`, `F'` is analytic along `A` on the closed unit disc, and `q` is analytic on a
neighbourhood of the closed unit disc, then the weighted circle mean of `F (diag (s ^ o) * g)`
equals `q 0 * (∏ τ, m_{u τ}(g τ)) * F 1`. -/
theorem circle_mean_of_isCircleFactorization {ε ε' : n → ℤˣ} {o : n → ℤ} {u : Φ → n → ℤ}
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
    (hA : ∀ s ∈ closedBall (0 : ℂ) 1,
      AnalyticAt ℂ (F' ∘ fun w τ ↦ Matrix.of (w τ)) (fun τ i j ↦ A τ s i j))
    {q : ℂ → ℂ} (hq : AnalyticOnNhd ℂ q (closedBall 0 1)) :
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
    simpa [Matrix.diagChar_def, (hfac _).apply_zero] using h1
  have hhol : AnalyticOnNhd ℂ (fun s ↦ q s * β * F' (fun τ ↦ A τ s)) (closedBall 0 1) :=
    (hq.mul analyticOnNhd_const).mul fun s hs ↦
      (hA s hs).comp (f := fun z τ i j ↦ A τ z i j)
        (AnalyticAt.pi fun τ ↦ AnalyticAt.pi fun i ↦ AnalyticAt.pi fun j ↦
          (hfac τ).analyticAt i j s)
  have hmean :
      ∫ θ : UnitAddCircle, q θ.toCircle * β * F' (fun τ ↦ A τ θ.toCircle)
          ∂AddCircle.haarAddCircle =
        q 0 * β * F' (fun τ ↦ A τ 0) := by
    simpa only [Complex.ofReal_one, one_mul, add_zero] using
      AddCircle.integral_haarAddCircle_comp_toCircle_eq_apply (T := (1 : ℝ))
        (f := fun s ↦ q s * β * F' (fun τ ↦ A τ s)) (c := 0) (R := 1)
        (hhol.differentiableOn.diffContOnCl_ball (by rw [abs_one]))
  have hint :
      ∫ θ : UnitAddCircle,
          F (fun τ : Φ ↦ TauCeti.Fock.diagTorus ε (fun i : n ↦ θ.toCircle ^ o i) * g τ) *
            ((∏ τ : Φ, ∏ i : n, ((θ.toCircle : ℂ) ^ o i) ^ u τ i)⁻¹ * q θ.toCircle)
          ∂AddCircle.haarAddCircle =
        ∫ θ : UnitAddCircle, q θ.toCircle * β * F' (fun τ ↦ A τ θ.toCircle)
          ∂AddCircle.haarAddCircle := by
    refine integral_congr_ae (ae_of_all _ fun θ ↦ ?_)
    have heq := apply_isCircleFactorization_on_circle ho hF' hg hfac θ.toCircle
    change _ = q θ.toCircle * β * F' (fun τ ↦ A τ θ.toCircle)
    rw [heq]
    change _ = q θ.toCircle * β * (β⁻¹ * _ * _)
    rw [mul_assoc (q _), ← mul_assoc β, ← mul_assoc β, mul_inv_cancel₀ hβ_ne, one_mul]
    ring
  rw [hint, hmean, hcentre]
  congr 2
  exact Finset.prod_congr rfl fun τ _ ↦ (hfac τ).principalMinorProd_eq.symm

/-! ### Global circle mean along analytic paths -/

omit [Fintype n] [Fintype Φ] in
/-- The circle matrix `θ ↦ fun τ i j ↦ (diag (θ ^ o)) i j` is continuous on `UnitAddCircle`. -/
private theorem continuous_circle_diag_entries (o : n → ℤ) :
    Continuous fun θ : UnitAddCircle ↦
      fun (_ : Φ) (i j : n) ↦ (Matrix.diagonal fun a : n ↦ (θ.toCircle : ℂ) ^ o a) i j := by
  have hcirc : Continuous fun θ : UnitAddCircle ↦ (θ.toCircle : ℂ) :=
    continuous_subtypeVal.comp AddCircle.continuous_toCircle
  refine continuous_pi fun _ ↦ continuous_pi fun i ↦ continuous_pi fun j ↦ ?_
  by_cases hij : i = j
  · subst hij
    simpa only [Matrix.diagonal_apply_eq] using
      continuous_iff_continuousAt.2 fun θ ↦
        hcirc.continuousAt.zpow₀ (o i) (Or.inl (Circle.coe_ne_zero _))
  · simpa only [Matrix.diagonal_apply_ne _ hij] using continuous_const

omit [DecidableEq n] in
/-- The circle weight `θ ↦ (∏ τ, ∏ i, (θ ^ o i) ^ u τ i)⁻¹ * q θ` is continuous on
`UnitAddCircle` whenever `q` is analytic on a neighbourhood of the closed unit disc. -/
private theorem continuous_circle_weight {o : n → ℤ} {u : Φ → n → ℤ} {q : ℂ → ℂ}
    (hq : AnalyticOnNhd ℂ q (closedBall 0 1)) :
    Continuous fun θ : UnitAddCircle ↦
      (∏ τ : Φ, ∏ i : n, ((θ.toCircle : ℂ) ^ o i) ^ u τ i)⁻¹ * q θ.toCircle := by
  have hcirc : Continuous fun θ : UnitAddCircle ↦ (θ.toCircle : ℂ) :=
    continuous_subtypeVal.comp AddCircle.continuous_toCircle
  have hpow (k : ℤ) : Continuous fun θ : UnitAddCircle ↦ (θ.toCircle : ℂ) ^ k :=
    continuous_iff_continuousAt.2 fun θ ↦
      hcirc.continuousAt.zpow₀ k (Or.inl (Circle.coe_ne_zero _))
  have hprod : Continuous fun θ : UnitAddCircle ↦
      ∏ τ : Φ, ∏ i : n, ((θ.toCircle : ℂ) ^ o i) ^ u τ i :=
    continuous_finsetProd univ fun τ _ ↦ continuous_finsetProd univ fun i _ ↦
      continuous_iff_continuousAt.2 fun θ ↦
        (hpow (o i)).continuousAt.zpow₀ (u τ i)
          (Or.inl (zpow_ne_zero _ (Circle.coe_ne_zero _)))
  refine (hprod.inv₀ fun θ ↦ Finset.prod_ne_zero_iff.2 fun τ _ ↦
    Finset.prod_ne_zero_iff.2 fun i _ ↦
      zpow_ne_zero _ (zpow_ne_zero _ (Circle.coe_ne_zero _))).mul ?_
  exact continuous_iff_continuousAt.2 fun θ ↦
    (hq _ (by rw [mem_closedBall_zero_iff, Circle.norm_coe])).continuousAt.comp hcirc.continuousAt

/-- Along real-analytic matrix paths `c τ`, the weighted circle mean of `F'` is real-analytic on
`ℝ`. -/
private theorem analyticOnNhd_circle_mean_along_path {o : n → ℤ} {u : Φ → n → ℤ} {q : ℂ → ℂ}
    (hq : AnalyticOnNhd ℂ q (closedBall 0 1)) {F' : (Φ → Matrix n n ℂ) → ℂ}
    {c : Φ → ℝ → n → n → ℂ} (hc : ∀ τ i j t, AnalyticAt ℝ (fun s ↦ c τ s i j) t)
    (hF' : ∀ (s : Circle) (t : ℝ),
      AnalyticAt ℂ (F' ∘ fun w τ ↦ Matrix.of (w τ))
        (fun τ i j ↦ (Matrix.diagonal (fun a ↦ (s : ℂ) ^ o a) * Matrix.of (c τ t)) i j)) :
    AnalyticOnNhd ℝ (fun t : ℝ ↦ ∫ θ : UnitAddCircle,
      F' (fun τ ↦ Matrix.diagonal (fun a ↦ (θ.toCircle : ℂ) ^ o a) * Matrix.of (c τ t)) *
        ((∏ τ : Φ, ∏ i : n, ((θ.toCircle : ℂ) ^ o i) ^ u τ i)⁻¹ * q θ.toCircle)
      ∂AddCircle.haarAddCircle) Set.univ := by
  let φ : UnitAddCircle → (Φ → n → n → ℂ) :=
    fun θ _ i j ↦ (Matrix.diagonal fun a : n ↦ (θ.toCircle : ℂ) ^ o a) i j
  have hφ : Continuous φ := continuous_circle_diag_entries o
  let K : Set (Φ → n → n → ℂ) := Set.range φ
  have hK : IsCompact K := isCompact_range hφ
  let g : UnitAddCircle → ℂ :=
    fun θ ↦ (∏ τ : Φ, ∏ i : n, ((θ.toCircle : ℂ) ^ o i) ^ u τ i)⁻¹ * q θ.toCircle
  have hg : Integrable g AddCircle.haarAddCircle :=
    (continuous_circle_weight hq).integrable_of_hasCompactSupport
      (HasCompactSupport.of_compactSpace _)
  let mulEntry : (Φ → n → n → ℂ) × (Φ → n → n → ℂ) → (Φ → n → n → ℂ) :=
    fun p τ i j ↦ ∑ k : n, p.2 τ i k * p.1 τ k j
  let projEntry (τ : Φ) (i j : n) : (Φ → n → n → ℂ) →L[ℂ] ℂ :=
    ((ContinuousLinearMap.proj (R := ℂ) (φ := fun _ : n ↦ ℂ) j).comp
      (ContinuousLinearMap.proj (R := ℂ) (φ := fun _ : n ↦ n → ℂ) i)).comp
        (ContinuousLinearMap.proj (R := ℂ) (φ := fun _ : Φ ↦ n → n → ℂ) τ)
  have hmul_an (p : (Φ → n → n → ℂ) × (Φ → n → n → ℂ)) : AnalyticAt ℂ mulEntry p := by
    refine AnalyticAt.pi fun τ ↦ AnalyticAt.pi fun i ↦ AnalyticAt.pi fun j ↦
      Finset.analyticAt_fun_sum univ fun k _ ↦ AnalyticAt.mul ?_ ?_
    · exact ((projEntry τ i k).comp
        (ContinuousLinearMap.snd ℂ (Φ → n → n → ℂ) (Φ → n → n → ℂ))).analyticAt p
    · exact ((projEntry τ k j).comp
        (ContinuousLinearMap.fst ℂ (Φ → n → n → ℂ) (Φ → n → n → ℂ))).analyticAt p
  intro t _
  have hjoint : ∀ y ∈ K,
      AnalyticAt ℂ (fun p : (Φ → n → n → ℂ) × (Φ → n → n → ℂ) ↦
        (F' ∘ fun w τ ↦ Matrix.of (w τ)) (mulEntry p)) ((fun τ ↦ c τ t), y) := by
    rintro _ ⟨θ, rfl⟩
    refine (hF' θ.toCircle t).comp_of_eq (hmul_an _) ?_
    ext τ i j
    simp [mulEntry, φ, Matrix.mul_apply]
  have hint : AnalyticAt ℂ (fun q : Φ → n → n → ℂ ↦ ∫ θ : UnitAddCircle,
      g θ • (F' ∘ fun w τ ↦ Matrix.of (w τ)) (mulEntry (q, φ θ))
      ∂AddCircle.haarAddCircle) (fun τ ↦ c τ t) :=
    TauCeti.analyticAt_integral_smul (μ := AddCircle.haarAddCircle) hK hφ
      (fun θ ↦ Set.mem_range_self θ) hjoint hg
  have hcomp : AnalyticAt ℝ (fun s : ℝ ↦ ∫ θ : UnitAddCircle,
      g θ • (F' ∘ fun w τ ↦ Matrix.of (w τ)) (mulEntry (fun τ ↦ c τ s, φ θ))
      ∂AddCircle.haarAddCircle) t :=
    hint.restrictScalars.comp (f := fun s : ℝ ↦ fun τ ↦ c τ s)
      (AnalyticAt.pi fun τ ↦ AnalyticAt.pi fun i ↦ AnalyticAt.pi fun j ↦ hc τ i j t)
  refine hcomp.congr (Eventually.of_forall fun s ↦ integral_congr_ae (ae_of_all _ fun θ ↦ ?_))
  simp only [smul_eq_mul, mul_comm (g θ), Function.comp_apply, mulEntry, φ, g]
  congr 2

/-- Extract entrywise real-analyticity from a path in `U(ε)` constructed by
`TauCeti.DiscreteSeries.exists_analytic_path`. -/
private theorem exists_entrywise_analytic_path {ε ε' : n → ℤˣ} (g : TauCeti.Fock.unitaryGroup ε)
    (hg : ((g : GL n ℂ) : Matrix n n ℂ) ∈ TauCeti.Fock.blockDiagonalSubalgebra ε') :
    ∃ c : ℝ → TauCeti.Fock.unitaryGroup ε,
      c 0 = 1 ∧ c 1 = g ∧
      (∀ (i j : n) (t : ℝ), AnalyticAt ℝ (fun s : ℝ ↦ ((c s : GL n ℂ) : Matrix n n ℂ) i j) t) ∧
      ∀ t : ℝ, ((c t : GL n ℂ) : Matrix n n ℂ) ∈ TauCeti.Fock.blockDiagonalSubalgebra ε' := by
  open scoped Matrix.Norms.L2Operator in
  obtain ⟨c, hc0, hc1, hcan, hcmem⟩ := exists_analytic_path g hg
  refine ⟨c, hc0, hc1, fun i j t ↦ ?_, hcmem⟩
  open scoped Matrix.Norms.L2Operator in
  let ev : Matrix n n ℂ →L[ℝ] ℂ :=
    ({ toFun := fun M ↦ M i j
       map_add' := fun _ _ ↦ rfl
       map_smul' := fun _ _ ↦ rfl } : Matrix n n ℂ →ₗ[ℝ] ℂ).toContinuousLinearMap
  exact (ev.analyticAt _).comp (hcan t)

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
    {q : ℂ → ℂ} (hq : AnalyticOnNhd ℂ q (closedBall 0 1)) :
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
  exact circle_mean_of_isCircleFactorization ho (fun h b hmem ↦ (hF' h b hmem).2)
    (fun τ ↦ hcmem τ t) hfac (fun s hs ↦ hVan fun τ _ ↦ hAmem τ s hs) hq

/-- **Circle mean of a holomorphic function of weight `u`.** Let `o` be injective, `ε'` an
arbitrary sign vector, `u τ` `K`-dominant for `ε'` and `o`, `F` holomorphic of weight `u` (variant
with `ε'`), `g τ` `ε'`-block-diagonal, and `q` analytic on a neighbourhood of the closed unit disc.
Then the weighted circle mean of `F (diag (s ^ o) * g)` over `UnitAddCircle` equals
`q 0 * (∏ τ, m_{u τ}(g τ)) * F 1`. -/
theorem IsHolOfWeight.circle_mean_principalMinorProd {ε ε' : n → ℤˣ} {o : n → ℤ} {u : Φ → n → ℤ}
    {F : (Φ → TauCeti.Fock.unitaryGroup ε) → ℂ} (ho : Function.Injective o)
    (hF : IsHolOfWeight ε o u F ε') (hu : ∀ τ : Φ, TauCeti.IsKDominant ε' o (u τ))
    {g : Φ → TauCeti.Fock.unitaryGroup ε}
    (hg : ∀ τ : Φ, ((g τ : GL n ℂ) : Matrix n n ℂ) ∈ TauCeti.Fock.blockDiagonalSubalgebra ε')
    {q : ℂ → ℂ} (hq : AnalyticOnNhd ℂ q (closedBall 0 1)) :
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
        exact mul_mem (diagonal_mem_blockDiagonalSubalgebra ε' _) (hcmem τ t), one_mem _⟩
    simpa [TauCeti.Fock.val_diagTorus, Matrix.diagChar_def] using h1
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

/-- Averaging over a probability space of measure-preserving maps leaves a Bochner integral
unchanged. -/
private theorem integral_eq_of_probability_mean {G Ω : Type*} [MeasurableSpace G]
    [MeasurableSpace Ω] {μ : Measure G} [SFinite μ] {ν : Measure Ω} [IsProbabilityMeasure ν]
    {f g : G → ℂ} {T : Ω → G → G} (hT_meas : Measurable T.uncurry)
    (hT : ∀ θ : Ω, MeasurePreserving (T θ) μ μ) (hf : Integrable f μ)
    (hmean : ∀ x : G, ∫ θ : Ω, f (T θ x) ∂ν = g x) :
    ∫ x : G, f x ∂μ = ∫ x : G, g x ∂μ := by
  calc ∫ x : G, f x ∂μ = ∫ _ : Ω, (∫ x : G, f x ∂μ) ∂ν := by simp
    _ = ∫ x : G, (∫ θ : Ω, f (T θ x) ∂ν) ∂μ :=
        (MeasureTheory.integral_integral_skew_product (MeasurePreserving.id ν)
          (ae_of_all _ fun θ ↦ (hT θ).map_eq) (hf.comp_snd ν) hT_meas).symm
    _ = ∫ x : G, g x ∂μ := by simp only [hmean]

omit [Fintype Φ] in
/-- The circle subgroup `θ ↦ diag (θ ^ o)` is continuous into `GL n ℂ`. -/
private theorem continuous_diagTorus_GL (ε : n → ℤˣ) (o : n → ℤ) :
    Continuous fun θ : UnitAddCircle ↦
      (TauCeti.Fock.diagTorus ε (fun i : n ↦ θ.toCircle ^ o i) : GL n ℂ) := by
  have hcirc : Continuous fun θ : UnitAddCircle ↦ (θ.toCircle : ℂ) :=
    continuous_subtypeVal.comp AddCircle.continuous_toCircle
  have hpow (k : ℤ) : Continuous fun θ : UnitAddCircle ↦ (θ.toCircle : ℂ) ^ k :=
    continuous_iff_continuousAt.2 fun θ ↦
      hcirc.continuousAt.zpow₀ k (Or.inl (Circle.coe_ne_zero _))
  rw [Units.continuous_iff]
  refine ⟨continuous_matrix fun i j ↦ ?_, continuous_matrix fun i j ↦ ?_⟩
  · have hval (θ : UnitAddCircle) :
        ((TauCeti.Fock.diagTorus ε (fun a ↦ θ.toCircle ^ o a) : GL n ℂ) : Matrix n n ℂ) i j =
          Matrix.diagonal (fun a ↦ (θ.toCircle : ℂ) ^ o a) i j := by
      simp [TauCeti.Fock.val_diagTorus]
    change Continuous fun θ : UnitAddCircle ↦
      ((TauCeti.Fock.diagTorus ε (fun a ↦ θ.toCircle ^ o a) : GL n ℂ) : Matrix n n ℂ) i j
    simp only [hval]
    by_cases hij : i = j
    · subst hij
      simpa only [Matrix.diagonal_apply_eq] using hpow (o i)
    · simpa only [Matrix.diagonal_apply_ne _ hij] using continuous_const
  · have hinv (θ : UnitAddCircle) :
        (↑(TauCeti.Fock.diagTorus ε (fun a ↦ θ.toCircle ^ o a) : GL n ℂ)⁻¹ : Matrix n n ℂ) i j =
          Matrix.diagonal (fun a ↦ (θ.toCircle : ℂ) ^ (-o a)) i j := by
      rw [← Subgroup.coe_inv, ← map_inv, TauCeti.Fock.val_diagTorus]
      by_cases hij : i = j
      · subst hij
        simp [_root_.zpow_neg]
      · simp [Matrix.diagonal_apply_ne _ hij]
    change Continuous fun θ : UnitAddCircle ↦
      (↑(TauCeti.Fock.diagTorus ε (fun a ↦ θ.toCircle ^ o a) : GL n ℂ)⁻¹ : Matrix n n ℂ) i j
    simp only [hinv]
    by_cases hij : i = j
    · subst hij
      simpa only [Matrix.diagonal_apply_eq] using hpow (-o i)
    · simpa only [Matrix.diagonal_apply_ne _ hij] using continuous_const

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
        Matrix.diagonal (fun i ↦ (θ.toCircle : ℂ) ^ o i) * ((k : GL n ℂ) : Matrix n n ℂ) := by
      simp [T, TauCeti.Fock.diagTorusK_val]
    rw [hval, (Matrix.blockTriangular_diagonal _).principalMinorProd_mul_left,
      Matrix.principalMinorProd_diagonal fun i ↦ zpow_ne_zero _ (Circle.coe_ne_zero _),
      map_mul, map_prod, ← Finset.prod_inv_distrib]
    congr 1
    refine Finset.prod_congr rfl fun i _ ↦ ?_
    rw [map_zpow₀, map_zpow₀, ← Circle.coe_inv_eq_conj, Circle.coe_inv, _root_.inv_zpow,
      _root_.inv_zpow]
  have hcoe (θ : UnitAddCircle) :
      (fun _ : Unit ↦
        (⟨((T θ * k : TauCeti.Fock.maxCompact ε) : GL n ℂ),
          TauCeti.Fock.maxCompact_le_unitaryGroup ε (T θ * k).property⟩ :
          TauCeti.Fock.unitaryGroup ε)) =
        fun _ : Unit ↦ TauCeti.Fock.diagTorus ε (fun i ↦ θ.toCircle ^ o i) *
          ⟨k.val, TauCeti.Fock.maxCompact_le_unitaryGroup ε k.property⟩ := by
    ext _ i j
    simp [T, TauCeti.Fock.diagTorusK_val, TauCeti.Fock.val_diagTorus]
  change ∫ θ : UnitAddCircle,
      F (fun _ : Unit ↦ ⟨((T θ * k : TauCeti.Fock.maxCompact ε) : GL n ℂ), _⟩) *
        conj ((((T θ * k : TauCeti.Fock.maxCompact ε) : GL n ℂ) :
          Matrix n n ℂ).principalMinorProd w)
      ∂AddCircle.haarAddCircle = _
  simp only [hconj, hcoe]
  simpa only [Fintype.prod_unique] using
    hF.circle_mean_principalMinorProd ho (fun _ ↦ hw) (fun _ ↦ hk_mem)
      (q := fun _ ↦ conj (((k : GL n ℂ) : Matrix n n ℂ).principalMinorProd w)) analyticOnNhd_const

/-- **Reproducing formula on `K_ε` (Schur orthogonality).** Let `o` be injective, `w : n → ℤ` be
`K`-dominant for `ε` and `o`, and `F` on `Unit → U(ε)` be holomorphic of weight `w` with block
restriction `ε`. Then the integral of `F k * conj (m_w k)` over the maximal compact subgroup
`K_ε = TauCeti.Fock.maxCompact ε` equals `TauCeti.Fock.kTypeNormSq ε w * F 1`. -/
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
  have hT_cont : Continuous T :=
    Continuous.subtype_mk ((continuous_diagTorus_GL ε o).congr fun θ ↦ Units.ext
      (by simp [TauCeti.Fock.val_diagTorus, TauCeti.Fock.diagTorusK_val])) _
  have hint_cont : Continuous fun k : TauCeti.Fock.maxCompact ε ↦
      F (ιK k) * conj (((k : GL n ℂ) : Matrix n n ℂ).principalMinorProd w) :=
    hF_cont.mul (Complex.continuous_conj.comp
      (TauCeti.Fock.continuous_principalMinorProd_maxCompact ε w))
  refine (integral_eq_of_probability_mean (ν := AddCircle.haarAddCircle)
    (T := fun θ k ↦ T θ * k)
    ((hT_cont.comp continuous_fst).mul continuous_snd).measurable
    (fun θ ↦ measurePreserving_mul_left _ (T θ))
    (hint_cont.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _))
    (circle_mean_mul_conj_principalMinorProd ho hw hF)).trans ?_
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
  let χ (w : Φ → n → ℤ) : ℂ := ∏ τ : Φ, ∏ i : n, ((θ.toCircle : ℂ) ^ o i) ^ w τ i
  have hrot :
      (∏ τ : Φ, ((((fun _ : Φ ↦ TauCeti.Fock.diagTorus ε fun i : n ↦ θ.toCircle ^ o i) * h) τ :
            GL n ℂ) : Matrix n n ℂ).principalMinorProd (v τ)) =
        χ v * ∏ τ : Φ, ((h τ : GL n ℂ) : Matrix n n ℂ).principalMinorProd (v τ) := by
    rw [← Finset.prod_mul_distrib]
    refine Finset.prod_congr rfl fun τ _ ↦ ?_
    have hval : ((((fun _ : Φ ↦ TauCeti.Fock.diagTorus ε fun i : n ↦ θ.toCircle ^ o i) * h) τ :
          GL n ℂ) : Matrix n n ℂ) =
        Matrix.diagonal (fun i ↦ (θ.toCircle : ℂ) ^ o i) * ((h τ : GL n ℂ) : Matrix n n ℂ) := by
      simp [TauCeti.Fock.val_diagTorus]
    rw [hval, (Matrix.blockTriangular_diagonal _).principalMinorProd_mul_left,
      Matrix.principalMinorProd_diagonal fun i ↦ zpow_ne_zero _ (Circle.coe_ne_zero _)]
  have hne : χ v ≠ 0 := Finset.prod_ne_zero_iff.2 fun τ _ ↦
    Finset.prod_ne_zero_iff.2 fun i _ ↦ zpow_ne_zero _ (zpow_ne_zero _ (Circle.coe_ne_zero _))
  have hadd : χ (u + v) = χ u * χ v := by
    simp only [χ, Pi.add_apply, zpow_add₀ (zpow_ne_zero _ (Circle.coe_ne_zero _)),
      Finset.prod_mul_distrib]
  change _ * (χ (u + v))⁻¹ = (χ u)⁻¹ * _
  rw [hrot, hadd, mul_inv]
  calc χ v * (∏ τ : Φ, ((h τ : GL n ℂ) : Matrix n n ℂ).principalMinorProd (v τ)) *
          ((χ u)⁻¹ * (χ v)⁻¹)
      = (χ v * (χ v)⁻¹) * (χ u)⁻¹ *
          ∏ τ : Φ, ((h τ : GL n ℂ) : Matrix n n ℂ).principalMinorProd (v τ) := by ring
    _ = (χ u)⁻¹ * ∏ τ : Φ, ((h τ : GL n ℂ) : Matrix n n ℂ).principalMinorProd (v τ) := by
        rw [mul_inv_cancel₀ hne, one_mul]

/-- **Circle mean for the model function `holMinorsPi`.** Let `o` be positive-first for `ε`, let
each `u τ` be `K`-dominant for `ε` and `o`, and let `F` be holomorphic of weight `u`. Then the
weighted circle mean of `F (diag (s ^ o) * h)` over `UnitAddCircle` equals
`holMinorsPi ε u h * F 1`. -/
theorem IsHolOfWeight.circle_mean_holMinorsPi {ε : n → ℤˣ} {o : n → ℤ} {u : Φ → n → ℤ}
    {F : (Φ → TauCeti.Fock.unitaryGroup ε) → ℂ} (ho : IsPosFirstOrder ε o)
    (hu : ∀ τ : Φ, TauCeti.IsKDominant ε o (u τ)) (hF : IsHolOfWeight ε o u F)
    (h : Φ → TauCeti.Fock.unitaryGroup ε) :
    ∫ θ : UnitAddCircle,
        F ((fun _ : Φ ↦ TauCeti.Fock.diagTorus ε fun i : n ↦ θ.toCircle ^ o i) * h) *
          (∏ τ : Φ, ∏ i : n, ((θ.toCircle : ℂ) ^ o i) ^ u τ i)⁻¹
        ∂AddCircle.haarAddCircle =
      holMinorsPi ε u h * F 1 := by
  have ho_inj : Function.Injective o := (isPosFirstOrder_iff.1 ho).1
  let c (τ : Φ) (i : n) : ℤ := if ε i = 1 then 2 * ∑ j : n, |u τ j| else 0
  have hden : IsHolOfWeight ε o c
      (fun g ↦ ∏ τ : Φ, ((g τ : GL n ℂ) : Matrix n n ℂ).principalMinorProd (c τ)) := by
    simpa only [Matrix.one_mul] using
      isHolOfWeight_principalMinorProd (ε := ε) (ε' := 1) (u := c) ho_inj
        (fun τ ↦ (ho.isKDominant_shift (hu τ)).2) isUnit_one
  let r (θ : UnitAddCircle) : Φ → TauCeti.Fock.unitaryGroup ε :=
    fun _ ↦ TauCeti.Fock.diagTorus ε fun i : n ↦ θ.toCircle ^ o i
  have hmean :
      ∫ θ : UnitAddCircle,
          F (r θ * h) *
            (∏ τ : Φ, (((r θ * h) τ : GL n ℂ) : Matrix n n ℂ).principalMinorProd (c τ)) *
            (∏ τ : Φ, ∏ i : n, ((θ.toCircle : ℂ) ^ o i) ^ (u + c) τ i)⁻¹
          ∂AddCircle.haarAddCircle =
        (∏ τ : Φ, ((h τ : GL n ℂ) : Matrix n n ℂ).principalMinorProd (u τ + c τ)) * F 1 := by
    simpa [r, Pi.mul_def, Pi.add_def] using
      (hF.mul ho_inj hden).circle_mean_principalMinorProd ho_inj
        (fun τ ↦ (ho.isKDominant_shift (hu τ)).1) (fun _ ↦ by simp) (q := fun _ ↦ 1)
        analyticOnNhd_const
  have hden_ne : ∏ τ : Φ, ((h τ : GL n ℂ) : Matrix n n ℂ).principalMinorProd (c τ) ≠ 0 :=
    Finset.prod_ne_zero_iff.2 fun τ _ ↦ principalMinorProd_ite_ne_zero ε (h τ)
      (mul_nonneg zero_le_two (Finset.sum_nonneg fun j _ ↦ abs_nonneg (u τ j)))
  rw [holMinorsPi_eq_div, div_mul_eq_mul_div, eq_div_iff hden_ne, ← hmean, ← integral_mul_const]
  refine integral_congr_ae (ae_of_all _ fun θ ↦ ?_)
  dsimp only [r]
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
  have hr_cont : Continuous r :=
    continuous_pi fun _ ↦ (continuous_diagTorus_GL ε o).subtype_mk _
  rw [← integral_complex_ofReal, ← integral_mul_const]
  refine integral_eq_of_probability_mean (ν := AddCircle.haarAddCircle)
    (T := fun θ h ↦ r θ * h) ((hr_cont.comp continuous_fst).mul continuous_snd).measurable
    (fun θ ↦ measurePreserving_mul_left μ (r θ)) hF_int fun h ↦ ?_
  have hrot (θ : UnitAddCircle) :
      conj (holMinorsPi ε u (r θ * h)) =
        (∏ τ : Φ, ∏ i : n, ((θ.toCircle : ℂ) ^ o i) ^ u τ i)⁻¹ * conj (holMinorsPi ε u h) := by
    rw [holMinorsPi_diagTorus_mul, map_mul, map_prod, ← Finset.prod_inv_distrib]
    congr 1
    refine Finset.prod_congr rfl fun τ _ ↦ ?_
    rw [map_prod, ← Finset.prod_inv_distrib]
    refine Finset.prod_congr rfl fun i _ ↦ ?_
    rw [map_zpow₀, Circle.coe_zpow, map_zpow₀, ← Circle.coe_inv_eq_conj, Circle.coe_inv,
      _root_.inv_zpow, _root_.inv_zpow]
  calc ∫ θ : UnitAddCircle, F (r θ * h) * conj (holMinorsPi ε u (r θ * h))
        ∂AddCircle.haarAddCircle
      = (∫ θ : UnitAddCircle, F (r θ * h) *
          (∏ τ : Φ, ∏ i : n, ((θ.toCircle : ℂ) ^ o i) ^ u τ i)⁻¹ ∂AddCircle.haarAddCircle) *
            conj (holMinorsPi ε u h) := by
        simp only [hrot, ← mul_assoc, integral_mul_const]
    _ = holMinorsPi ε u h * F 1 * conj (holMinorsPi ε u h) := by
        rw [hF.circle_mean_holMinorsPi ho hu]
    _ = ((‖holMinorsPi ε u h‖ ^ 2 : ℝ) : ℂ) * F 1 := by
        rw [mul_right_comm, Complex.mul_conj', Complex.ofReal_pow]

/-- **Uniqueness under Hermitian symmetry.** If `o` is positive-first for `ε`, each `u τ` is
`K`-dominant for `ε` and `o`, `F` is holomorphic of weight `u`, and `F g⁻¹ = conj (F g)` for all
`g ∈ U(ε)^Φ`, then `F h = holMinorsPi ε u h * F 1`. -/
theorem IsHolOfWeight.eq_holMinorsPi_mul {ε : n → ℤˣ} {o : n → ℤ} {u : Φ → n → ℤ}
    {F : (Φ → TauCeti.Fock.unitaryGroup ε) → ℂ} (ho : IsPosFirstOrder ε o)
    (hu : ∀ τ : Φ, TauCeti.IsKDominant ε o (u τ)) (hF : IsHolOfWeight ε o u F)
    (hF_inv : ∀ g : Φ → TauCeti.Fock.unitaryGroup ε, F g⁻¹ = conj (F g))
    (h : Φ → TauCeti.Fock.unitaryGroup ε) :
    F h = holMinorsPi ε u h * F 1 := by
  have hleft (t : Φ → n → Circle) (y : Φ → TauCeti.Fock.unitaryGroup ε) :
      F ((fun τ ↦ TauCeti.Fock.diagTorus ε (t τ))⁻¹ * y) =
        (∏ τ : Φ, ∏ i : n, ((t τ i : ℂ) ^ u τ i))⁻¹ * F y := by
    have hconj := congrArg conj (hF.apply_mul_diagTorus (fun _ ↦ by simp) (h := y⁻¹) t)
    rw [← hF_inv, _root_.mul_inv_rev, inv_inv, map_mul, ← hF_inv, inv_inv] at hconj
    refine hconj.trans (congrArg (· * F y) ?_)
    rw [map_prod, ← Finset.prod_inv_distrib]
    refine Finset.prod_congr rfl fun τ _ ↦ ?_
    rw [map_prod, ← Finset.prod_inv_distrib]
    refine Finset.prod_congr rfl fun i _ ↦ ?_
    rw [map_zpow₀, ← Circle.coe_inv_eq_conj, Circle.coe_inv, _root_.inv_zpow]
  have hconst (θ : UnitAddCircle) :
      F ((fun _ : Φ ↦ TauCeti.Fock.diagTorus ε fun i : n ↦ θ.toCircle ^ o i) * h) *
        (∏ τ : Φ, ∏ i : n, ((θ.toCircle : ℂ) ^ o i) ^ u τ i)⁻¹ = F h := by
    have hstep := hleft (fun _ i ↦ θ.toCircle ^ o i)
      ((fun _ : Φ ↦ TauCeti.Fock.diagTorus ε fun i : n ↦ θ.toCircle ^ o i) * h)
    rw [inv_mul_cancel_left] at hstep
    simpa only [Circle.coe_zpow, mul_comm] using hstep.symm
  calc F h = ∫ _ : UnitAddCircle, F h ∂AddCircle.haarAddCircle := by simp
    _ = ∫ θ : UnitAddCircle,
          F ((fun _ : Φ ↦ TauCeti.Fock.diagTorus ε fun i : n ↦ θ.toCircle ^ o i) * h) *
            (∏ τ : Φ, ∏ i : n, ((θ.toCircle : ℂ) ^ o i) ^ u τ i)⁻¹
          ∂AddCircle.haarAddCircle := by
        simp only [hconst]
    _ = holMinorsPi ε u h * F 1 := hF.circle_mean_holMinorsPi ho hu h

end TauCeti.DiscreteSeries
