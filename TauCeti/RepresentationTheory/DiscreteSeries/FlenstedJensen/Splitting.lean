/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Matrix.Accretive
public import TauCeti.RepresentationTheory.DiscreteSeries.FlenstedJensen
import Mathlib.Analysis.Calculus.Deriv.Prod
import TauCeti.Analysis.Calculus.ContDiff.Matrix
import TauCeti.Analysis.HeisenbergModel.Fock.BlockDiagonal
import TauCeti.Analysis.Matrix.IndefiniteUnitaryGroup.CompactPart
import TauCeti.Analysis.Matrix.Normed
import TauCeti.Analysis.Matrix.UnitaryGroup.PrincipalMinor.ParametricIntegral
import TauCeti.LinearAlgebra.Matrix.Charpoly.Inverse
import TauCeti.RepresentationTheory.DiscreteSeries.Flag.MaximalCompact
import TauCeti.RepresentationTheory.DiscreteSeries.LowestKType.Order

/-!
# Flensted-Jensen's function: independence of the splitting and analyticity

Let `G = U(ε)` with maximal compact subgroup `K`, let `l = 2λ` be a doubled Harish-Chandra parameter
with lowest `K`-type `Λ`, and let `c_λ(g) = Ξ_l(a_g, a_g⁻¹ g)` be Flensted-Jensen's function
(`TauCeti.DiscreteSeries.flenstedJensen`), where `a_g` is the block diagonal part of `g`. Suppose
that the entries of `l` are distinct and of one parity and that `a_g⁻¹ g` is strictly accretive.
Then `a_g` can be replaced by any other block diagonal `a` with `a⁻¹ g` strictly accretive, and if
`g = p z q*` with `p`, `q` block diagonal and `z` strictly accretive, then

`c_λ(g) = (∫_K m_Λ(p k) · conj m_Λ(q k) / m_{-(λ+ρ)}(k* z k) dk) / ‖m_Λ‖²_K`.

The reason is that the integral on the right, read as a function of `p` and of `r = q*` for fixed
`g`, is complex analytic and unchanged under `(p, r) ↦ (p x, x* r)` for `x` invertible and block
diagonal. As `x ↦ x*` is antilinear, its complex derivative in `p` alone vanishes in the block
diagonal directions, and the block diagonal `a` with `a⁻¹ g` strictly accretive form a convex set.

The hypothesis on `g` is that `a_g⁻¹ g` is strictly accretive. This holds at every point of `G`
(`TauCeti.DiscreteSeries.isStrictlyAccretive_inv_compactPart_mul_coe`), and it is an open condition,
so the formulas also hold near `G` in the space of all matrices.

## Main results

In the first five statements the entries of `l` are distinct and of one parity.

* `TauCeti.DiscreteSeries.flenstedJensen_eq_flenstedJensenIntegral`: `c_λ(g) = Ξ_l(a, a⁻¹ g)` for
  every block diagonal `a` with `a⁻¹ g` strictly accretive, if `a_g⁻¹ g` is strictly accretive.
* `TauCeti.DiscreteSeries.flenstedJensen_mul_mul_conjTranspose`: the integral formula above for
  `c_λ(g)` at `g = p z q*`, for `p`, `q` block diagonal and `z` and `a_g⁻¹ g` strictly accretive.
* `TauCeti.DiscreteSeries.flenstedJensen_polar`: specialization of the splitting formula to
  `p z q⁻¹` with `p, q ∈ K` and `z ∈ U(ε)` strictly accretive.
* `TauCeti.DiscreteSeries.flenstedJensenIntegral_inv_mul_eq_integral`: the same formula for
  `Ξ_l(a, a⁻¹ g)`, for every block diagonal `a` with `a⁻¹ g` strictly accretive.
* `TauCeti.DiscreteSeries.flenstedJensenIntegral_one_mul_mul`:
  `Ξ_l(1, b' y b) = b'^Λ · b^Λ · Ξ_l(1, y)` for block diagonal `b'` and `b`, triangular for `l` and
  for `-l`, if `y` and `b' y b` are strictly accretive.
* `TauCeti.DiscreteSeries.flenstedJensen_mul_right_of_blockTriangular`: right multiplication by a
  block diagonal matrix triangular for `-l` acts by the diagonal character of the lowest `K`-type
  when the normalized matrices before and after multiplication are strictly accretive.
* `TauCeti.DiscreteSeries.analyticAt_flenstedJensen`: for every `l`, `c_λ` is complex analytic at
  every `g` with `a_g⁻¹ g` strictly accretive, in particular at every point of `G`
  (`TauCeti.DiscreteSeries.analyticAt_flenstedJensen_coe`).

## References

* M. Flensted-Jensen, *Discrete series for semisimple symmetric spaces*, Ann. of Math. 111 (1980),
  253–311.
* B. Sun, *Matrix coefficients of cohomologically induced representations*, Compositio Math. 143
  (2007), Theorem 1.1.
* The shorter formal proof of the Riemann hypothesis for Dirichlet `L`-functions,
  <https://github.com/lsernau/grh-lean/tree/72fead102f663d5c7a407964a13dc0cf9d977207/grh>
  (Apache 2.0, Copyright 2026 Anthropic, PBC): the statements follow
  `New.flenstedJensen_eq_of_accretive`, `New.dsCoeff_eq_flenstedJensen`,
  `New.dsCoeff_eq_integral_of_eq_mul_mul_conjTranspose`,
  `New.DiscreteSeries.flenstedJensen_triangular_mul_mul_triangular` and
  `New.HCParam.analyticAt_dsCoeff` in
  `src/Lib/DiscreteSeries/FlenstedJensen/CasimirEigenfunction.lean`, for matrices near `G` in place
  of elements of `G`.
-/

public section

open MeasureTheory Matrix TauCeti.Fock
open scoped ComplexConjugate ComplexOrder Matrix.Norms.Operator Topology

namespace TauCeti.DiscreteSeries

variable {ι : Type*} [Fintype ι] [DecidableEq ι] {ε : ι → ℤˣ} {l : ι → ℤ}

/-- The integral `∫_K m_Λ(p k) · conj m_Λ(q k) / m_{-(λ+ρ)}(k* z k) dk` of a splitting
`g = p z q*`. -/
private noncomputable def splittingIntegral (ε : ι → ℤˣ) (l : ι → ℤ) (p q z : Matrix ι ι ℂ) : ℂ :=
  ∫ k : maxCompact ε, (p * ((k : GL ι ℂ) : Matrix ι ι ℂ)).principalMinorProd (lowestKType ε l) *
    conj ((q * ((k : GL ι ℂ) : Matrix ι ι ℂ)).principalMinorProd (lowestKType ε l)) /
    (star ((k : GL ι ℂ) : Matrix ι ι ℂ) * z * ((k : GL ι ℂ) : Matrix ι ι ℂ)).principalMinorProd
      (-paramAddRho l) ∂haarProb (maxCompact ε)

private theorem flenstedJensenIntegral_eq_splittingIntegral (a z : Matrix ι ι ℂ) :
    flenstedJensenIntegral ε l a z =
      splittingIntegral ε l a 1 z / kTypeNormSq ε (lowestKType ε l) := by
  simp only [flenstedJensenIntegral_def, splittingIntegral, Matrix.one_mul]

/-- The integrand of the splitting `g = p z q*` at `k`, extended from `K` to all matrices `y`, with
`y⁻¹*` in place of `k` in the denominator. -/
private noncomputable def splittingDensity (ε : ι → ℤˣ) (l : ι → ℤ) (p q z y : Matrix ι ι ℂ) : ℂ :=
  (p * y).principalMinorProd (lowestKType ε l) *
    conj ((q * y).principalMinorProd (lowestKType ε l)) /
      (y⁻¹ * z * y⁻¹ᴴ).principalMinorProd (-paramAddRho l)

private theorem continuousOn_splittingDensity (p q : GL ι ℂ) {z : Matrix ι ι ℂ}
    (hz : z.IsStrictlyAccretive) :
    ContinuousOn (splittingDensity ε l p q z) {y | y ∈ blockDiagonalSubalgebra ε ∧ IsUnit y} := by
  rintro _ ⟨-, y, rfl⟩
  refine (Units.isOpenEmbedding_val.continuousAt_iff.1 (Continuous.continuousAt ?_)
    ).continuousWithinAt
  have h (g : GL ι ℂ) : Continuous fun y : GL ι ℂ ↦
      ((g : Matrix ι ι ℂ) * (y : Matrix ι ι ℂ)).principalMinorProd (lowestKType ε l) :=
    (continuous_principalMinorProd _).comp (continuous_const.mul continuous_id)
  have hinv (y : GL ι ℂ) : (y : Matrix ι ι ℂ)⁻¹ * z * (y : Matrix ι ι ℂ)⁻¹ᴴ =
      ((star y⁻¹ : GL ι ℂ) : Matrix ι ι ℂ)ᴴ * z * (star y⁻¹ : GL ι ℂ) := by
    simp [star_eq_conjTranspose]
  refine ((h p).mul (Complex.continuous_conj.comp (h q))).div ?_ fun y ↦ ?_
  · simp only [hinv]
    exact (continuous_principalMinorProd_conjTranspose_mul_mul
      ((isUnit_iff_isUnit_det z).2 hz.det_ne_zero.isUnit) _).comp
        (continuous_star.comp continuous_inv)
  · rw [hinv]
    exact (hz.conjTranspose_mul_mul_of_isUnit (star y⁻¹ : GL ι ℂ).isUnit
      ).principalMinorProd_ne_zero _

/-- Let `l` be injective with entries of one parity. The weights `Λ` of the numerator and `-(λ+ρ)`
of the denominator add up to `-2ρ_c`, so the extended integrand is a density on the flags of the
block diagonal matrices: under `y ↦ y b`, for `b` block diagonal and triangular for `-l`, it is
multiplied by the square of the absolute value of the character of weight `-2ρ_c` at `b`. -/
private theorem splittingDensity_mul (hl : l.Injective) (hpar : ∀ a b, Even (l a - l b))
    (p q z : Matrix ι ι ℂ) (y : GL ι ℂ) {b : GL ι ℂ}
    (hbε : (b : Matrix ι ι ℂ) ∈ blockDiagonalSubalgebra ε)
    (hb : b ∈ blockTriangularGroup ℂ (-l)) :
    splittingDensity ε l p q z (y * b) =
      ‖diagChar (-twoRhoOn l fun i j ↦ ε i = ε j) (b : Matrix ι ι ℂ)‖ ^ 2 •
        splittingDensity ε l p q z y := by
  set Λ := lowestKType ε l
  set w := -paramAddRho l
  have ho : (-l).Injective := neg_injective.comp hl
  have hd := apply_self_ne_zero_of_mem_blockTriangularGroup ℂ hb ho
  have hbt : (b : Matrix ι ι ℂ).BlockTriangular (-l) := mem_blockTriangularGroup_iff.1 hb
  have hΛ (g : Matrix ι ι ℂ) : (g * (y * b)).principalMinorProd Λ =
      (g * y).principalMinorProd Λ * diagChar Λ (b : Matrix ι ι ℂ) := by
    rw [← Matrix.mul_assoc]
    exact (isKDominant_lowestKType ε hl hpar).principalMinorProd_mul_right ho
      (mem_blockDiagonalSubalgebra_iff_apply_eq_zero.1 hbε) hbt hd _
  -- `b⁻¹*` is triangular for `l`, along which `w` is antitone.
  have hb' : star b⁻¹ ∈ blockTriangularGroup ℂ l := by
    have h := mem_blockTriangularGroup_iff.1 (inv_mem hb)
    exact mem_blockTriangularGroup_iff.2 fun i j hij ↦ by
      simpa [star_eq_conjTranspose] using congrArg star (h (show (-l) i < (-l) j by simpa))
  have hw : ((y * b : Matrix ι ι ℂ)⁻¹ * z * (y * b : Matrix ι ι ℂ)⁻¹ᴴ).principalMinorProd w =
      ((‖diagChar w (b : Matrix ι ι ℂ)‖ ^ 2)⁻¹ : ℝ) *
        ((y : Matrix ι ι ℂ)⁻¹ * z * (y : Matrix ι ι ℂ)⁻¹ᴴ).principalMinorProd w := by
    have h := principalMinorProd_conjTranspose_mul_mul_of_mem_blockTriangularGroup hl
      (isKDominant_neg_paramAddRho 1 l) z (y : Matrix ι ι ℂ)⁻¹ᴴ hb'
    have hchar : ‖diagChar w ((star b⁻¹ : GL ι ℂ) : Matrix ι ι ℂ)‖ =
        ‖diagChar w (b : Matrix ι ι ℂ)‖⁻¹ := by
      have hinv := hbt.diagChar_inv ho ((isUnit_iff_isUnit_det _).1 b.isUnit).ne_zero w
      rw [← norm_inv, ← hinv, ← norm_star]
      simp [diagChar_def, star_eq_conjTranspose]
    rw [hchar, inv_pow] at h
    simpa [Matrix.mul_inv_rev, star_eq_conjTranspose, Matrix.mul_assoc] using h
  have hsum : -twoRhoOn l (fun i j ↦ ε i = ε j) = Λ + w := funext fun i ↦ by
    simp only [Λ, w, lowestKType_def, Pi.neg_apply, Pi.add_apply]
    ring
  have hw0 : (‖diagChar w (b : Matrix ι ι ℂ)‖ : ℂ) ≠ 0 := by
    simpa [diagChar_def, Finset.prod_eq_zero_iff] using fun i ↦ zpow_ne_zero _ (hd i)
  have hdef (y : Matrix ι ι ℂ) : splittingDensity ε l p q z y =
      (p * y).principalMinorProd Λ * conj ((q * y).principalMinorProd Λ) /
        (y⁻¹ * z * y⁻¹ᴴ).principalMinorProd w := rfl
  simp only [hdef, hΛ, hw]
  rw [hsum, diagChar_add hd, norm_mul, Complex.real_smul, map_mul]
  push_cast
  rw [mul_pow, ← Complex.mul_conj' (diagChar Λ (b : Matrix ι ι ℂ))]
  field_simp

/-- **Invariance of the splitting integral.** Let `l` be injective with entries of one parity. The
integral of the splitting `g = p z q*` with `p`, `q` invertible and `z` strictly accretive is
unchanged when `p`, `q`, `z` are replaced by `p x`, `q x`, `x⁻¹ z x⁻¹*` for `x` invertible and block
diagonal: the extended integrand is a density on the flags of the block diagonal matrices. -/
private theorem splittingIntegral_mul_mul (hl : l.Injective) (hpar : ∀ a b, Even (l a - l b))
    {p q x z : Matrix ι ι ℂ} (hp : IsUnit p) (hq : IsUnit q) (hx : IsUnit x)
    (hxε : x ∈ blockDiagonalSubalgebra ε) (hz : z.IsStrictlyAccretive) :
    splittingIntegral ε l (p * x) (q * x) (x⁻¹ * z * x⁻¹ᴴ) = splittingIntegral ε l p q z := by
  lift x to GL ι ℂ using hx
  lift p to GL ι ℂ using hp
  lift q to GL ι ℂ using hq
  have hk (k : maxCompact ε) (y : Matrix ι ι ℂ) : splittingDensity ε l p q z (y * (k : GL ι ℂ)) =
      (p * y * (k : GL ι ℂ)).principalMinorProd (lowestKType ε l) *
        conj ((q * y * (k : GL ι ℂ)).principalMinorProd (lowestKType ε l)) /
          (star ((k : GL ι ℂ) : Matrix ι ι ℂ) * (y⁻¹ * z * y⁻¹ᴴ) *
            (k : GL ι ℂ)).principalMinorProd (-paramAddRho l) := by
    have hinv : ((k : GL ι ℂ) : Matrix ι ι ℂ)⁻¹ = ((k : GL ι ℂ) : Matrix ι ι ℂ)ᴴ :=
      inv_eq_left_inv (mem_unitaryGroup_iff'.1
        (mem_maxCompact_iff_mem_unitaryGroup_and_mem_blockDiagonalSubalgebra.1 k.property).1)
    simp only [splittingDensity, Matrix.mul_inv_rev, hinv, conjTranspose_mul,
      conjTranspose_conjTranspose, star_eq_conjTranspose, Matrix.mul_assoc]
  have h := integral_haarProb_maxCompact_mul_left_eq_self hl (continuousOn_splittingDensity p q hz)
    (fun y b _ hbε hb ↦ splittingDensity_mul hl hpar p q z y hbε hb) hxε
  have h1 (k : maxCompact ε) := hk k 1
  simp only [Matrix.one_mul, Matrix.mul_one, inv_one, conjTranspose_one] at h1
  simp only [hk, h1] at h
  exact h

/-- If the entries of `A`, `B` and `Z` are complex analytic at `x`, the matrices `A x` and `B x` are
invertible and `Z x` is strictly accretive, then the integral of the splitting with `p = A y`,
`q* = B y` and `z = Z y` is a complex analytic function of `y` at `x`. -/
private theorem analyticAt_splittingIntegral {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
    {A B Z : E → Matrix ι ι ℂ} {x : E} (hA : ∀ a c, AnalyticAt ℂ (fun y ↦ A y a c) x)
    (hB : ∀ a c, AnalyticAt ℂ (fun y ↦ B y a c) x) (hZ : ∀ a c, AnalyticAt ℂ (fun y ↦ Z y a c) x)
    (hAx : (A x).det ≠ 0) (hBx : (B x).det ≠ 0) (hZx : (Z x).IsStrictlyAccretive) :
    AnalyticAt ℂ (fun y ↦ splittingIntegral ε l (A y) (B y)ᴴ (Z y)) x := by
  have h := analyticAt_integral_principalMinorProd_mul_mul_inv (haarProb (maxCompact ε))
    (integrable_const (1 : ℂ)) (Units.continuous_val.comp continuous_subtypeVal)
    (fun k ↦ (mem_maxCompact_iff_mem_unitaryGroup_and_mem_blockDiagonalSubalgebra.1 k.property).1)
    (lowestKType ε l) (lowestKType ε l) (-paramAddRho l) hA hB hZ hAx hBx hZx
  refine h.congr (.of_forall fun y ↦ ?_)
  simp only [splittingIntegral]
  refine integral_congr_ae (ae_of_all _ fun k ↦ ?_)
  simp only [Function.comp_apply, one_mul, div_eq_mul_inv, star_eq_conjTranspose]
  rw [starRingEnd_apply, ← principalMinorProd_conjTranspose, conjTranspose_mul,
    conjTranspose_conjTranspose]

/-- If `p⁻¹ g` is strictly accretive, then the integral of the splitting `g = x (x⁻¹ g r⁻¹) r`, with
`r` in place of `q*`, is a complex analytic function of `(x, r)` at `(p, 1)`. -/
private theorem analyticAt_splittingIntegral_inv_mul_mul_inv {g p : Matrix ι ι ℂ}
    (hp : (p⁻¹ * g).IsStrictlyAccretive) :
    AnalyticAt ℂ (fun x : Matrix ι ι ℂ × Matrix ι ι ℂ ↦
      splittingIntegral ε l x.1 x.2ᴴ (x.1⁻¹ * g * x.2⁻¹)) (p, 1) := by
  have h₁ (a c : ι) : AnalyticAt ℂ (fun x : Matrix ι ι ℂ × Matrix ι ι ℂ ↦ x.1 a c) (p, 1) :=
    (analyticAt_apply_apply a c p).comp_of_eq analyticAt_fst rfl
  have h₂ (a c : ι) : AnalyticAt ℂ (fun x : Matrix ι ι ℂ × Matrix ι ι ℂ ↦ x.2 a c) (p, 1) :=
    (analyticAt_apply_apply a c 1).comp_of_eq analyticAt_snd rfl
  exact analyticAt_splittingIntegral h₁ h₂
    (AnalyticAt.matrix_mul_apply (AnalyticAt.matrix_mul_apply
      (AnalyticAt.matrix_inv_apply h₁ hp.det_ne_zero_of_inv_mul)
        fun _ _ ↦ analyticAt_const (v := g _ _)) (AnalyticAt.matrix_inv_apply h₂ (by simp)))
    hp.det_ne_zero_of_inv_mul (by simp) (by simpa using hp)

/-- Let `l` be injective with entries of one parity and `p⁻¹ g` strictly accretive. At `(p, 1)`, the
complex derivative in `p` alone of the integral of the splitting `g = p (p⁻¹ g r⁻¹) r` vanishes in
the block diagonal directions, since `x ↦ x*` is antilinear. -/
private theorem fderiv_splittingIntegral_eq_zero (hl : l.Injective)
    (hpar : ∀ a b, Even (l a - l b)) {g p X : Matrix ι ι ℂ} (hp : (p⁻¹ * g).IsStrictlyAccretive)
    (hX : X ∈ blockDiagonalSubalgebra ε) :
    fderiv ℂ (fun x : Matrix ι ι ℂ × Matrix ι ι ℂ ↦
      splittingIntegral ε l x.1 x.2ᴴ (x.1⁻¹ * g * x.2⁻¹)) (p, 1) (p * X, 0) = 0 := by
  have hΦ := (analyticAt_splittingIntegral_inv_mul_mul_inv (ε := ε) (l := l) hp
    ).differentiableAt.hasFDerivAt
  set Φ := fun x : Matrix ι ι ℂ × Matrix ι ι ℂ ↦
    splittingIntegral ε l x.1 x.2ᴴ (x.1⁻¹ * g * x.2⁻¹)
  set L := fderiv ℂ Φ (p, 1)
  -- `Φ` is constant along `s ↦ (p (1 + s Y), (1 + s Y)*)` for real `s` near `0`.
  have hzero {Y : Matrix ι ι ℂ} (hY : Y ∈ blockDiagonalSubalgebra ε) : L (p * Y, Yᴴ) = 0 := by
    have hc : HasDerivAt (fun s : ℝ ↦ (p + s • (p * Y), (1 : Matrix ι ι ℂ) + s • Yᴴ))
        (p * Y, Yᴴ) 0 := by
      have h (A B : Matrix ι ι ℂ) : HasDerivAt (fun s : ℝ ↦ A + s • B) B 0 :=
        (((hasDerivAt_id (0 : ℝ)).smul_const B).const_add A).congr_deriv (one_smul ℝ B)
      exact (h p _).prodMk (h 1 _)
    have h := (hΦ.restrictScalars ℝ).comp_hasDerivAt_of_eq 0 hc (by simp)
    have hev : ∀ᶠ s : ℝ in 𝓝 0, (1 + s • Y).det ≠ 0 :=
      ContinuousAt.eventually_ne (by fun_prop) (by simp)
    refine h.unique ((hasDerivAt_const 0 (Φ (p, 1))).congr_of_eventuallyEq ?_)
    filter_upwards [hev] with s hs
    have hmem : 1 + s • Y ∈ blockDiagonalSubalgebra ε := by
      rw [← Complex.coe_smul]
      exact add_mem (one_mem _) (Subalgebra.smul_mem _ hY _)
    have hunit {M : Matrix ι ι ℂ} (h : M.det ≠ 0) : IsUnit M := (isUnit_iff_isUnit_det M).2 h.isUnit
    have := splittingIntegral_mul_mul hl hpar (hunit hp.det_ne_zero_of_inv_mul) isUnit_one
      (hunit hs) hmem hp
    have h1 : p + s • (p * Y) = p * (1 + s • Y) := by simp [Matrix.mul_add]
    have h2 : 1 + s • Yᴴ = (1 + s • Y)ᴴ := by simp
    simp only [Function.comp_apply, Φ, h1, h2, conjTranspose_conjTranspose, conjTranspose_one,
      inv_one, Matrix.mul_one, Matrix.mul_inv_rev]
    simpa only [Matrix.one_mul, conjTranspose_nonsing_inv, Matrix.mul_assoc] using this
  have h1 := hzero hX
  have h2 := hzero (Subalgebra.smul_mem _ hX Complex.I)
  have e1 : ((p * X, Xᴴ) : Matrix ι ι ℂ × Matrix ι ι ℂ) = (p * X, 0) + (0, Xᴴ) := by simp
  have e2 : ((p * (Complex.I • X), (Complex.I • X)ᴴ) : Matrix ι ι ℂ × Matrix ι ι ℂ) =
      Complex.I • ((p * X, 0) - (0, Xᴴ)) := by simp
  rw [e1, map_add] at h1
  rw [e2, map_smul, smul_eq_zero_iff_right Complex.I_ne_zero, map_sub] at h2
  linear_combination (h1 + h2) / 2

/-- Let `l` be injective with entries of one parity. For block diagonal `a` with `a⁻¹ g` strictly
accretive, the integral of the splitting `g = a (a⁻¹ g)` does not depend on `a`. -/
private theorem splittingIntegral_inv_mul_eq (hl : l.Injective) (hpar : ∀ a b, Even (l a - l b))
    {g a₀ a₁ : Matrix ι ι ℂ} (h₀ε : a₀ ∈ blockDiagonalSubalgebra ε)
    (h₁ε : a₁ ∈ blockDiagonalSubalgebra ε) (h₀ : (a₀⁻¹ * g).IsStrictlyAccretive)
    (h₁ : (a₁⁻¹ * g).IsStrictlyAccretive) :
    splittingIntegral ε l a₁ 1 (a₁⁻¹ * g) = splittingIntegral ε l a₀ 1 (a₀⁻¹ * g) := by
  -- The derivative vanishes along the segment from `a₀` to `a₁`.
  have hderiv {t : ℝ} (ht : t ∈ Set.Icc (0 : ℝ) 1) :
      HasDerivAt (fun t : ℝ ↦ splittingIntegral ε l (AffineMap.lineMap a₀ a₁ t) 1
        ((AffineMap.lineMap a₀ a₁ t)⁻¹ * g)) 0 t := by
    set a := AffineMap.lineMap a₀ a₁ t with ha
    have hacc : (a⁻¹ * g).IsStrictlyAccretive :=
      (convex_setOf_isStrictlyAccretive_inv_mul g).lineMap_mem h₀ h₁ ht
    have haε : a ∈ blockDiagonalSubalgebra ε := by
      rw [ha, AffineMap.lineMap_apply_module, ← Complex.coe_smul, ← Complex.coe_smul]
      exact add_mem (Subalgebra.smul_mem _ h₀ε _) (Subalgebra.smul_mem _ h₁ε _)
    have hfd := fderiv_splittingIntegral_eq_zero hl hpar hacc
      (mul_mem (Matrix.nonsing_inv_mem haε) (sub_mem h₁ε h₀ε))
    rw [Matrix.mul_nonsing_inv_cancel_left _ _ hacc.det_ne_zero_of_inv_mul.isUnit] at hfd
    have hc : HasDerivAt (fun t : ℝ ↦ (AffineMap.lineMap a₀ a₁ t, (1 : Matrix ι ι ℂ)))
        (a₁ - a₀, 0) t :=
      HasDerivAt.prodMk AffineMap.hasDerivAt_lineMap (hasDerivAt_const t 1)
    have h := ((analyticAt_splittingIntegral_inv_mul_mul_inv (ε := ε) (l := l) hacc
      ).differentiableAt.hasFDerivAt.restrictScalars ℝ).comp_hasDerivAt_of_eq t hc rfl
    exact (h.congr_deriv hfd).congr_of_eventuallyEq (.of_forall fun s ↦ by simp)
  have h := constant_of_has_deriv_right_zero
    (fun t ht ↦ (hderiv ht).continuousAt.continuousWithinAt)
    (fun t ht ↦ (hderiv (Set.Ico_subset_Icc_self ht)).hasDerivWithinAt) 1 (by simp)
  simpa using h

/-- **Independence of the splitting.** Let `l = 2λ` be injective with entries of one parity, and let
`g = p z q*` with `p`, `q` block diagonal for `ε` and `z` strictly accretive. For every block
diagonal `a` with `a⁻¹ g` strictly accretive,
`Ξ_l(a, a⁻¹ g) = (∫_K m_Λ(p k) · conj m_Λ(q k) / m_{-(λ+ρ)}(k* z k) dk) / ‖m_Λ‖²_K`. -/
theorem flenstedJensenIntegral_inv_mul_eq_integral (hl : l.Injective)
    (hpar : ∀ a b, Even (l a - l b)) {a p q z : Matrix ι ι ℂ} (ha : a ∈ blockDiagonalSubalgebra ε)
    (hp : p ∈ blockDiagonalSubalgebra ε) (hq : q ∈ blockDiagonalSubalgebra ε)
    (hz : z.IsStrictlyAccretive) (haz : (a⁻¹ * (p * z * qᴴ)).IsStrictlyAccretive) :
    flenstedJensenIntegral ε l a (a⁻¹ * (p * z * qᴴ)) =
      (∫ k : maxCompact ε,
          (p * ((k : GL ι ℂ) : Matrix ι ι ℂ)).principalMinorProd (lowestKType ε l) *
            conj ((q * ((k : GL ι ℂ) : Matrix ι ι ℂ)).principalMinorProd (lowestKType ε l)) /
            (star ((k : GL ι ℂ) : Matrix ι ι ℂ) * z *
              ((k : GL ι ℂ) : Matrix ι ι ℂ)).principalMinorProd (-paramAddRho l)
          ∂haarProb (maxCompact ε)) /
        kTypeNormSq ε (lowestKType ε l) := by
  have hdet := haz.det_ne_zero
  simp only [det_mul, det_conjTranspose, mul_ne_zero_iff, star_ne_zero] at hdet
  obtain ⟨-, ⟨hp0, -⟩, hq0⟩ := hdet
  have hpu : IsUnit p := (isUnit_iff_isUnit_det p).2 hp0.isUnit
  have hqu : IsUnit q := (isUnit_iff_isUnit_det q).2 hq0.isUnit
  have hqu' := (isUnit_iff_isUnit_det q).1 hqu
  -- The splitting `p z q*` has the integral of the splitting `(p q⁻¹) (q z q*)`.
  have hz' : (q * z * qᴴ).IsStrictlyAccretive := by
    simpa [star_eq_conjTranspose] using hz.conjTranspose_mul_mul_of_isUnit hqu.star
  have hq_inv : (p * q⁻¹)⁻¹ * (p * z * qᴴ) = q * z * qᴴ := by
    simp only [Matrix.mul_inv_rev, Matrix.mul_assoc, nonsing_inv_nonsing_inv q hqu',
      nonsing_inv_mul_cancel_left p _ hp0.isUnit]
  have h1 := splittingIntegral_mul_mul hl hpar (hpu.mul (isUnit_nonsing_inv_iff.2 hqu)) isUnit_one
    hqu hq hz'
  have hz_eq : q⁻¹ * (q * z * qᴴ) * q⁻¹ᴴ = z := by
    have hq_star : qᴴ * q⁻¹ᴴ = 1 := by
      rw [← conjTranspose_mul, nonsing_inv_mul q hqu', conjTranspose_one]
    simp only [Matrix.mul_assoc, nonsing_inv_mul_cancel_left q _ hqu', hq_star, Matrix.mul_one]
  rw [nonsing_inv_mul_cancel_right _ _ hqu', Matrix.one_mul, hz_eq] at h1
  have h2 := splittingIntegral_inv_mul_eq hl hpar (mul_mem hp (Matrix.nonsing_inv_mem hq)) ha
    (hq_inv.symm ▸ hz') haz
  rw [hq_inv, ← h1] at h2
  rw [flenstedJensenIntegral_eq_splittingIntegral, h2, splittingIntegral]

/-- **Flensted-Jensen's function from any block diagonal factor.** Let `l = 2λ` be injective with
entries of one parity, and let `a_g⁻¹ g` be strictly accretive, as it is for `g ∈ U(ε)`
(`TauCeti.DiscreteSeries.isStrictlyAccretive_inv_compactPart_mul_coe`). Then
`c_λ(g) = Ξ_l(a, a⁻¹ g)` for every block diagonal `a` with `a⁻¹ g` strictly accretive. -/
theorem flenstedJensen_eq_flenstedJensenIntegral (hl : l.Injective)
    (hpar : ∀ a b, Even (l a - l b)) {g a : Matrix ι ι ℂ}
    (hg : ((compactPart ε g)⁻¹ * g).IsStrictlyAccretive) (ha : a ∈ blockDiagonalSubalgebra ε)
    (hag : (a⁻¹ * g).IsStrictlyAccretive) :
    flenstedJensen ε l g = flenstedJensenIntegral ε l a (a⁻¹ * g) := by
  rw [flenstedJensen_def, flenstedJensenIntegral_eq_splittingIntegral,
    flenstedJensenIntegral_eq_splittingIntegral, splittingIntegral_inv_mul_eq hl hpar ha
      (compactPart_mem_blockDiagonalSubalgebra ε g) hag hg]

/-- **Flensted-Jensen's function from any splitting.** Let `l = 2λ` be injective with entries of one
parity, and let `g = p z q*` with `p`, `q` block diagonal for `ε` and `z` strictly accretive. If
`a_g⁻¹ g` is strictly accretive, as it is for `g ∈ U(ε)`
(`TauCeti.DiscreteSeries.isStrictlyAccretive_inv_compactPart_mul_coe`), then
`c_λ(g) = (∫_K m_Λ(p k) · conj m_Λ(q k) / m_{-(λ+ρ)}(k* z k) dk) / ‖m_Λ‖²_K`. -/
theorem flenstedJensen_mul_mul_conjTranspose (hl : l.Injective) (hpar : ∀ a b, Even (l a - l b))
    {p q z : Matrix ι ι ℂ} (hp : p ∈ blockDiagonalSubalgebra ε) (hq : q ∈ blockDiagonalSubalgebra ε)
    (hz : z.IsStrictlyAccretive)
    (hg : ((compactPart ε (p * z * qᴴ))⁻¹ * (p * z * qᴴ)).IsStrictlyAccretive) :
    flenstedJensen ε l (p * z * qᴴ) =
      (∫ k : maxCompact ε,
          (p * ((k : GL ι ℂ) : Matrix ι ι ℂ)).principalMinorProd (lowestKType ε l) *
            conj ((q * ((k : GL ι ℂ) : Matrix ι ι ℂ)).principalMinorProd (lowestKType ε l)) /
            (star ((k : GL ι ℂ) : Matrix ι ι ℂ) * z *
              ((k : GL ι ℂ) : Matrix ι ι ℂ)).principalMinorProd (-paramAddRho l)
          ∂haarProb (maxCompact ε)) /
        kTypeNormSq ε (lowestKType ε l) := by
  rw [flenstedJensen_def, flenstedJensenIntegral_inv_mul_eq_integral hl hpar
    (compactPart_mem_blockDiagonalSubalgebra ε _) hp hq hz hg]

/-- For `g ∈ U(ε)`, the matrix `a_g⁻¹ g` is strictly accretive. -/
theorem isStrictlyAccretive_inv_compactPart_mul_coe (g : unitaryGroup ε) :
    ((compactPart ε ((g : GL ι ℂ) : Matrix ι ι ℂ))⁻¹ * (g : GL ι ℂ)).IsStrictlyAccretive :=
  isStrictlyAccretive_inv_compactPart_mul ε (by
    simpa [signMatrix_eq_diagonal, star_eq_conjTranspose] using mem_unitaryGroupOf_iff.1 g.property)

/-- **Polar formula for Flensted-Jensen's function.** For an injective same-parity parameter
`l = 2λ` with `μ = paramAddRho l` (so `μ = λ + ρ` when every `l a + #ι - 1` is even), `p, q ∈ K`,
and `z ∈ U(ε)` strictly accretive,
`c_λ(p z q⁻¹) = (∫_K m_Λ(p u) · conj m_Λ(q u) / m_{-μ}(u* z u) du) / ‖m_Λ‖²_K`. -/
theorem flenstedJensen_polar (hl : l.Injective) (hpar : ∀ i j, Even (l i - l j))
    (p q : maxCompact ε) {z : unitaryGroup ε}
    (hz : ((z : GL ι ℂ) : Matrix ι ι ℂ).IsStrictlyAccretive) :
    flenstedJensen ε l
        (((p : GL ι ℂ) : Matrix ι ι ℂ) * ((z : GL ι ℂ) : Matrix ι ι ℂ) *
          ((q⁻¹ : maxCompact ε) : GL ι ℂ)) =
      (∫ u : maxCompact ε,
          (((p : GL ι ℂ) : Matrix ι ι ℂ) * ((u : GL ι ℂ) : Matrix ι ι ℂ)).principalMinorProd
              (lowestKType ε l) *
            conj ((((q : GL ι ℂ) : Matrix ι ι ℂ) *
              ((u : GL ι ℂ) : Matrix ι ι ℂ)).principalMinorProd (lowestKType ε l)) /
            (star ((u : GL ι ℂ) : Matrix ι ι ℂ) * ((z : GL ι ℂ) : Matrix ι ι ℂ) *
              ((u : GL ι ℂ) : Matrix ι ι ℂ)).principalMinorProd (-paramAddRho l)
          ∂haarProb (maxCompact ε)) /
        kTypeNormSq ε (lowestKType ε l) := by
  have hq : (((q⁻¹ : maxCompact ε) : GL ι ℂ) : Matrix ι ι ℂ) =
      ((q : GL ι ℂ) : Matrix ι ι ℂ)ᴴ := by
    rw [Subgroup.coe_inv, Matrix.coe_units_inv, ← maxCompact_star_eq_inv q,
      star_eq_conjTranspose]
  have hmem : (p : GL ι ℂ) * (z : GL ι ℂ) * ((q⁻¹ : maxCompact ε) : GL ι ℂ) ∈
      unitaryGroup ε :=
    mul_mem (mul_mem (maxCompact_le_unitaryGroup ε p.property) z.property)
      (maxCompact_le_unitaryGroup ε q⁻¹.property)
  have hval : ((p : GL ι ℂ) : Matrix ι ι ℂ) * ((z : GL ι ℂ) : Matrix ι ι ℂ) *
      ((q : GL ι ℂ) : Matrix ι ι ℂ)ᴴ =
      (((⟨_, hmem⟩ : unitaryGroup ε) : GL ι ℂ) : Matrix ι ι ℂ) := by
    simp only [hq, Units.val_mul]
  have hacc : ((compactPart ε (((p : GL ι ℂ) : Matrix ι ι ℂ) * ((z : GL ι ℂ) : Matrix ι ι ℂ) *
      ((q : GL ι ℂ) : Matrix ι ι ℂ)ᴴ))⁻¹ * (((p : GL ι ℂ) : Matrix ι ι ℂ) *
      ((z : GL ι ℂ) : Matrix ι ι ℂ) * ((q : GL ι ℂ) : Matrix ι ι ℂ)ᴴ)).IsStrictlyAccretive := by
    rw [hval]
    exact isStrictlyAccretive_inv_compactPart_mul_coe ⟨_, hmem⟩
  rw [hq]
  exact flenstedJensen_mul_mul_conjTranspose hl hpar
    ((mem_maxCompact_iff_mem_blockDiagonalSubalgebra ε
      (maxCompact_le_unitaryGroup ε p.property)).1 p.property)
    ((mem_maxCompact_iff_mem_blockDiagonalSubalgebra ε
      (maxCompact_le_unitaryGroup ε q.property)).1 q.property)
    hz hacc

/-- The diagonal character of a right factor pulls out of an arbitrary splitting integral. -/
private theorem splittingIntegral_conjTranspose_mul (hl : l.Injective)
    (hpar : ∀ a b, Even (l a - l b)) {b : Matrix ι ι ℂ}
    (hbε : b ∈ blockDiagonalSubalgebra ε) (hbl : b.BlockTriangular (-l)) (hb : b.det ≠ 0)
    (p q z : Matrix ι ι ℂ) :
    splittingIntegral ε l p (bᴴ * q) z =
      diagChar (lowestKType ε l) b * splittingIntegral ε l p q z := by
  have ho : (-l).Injective := neg_injective.comp hl
  have hd := apply_self_ne_zero_of_mem_blockTriangularGroup ℂ
    (g := GeneralLinearGroup.mkOfDetNeZero b hb) (mem_blockTriangularGroup_iff.2 hbl) ho
  simp only [splittingIntegral, ← integral_const_mul]
  refine integral_congr_ae (ae_of_all _ fun k ↦ ?_)
  dsimp only
  rw [Matrix.mul_assoc, ← Complex.star_def, ← principalMinorProd_conjTranspose, conjTranspose_mul,
    conjTranspose_conjTranspose, (isKDominant_lowestKType ε hl hpar).principalMinorProd_mul_right
      ho (mem_blockDiagonalSubalgebra_iff_apply_eq_zero.1 hbε) hbl hd,
    principalMinorProd_conjTranspose, Complex.star_def]
  ring

/-- **Triangular factors.** Let `l = 2λ` be injective with entries of one parity, let `b'` be block
diagonal for `ε` and triangular for `l`, and `b` block diagonal and triangular for `-l`. If `y` and
`b' y b` are strictly accretive, then `Ξ_l(1, b' y b) = b'^Λ · b^Λ · Ξ_l(1, y)`. The matrices `b'`
and `b` are automatically invertible. -/
theorem flenstedJensenIntegral_one_mul_mul (hl : l.Injective) (hpar : ∀ a b, Even (l a - l b))
    {b' b y : Matrix ι ι ℂ} (hb'ε : b' ∈ blockDiagonalSubalgebra ε) (hb'l : b'.BlockTriangular l)
    (hbε : b ∈ blockDiagonalSubalgebra ε) (hbl : b.BlockTriangular (-l))
    (hy : y.IsStrictlyAccretive) (hbyb : (b' * y * b).IsStrictlyAccretive) :
    flenstedJensenIntegral ε l 1 (b' * y * b) =
      diagChar (lowestKType ε l) b' * diagChar (lowestKType ε l) b *
        flenstedJensenIntegral ε l 1 y := by
  have hdet := hbyb.det_ne_zero
  simp only [det_mul, mul_ne_zero_iff] at hdet
  have ho : (-l).Injective := neg_injective.comp hl
  have hdom := isKDominant_lowestKType ε hl hpar
  have hleft {c : Matrix ι ι ℂ} (hcε : c ∈ blockDiagonalSubalgebra ε)
      (hcl : c.BlockTriangular (OrderDual.toDual ∘ (-l))) (hc : c.det ≠ 0) (k : Matrix ι ι ℂ) :
      (c * k).principalMinorProd (lowestKType ε l) =
        diagChar (lowestKType ε l) c * k.principalMinorProd (lowestKType ε l) :=
    hdom.principalMinorProd_mul_left ho (mem_blockDiagonalSubalgebra_iff_apply_eq_zero.1 hcε) hcl
      (apply_self_ne_zero_of_mem_blockTriangularGroup ℂ (g := GeneralLinearGroup.mkOfDetNeZero c hc)
        (mem_blockTriangularGroup_iff.2 hcl) (OrderDual.toDual.injective.comp ho)) k
  have h := flenstedJensenIntegral_inv_mul_eq_integral hl hpar (one_mem _) hb'ε
    (conjTranspose_mem_blockDiagonalSubalgebra hbε) hy (by simpa using hbyb)
  have hsplit := splittingIntegral_conjTranspose_mul hl hpar hbε hbl hdet.2 b' 1 y
  simp only [Matrix.mul_one] at hsplit
  rw [inv_one, Matrix.one_mul, conjTranspose_conjTranspose, ← splittingIntegral] at h
  rw [h, hsplit, flenstedJensenIntegral_eq_splittingIntegral, ← mul_div_assoc]
  congr 1
  simp only [splittingIntegral, ← integral_const_mul]
  refine integral_congr_ae (ae_of_all _ fun k ↦ ?_)
  simp only [hleft hb'ε (fun i j hij ↦ hb'l (by simpa using hij)) hdet.1.1, Matrix.one_mul]
  ring

/-- For injective same-parity `l` and strictly accretive normalizations before and after
multiplication, a block diagonal `b` triangular for `-l` acts on `c_λ` by `diagChar Λ b`. -/
theorem flenstedJensen_mul_right_of_blockTriangular (hl : l.Injective)
    (hpar : ∀ i j, Even (l i - l j)) {g b : Matrix ι ι ℂ}
    (hbε : b ∈ blockDiagonalSubalgebra ε) (hbl : b.BlockTriangular (-l))
    (hg : ((compactPart ε g)⁻¹ * g).IsStrictlyAccretive)
    (hgb : ((compactPart ε (g * b))⁻¹ * (g * b)).IsStrictlyAccretive) :
    flenstedJensen ε l (g * b) = diagChar (lowestKType ε l) b * flenstedJensen ε l g := by
  set a := compactPart ε g
  set z := a⁻¹ * g
  have haz : a * z = g := mul_nonsing_inv_cancel_left a g hg.det_ne_zero_of_inv_mul.isUnit
  have hdet := (isStrictlyAccretive_inv_mul_comm.mp hgb).det_ne_zero_of_inv_mul
  rw [det_mul] at hdet
  have hbdet := (mul_ne_zero_iff.mp hdet).2
  have hmul := flenstedJensen_mul_mul_conjTranspose hl hpar (p := a) (q := bᴴ) (z := z)
    (compactPart_mem_blockDiagonalSubalgebra ε g) (conjTranspose_mem_blockDiagonalSubalgebra hbε) hg
    (by simpa only [conjTranspose_conjTranspose, haz] using hgb)
  have hsplit := splittingIntegral_conjTranspose_mul hl hpar hbε hbl hbdet a 1 z
  simp only [Matrix.mul_one] at hsplit
  rw [conjTranspose_conjTranspose, haz, ← splittingIntegral, hsplit, mul_div_assoc] at hmul
  rw [hmul, flenstedJensen_def, flenstedJensenIntegral_eq_splittingIntegral]

/-- **Analyticity of Flensted-Jensen's function.** For every `l`, `c_λ` is a complex analytic
function of a matrix at every `g` with `a_g⁻¹ g` strictly accretive, in particular at every
`g ∈ U(ε)` (`TauCeti.DiscreteSeries.analyticAt_flenstedJensen_coe`). -/
theorem analyticAt_flenstedJensen {g : Matrix ι ι ℂ}
    (hg : ((compactPart ε g)⁻¹ * g).IsStrictlyAccretive) :
    AnalyticAt ℂ (flenstedJensen ε l) g := by
  have hc (a c : ι) : AnalyticAt ℂ (fun x : Matrix ι ι ℂ ↦ compactPart ε x a c) g := by
    simp only [compactPart_apply]
    split_ifs
    · exact analyticAt_apply_apply a c g
    · exact analyticAt_const
  have h := analyticAt_splittingIntegral (ε := ε) (l := l) (B := fun _ ↦ 1)
    (Z := fun x ↦ (compactPart ε x)⁻¹ * x) hc (fun _ _ ↦ analyticAt_const)
    (AnalyticAt.matrix_mul_apply (AnalyticAt.matrix_inv_apply hc hg.det_ne_zero_of_inv_mul)
      fun a c ↦ analyticAt_apply_apply a c g) hg.det_ne_zero_of_inv_mul (by simp) hg
  refine (h.div_const (c := (kTypeNormSq ε (lowestKType ε l) : ℂ))).congr (.of_forall fun x ↦ ?_)
  simp only [flenstedJensen_def, flenstedJensenIntegral_eq_splittingIntegral, conjTranspose_one]

/-- For every `l`, `c_λ` is a complex analytic function of a matrix at every point of `U(ε)`. -/
theorem analyticAt_flenstedJensen_coe (g : unitaryGroup ε) :
    AnalyticAt ℂ (flenstedJensen ε l) ((g : GL ι ℂ) : Matrix ι ι ℂ) :=
  analyticAt_flenstedJensen (isStrictlyAccretive_inv_compactPart_mul_coe g)

end TauCeti.DiscreteSeries
