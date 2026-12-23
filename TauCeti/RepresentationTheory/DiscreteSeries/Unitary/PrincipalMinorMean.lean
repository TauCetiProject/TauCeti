/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Matrix.Exponential.UnitaryCommutant
public import TauCeti.RepresentationTheory.DiscreteSeries.Unitary.KHighest
import Mathlib.Analysis.Calculus.Deriv.ZPow
import Mathlib.Analysis.Calculus.LineDeriv.Basic
import TauCeti.Analysis.Calculus.ContDiff.Matrix
import TauCeti.Analysis.Complex.CauchyIntegralPolydisc
import TauCeti.Analysis.Matrix.PrincipalMinorProd
import TauCeti.MeasureTheory.Integral.ContinuousMap
import TauCeti.LinearAlgebra.Matrix.GeneralLinearGroup.Unitary

/-!
# Means against products of principal minors are lowered like highest weight vectors

Let `π` be a strongly continuous representation of `U(ε)` on a normed space `X`, whose derivative
along `ι : M → X` is the `𝔤𝔩_n`-module `ρ`, and let `ν` be `K`-dominant for the order `-l`. For a
functional `φ`, the mean `ψ w = ∫_K φ (π k w) conj (m_ν k) dk`, with `m_ν` the product of principal
minors of weight `ν`, behaves on `ι M` like a highest weight vector of weight `ν` in the dual: for
`ε a = ε c` and `l c ≤ l a`, `ψ (ι (E_ca y)) = δ_ca ν_c ψ (ι y)`.

The proof extends `j ↦ ψ (π j (ι y))` from `K` to the function
`Φ g = ∫_K φ (π k (ι y)) m_ν (g k⁻¹) dk`, complex analytic near `1`. Along `K` the derivative of
`Φ` at `1` is the action `ρ` (`TauCeti.hasFDerivAt_apply_eq_of_commute`); along the lines
`1 + t E_ca`, which are block triangular, `Φ` is `diagChar ν` times `Φ 1`.

## Provenance

Adapted from `New.Orbital.mean_coefficient_lowering` in
`src/Lib/DiscreteSeries/Character/MultiplicityOrbitalIntegral.lean` and
`New.fderiv_eq_of_borel_equivariant` in
`src/Lib/DiscreteSeries/FlenstedJensen/CasimirEigenfunction.lean`
of https://github.com/leanprover-community/riemann-hypothesis at commit `bc0e48a9c6` (Apache 2.0,
Copyright 2026 Anthropic, PBC; descended from https://github.com/lsernau/grh-lean). The source
states it for the discrete series module and its embedding in `L²`; here for any representation
with a derived action and any functional `φ`.
-/

public section

open Matrix MeasureTheory Set
open scoped ComplexConjugate Topology Matrix.Norms.Operator

attribute [local instance 100] LieRing.ofAssociativeRing

namespace TauCeti

variable {n : Type*} [Fintype n] [DecidableEq n]

/-- **Derivative along a line of triangular matrices.** If `f` has the complex derivative `D` at
`1` and `f (1 + t E_ij) = diagChar w (1 + t E_ij) * f 1` for `t` near `0`, then
`D E_ij = δ_ij w_i f 1`. -/
theorem hasFDerivAt_single_eq_of_eventually_eq_diagChar {f : Matrix n n ℂ → ℂ}
    {D : Matrix n n ℂ →L[ℂ] ℂ} (hf : HasFDerivAt f D 1) {w : n → ℤ} {i j : n}
    (h : ∀ᶠ t : ℂ in 𝓝 0,
      f (1 + t • single i j 1) = diagChar w (1 + t • single i j (1 : ℂ)) * f 1) :
    D (single i j 1) = (if i = j then (w i : ℂ) else 0) * f 1 := by
  -- `diagChar w (1 + t E_ij)` is `(1 + t) ^ w i` if `i = j` and `1` otherwise
  have h_fun : (fun t : ℂ ↦ diagChar w (1 + t • single i j (1 : ℂ))) =
      fun t ↦ if i = j then (1 + t) ^ w i else 1 := by
    funext t
    rw [diagChar_def]
    split_ifs with hij
    · subst hij
      rw [Finset.prod_eq_single i (fun b _ hb ↦ ?_) (by simp)]
      · rw [Matrix.add_apply, Matrix.one_apply_eq, Matrix.smul_apply, single_apply]
        simp
      · rw [Matrix.add_apply, Matrix.one_apply_eq, Matrix.smul_apply, single_apply]
        simp [Ne.symm hb]
    · refine Finset.prod_eq_one fun b _ ↦ ?_
      rw [Matrix.add_apply, Matrix.one_apply_eq, Matrix.smul_apply, single_apply]
      have : ¬(i = b ∧ j = b) := fun h ↦ hij (h.1.trans h.2.symm)
      simp [this]
  have h_char : HasDerivAt (fun t : ℂ ↦ if i = j then (1 + t) ^ w i else 1)
      (if i = j then (w i : ℂ) else 0) 0 := by
    split_ifs
    · simpa [Function.comp_def] using (hasDerivAt_zpow (w i) ((1 : ℂ) + 0) (Or.inl (by simp))).comp
        (0 : ℂ) ((hasDerivAt_id (0 : ℂ)).const_add 1)
    · exact hasDerivAt_const _ _
  have hline : HasDerivAt (fun t : ℂ ↦ f (1 + t • single i j 1)) (D (single i j 1)) 0 :=
    hf.hasLineDerivAt _
  refine hline.unique ((h_char.mul_const (f 1)).congr_of_eventuallyEq ?_)
  filter_upwards [h] with t ht
  rw [ht]
  exact congrArg (· * f 1) (congrFun h_fun t)

namespace DiscreteSeries

variable {ε : n → ℤˣ} {X M : Type*} [NormedAddCommGroup X] [NormedSpace ℂ X] [AddCommGroup M]
  [Module ℂ M] {π : Matrix.unitaryGroupOf (Fock.signMatrix ε) →* X →L[ℂ] X} {ι : M →ₗ[ℂ] X}
  {ρ : Matrix n n ℂ →ₗ⁅ℂ⁆ Module.End ℂ M}

/-- The inverse of an element of `K_ε`, as a matrix. -/
private abbrev invMat (k : Fock.maxCompact ε) : Matrix n n ℂ :=
  (((k⁻¹ : Fock.maxCompact ε) : GL n ℂ) : Matrix n n ℂ)

/-- The extension `g ↦ ∫_K f k m_ν (g k⁻¹) dk` of a continuous `f` is complex analytic at `1`. -/
private theorem analyticAt_integral_smul_principalMinorProd {f : Fock.maxCompact ε → ℂ}
    (hf : Continuous f) (ν : n → ℤ) :
    AnalyticAt ℂ (fun g : Matrix n n ℂ ↦ ∫ k, f k • (g * invMat k).principalMinorProd ν
      ∂haarProb (Fock.maxCompact ε)) 1 := by
  have hκ : Continuous fun k : Fock.maxCompact ε ↦ invMat k :=
    Units.continuous_val.comp (continuous_subtypeVal.comp continuous_inv)
  refine analyticAt_integral_smul (f := fun p : Matrix n n ℂ × Matrix n n ℂ ↦
    (p.1 * p.2).principalMinorProd ν) (isCompact_range hκ) hκ (fun k ↦ mem_range_self k)
    (fun m ⟨k, hk⟩ ↦ ?_) hf.integrable_of_compactSpace
  have hentry₁ (i j : n) : AnalyticAt ℂ (fun p : Matrix n n ℂ × Matrix n n ℂ ↦ p.1 i j) (1, m) :=
    by exact (LinearMap.toContinuousLinearMap
      ((Matrix.entryLinearMap ℂ ℂ i j).comp (LinearMap.fst ℂ _ (Matrix n n ℂ)))).analyticAt (1, m)
  have hentry₂ (i j : n) : AnalyticAt ℂ (fun p : Matrix n n ℂ × Matrix n n ℂ ↦ p.2 i j) (1, m) :=
    by exact (LinearMap.toContinuousLinearMap
      ((Matrix.entryLinearMap ℂ ℂ i j).comp (LinearMap.snd ℂ (Matrix n n ℂ) _))).analyticAt (1, m)
  refine analyticAt_principalMinorProd
    (fun i j ↦ AnalyticAt.matrix_mul_apply hentry₁ hentry₂ i j) ?_ ν
  rw [← hk, one_mul]
  exact (Matrix.isUnits_det_units ((k⁻¹ : Fock.maxCompact ε) : GL n ℂ)).ne_zero

/-- On `K_ε` the extension is a mean against `conj m_ν`: by right invariance of the Haar measure,
`∫_K F k m_ν (j k⁻¹) dk = ∫_K F (k j) conj (m_ν k) dk` for `j ∈ K_ε`. -/
private theorem integral_smul_principalMinorProd_mul_inv (F : Fock.maxCompact ε → ℂ) (ν : n → ℤ)
    (j : Fock.maxCompact ε) :
    ∫ k, F k • (((j : GL n ℂ) : Matrix n n ℂ) * invMat k).principalMinorProd ν
        ∂haarProb (Fock.maxCompact ε) =
      ∫ k, F (k * j) * conj (((k : GL n ℂ) : Matrix n n ℂ).principalMinorProd ν)
        ∂haarProb (Fock.maxCompact ε) := by
  rw [← integral_mul_right_eq_self _ j]
  refine integral_congr_ae (ae_of_all _ fun k ↦ ?_)
  have hk : ((k : GL n ℂ) : Matrix n n ℂ) ∈ Matrix.unitaryGroup n ℂ :=
    mem_unitarySubgroup_GL_iff_mem_unitaryGroup.1 ((Fock.mem_maxCompact_iff ε).1 k.property).2
  have hGL : (j : GL n ℂ) * (((k * j)⁻¹ : Fock.maxCompact ε) : GL n ℂ) = (k : GL n ℂ)⁻¹ := by
    simp [_root_.mul_inv_rev]
  have hκk : ((j : GL n ℂ) : Matrix n n ℂ) * invMat (k * j) = ((k : GL n ℂ) : Matrix n n ℂ)⁻¹ := by
    rw [invMat, ← Matrix.coe_units_inv, ← hGL, Units.val_mul]
  simp only [hκk, principalMinorProd_inv_of_mem_unitaryGroup hk, smul_eq_mul, Complex.star_def]

/-- Along the line `1 + t E_ca`, for `ε a = ε c` and `l c ≤ l a`, block triangular for `-l`, the
extension is `diagChar ν` times its value at `1`, for `‖t‖ < 1`. -/
private theorem eventually_integral_smul_principalMinorProd_line {l ν : n → ℤ}
    (hl : Function.Injective l) (hν : IsKDominant ε (-l) ν) {a c : n} (hε : ε a = ε c)
    (hlac : l c ≤ l a) (f : Fock.maxCompact ε → ℂ) :
    ∀ᶠ t : ℂ in 𝓝 0, ∫ k, f k • ((1 + t • single c a 1) * invMat k).principalMinorProd ν
        ∂haarProb (Fock.maxCompact ε) =
      diagChar ν (1 + t • single c a (1 : ℂ)) *
        ∫ k, f k • (1 * invMat k).principalMinorProd ν ∂haarProb (Fock.maxCompact ε) := by
  filter_upwards [Metric.ball_mem_nhds (0 : ℂ) one_pos] with t ht
  have hbε (i j : n) (hij : ε i ≠ ε j) : (1 + t • single c a (1 : ℂ)) i j = 0 := by
    have hne : i ≠ j := fun h ↦ hij (h ▸ rfl)
    rw [Matrix.add_apply, Matrix.one_apply_ne hne, Matrix.smul_apply, single_apply]
    split_ifs with h
    · exact absurd (h.1 ▸ h.2 ▸ hε.symm) hij
    · simp
  have hbo : (1 + t • single c a (1 : ℂ)).BlockTriangular (OrderDual.toDual ∘ (-l)) := by
    intro i j hij
    simp only [Function.comp_apply, Pi.neg_apply, OrderDual.toDual_lt_toDual, neg_lt_neg_iff]
      at hij
    have hne : i ≠ j := fun h ↦ (h ▸ hij).false
    rw [Matrix.add_apply, Matrix.one_apply_ne hne, Matrix.smul_apply, single_apply]
    split_ifs with h
    · exact absurd (h.1 ▸ h.2 ▸ hij) hlac.not_gt
    · simp
  have hdiag (i : n) : (1 + t • single c a (1 : ℂ)) i i ≠ 0 := by
    rw [Matrix.add_apply, Matrix.one_apply_eq, Matrix.smul_apply, single_apply]
    split_ifs
    · intro h0
      have : ‖t‖ = 1 := by
        rw [smul_eq_mul, mul_one, add_eq_zero_iff_eq_neg'] at h0
        simp [h0]
      rw [Metric.mem_ball, dist_zero_right] at ht
      exact ht.ne this
    · simp
  rw [← integral_const_mul]
  refine integral_congr_ae (ae_of_all _ fun k ↦ ?_)
  dsimp only
  rw [one_mul, hν.principalMinorProd_mul_left (neg_injective.comp hl) hbε hbo hdiag,
    smul_eq_mul, smul_eq_mul]
  ring

/-- **Means against principal minors are lowered like highest weight vectors.** Let `π` be a
strongly continuous representation of `U(ε)` with derivative `ρ` along `ι`, let `ν` be
`K`-dominant for the order `-l`, and let `ψ w = ∫_K φ (π k w) conj (m_ν k) dk` for a continuous
functional `φ`. For `ε a = ε c` and `l c ≤ l a`, `ψ (ι (E_ca y)) = δ_ca ν_c ψ (ι y)`. -/
theorem map_single_eq_of_integral_conj_principalMinorProd
    (hcont : ∀ x, Continuous fun g ↦ π g x) (hd : IsDerivedAction π ι ρ) {l ν : n → ℤ}
    (hl : Function.Injective l) (hν : IsKDominant ε (-l) ν) (φ : X →L[ℂ] ℂ) {ψ : X →L[ℂ] ℂ}
    (hψ : ∀ w, ψ w = ∫ k : Fock.maxCompact ε,
      φ (π ⟨k.val, Fock.maxCompact_le_unitaryGroup ε k.property⟩ w) *
      conj (((k : GL n ℂ) : Matrix n n ℂ).principalMinorProd ν) ∂haarProb (Fock.maxCompact ε))
    (y : M) {a c : n} (hε : ε a = ε c) (hlac : l c ≤ l a) :
    ψ (ι (ρ (single c a 1) y)) = (if c = a then (ν c : ℂ) else 0) * ψ (ι y) := by
  set K := Fock.maxCompact ε
  let toU (k : K) : Matrix.unitaryGroupOf (Fock.signMatrix ε) :=
    ⟨k.val, Fock.maxCompact_le_unitaryGroup ε k.property⟩
  let f (k : K) : ℂ := φ (π (toU k) (ι y))
  have hf : Continuous f :=
    φ.continuous.comp ((hcont (ι y)).comp (continuous_subtypeVal.subtype_mk _))
  -- the extension `Φ` of `j ↦ ψ (π j (ι y))` from `K`, analytic near `1`
  let Φ (g : Matrix n n ℂ) : ℂ := ∫ k, f k • (g * invMat k).principalMinorProd ν ∂haarProb K
  have hΦ : HasFDerivAt Φ (fderiv ℂ Φ 1) 1 :=
    (analyticAt_integral_smul_principalMinorProd hf ν).differentiableAt.hasFDerivAt
  have hΦK (j : K) : Φ ((j : GL n ℂ) : Matrix n n ℂ) = ψ (π (toU j) (ι y)) := by
    refine (integral_smul_principalMinorProd_mul_inv f ν j).trans ?_
    rw [hψ]
    refine integral_congr_ae (ae_of_all _ fun k ↦ ?_)
    simp only [f, show toU (k * j) = toU k * toU j from rfl, map_mul]
    rfl
  have hΦ1 : Φ 1 = ψ (ι y) := by
    simpa [show toU 1 = 1 from rfl] using hΦK 1
  -- along `K` the derivative of `Φ` at `1` is the action `ρ`
  let L : Matrix n n ℂ →ₗ[ℂ] ℂ :=
    ψ.toLinearMap ∘ₗ ι ∘ₗ LinearMap.applyₗ y ∘ₗ (ρ : Matrix n n ℂ →ₗ[ℂ] Module.End ℂ M)
  have h_deriv (Y : Matrix.unitaryLieAlgebraOf (Fock.signMatrix ε))
      (hY : Commute (Y : Matrix n n ℂ) (Fock.signMatrix ε)) :
      HasDerivAt (fun t : ℝ ↦ Φ (expU (t • Y)).val.val) (L Y) 0 := by
    have hmem (t : ℝ) : ((expU (t • Y) : Matrix.unitaryGroupOf _) : GL n ℂ) ∈ K := by
      refine (Fock.mem_maxCompact_iff_mem_blockDiagonalSubalgebra ε (expU (t • Y)).property).2
        (Fock.mem_blockDiagonalSubalgebra.2 ?_)
      rw [coe_expU]
      exact ((hY.smul_left t).exp_left)
    have h_eq : (fun t : ℝ ↦ Φ (expU (t • Y)).val.val) =
        fun t ↦ ψ (π (expU (t • Y)) (ι y)) :=
      funext fun t ↦ hΦK ⟨_, hmem t⟩
    rw [h_eq]
    exact (ψ.restrictScalars ℝ).hasFDerivAt.comp_hasDerivAt 0 (isDerivedAction_iff.1 hd Y y)
  have hcomm : Commute (single c a (1 : ℂ)) (Fock.signMatrix ε) := by
    refine Fock.mem_blockDiagonalSubalgebra.1
      (Fock.mem_blockDiagonalSubalgebra_iff_apply_eq_zero.2 fun i j hij ↦ ?_)
    rw [single_apply]
    split_ifs with h
    · exact absurd (h.1 ▸ h.2 ▸ hε.symm) hij
    · rfl
  have hD := hasFDerivAt_apply_eq_of_commute Fock.conjTranspose_signMatrix
    Fock.signMatrix_mul_signMatrix hΦ L h_deriv hcomm
  -- along the triangular line `1 + t E_ca`, `Φ` is `diagChar ν` times `Φ 1`
  have hlow := hasFDerivAt_single_eq_of_eventually_eq_diagChar hΦ
    (eventually_integral_smul_principalMinorProd_line hl hν hε hlac f)
  rw [hD] at hlow
  simpa [L, hΦ1] using hlow

end DiscreteSeries

end TauCeti
