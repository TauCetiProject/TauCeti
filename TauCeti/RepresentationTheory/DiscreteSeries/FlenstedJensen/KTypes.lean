/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.Lie.GeneralLinear.Root.Cone
public import TauCeti.LinearAlgebra.Matrix.IndefiniteUnitaryGroup.KDominant
public import TauCeti.RepresentationTheory.DiscreteSeries.FlenstedJensen.Splitting
import TauCeti.Algebra.BigOperators.ZPow
import TauCeti.Analysis.Calculus.ContDiff.Matrix
import TauCeti.Analysis.Complex.CauchyIntegralPolydisc
import TauCeti.Analysis.Complex.Circle.Basic
import TauCeti.Analysis.Matrix.IndefiniteUnitaryGroup.Polar
import TauCeti.Analysis.Matrix.Normed
import TauCeti.Analysis.Matrix.PrincipalMinorProd
import TauCeti.LinearAlgebra.Matrix.GeneralLinearGroup.Unitary
import TauCeti.MeasureTheory.Integral.ContinuousMap
import TauCeti.MeasureTheory.Integral.Prod.Basic
import TauCeti.Order.Preorder.Finite
import TauCeti.RepresentationTheory.DiscreteSeries.CircleMean
import TauCeti.RepresentationTheory.DiscreteSeries.LowestKType.Order
import TauCeti.RepresentationTheory.DiscreteSeries.Unitary.Exp
import TauCeti.Topology.Algebra.Group.Subgroup

/-!
# First properties of Flensted-Jensen's function and its `K`-type projections

Let `ε : ι → ℤˣ` be a sign vector, `G = U(ε)` (`TauCeti.Fock.unitaryGroup ε`) the unitary group of
`diag(ε)`, `K = U(p) × U(q)` (`TauCeti.Fock.maxCompact ε`) its maximal compact subgroup with Haar
probability measure `dk`, and `l = 2λ` an injective doubled parameter with entries of one parity
and lowest `K`-type `Λ = TauCeti.lowestKType ε l`. This file proves the first symmetry and
evaluation properties of Flensted-Jensen's function `c_λ` (`TauCeti.DiscreteSeries.flenstedJensen`)
and computes its projections onto the `K`-types `m_ν` (`Matrix.principalMinorProd`):

* `TauCeti.DiscreteSeries.flenstedJensen_inv`: `c_λ(g⁻¹) = conj (c_λ(g))` for `g ∈ G`;
* `TauCeti.DiscreteSeries.flenstedJensen_of_mem_blockDiagonalSubalgebra` and
  `TauCeti.DiscreteSeries.flenstedJensen_of_mem_maxCompact`: `c_λ(a) = m_Λ(a)` for invertible
  block-diagonal `a`, in particular on `K`;
* `TauCeti.DiscreteSeries.analyticAt_integral_mul_flenstedJensen`: `z ↦ ∫_K φ(k) c_λ(x k z) dk` is
  complex analytic at every `b ∈ G`, for `φ` integrable on `K`, in particular for `φ = conj m_ν`
  (`TauCeti.DiscreteSeries.analyticAt_integral_conj_principalMinorProd_mul_flenstedJensen`);
* `TauCeti.DiscreteSeries.integral_conj_principalMinorProd_lowestKType_mul_flenstedJensen`:
  `∫_K conj (m_Λ(k)) c_λ(x k b) dk = ‖m_Λ‖²_K · c_λ(x) c_λ(b)` for `x, b ∈ G`;
* `TauCeti.DiscreteSeries.integral_conj_principalMinorProd_mul_flenstedJensen_eq_zero`:
  `∫_K conj (m_ν(k)) c_λ(x k b) dk = 0` for `x, b ∈ G` and any weight `ν` that is `K`-dominant for
  `-l` with `ν - Λ ∉ TauCeti.rootCone l`.

## References

* M. Flensted-Jensen, *Discrete series for semisimple symmetric spaces*, Ann. of Math. 111 (1980),
  253–311.
* B. Sun, *Matrix coefficients of cohomologically induced representations*, Compositio Math. 143
  (2007), Theorem 1.1.
* A. W. Knapp, *Representation Theory of Semisimple Groups*, Princeton Univ. Press, 1986, ch. IX.
* The shorter formal proof of the Riemann hypothesis for Dirichlet `L`-functions,
  <https://github.com/leanprover-community/riemann-hypothesis> at commit `bc0e48a9c6` (Apache 2.0,
  Copyright 2026 Anthropic, PBC, descended from <https://github.com/lsernau/grh-lean>): adapted
  from `New.dsCoeff_inv`, `New.dsCoeff_of_mem_blockDiagAlg`,
  `New.dsCoeff_of_mem_maxCompactU`, `New.analyticAt_integral_conj_weightMinors_mul_dsCoeff`,
  `New.integral_conj_weightMinors_lowestKType_mul_dsCoeff`, and
  `New.integral_conj_weightMinors_mul_dsCoeff_eq_zero` in
  `src/Lib/DiscreteSeries/FlenstedJensen/PsiKTypes.lean`. Here `HasGap` is weakened to injectivity
  and equal parity of `l`, matching `Splitting.lean`.
-/

public section

noncomputable section

open Matrix MeasureTheory TauCeti.Fock
open scoped ComplexConjugate ComplexOrder Topology

namespace TauCeti.DiscreteSeries

variable {ι : Type*} [Fintype ι] [DecidableEq ι] {ε : ι → ℤˣ} {l : ι → ℤ}

/-! ### Inversion and block-diagonal evaluation -/

/-- **Inversion symmetry of Flensted-Jensen's function.** Let `l = 2λ` be injective with entries of
one parity. Then `c_λ(g⁻¹) = conj (c_λ(g))` for every `g ∈ U(ε)`. -/
theorem flenstedJensen_inv (hl : l.Injective) (hpar : ∀ a b, Even (l a - l b))
    (g : unitaryGroup ε) :
    flenstedJensen ε l ((g⁻¹ : GL ι ℂ) : Matrix ι ι ℂ) =
      conj (flenstedJensen ε l ((g : GL ι ℂ) : Matrix ι ι ℂ)) := by
  obtain ⟨kGL, hkU, hk_unit, zGL, hzU, hz_pos, hgkz⟩ :=
    Matrix.unitaryGroupOf.exists_unitary_mul_posDef_eq (signMatrix_mul_signMatrix (ε := ε))
      g.property
  let k : maxCompact ε := ⟨kGL, (mem_maxCompact_iff ε).2
    ⟨hkU, mem_unitarySubgroup_GL_iff_mem_unitaryGroup.2 hk_unit⟩⟩
  let z : unitaryGroup ε := ⟨zGL, hzU⟩
  have hg : g = ⟨k.val, maxCompact_le_unitaryGroup ε k.property⟩ * z := Subtype.ext hgkz
  have hz_inv_pos : (((z⁻¹ : unitaryGroup ε) : GL ι ℂ) : Matrix ι ι ℂ).PosDef := by
    simpa only [Subgroup.coe_inv, Matrix.coe_units_inv] using hz_pos.inv
  let F (u : maxCompact ε) : ℂ :=
    (((k : GL ι ℂ) : Matrix ι ι ℂ) * ((u : GL ι ℂ) : Matrix ι ι ℂ)).principalMinorProd
        (lowestKType ε l) *
      conj (((u : GL ι ℂ) : Matrix ι ι ℂ).principalMinorProd (lowestKType ε l)) /
      (star ((u : GL ι ℂ) : Matrix ι ι ℂ) * ((z : GL ι ℂ) : Matrix ι ι ℂ) *
        ((u : GL ι ℂ) : Matrix ι ι ℂ)).principalMinorProd (-paramAddRho l)
  have hself : flenstedJensen ε l ((g : GL ι ℂ) : Matrix ι ι ℂ) =
      (∫ u : maxCompact ε, F u ∂haarProb (maxCompact ε)) / kTypeNormSq ε (lowestKType ε l) := by
    simpa [F, hg] using flenstedJensen_polar hl hpar k 1 hz_pos.isStrictlyAccretive
  have hinv_eq : g⁻¹ =
      ⟨(1 : maxCompact ε).val, maxCompact_le_unitaryGroup ε (1 : maxCompact ε).property⟩ *
        z⁻¹ * (⟨k.val, maxCompact_le_unitaryGroup ε k.property⟩ : unitaryGroup ε)⁻¹ := by
    rw [hg, _root_.mul_inv_rev]
    ext
    simp
  have hinv : flenstedJensen ε l ((g⁻¹ : GL ι ℂ) : Matrix ι ι ℂ) =
      (∫ u : maxCompact ε, conj (F u) ∂haarProb (maxCompact ε)) /
        kTypeNormSq ε (lowestKType ε l) := by
    have hpol := flenstedJensen_polar hl hpar 1 k hz_inv_pos.isStrictlyAccretive
    rw [← hinv_eq, Subgroup.coe_inv] at hpol
    refine hpol.trans (congrArg (· / _) (integral_congr_ae (ae_of_all _ fun u ↦ ?_)))
    dsimp only [F]
    rw [Subgroup.coe_inv, Matrix.coe_units_inv,
      principalMinorProd_star_mul_inv_mul u z (-paramAddRho l)]
    simp only [Subgroup.coe_one, Units.val_one, Matrix.one_mul, map_div₀, map_mul,
      Complex.conj_conj, mul_comm]
  rw [hinv, hself, integral_conj, map_div₀, Complex.conj_ofReal]

/-- **Evaluation on invertible block-diagonal matrices.** For every invertible
`a ∈ blockDiagonalSubalgebra ε`, `c_λ(a) = m_Λ(a)`. -/
theorem flenstedJensen_of_mem_blockDiagonalSubalgebra {a : Matrix ι ι ℂ}
    (ha : a ∈ blockDiagonalSubalgebra ε) (ha_det : a.det ≠ 0) :
    flenstedJensen ε l a = a.principalMinorProd (lowestKType ε l) := by
  obtain ⟨o₀, ho₀, hlt⟩ := TauCeti.exists_injective_nat_lt_of_apply_lt (-lowestKType ε l)
  let o : ι → ℤ := fun i ↦ (o₀ i : ℤ)
  have ho : o.Injective := Nat.cast_injective.comp ho₀
  have hdom : IsKDominant ε o (lowestKType ε l) := isKDominant_iff.2 fun i j _ hij ↦ by
    by_contra! hgt
    exact (Nat.cast_lt.1 hij).not_gt (hlt j i (neg_lt_neg hgt))
  have hhol : IsHolOfWeight ε o (fun _ : Unit ↦ lowestKType ε l)
      (fun h ↦ ∏ _ : Unit, (a * ((h () : GL ι ℂ) : Matrix ι ι ℂ)).principalMinorProd
        (lowestKType ε l)) ε :=
    isHolOfWeight_principalMinorProd ho (fun _ ↦ hdom) ((isUnit_iff_isUnit_det a).2 ha_det.isUnit)
  have hint :
      ∫ u : maxCompact ε,
          (a * ((u : GL ι ℂ) : Matrix ι ι ℂ)).principalMinorProd (lowestKType ε l) *
            conj (((u : GL ι ℂ) : Matrix ι ι ℂ).principalMinorProd (lowestKType ε l))
          ∂haarProb (maxCompact ε) =
        (kTypeNormSq ε (lowestKType ε l) : ℂ) * a.principalMinorProd (lowestKType ε l) := by
    simpa using hhol.integral_mul_conj_principalMinorProd ho hdom
  have hk_one (k : maxCompact ε) :
      star ((k : GL ι ℂ) : Matrix ι ι ℂ) * 1 * ((k : GL ι ℂ) : Matrix ι ι ℂ) = 1 := by
    rw [Matrix.mul_one, ← mem_unitaryGroup_iff']
    exact (mem_maxCompact_iff_mem_unitaryGroup_and_mem_blockDiagonalSubalgebra.1 k.property).1
  rw [flenstedJensen_def, compactPart_eq_self_iff_mem_blockDiagonalSubalgebra.2 ha,
    nonsing_inv_mul a ha_det.isUnit, flenstedJensenIntegral_def]
  simp only [hk_one, principalMinorProd_one, div_one, hint]
  exact mul_div_cancel_left₀ _ (by exact_mod_cast (kTypeNormSq_pos ε _).ne')

/-- **Evaluation on `K = U(p) × U(q)`.** For every `k ∈ K`, `c_λ(k) = m_Λ(k)`. -/
@[simp]
theorem flenstedJensen_of_mem_maxCompact (k : maxCompact ε) :
    flenstedJensen ε l ((k : GL ι ℂ) : Matrix ι ι ℂ) =
      ((k : GL ι ℂ) : Matrix ι ι ℂ).principalMinorProd (lowestKType ε l) :=
  flenstedJensen_of_mem_blockDiagonalSubalgebra
    (mem_maxCompact_iff_mem_unitaryGroup_and_mem_blockDiagonalSubalgebra.1 k.property).2
    (isUnit_iff_isUnit_det _ |>.1 (k : GL ι ℂ).isUnit).ne_zero

/-! ### `K`-type projections of Flensted-Jensen's function -/

open scoped Matrix.Norms.Operator in
/-- For every integrable weight `φ` on `K` and `x, b ∈ U(ε)`, the integral
`z ↦ ∫_K φ(k) c_λ(x k z) dk` is complex analytic at `b`. -/
theorem analyticAt_integral_mul_flenstedJensen {φ : maxCompact ε → ℂ}
    (hφ : Integrable φ (haarProb (maxCompact ε))) (x b : unitaryGroup ε) :
    AnalyticAt ℂ
      (fun z : Matrix ι ι ℂ ↦ ∫ k : maxCompact ε,
        φ k * flenstedJensen ε l
          (((x : GL ι ℂ) : Matrix ι ι ℂ) * ((k : GL ι ℂ) : Matrix ι ι ℂ) * z)
        ∂haarProb (maxCompact ε))
      ((b : GL ι ℂ) : Matrix ι ι ℂ) := by
  let κ : maxCompact ε → Matrix ι ι ℂ :=
    fun k ↦ ((x : GL ι ℂ) : Matrix ι ι ℂ) * ((k : GL ι ℂ) : Matrix ι ι ℂ)
  have hκ : Continuous κ :=
    continuous_const.mul (Units.continuous_val.comp continuous_subtypeVal)
  let K : Set (Matrix ι ι ℂ) := κ '' Set.univ
  have hK : IsCompact K := isCompact_univ.image hκ
  have hf : ∀ y ∈ K, AnalyticAt ℂ (fun p : Matrix ι ι ℂ × Matrix ι ι ℂ ↦
      flenstedJensen ε l (p.2 * p.1)) (((b : GL ι ℂ) : Matrix ι ι ℂ), y) := by
    rintro _ ⟨k, -, rfl⟩
    let g : unitaryGroup ε := x * ⟨k.val, maxCompact_le_unitaryGroup ε k.property⟩ * b
    have hg : ((g : GL ι ℂ) : Matrix ι ι ℂ) = κ k * ((b : GL ι ℂ) : Matrix ι ι ℂ) := by
      simp [g, κ, Subgroup.coe_mul, Units.val_mul]
    have hmul : AnalyticAt ℂ (fun p : Matrix ι ι ℂ × Matrix ι ι ℂ ↦ p.2 * p.1)
        (((b : GL ι ℂ) : Matrix ι ι ℂ), κ k) :=
      analyticAt_snd.mul analyticAt_fst
    exact (analyticAt_flenstedJensen_coe (ε := ε) (l := l) g).comp_of_eq hmul hg.symm
  simpa only [smul_eq_mul, κ] using
    TauCeti.analyticAt_integral_smul (V := Matrix ι ι ℂ) (E := ℂ) hK hκ
      (fun k ↦ Set.mem_image_of_mem κ (Set.mem_univ k)) hf hφ

open scoped Matrix.Norms.Operator in
/-- For every weight `ν` and `x, b ∈ U(ε)`, the integral `z ↦ ∫_K conj (m_ν(k)) c_λ(x k z) dk` is
complex analytic at `b`. -/
theorem analyticAt_integral_conj_principalMinorProd_mul_flenstedJensen (ν : ι → ℤ)
    (x b : unitaryGroup ε) :
    AnalyticAt ℂ
      (fun z : Matrix ι ι ℂ ↦ ∫ k : maxCompact ε,
        conj (((k : GL ι ℂ) : Matrix ι ι ℂ).principalMinorProd ν) *
          flenstedJensen ε l (((x : GL ι ℂ) : Matrix ι ι ℂ) * ((k : GL ι ℂ) : Matrix ι ι ℂ) * z)
        ∂haarProb (maxCompact ε))
      ((b : GL ι ℂ) : Matrix ι ι ℂ) :=
  analyticAt_integral_mul_flenstedJensen ((Complex.continuous_conj.comp
    (continuous_principalMinorProd_maxCompact ε ν)).integrable_of_compactSpace) x b

/-- The conjugate `k* y k` of a matrix `y` by `k ∈ K`. -/
private def compactConj (y : Matrix ι ι ℂ) (k : maxCompact ε) : Matrix ι ι ℂ :=
  star ((k : GL ι ℂ) : Matrix ι ι ℂ) * y * ((k : GL ι ℂ) : Matrix ι ι ℂ)

private theorem compactConj_one (k : maxCompact ε) : compactConj 1 k = 1 := by
  rw [compactConj, Matrix.mul_one]
  exact mem_unitaryGroup_iff'.1
    (mem_maxCompact_iff_mem_unitaryGroup_and_mem_blockDiagonalSubalgebra.1 k.property).1

private theorem compactConj_mul (y : Matrix ι ι ℂ) (k t : maxCompact ε) :
    compactConj y (k * t) = compactConj (compactConj y k) t := by
  simp only [compactConj, Subgroup.coe_mul, Units.val_mul, star_mul, Matrix.mul_assoc]

private theorem continuous_compactConj :
    Continuous fun p : Matrix ι ι ℂ × maxCompact ε ↦ compactConj p.1 p.2 := by
  have hk : Continuous fun k : maxCompact ε ↦ ((k : GL ι ℂ) : Matrix ι ι ℂ) :=
    Units.continuous_val.comp continuous_subtypeVal
  exact ((continuous_star.comp (hk.comp continuous_snd)).mul continuous_fst).mul
    (hk.comp continuous_snd)

/-- The strictly accretive factor `a_x⁻¹ x` of `x ∈ U(ε)`, for `a_x` its block diagonal part. -/
private def accretivePart (x : unitaryGroup ε) : Matrix ι ι ℂ :=
  (compactPart ε ((x : GL ι ℂ) : Matrix ι ι ℂ))⁻¹ * ((x : GL ι ℂ) : Matrix ι ι ℂ)

/-- The integrand `m_Λ(a k) · conj (m_Λ(k)) / m_{-(λ+ρ)}(k* z k)` of `Ξ_l(a, z)`. -/
private def integralDensity (l : ι → ℤ) (a z : Matrix ι ι ℂ) (k : maxCompact ε) : ℂ :=
  (a * ((k : GL ι ℂ) : Matrix ι ι ℂ)).principalMinorProd (lowestKType ε l) *
    conj (((k : GL ι ℂ) : Matrix ι ι ℂ).principalMinorProd (lowestKType ε l)) /
    (compactConj z k).principalMinorProd (-paramAddRho l)

private theorem integral_integralDensity (l : ι → ℤ) (a z : Matrix ι ι ℂ) :
    ∫ k : maxCompact ε, integralDensity l a z k ∂haarProb (maxCompact ε) =
      kTypeNormSq ε (lowestKType ε l) * flenstedJensenIntegral ε l a z := by
  have hc : (kTypeNormSq ε (lowestKType ε l) : ℂ) ≠ 0 :=
    Complex.ofReal_ne_zero.2 (kTypeNormSq_pos ε _).ne'
  rw [flenstedJensenIntegral_def, mul_div_cancel₀ _ hc]
  simp only [integralDensity, compactConj]

/-- The integrand on `K × K` whose integral is `‖m_Λ‖²_K` times the projection
`∫_K conj (m_ν(k)) c_λ(x k b) dk`. -/
private def projectionIntegrand (l ν : ι → ℤ) (x b : unitaryGroup ε) (j k : maxCompact ε) : ℂ :=
  (((k * j⁻¹ : maxCompact ε) : GL ι ℂ) : Matrix ι ι ℂ).principalMinorProd ν *
    ((compactPart ε ((x : GL ι ℂ) : Matrix ι ι ℂ) *
        ((j : GL ι ℂ) : Matrix ι ι ℂ)).principalMinorProd (lowestKType ε l) *
      conj (((k : GL ι ℂ) : Matrix ι ι ℂ).principalMinorProd (lowestKType ε l)) /
      (compactConj (accretivePart x) j *
        compactConj ((b : GL ι ℂ) : Matrix ι ι ℂ) k).principalMinorProd (-paramAddRho l))

/-! #### The circle mean -/

/-- Conjugating `y` by the circle element `diag(s ^ o)` in `m_μ(w · y)` replaces `y` by the curve
`A` of its circle factorization at `s`, up to a constant. -/
private theorem principalMinorProd_mul_circle_conj {ε' : ι → ℤˣ} {o μ : ι → ℤ}
    (ho : o.Injective) (hμ : IsKDominant ε' (-o) μ) {w y : Matrix ι ι ℂ}
    {A : ℂ → Matrix ι ι ℂ} {C : GL ι ℂ} (hy : IsCircleFactorization ε' (-o) μ y A C) (s : Circle) :
    (w * compactConj y (diagTorusK ε fun i ↦ s ^ o i)).principalMinorProd μ =
      (w * A s).principalMinorProd μ * diagChar μ (C : Matrix ι ι ℂ) := by
  let M : Matrix ι ι ℂ :=
    diagonal (fun i ↦ (s : ℂ) ^ (-o i)) * (C : Matrix ι ι ℂ) * diagonal fun i ↦ (s : ℂ) ^ o i
  have hM_apply (i j : ι) : M i j = (s : ℂ) ^ (-o i) * (C : Matrix ι ι ℂ) i j * (s : ℂ) ^ o j := by
    simp only [M, mul_diagonal, diagonal_mul]
  have hM_self (i : ι) : M i i = (C : Matrix ι ι ℂ) i i := by
    rw [hM_apply, mul_right_comm, ← zpow_add₀ (Circle.coe_ne_zero s), neg_add_cancel, zpow_zero,
      one_mul]
  have hstar : star (diagonal fun i ↦ (s : ℂ) ^ o i) = diagonal fun i ↦ (s : ℂ) ^ (-o i) := by
    rw [star_eq_conjTranspose, diagonal_conjTranspose]
    congr 1; ext i
    simpa only [Pi.star_apply, RCLike.star_def, zpow_zero, one_mul, zero_sub] using
      Complex.zpow_mul_conj_zpow_of_mem_sphere s.property 0 (o i)
  have hconj : w * compactConj y (diagTorusK ε fun i ↦ s ^ o i) = w * A s * M := by
    have h : diagonal (fun i ↦ (s : ℂ) ^ (-o i)) * y =
        A s * (diagonal (fun i ↦ (s : ℂ) ^ (-o i)) * (C : Matrix ι ι ℂ)) := hy.diagonal_mul_eq s
    simp only [compactConj, diagTorusK_val, Circle.coe_zpow, hstar, h, M, Matrix.mul_assoc]
  have hC := mem_blockTriangularGroup_iff.1 hy.mem_blockTriangularGroup
  rw [hconj, hμ.principalMinorProd_mul_right (neg_injective.comp ho)
    (fun i j hij ↦ by
      rw [hM_apply, mem_blockDiagonalSubalgebra_iff_apply_eq_zero.1 hy.mem_blockDiagonalSubalgebra
        i j hij, mul_zero, zero_mul])
    (fun i j hij ↦ by rw [hM_apply, hC hij, mul_zero, zero_mul])
    (fun i ↦ hM_self i ▸ apply_self_ne_zero_of_mem_blockTriangularGroup ℂ
      hy.mem_blockTriangularGroup (neg_injective.comp ho) i)]
  simp only [diagChar_def, hM_self]

private theorem diffContOnCl_circleFactorization_quotient {ε' : ι → ℤˣ} {o μ : ι → ℤ} (N : ℕ)
    (c : ℂ) {w y : Matrix ι ι ℂ} {A : ℂ → Matrix ι ι ℂ} {C : GL ι ℂ}
    (hy : IsCircleFactorization ε' o μ y A C)
    (hA_minor : ∀ s : ℂ, ‖s‖ ≤ 1 → (w * A s).principalMinorProd μ ≠ 0) :
    DiffContOnCl ℂ (fun s : ℂ ↦ s ^ N * (c / (w * A s).principalMinorProd μ) /
      diagChar μ (C : Matrix ι ι ℂ)) (Metric.ball 0 1) := by
  have hm_an (s : ℂ) (hs : ‖s‖ ≤ 1) :
      AnalyticAt ℂ (fun s ↦ (w * A s).principalMinorProd μ) s := by
    by_cases hμ : μ = 0
    · simpa only [hμ, principalMinorProd_zero] using analyticAt_const
    · obtain ⟨i, hi⟩ := Function.ne_iff.1 hμ
      exact Matrix.analyticAt_principalMinorProd
        (AnalyticAt.matrix_mul_apply (M := fun _ ↦ w) (fun _ _ ↦ analyticAt_const)
          fun a b ↦ hy.analyticAt a b s)
        (fun hdet ↦ hA_minor s hs (principalMinorProd_eq_zero_of_det_eq_zero hdet hi)) μ
  have hq_an : AnalyticOnNhd ℂ (fun s : ℂ ↦ s ^ N * (c / (w * A s).principalMinorProd μ) /
      diagChar μ (C : Matrix ι ι ℂ)) (Metric.closedBall 0 1) := fun s hs ↦ by
    have hs' : ‖s‖ ≤ 1 := by simpa using hs
    exact ((analyticAt_id.pow N).mul
      (analyticAt_const.div (hm_an s hs') (hA_minor s hs'))).div_const
  exact hq_an.differentiableOn.diffContOnCl_ball subset_rfl

/-- For `t = diag(s ^ o)`, `conj (m_Λ(k t)) = s ^ N · conj (m_Λ(k)) / χ_ν(t)` with
`N = o ⬝ᵥ (ν - Λ)`, where `χ_ν(t) = ∏ i, t_i ^ ν_i`. -/
private theorem conj_principalMinorProd_mul_circle {o ν Λ : ι → ℤ} {N : ℕ}
    (hN : (N : ℤ) = o ⬝ᵥ (ν - Λ)) (k : maxCompact ε) (s : Circle) :
    conj ((((k * diagTorusK ε fun i ↦ s ^ o i : maxCompact ε) : GL ι ℂ) :
        Matrix ι ι ℂ).principalMinorProd Λ) =
      (∏ i, ((s : ℂ) ^ o i) ^ ν i)⁻¹ *
        ((s : ℂ) ^ N * conj (((k : GL ι ℂ) : Matrix ι ι ℂ).principalMinorProd Λ)) := by
  have hs := Circle.coe_ne_zero s
  have hchar (v : ι → ℤ) : ∏ i, ((s : ℂ) ^ o i) ^ v i = (s : ℂ) ^ (o ⬝ᵥ v) := by
    simp only [← _root_.zpow_mul, dotProduct]
    exact Finset.prod_zpow_eq_zpow_sum_of_isUnit _ hs.isUnit _
  have hconj : conj ((s : ℂ) ^ (o ⬝ᵥ Λ)) = (s : ℂ) ^ (-(o ⬝ᵥ Λ)) := by
    simpa only [zpow_zero, one_mul, zero_sub] using
      Complex.zpow_mul_conj_zpow_of_mem_sphere s.property 0 (o ⬝ᵥ Λ)
  have hexp : -(o ⬝ᵥ Λ) = -(o ⬝ᵥ ν) + N := by rw [hN, dotProduct_sub]; ring
  rw [Subgroup.coe_mul, Units.val_mul, diagTorusK_val]
  simp only [Circle.coe_zpow]
  rw [principalMinorProd_mul_diagonal _ fun i ↦ zpow_ne_zero (o i) hs, hchar, hchar, map_mul,
    hconj, hexp, zpow_add₀ hs, _root_.zpow_neg, zpow_natCast]
  ring

/-- **Circle average against a circle factorization.** Averaging over the circle subgroup
`t = diag(θ ^ o)` splits the product `m_ν(k t j⁻¹) · (u · conj (m_Λ(k t)) / m_μ(w · (t* y t)))`
into separate `j`- and `k`-factors when `ν = Λ`, and vanishes when `ν ≠ Λ`, as
`o ⬝ᵥ (ν - Λ) = N > 0`. -/
private theorem integral_circle_principalMinorProd_div {ε' : ι → ℤˣ} {o ν Λ μ : ι → ℤ} {N : ℕ}
    (ho : o.Injective) (hν : IsKDominant ε o ν) (hμ : IsKDominant ε' (-o) μ)
    (hN : (N : ℤ) = o ⬝ᵥ (ν - Λ)) (hN_zero : N = 0 ↔ ν = Λ) (j k : maxCompact ε) (u : ℂ)
    {w y : Matrix ι ι ℂ} {A : ℂ → Matrix ι ι ℂ} {C : GL ι ℂ}
    (hy : IsCircleFactorization ε' (-o) μ y A C)
    (hA_minor : ∀ s : ℂ, ‖s‖ ≤ 1 → (w * A s).principalMinorProd μ ≠ 0) :
    ∫ θ : UnitAddCircle,
        (((k * (diagTorusK ε fun i ↦ θ.toCircle ^ o i) * j⁻¹ : maxCompact ε) : GL ι ℂ) :
            Matrix ι ι ℂ).principalMinorProd ν *
          (u * conj ((((k * diagTorusK ε fun i ↦ θ.toCircle ^ o i : maxCompact ε) : GL ι ℂ) :
              Matrix ι ι ℂ).principalMinorProd Λ) /
            (w * compactConj y (diagTorusK ε fun i ↦ θ.toCircle ^ o i)).principalMinorProd μ)
        ∂AddCircle.haarAddCircle =
      u * conj (((j : GL ι ℂ) : Matrix ι ι ℂ).principalMinorProd Λ) / w.principalMinorProd μ *
        (((k : GL ι ℂ) : Matrix ι ι ℂ).principalMinorProd Λ *
          conj (((k : GL ι ℂ) : Matrix ι ι ℂ).principalMinorProd Λ) / y.principalMinorProd μ) *
        if ν = Λ then 1 else 0 := by
  let jG : unitaryGroup ε := ⟨(j⁻¹ : maxCompact ε).val, maxCompact_le_unitaryGroup ε j⁻¹.property⟩
  have hhol : IsHolOfWeight ε o (fun _ : Unit ↦ ν)
      (fun g ↦ ∏ _ : Unit, (((k : GL ι ℂ) : Matrix ι ι ℂ) *
        ((g () : GL ι ℂ) : Matrix ι ι ℂ)).principalMinorProd ν) ε :=
    isHolOfWeight_principalMinorProd ho (fun _ ↦ hν) (k : GL ι ℂ).isUnit
  -- Up to a holomorphic factor on the disc, the integrand is `g ↦ m_ν(k g)`, of weight `ν`.
  have hcircle := hhol.integral_haarAddCircle_eq_mul_prod_principalMinorProd_mul ho (fun _ ↦ hν)
    (g := fun _ ↦ jG)
    (fun _ ↦ (mem_maxCompact_iff_mem_unitaryGroup_and_mem_blockDiagonalSubalgebra.1
      j⁻¹.property).2)
    (diffContOnCl_circleFactorization_quotient N
      (u * conj (((k : GL ι ℂ) : Matrix ι ι ℂ).principalMinorProd Λ)) hy hA_minor)
  simp only [Fintype.prod_unique, Pi.one_apply, Subgroup.coe_one, Units.val_one,
    Matrix.mul_one] at hcircle
  refine (integral_congr_ae (ae_of_all _ fun θ ↦ ?_)).trans (hcircle.trans ?_)
  · rw [conj_principalMinorProd_mul_circle hN, principalMinorProd_mul_circle_conj ho hμ hy]
    simp only [jG, Subgroup.coe_mul, Units.val_mul, diagTorusK_val, val_diagTorus,
      Matrix.mul_assoc]
    ring
  · -- The value at the centre of the disc.
    have hjG : ((jG : GL ι ℂ) : Matrix ι ι ℂ).principalMinorProd ν =
        conj (((j : GL ι ℂ) : Matrix ι ι ℂ).principalMinorProd ν) := by
      simp only [jG, Subgroup.coe_inv, coe_units_inv, principalMinorProd_inv_maxCompact]
    by_cases heq : ν = Λ
    · subst heq
      simp only [hN_zero.2 rfl, pow_zero, one_mul, hy.apply_zero,
        ← hy.principalMinorProd_eq, hjG, ↓reduceIte, mul_one]
      ring
    · simp only [zero_pow (mt hN_zero.1 heq), zero_mul, zero_div, heq, ↓reduceIte, mul_zero]

/-- **Circle average of the projection integrand** over the second variable: it separates the two
variables, and vanishes unless `ν = Λ`. -/
private theorem integral_circle_projectionIntegrand {ε' : ι → ℤˣ} {o ν : ι → ℤ} {N : ℕ}
    (ho : o.Injective) (hν : IsKDominant ε o ν) (hμ : IsKDominant ε' (-o) (-paramAddRho l))
    (hN : (N : ℤ) = o ⬝ᵥ (ν - lowestKType ε l)) (hN_zero : N = 0 ↔ ν = lowestKType ε l)
    (x b : unitaryGroup ε) (j k : maxCompact ε) {A : ℂ → Matrix ι ι ℂ} {C : GL ι ℂ}
    (hb : IsCircleFactorization ε' (-o) (-paramAddRho l)
      (compactConj ((b : GL ι ℂ) : Matrix ι ι ℂ) k) A C)
    (hA : ∀ s : ℂ, ‖s‖ ≤ 1 → (compactConj (accretivePart x) j * A s).IsStrictlyAccretive) :
    ∫ θ : UnitAddCircle,
        projectionIntegrand l ν x b j (k * diagTorusK ε fun i ↦ θ.toCircle ^ o i)
        ∂AddCircle.haarAddCircle =
      integralDensity l (compactPart ε ((x : GL ι ℂ) : Matrix ι ι ℂ)) (accretivePart x) j *
        integralDensity l 1 ((b : GL ι ℂ) : Matrix ι ι ℂ) k *
        if ν = lowestKType ε l then 1 else 0 := by
  simp only [projectionIntegrand, integralDensity, compactConj_mul _ k, Matrix.one_mul]
  exact integral_circle_principalMinorProd_div ho hν hμ hN hN_zero j k _ hb
    fun s hs ↦ (hA s hs).principalMinorProd_ne_zero _

/-! #### The integral over `K × K` near the identity -/

private theorem eventually_forall_isStrictlyAccretive_circleFactorization {o μ : ι → ℤ}
    (ho : (-o).Injective) (hμ : IsKDominant (1 : ι → ℤˣ) (-o) μ) (x : unitaryGroup ε) :
    ∀ᶠ b : unitaryGroup ε in 𝓝 1, ∀ k : maxCompact ε,
      (∀ j : maxCompact ε, (compactConj (accretivePart x) j *
        compactConj ((b : GL ι ℂ) : Matrix ι ι ℂ) k).IsStrictlyAccretive) ∧
      (compactConj ((b : GL ι ℂ) : Matrix ι ι ℂ) k).IsStrictlyAccretive ∧
      ∃ (A : ℂ → Matrix ι ι ℂ) (C : GL ι ℂ),
        IsCircleFactorization 1 (-o) μ (compactConj ((b : GL ι ℂ) : Matrix ι ι ℂ) k) A C ∧
          ∀ s : ℂ, ‖s‖ ≤ 1 → ∀ j : maxCompact ε,
            (compactConj (accretivePart x) j * A s).IsStrictlyAccretive := by
  have h_transfer {P : Matrix ι ι ℂ → Prop} (hP : ∀ᶠ y : Matrix ι ι ℂ in 𝓝 1, P y) :
      ∀ᶠ b : unitaryGroup ε in 𝓝 1, ∀ k : maxCompact ε,
        P (compactConj ((b : GL ι ℂ) : Matrix ι ι ℂ) k) := by
    have hcont_b : Continuous fun b : unitaryGroup ε ↦ ((b : GL ι ℂ) : Matrix ι ι ℂ) :=
      Units.continuous_val.comp continuous_subtypeVal
    have hnear : ∀ᶠ y : Matrix ι ι ℂ in 𝓝 1, ∀ k : maxCompact ε, P (compactConj y k) :=
      ((isCompact_univ (X := maxCompact ε)).eventually_forall_of_forall_eventually fun k _ ↦
        continuous_compactConj.continuousAt (x := ((1 : Matrix ι ι ℂ), k)) |>.eventually
          (by simpa only [compactConj_one k] using hP)).mono fun y hy k ↦ hy k (Set.mem_univ k)
    exact (hcont_b.tendsto' 1 1 (by simp only [Subgroup.coe_one, Units.val_one])).eventually hnear
  have hacc_x (j : maxCompact ε) : (compactConj (accretivePart x) j).IsStrictlyAccretive := by
    simpa only [compactConj, accretivePart, star_eq_conjTranspose] using
      (isStrictlyAccretive_inv_compactPart_mul_coe x).conjTranspose_mul_mul_of_isUnit
        (j : GL ι ℂ).isUnit
  have h_acc_near : ∀ᶠ y : Matrix ι ι ℂ in 𝓝 1, ∀ j : maxCompact ε,
      (compactConj (accretivePart x) j * y).IsStrictlyAccretive := by
    have hcont : Continuous fun p : Matrix ι ι ℂ × maxCompact ε ↦
        compactConj (accretivePart x) p.2 * p.1 :=
      (continuous_compactConj.comp (continuous_const.prodMk continuous_snd)).mul continuous_fst
    exact ((isCompact_univ (X := maxCompact ε)).eventually_forall_of_forall_eventually fun j _ ↦
      hcont.continuousAt (x := ((1 : Matrix ι ι ℂ), j)) |>.eventually
        (by simpa only [Matrix.mul_one] using (hacc_x j).eventually_nhds)).mono fun y hy j ↦
          hy j (Set.mem_univ j)
  filter_upwards [h_transfer h_acc_near,
    h_transfer (Matrix.PosDef.one.isStrictlyAccretive.eventually_nhds),
    h_transfer (eventually_exists_isCircleFactorization (ε' := 1) ho hμ h_acc_near)] with
      b hb_acc hb hb_fac
  intro k
  obtain ⟨A, C, hAC, hA_acc⟩ := hb_fac k (by simp)
  exact ⟨fun j ↦ hb_acc k j, hb k, A, C, hAC, fun s hs j ↦ hA_acc s (by simpa using hs) j⟩

private theorem continuous_projectionIntegrand (l ν : ι → ℤ) (x b : unitaryGroup ε)
    (h_acc : ∀ k j : maxCompact ε, (compactConj (accretivePart x) j *
      compactConj ((b : GL ι ℂ) : Matrix ι ι ℂ) k).IsStrictlyAccretive) :
    Continuous (projectionIntegrand l ν x b).uncurry := by
  let axGL : GL ι ℂ := GeneralLinearGroup.mkOfDetNeZero
    (compactPart ε ((x : GL ι ℂ) : Matrix ι ι ℂ))
    (isStrictlyAccretive_inv_compactPart_mul_coe x).det_ne_zero_of_inv_mul
  have h1 : Continuous fun p : maxCompact ε × maxCompact ε ↦
      (compactPart ε ((x : GL ι ℂ) : Matrix ι ι ℂ) *
        ((p.1 : GL ι ℂ) : Matrix ι ι ℂ)).principalMinorProd (lowestKType ε l) :=
    ((Matrix.continuous_principalMinorProd (lowestKType ε l)).comp
      ((continuous_const (y := axGL)).mul (continuous_subtypeVal.comp continuous_fst))).congr
        fun p ↦ by simp [axGL]
  have h2 : Continuous fun p : maxCompact ε × maxCompact ε ↦
      (compactConj (accretivePart x) p.1 *
        compactConj ((b : GL ι ℂ) : Matrix ι ι ℂ) p.2).principalMinorProd (-paramAddRho l) := by
    let f : maxCompact ε × maxCompact ε → GL ι ℂ := fun p ↦
      ((p.1 : GL ι ℂ)⁻¹ * (axGL⁻¹ * (x : GL ι ℂ)) * (p.1 : GL ι ℂ)) *
        ((p.2 : GL ι ℂ)⁻¹ * (b : GL ι ℂ) * (p.2 : GL ι ℂ))
    have hf : Continuous f := by
      have hk1 : Continuous fun p : maxCompact ε × maxCompact ε ↦ (p.1 : GL ι ℂ) :=
        continuous_subtypeVal.comp continuous_fst
      have hk2 : Continuous fun p : maxCompact ε × maxCompact ε ↦ (p.2 : GL ι ℂ) :=
        continuous_subtypeVal.comp continuous_snd
      exact ((hk1.inv.mul continuous_const).mul hk1).mul
        ((hk2.inv.mul continuous_const).mul hk2)
    exact ((Matrix.continuous_principalMinorProd (-paramAddRho l)).comp hf).congr fun p ↦ by
      simp [f, axGL, compactConj, accretivePart, star_maxCompact_eq_inv, Matrix.coe_units_inv]
  exact ((continuous_principalMinorProd_maxCompact ε ν).comp
    (continuous_snd.mul (continuous_inv.comp continuous_fst))).mul
    ((h1.mul (Complex.continuous_conj.comp
      ((continuous_principalMinorProd_maxCompact ε _).comp continuous_snd))).div h2 fun p ↦
        (h_acc p.2 p.1).principalMinorProd_ne_zero _)

private theorem conj_principalMinorProd_mul_flenstedJensen_eq_integral (hl : l.Injective)
    (hpar : ∀ a b, Even (l a - l b)) (x b : unitaryGroup ε) (ν : ι → ℤ) (a : maxCompact ε)
    (h_acc : (compactConj (accretivePart x) a *
      ((b : GL ι ℂ) : Matrix ι ι ℂ)).IsStrictlyAccretive) :
    conj (((a : GL ι ℂ) : Matrix ι ι ℂ).principalMinorProd ν) *
        flenstedJensen ε l (((x * ⟨a.val, maxCompact_le_unitaryGroup ε a.property⟩ * b :
          unitaryGroup ε) : GL ι ℂ) : Matrix ι ι ℂ) *
        (kTypeNormSq ε (lowestKType ε l) : ℂ) =
      ∫ k : maxCompact ε, projectionIntegrand l ν x b (a * k) k ∂haarProb (maxCompact ε) := by
  have ha_mem : compactPart ε ((x : GL ι ℂ) : Matrix ι ι ℂ) * ((a : GL ι ℂ) : Matrix ι ι ℂ) ∈
      blockDiagonalSubalgebra ε :=
    mul_mem (compactPart_mem_blockDiagonalSubalgebra ε _)
      (mem_maxCompact_iff_mem_unitaryGroup_and_mem_blockDiagonalSubalgebra.1 a.property).2
  have h_inv_mul : (compactPart ε ((x : GL ι ℂ) : Matrix ι ι ℂ) *
        ((a : GL ι ℂ) : Matrix ι ι ℂ))⁻¹ *
      (((x * ⟨a.val, maxCompact_le_unitaryGroup ε a.property⟩ * b :
        unitaryGroup ε) : GL ι ℂ) : Matrix ι ι ℂ) =
      compactConj (accretivePart x) a * ((b : GL ι ℂ) : Matrix ι ι ℂ) := by
    simp only [compactConj, accretivePart, star_maxCompact_eq_inv, Matrix.coe_units_inv,
      Subgroup.coe_mul, Units.val_mul, Matrix.mul_inv_rev, Matrix.mul_assoc]
  rw [flenstedJensen_eq_flenstedJensenIntegral hl hpar
    (isStrictlyAccretive_inv_compactPart_mul_coe _) ha_mem (h_inv_mul ▸ h_acc), h_inv_mul,
    mul_assoc, mul_comm (flenstedJensenIntegral _ _ _ _), ← integral_integralDensity,
    ← integral_const_mul]
  refine integral_congr_ae (ae_of_all _ fun k ↦ ?_)
  have hk_inv : k * (a * k)⁻¹ = a⁻¹ := by rw [_root_.mul_inv_rev, mul_inv_cancel_left]
  -- Conjugation by `k ∈ K` is multiplicative.
  have hconj_mul (y z : Matrix ι ι ℂ) :
      compactConj (y * z) k = compactConj y k * compactConj z k := by
    have hk_unit : ((k : GL ι ℂ) : Matrix ι ι ℂ) * star ((k : GL ι ℂ) : Matrix ι ι ℂ) = 1 :=
      mem_unitaryGroup_iff.1
        (mem_maxCompact_iff_mem_unitaryGroup_and_mem_blockDiagonalSubalgebra.1 k.property).1
    simp only [compactConj, Matrix.mul_assoc]
    rw [← Matrix.mul_assoc ((k : GL ι ℂ) : Matrix ι ι ℂ) (star ((k : GL ι ℂ) : Matrix ι ι ℂ)),
      hk_unit, Matrix.one_mul]
  simp only [projectionIntegrand, integralDensity, hk_inv, hconj_mul, compactConj_mul,
    Subgroup.coe_inv, Matrix.coe_units_inv, principalMinorProd_inv_maxCompact, Subgroup.coe_mul,
    Units.val_mul, Matrix.mul_assoc]

/-- The product integral of the projection integrand, computed by averaging the second variable over
a circle subgroup. -/
private theorem integral_projectionIntegrand {o ν : ι → ℤ} {N : ℕ} (ho : o.Injective)
    (hν : IsKDominant ε o ν) (hμ : IsKDominant (1 : ι → ℤˣ) (-o) (-paramAddRho l))
    (hN : (N : ℤ) = o ⬝ᵥ (ν - lowestKType ε l)) (hN_zero : N = 0 ↔ ν = lowestKType ε l)
    (x b : unitaryGroup ε) (hcont : Continuous (projectionIntegrand l ν x b).uncurry)
    (hb : ∀ k : maxCompact ε, ∃ (A : ℂ → Matrix ι ι ℂ) (C : GL ι ℂ),
      IsCircleFactorization 1 (-o) (-paramAddRho l)
          (compactConj ((b : GL ι ℂ) : Matrix ι ι ℂ) k) A C ∧
        ∀ s : ℂ, ‖s‖ ≤ 1 → ∀ j : maxCompact ε,
          (compactConj (accretivePart x) j * A s).IsStrictlyAccretive) :
    ∫ p, (projectionIntegrand l ν x b).uncurry p
        ∂(haarProb (maxCompact ε)).prod (haarProb (maxCompact ε)) =
      (∫ j, integralDensity l (compactPart ε ((x : GL ι ℂ) : Matrix ι ι ℂ)) (accretivePart x) j
          ∂haarProb (maxCompact ε)) *
        (∫ k, integralDensity l 1 ((b : GL ι ℂ) : Matrix ι ι ℂ) k ∂haarProb (maxCompact ε)) *
        if ν = lowestKType ε l then 1 else 0 := by
  let τ (θ : UnitAddCircle) : maxCompact ε := diagTorusK ε fun i ↦ θ.toCircle ^ o i
  have hτ : Continuous τ := by fun_prop
  rw [← integral_prod_mul, ← integral_mul_const]
  refine integral_eq_of_probability_mean (ν := AddCircle.haarAddCircle)
    (T := fun θ (p : maxCompact ε × maxCompact ε) ↦ p * (1, τ θ))
    (continuous_snd.mul (continuous_const.prodMk (hτ.comp continuous_fst))).measurable
    (ae_of_all _ fun θ ↦ (measurePreserving_mul_right _ (1, τ θ)).map_eq)
    hcont.integrable_of_compactSpace (ae_of_all _ fun ⟨j, k⟩ ↦ ?_)
  obtain ⟨A, C, hAC, hA⟩ := hb k
  simpa only [Function.uncurry_apply_pair, Prod.mk_mul_mk, mul_one] using
    integral_circle_projectionIntegrand ho hν hμ hN hN_zero x b j k hAC fun s hs ↦ hA s hs j

private theorem eventually_integral_conj_principalMinorProd_mul_flenstedJensen (hl : l.Injective)
    (hpar : ∀ a b, Even (l a - l b)) (x : unitaryGroup ε) {ν : ι → ℤ}
    (hν : IsKDominant ε (-l) ν)
    (h_cone : ν ≠ lowestKType ε l → ν - lowestKType ε l ∉ rootCone l) :
    ∀ᶠ b : unitaryGroup ε in 𝓝 1,
      ∫ k : maxCompact ε,
          conj (((k : GL ι ℂ) : Matrix ι ι ℂ).principalMinorProd ν) *
            flenstedJensen ε l (((x * ⟨k.val, maxCompact_le_unitaryGroup ε k.property⟩ * b :
              unitaryGroup ε) : GL ι ℂ) : Matrix ι ι ℂ)
          ∂haarProb (maxCompact ε) =
        (kTypeNormSq ε (lowestKType ε l) : ℂ) *
          (flenstedJensen ε l ((x : GL ι ℂ) : Matrix ι ι ℂ) *
            flenstedJensen ε l ((b : GL ι ℂ) : Matrix ι ι ℂ)) *
          if ν = lowestKType ε l then 1 else 0 := by
  obtain ⟨o, N, ho_inj, hν_dom, hμ_dom, hN, hN_zero⟩ :=
    exists_order_isKDominant_dotProduct_eq_natCast hl hν h_cone
  filter_upwards [eventually_forall_isStrictlyAccretive_circleFactorization
    (neg_injective.comp ho_inj) hμ_dom x] with b hb
  have h_cont := continuous_projectionIntegrand l ν x b fun k ↦ (hb k).1
  have h_x : flenstedJensen ε l ((x : GL ι ℂ) : Matrix ι ι ℂ) =
      flenstedJensenIntegral ε l (compactPart ε ((x : GL ι ℂ) : Matrix ι ι ℂ))
        (accretivePart x) := flenstedJensen_def ..
  have hconj_one (y : Matrix ι ι ℂ) : compactConj y (1 : maxCompact ε) = y := by
    simp [compactConj]
  have h_b : flenstedJensen ε l ((b : GL ι ℂ) : Matrix ι ι ℂ) =
      flenstedJensenIntegral ε l 1 ((b : GL ι ℂ) : Matrix ι ι ℂ) := by
    simpa only [inv_one, Matrix.one_mul] using flenstedJensen_eq_flenstedJensenIntegral hl hpar
      (isStrictlyAccretive_inv_compactPart_mul_coe b) (one_mem _)
      (by simpa only [inv_one, Matrix.one_mul, hconj_one] using (hb 1).2.1)
  have h_shear := (measurePreserving_mul_prod (haarProb (maxCompact ε))
    (haarProb (maxCompact ε))).integral_integral_comp h_cont.integrable_of_compactSpace
  apply mul_right_cancel₀ (Complex.ofReal_ne_zero.2 (kTypeNormSq_pos ε (lowestKType ε l)).ne')
  rw [← integral_mul_const, integral_congr_ae (ae_of_all _ fun a ↦
      conj_principalMinorProd_mul_flenstedJensen_eq_integral hl hpar x b ν a
        (by simpa only [hconj_one] using (hb 1).1 a))]
  refine h_shear.trans ?_
  rw [integral_projectionIntegrand ho_inj hν_dom hμ_dom hN hN_zero x b h_cont fun k ↦ (hb k).2.2,
    integral_integralDensity, integral_integralDensity, h_x, h_b]
  ring

open scoped Matrix.Norms.Operator in
private theorem integral_conj_principalMinorProd_mul_flenstedJensen_eq_mul_ite (hl : l.Injective)
    (hpar : ∀ a b, Even (l a - l b)) (x b : unitaryGroup ε) {ν : ι → ℤ}
    (hν : IsKDominant ε (-l) ν)
    (h_cone : ν ≠ lowestKType ε l → ν - lowestKType ε l ∉ rootCone l) :
    ∫ k : maxCompact ε,
        conj (((k : GL ι ℂ) : Matrix ι ι ℂ).principalMinorProd ν) *
          flenstedJensen ε l (((x * ⟨k.val, maxCompact_le_unitaryGroup ε k.property⟩ * b :
            unitaryGroup ε) : GL ι ℂ) : Matrix ι ι ℂ)
        ∂haarProb (maxCompact ε) =
      (kTypeNormSq ε (lowestKType ε l) : ℂ) *
        (flenstedJensen ε l ((x : GL ι ℂ) : Matrix ι ι ℂ) *
          flenstedJensen ε l ((b : GL ι ℂ) : Matrix ι ι ℂ)) *
        if ν = lowestKType ε l then 1 else 0 := by
  let e : (ι → ι → ℂ) ≃L[ℝ] Matrix ι ι ℂ := ofContinuousLinearEquiv ℝ
  have he (g : unitaryGroup ε) :
      e (fun i j ↦ ((g : GL ι ℂ) : Matrix ι ι ℂ) i j) = ((g : GL ι ℂ) : Matrix ι ι ℂ) :=
    congrFun (coe_ofContinuousLinearEquiv ℝ) _
  let P (m : ι → ι → ℂ) : ℂ :=
    ∫ k : maxCompact ε,
      conj (((k : GL ι ℂ) : Matrix ι ι ℂ).principalMinorProd ν) *
        flenstedJensen ε l
          (((x : GL ι ℂ) : Matrix ι ι ℂ) * ((k : GL ι ℂ) : Matrix ι ι ℂ) * e m)
      ∂haarProb (maxCompact ε)
  let Q (m : ι → ι → ℂ) : ℂ :=
    (kTypeNormSq ε (lowestKType ε l) : ℂ) *
      (flenstedJensen ε l ((x : GL ι ℂ) : Matrix ι ι ℂ) * flenstedJensen ε l (e m)) *
      if ν = lowestKType ε l then 1 else 0
  have hP (g : unitaryGroup ε) : AnalyticAt ℝ P fun i j ↦ ((g : GL ι ℂ) : Matrix ι ι ℂ) i j :=
    (analyticAt_integral_conj_principalMinorProd_mul_flenstedJensen ν x g).restrictScalars
      |>.comp_of_eq (e.toContinuousLinearMap.analyticAt _) (he g)
  have hQ (g : unitaryGroup ε) : AnalyticAt ℝ Q fun i j ↦ ((g : GL ι ℂ) : Matrix ι ι ℂ) i j :=
    (analyticAt_const.mul (analyticAt_const.mul
      ((analyticAt_flenstedJensen_coe (ε := ε) (l := l) g).restrictScalars.comp_of_eq
        (e.toContinuousLinearMap.analyticAt _) (he g)))).mul analyticAt_const
  have hP_coe (g : unitaryGroup ε) : P (fun i j ↦ ((g : GL ι ℂ) : Matrix ι ι ℂ) i j) =
      ∫ k : maxCompact ε,
        conj (((k : GL ι ℂ) : Matrix ι ι ℂ).principalMinorProd ν) *
          flenstedJensen ε l (((x * ⟨k.val, maxCompact_le_unitaryGroup ε k.property⟩ * g :
            unitaryGroup ε) : GL ι ℂ) : Matrix ι ι ℂ)
        ∂haarProb (maxCompact ε) := by
    simp only [P, he, Subgroup.coe_mul, Units.val_mul]
  have hQ_coe (g : unitaryGroup ε) : Q (fun i j ↦ ((g : GL ι ℂ) : Matrix ι ι ℂ) i j) =
      (kTypeNormSq ε (lowestKType ε l) : ℂ) *
        (flenstedJensen ε l ((x : GL ι ℂ) : Matrix ι ι ℂ) *
          flenstedJensen ε l ((g : GL ι ℂ) : Matrix ι ι ℂ)) *
        if ν = lowestKType ε l then 1 else 0 := by
    simp only [Q, he]
  rw [← hP_coe, ← hQ_coe]
  refine eq_of_analyticAt_of_eventually_eq hP hQ ?_ b
  filter_upwards [eventually_integral_conj_principalMinorProd_mul_flenstedJensen hl hpar x hν
    h_cone] with g hg
  rw [hP_coe, hQ_coe, hg]

/-- **Projection of Flensted-Jensen's function onto its lowest `K`-type.** Let `l = 2λ` be
injective with entries of one parity. For all `x, b ∈ U(ε)`,
`∫_K conj (m_Λ(k)) c_λ(x k b) dk = ‖m_Λ‖²_K · c_λ(x) c_λ(b)`. -/
theorem integral_conj_principalMinorProd_lowestKType_mul_flenstedJensen (hl : l.Injective)
    (hpar : ∀ a b, Even (l a - l b)) (x b : unitaryGroup ε) :
    ∫ k : maxCompact ε,
        conj (((k : GL ι ℂ) : Matrix ι ι ℂ).principalMinorProd (lowestKType ε l)) *
          flenstedJensen ε l (((x * ⟨k.val, maxCompact_le_unitaryGroup ε k.property⟩ * b :
            unitaryGroup ε) : GL ι ℂ) : Matrix ι ι ℂ)
        ∂haarProb (maxCompact ε) =
      (kTypeNormSq ε (lowestKType ε l) : ℂ) *
        (flenstedJensen ε l ((x : GL ι ℂ) : Matrix ι ι ℂ) *
          flenstedJensen ε l ((b : GL ι ℂ) : Matrix ι ι ℂ)) := by
  simpa using integral_conj_principalMinorProd_mul_flenstedJensen_eq_mul_ite hl hpar x b
    (isKDominant_lowestKType ε hl hpar) (absurd rfl)

/-- **Vanishing of `K`-type projections outside `Λ + rootCone l`.** Let `l = 2λ` be injective
with entries of one parity, and let `ν` be `K`-dominant for `-l` with `ν - Λ ∉ TauCeti.rootCone l`.
Then `∫_K conj (m_ν(k)) c_λ(x k b) dk = 0` for all `x, b ∈ U(ε)`. -/
theorem integral_conj_principalMinorProd_mul_flenstedJensen_eq_zero (hl : l.Injective)
    (hpar : ∀ a b, Even (l a - l b)) (x b : unitaryGroup ε) {ν : ι → ℤ}
    (hν : IsKDominant ε (-l) ν) (h_cone : ν - lowestKType ε l ∉ rootCone l) :
    ∫ k : maxCompact ε,
        conj (((k : GL ι ℂ) : Matrix ι ι ℂ).principalMinorProd ν) *
          flenstedJensen ε l (((x * ⟨k.val, maxCompact_le_unitaryGroup ε k.property⟩ * b :
            unitaryGroup ε) : GL ι ℂ) : Matrix ι ι ℂ)
        ∂haarProb (maxCompact ε) = 0 := by
  rw [integral_conj_principalMinorProd_mul_flenstedJensen_eq_mul_ite hl hpar x b hν fun _ ↦ h_cone,
    ite_eq_right fun h_eq ↦ h_cone (by simp [h_eq, zero_mem]), mul_zero]

end TauCeti.DiscreteSeries
