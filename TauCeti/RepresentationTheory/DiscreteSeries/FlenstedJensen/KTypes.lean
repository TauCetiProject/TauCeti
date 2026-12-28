/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.Lie.GeneralLinear.Root.Cone
public import TauCeti.LinearAlgebra.Matrix.IndefiniteUnitaryGroup.KDominant
public import TauCeti.RepresentationTheory.DiscreteSeries.FlenstedJensen.Splitting
import Mathlib.Analysis.Analytic.Uniqueness
import Mathlib.MeasureTheory.Constructions.BorelSpace.Basic
import TauCeti.Analysis.Complex.CauchyIntegralPolydisc
import TauCeti.Analysis.Complex.Circle.BigOperators
import TauCeti.Analysis.Matrix.IndefiniteUnitaryGroup.Polar
import TauCeti.Analysis.Matrix.Normed
import TauCeti.Analysis.Matrix.PrincipalMinorProd
import TauCeti.Analysis.Matrix.UnitaryGroup.PrincipalMinor.ParametricIntegral
import TauCeti.LinearAlgebra.Matrix.GeneralLinearGroup.Unitary
import TauCeti.MeasureTheory.Integral.Prod.Basic
import TauCeti.RepresentationTheory.DiscreteSeries.CircleMean
import TauCeti.RepresentationTheory.DiscreteSeries.FlenstedJensen.Analytic
import TauCeti.RepresentationTheory.DiscreteSeries.HolomorphicWeight
import TauCeti.RepresentationTheory.DiscreteSeries.LowerLiePart
import TauCeti.RepresentationTheory.DiscreteSeries.LowestKType.Order
import TauCeti.RepresentationTheory.DiscreteSeries.Unitary.Exp
import TauCeti.Topology.Algebra.Matrix.UnitaryGroup.SecondCountable

/-!
# First properties of Flensted-Jensen's function and its `K`-type projections

Let `ε : ι → ℤˣ` be a sign vector, `G = U(ε)` (`TauCeti.Fock.unitaryGroup ε`) the unitary group of
`diag(ε)`, `K = U(p) × U(q)` (`TauCeti.Fock.maxCompact ε`) its maximal compact subgroup with Haar
probability measure `dk`, and `l = 2λ` an injective doubled parameter with entries of one parity
and lowest `K`-type `Λ = TauCeti.lowestKType ε l`. This file proves the first symmetry and
evaluation properties of Flensted-Jensen's function `c_λ` (`TauCeti.DiscreteSeries.flenstedJensen`)
and computes its projections onto the `K`-types `m_ν` (`Matrix.principalMinorProd`):

* `TauCeti.DiscreteSeries.flenstedJensen_polar`: the polar integral formula for `c_λ(p z q⁻¹)`
  with `p, q ∈ K` and `z ∈ G` positive definite;
* `TauCeti.DiscreteSeries.flenstedJensen_inv`: `c_λ(g⁻¹) = conj (c_λ(g))` for `g ∈ G`;
* `TauCeti.DiscreteSeries.flenstedJensen_of_mem_blockDiagonalSubalgebra` and
  `TauCeti.DiscreteSeries.flenstedJensen_of_mem_maxCompact`: `c_λ(a) = m_Λ(a)` for invertible
  block-diagonal `a`, in particular on `K`;
* `TauCeti.DiscreteSeries.analyticAt_integral_conj_principalMinorProd_mul_flenstedJensen`:
  `z ↦ ∫_K conj (m_ν(k)) c_λ(x k z) dk` is complex analytic at every `b ∈ G`;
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
  from `New.dsCoeff_polar`, `New.dsCoeff_inv`, `New.dsCoeff_of_mem_blockDiagAlg`,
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

/-! ### Polar formula, inversion, and block-diagonal evaluation -/

private theorem star_maxCompact_eq_inv (k : maxCompact ε) :
    star ((k : GL ι ℂ) : Matrix ι ι ℂ) = (((k : GL ι ℂ)⁻¹ : GL ι ℂ) : Matrix ι ι ℂ) := by
  have hkU := (mem_maxCompact_iff_mem_unitaryGroup_and_mem_blockDiagonalSubalgebra.1 k.property).1
  rw [Matrix.coe_units_inv]
  exact (inv_eq_left_inv (mem_unitaryGroup_iff'.1 hkU)).symm

private theorem principalMinorProd_inv_unitaryGroup (g : unitaryGroup ε) (w : ι → ℤ) :
    ((g⁻¹ : GL ι ℂ) : Matrix ι ι ℂ).principalMinorProd w =
      conj (((g : GL ι ℂ) : Matrix ι ι ℂ).principalMinorProd w) := by
  have hval : ((g⁻¹ : GL ι ℂ) : Matrix ι ι ℂ) =
      diagonal (fun i ↦ ((ε i : ℤ) : ℂ)) * ((g : GL ι ℂ) : Matrix ι ι ℂ)ᴴ *
        diagonal (fun i ↦ ((ε i : ℤ) : ℂ)) := by
    rw [← signMatrix_eq_diagonal]
    exact val_inv_unitaryGroup g
  have hdet : ((g⁻¹ : GL ι ℂ) : Matrix ι ι ℂ).det =
      conj (((g : GL ι ℂ) : Matrix ι ι ℂ).det) := by
    rw [hval, det_mul, det_mul, det_conjTranspose, mul_right_comm, ← det_mul, diagonal_mul_diagonal]
    have h1 : (fun i ↦ ((ε i : ℤ) : ℂ) * ((ε i : ℤ) : ℂ)) = fun _ ↦ 1 := funext fun i ↦ by
      rw [← Int.cast_mul, Int.isUnit_mul_self (ε i).isUnit, Int.cast_one]
    rw [h1, Matrix.diagonal_one, det_one, one_mul, Complex.star_def]
  rw [← Complex.star_def, ← principalMinorProd_conjTranspose, principalMinorProd_def,
    principalMinorProd_def]
  refine Finset.prod_congr rfl fun t _ ↦ ?_
  rw [hval, principalMinor_diagonal_mul_mul_diagonal, ← hval, hdet, det_conjTranspose,
    Complex.star_def]

private theorem principalMinorProd_star_mul_inv_mul (u : maxCompact ε) (z : unitaryGroup ε)
    (w : ι → ℤ) :
    (star ((u : GL ι ℂ) : Matrix ι ι ℂ) * (((z⁻¹ : unitaryGroup ε) : GL ι ℂ) : Matrix ι ι ℂ) *
      ((u : GL ι ℂ) : Matrix ι ι ℂ)).principalMinorProd w =
      conj ((star ((u : GL ι ℂ) : Matrix ι ι ℂ) * ((z : GL ι ℂ) : Matrix ι ι ℂ) *
        ((u : GL ι ℂ) : Matrix ι ι ℂ)).principalMinorProd w) := by
  let uG : unitaryGroup ε := ⟨u.val, maxCompact_le_unitaryGroup ε u.property⟩
  have h1 : ((((uG⁻¹ * z * uG)⁻¹ : unitaryGroup ε) : GL ι ℂ) : Matrix ι ι ℂ) =
      (((uG⁻¹ * z⁻¹ * uG : unitaryGroup ε) : GL ι ℂ) : Matrix ι ι ℂ) := by
    congr 2
    simp [_root_.mul_inv_rev, mul_assoc]
  have h2 : ((((uG⁻¹ * z * uG)⁻¹ : unitaryGroup ε) : GL ι ℂ) : Matrix ι ι ℂ).principalMinorProd w =
      conj ((((uG⁻¹ * z * uG : unitaryGroup ε) : GL ι ℂ) : Matrix ι ι ℂ).principalMinorProd w) := by
    simpa [Subgroup.coe_inv] using principalMinorProd_inv_unitaryGroup (uG⁻¹ * z * uG) w
  rw [h1] at h2
  simpa [star_maxCompact_eq_inv u, uG, Subgroup.coe_inv, Subgroup.coe_mul, Units.val_mul] using h2

/-- **Polar integral formula for Flensted-Jensen's function.** Let `l = 2λ` be injective with
entries of one parity, `p, q ∈ K = U(p) × U(q)`, and `z ∈ U(ε)` positive definite. Then
`c_λ(p z q⁻¹) = (∫_K m_Λ(p u) · conj (m_Λ(q u)) / m_{-(λ+ρ)}(u* z u) du) / ‖m_Λ‖²_K`. -/
theorem flenstedJensen_polar (hl : l.Injective) (hpar : ∀ a b, Even (l a - l b))
    (p q : maxCompact ε) {z : unitaryGroup ε} (hz : ((z : GL ι ℂ) : Matrix ι ι ℂ).PosDef) :
    flenstedJensen ε l
        (((⟨p.val, maxCompact_le_unitaryGroup ε p.property⟩ * z *
          (⟨q.val, maxCompact_le_unitaryGroup ε q.property⟩ : unitaryGroup ε)⁻¹ :
            unitaryGroup ε) : GL ι ℂ) : Matrix ι ι ℂ) =
      (∫ u : maxCompact ε,
          (((p : GL ι ℂ) : Matrix ι ι ℂ) * ((u : GL ι ℂ) : Matrix ι ι ℂ)).principalMinorProd
              (lowestKType ε l) *
            conj ((((q : GL ι ℂ) : Matrix ι ι ℂ) *
              ((u : GL ι ℂ) : Matrix ι ι ℂ)).principalMinorProd (lowestKType ε l)) /
            (star ((u : GL ι ℂ) : Matrix ι ι ℂ) * ((z : GL ι ℂ) : Matrix ι ι ℂ) *
              ((u : GL ι ℂ) : Matrix ι ι ℂ)).principalMinorProd (-paramAddRho l)
          ∂haarProb (maxCompact ε)) /
        kTypeNormSq ε (lowestKType ε l) := by
  have hp : ((p : GL ι ℂ) : Matrix ι ι ℂ) ∈ blockDiagonalSubalgebra ε :=
    (mem_maxCompact_iff_mem_unitaryGroup_and_mem_blockDiagonalSubalgebra.1 p.property).2
  have hq : ((q : GL ι ℂ) : Matrix ι ι ℂ) ∈ blockDiagonalSubalgebra ε :=
    (mem_maxCompact_iff_mem_unitaryGroup_and_mem_blockDiagonalSubalgebra.1 q.property).2
  have hprod :
      (((⟨p.val, maxCompact_le_unitaryGroup ε p.property⟩ * z *
        (⟨q.val, maxCompact_le_unitaryGroup ε q.property⟩ : unitaryGroup ε)⁻¹ :
          unitaryGroup ε) : GL ι ℂ) : Matrix ι ι ℂ) =
        ((p : GL ι ℂ) : Matrix ι ι ℂ) * ((z : GL ι ℂ) : Matrix ι ι ℂ) *
          ((q : GL ι ℂ) : Matrix ι ι ℂ)ᴴ := by
    rw [← star_eq_conjTranspose, star_maxCompact_eq_inv q]
    simp [Subgroup.coe_mul, Units.val_mul]
  rw [hprod]
  exact flenstedJensen_mul_mul_conjTranspose hl hpar hp hq hz.isStrictlyAccretive
    (hprod ▸ isStrictlyAccretive_inv_compactPart_mul_coe _)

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
    simpa [Subgroup.coe_inv, Matrix.coe_units_inv] using hz_pos.inv
  let F (u : maxCompact ε) : ℂ :=
    (((k : GL ι ℂ) : Matrix ι ι ℂ) * ((u : GL ι ℂ) : Matrix ι ι ℂ)).principalMinorProd
        (lowestKType ε l) *
      conj (((u : GL ι ℂ) : Matrix ι ι ℂ).principalMinorProd (lowestKType ε l)) /
      (star ((u : GL ι ℂ) : Matrix ι ι ℂ) * ((z : GL ι ℂ) : Matrix ι ι ℂ) *
        ((u : GL ι ℂ) : Matrix ι ι ℂ)).principalMinorProd (-paramAddRho l)
  have hself : flenstedJensen ε l ((g : GL ι ℂ) : Matrix ι ι ℂ) =
      (∫ u : maxCompact ε, F u ∂haarProb (maxCompact ε)) / kTypeNormSq ε (lowestKType ε l) := by
    simpa [F, hg] using flenstedJensen_polar hl hpar k 1 hz_pos
  have hinv_eq : g⁻¹ =
      ⟨(1 : maxCompact ε).val, maxCompact_le_unitaryGroup ε (1 : maxCompact ε).property⟩ *
        z⁻¹ * (⟨k.val, maxCompact_le_unitaryGroup ε k.property⟩ : unitaryGroup ε)⁻¹ := by
    rw [hg, _root_.mul_inv_rev]
    ext
    simp
  have hinv : flenstedJensen ε l ((g⁻¹ : GL ι ℂ) : Matrix ι ι ℂ) =
      (∫ u : maxCompact ε, conj (F u) ∂haarProb (maxCompact ε)) /
        kTypeNormSq ε (lowestKType ε l) := by
    have hpol := flenstedJensen_polar hl hpar 1 k hz_inv_pos
    rw [← hinv_eq] at hpol
    refine hpol.trans (congrArg (· / _) (integral_congr_ae (ae_of_all _ fun u ↦ ?_)))
    dsimp only [F]
    rw [principalMinorProd_star_mul_inv_mul u z (-paramAddRho l)]
    simp only [Subgroup.coe_one, Units.val_one, Matrix.one_mul, map_div₀, map_mul,
      Complex.conj_conj, mul_comm]
  rw [hinv, hself, integral_conj, map_div₀, Complex.conj_ofReal]

/-- **Evaluation on invertible block-diagonal matrices.** Let `l = 2λ` be injective with entries of
one parity. For every invertible `a ∈ blockDiagonalSubalgebra ε`, `c_λ(a) = m_Λ(a)`. -/
theorem flenstedJensen_of_mem_blockDiagonalSubalgebra (hl : l.Injective)
    (hpar : ∀ a b, Even (l a - l b)) {a : Matrix ι ι ℂ} (ha : a ∈ blockDiagonalSubalgebra ε)
    (ha_det : a.det ≠ 0) :
    flenstedJensen ε l a = a.principalMinorProd (lowestKType ε l) := by
  have hhol : IsHolOfWeight ε (-l) (fun _ : Unit ↦ lowestKType ε l)
      (fun h ↦ ∏ _ : Unit, (a * ((h () : GL ι ℂ) : Matrix ι ι ℂ)).principalMinorProd
        (lowestKType ε l)) ε :=
    isHolOfWeight_principalMinorProd (neg_injective.comp hl)
      (fun _ ↦ isKDominant_lowestKType ε hl hpar) ((isUnit_iff_isUnit_det a).2 ha_det.isUnit)
  have hint :
      ∫ u : maxCompact ε,
          (a * ((u : GL ι ℂ) : Matrix ι ι ℂ)).principalMinorProd (lowestKType ε l) *
            conj (((u : GL ι ℂ) : Matrix ι ι ℂ).principalMinorProd (lowestKType ε l))
          ∂haarProb (maxCompact ε) =
        (kTypeNormSq ε (lowestKType ε l) : ℂ) * a.principalMinorProd (lowestKType ε l) := by
    simpa using hhol.integral_mul_conj_principalMinorProd (neg_injective.comp hl)
      (isKDominant_lowestKType ε hl hpar)
  have hk_one (k : maxCompact ε) :
      star ((k : GL ι ℂ) : Matrix ι ι ℂ) * 1 * ((k : GL ι ℂ) : Matrix ι ι ℂ) = 1 := by
    rw [Matrix.mul_one, ← mem_unitaryGroup_iff']
    exact (mem_maxCompact_iff_mem_unitaryGroup_and_mem_blockDiagonalSubalgebra.1 k.property).1
  rw [flenstedJensen_def, compactPart_eq_self_iff_mem_blockDiagonalSubalgebra.2 ha,
    nonsing_inv_mul a ha_det.isUnit, flenstedJensenIntegral_def]
  simp only [hk_one, principalMinorProd_one, div_one, hint]
  exact mul_div_cancel_left₀ _ (by exact_mod_cast (kTypeNormSq_pos ε _).ne')

/-- **Evaluation on `K = U(p) × U(q)`.** Let `l = 2λ` be injective with entries of one parity. For
every `k ∈ K`, `c_λ(k) = m_Λ(k)`. -/
theorem flenstedJensen_of_mem_maxCompact (hl : l.Injective) (hpar : ∀ a b, Even (l a - l b))
    (k : maxCompact ε) :
    flenstedJensen ε l ((k : GL ι ℂ) : Matrix ι ι ℂ) =
      ((k : GL ι ℂ) : Matrix ι ι ℂ).principalMinorProd (lowestKType ε l) :=
  flenstedJensen_of_mem_blockDiagonalSubalgebra hl hpar
    (mem_maxCompact_iff_mem_unitaryGroup_and_mem_blockDiagonalSubalgebra.1 k.property).2
    (isUnit_iff_isUnit_det _ |>.1 (k : GL ι ℂ).isUnit).ne_zero

/-! ### `K`-type projections of Flensted-Jensen's function -/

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
      ((b : GL ι ℂ) : Matrix ι ι ℂ) := by
  let φ : maxCompact ε → Matrix ι ι ℂ :=
    fun k ↦ ((x : GL ι ℂ) : Matrix ι ι ℂ) * ((k : GL ι ℂ) : Matrix ι ι ℂ)
  have hφ : Continuous φ :=
    continuous_const.mul (Units.continuous_val.comp continuous_subtypeVal)
  let K : Set (Matrix ι ι ℂ) := φ '' Set.univ
  have hK : IsCompact K := isCompact_univ.image hφ
  have hf : ∀ y ∈ K, AnalyticAt ℂ (fun p : Matrix ι ι ℂ × Matrix ι ι ℂ ↦
      flenstedJensen ε l (p.2 * p.1)) (((b : GL ι ℂ) : Matrix ι ι ℂ), y) := by
    rintro _ ⟨k, -, rfl⟩
    let g : unitaryGroup ε := x * ⟨k.val, maxCompact_le_unitaryGroup ε k.property⟩ * b
    have hg : ((g : GL ι ℂ) : Matrix ι ι ℂ) = φ k * ((b : GL ι ℂ) : Matrix ι ι ℂ) := by
      simp [g, φ, Subgroup.coe_mul, Units.val_mul]
    have hmul : AnalyticAt ℂ (fun p : Matrix ι ι ℂ × Matrix ι ι ℂ ↦ p.2 * p.1)
        (((b : GL ι ℂ) : Matrix ι ι ℂ), φ k) :=
      analyticAt_snd.mul analyticAt_fst
    exact (analyticAt_flenstedJensen_coe (ε := ε) (l := l) g).comp_of_eq hmul hg.symm
  have hg_int : Integrable (fun k : maxCompact ε ↦
      conj (((k : GL ι ℂ) : Matrix ι ι ℂ).principalMinorProd ν)) (haarProb (maxCompact ε)) :=
    Continuous.integrable_of_hasCompactSupport
      (Complex.continuous_conj.comp (continuous_principalMinorProd_maxCompact ε ν))
      (HasCompactSupport.of_compactSpace _)
  simpa only [smul_eq_mul, φ] using
    TauCeti.analyticAt_integral_smul (V := Matrix ι ι ℂ) (E := ℂ) hK hφ
      (fun k ↦ Set.mem_image_of_mem φ (Set.mem_univ k)) hf hg_int

omit [DecidableEq ι] in
private theorem exists_order_isKDominant_dotProduct_eq_natCast (hl : l.Injective) {ν : ι → ℤ}
    (hν : IsKDominant ε (-l) ν)
    (h_cone : ν ≠ lowestKType ε l → ν - lowestKType ε l ∉ rootCone l) :
    ∃ (o : ι → ℤ) (N : ℕ), o.Injective ∧ IsKDominant ε o ν ∧
      IsKDominant (1 : ι → ℤˣ) (-o) (-paramAddRho l) ∧ (N : ℤ) = o ⬝ᵥ (ν - lowestKType ε l) ∧
      (N = 0 ↔ ν = lowestKType ε l) := by
  have h_exists : ∃ (o : ι → ℤ) (N : ℕ),
      (∀ i j, l j < l i → o i < o j) ∧ (N : ℤ) = o ⬝ᵥ (ν - lowestKType ε l) ∧
      (N = 0 ↔ ν = lowestKType ε l) := by
    by_cases h_eq : ν = lowestKType ε l
    · exact ⟨-l, 0, fun _ _ h ↦ neg_lt_neg h, by simp [h_eq], by simp [h_eq]⟩
    · obtain ⟨o, ho, h_not_le⟩ := by
        simpa only [mem_rootCone, not_forall, not_le] using h_cone h_eq
      exact ⟨o, (o ⬝ᵥ (ν - lowestKType ε l)).toNat, ho, Int.toNat_of_nonneg h_not_le.le,
        ⟨fun h0 ↦ absurd (Int.toNat_eq_zero.1 h0) (not_le.2 h_not_le), fun h ↦ absurd h h_eq⟩⟩
  obtain ⟨o, N, ho, hN, hN_zero⟩ := h_exists
  have h_order (i j : ι) (hij : o i < o j) : l j < l i := by
    by_contra! hle
    rcases hle.lt_or_eq with hlt | heq
    · exact (ho j i hlt).not_gt hij
    · exact hij.ne (congrArg o (hl heq))
  have ho_inj : o.Injective := fun i j hij ↦ hl <| le_antisymm
    (not_lt.1 fun hlt ↦ (ho i j hlt).ne hij)
    (not_lt.1 fun hlt ↦ (ho j i hlt).ne' hij)
  have hν_dom : IsKDominant ε o ν := isKDominant_iff.2 fun i j hsign hij ↦
    isKDominant_iff.1 hν i j hsign (neg_lt_neg (h_order i j hij))
  have hμ_dom : IsKDominant (1 : ι → ℤˣ) (-o) (-paramAddRho l) :=
    isKDominant_iff.2 fun i j _ hij ↦
      isKDominant_iff.1 (isKDominant_neg_paramAddRho (1 : ι → ℤˣ) l) i j rfl
        (h_order j i (neg_lt_neg_iff.1 hij))
  exact ⟨o, N, ho_inj, hν_dom, hμ_dom, hN, hN_zero⟩

private theorem principalMinorProd_mul_circle_conj {o μ : ι → ℤ} (ho : o.Injective)
    (hμ : IsKDominant (1 : ι → ℤˣ) (-o) μ) {w y : Matrix ι ι ℂ} {A : ℂ → Matrix ι ι ℂ}
    {C : GL ι ℂ} (hy : IsCircleFactorization 1 (-o) μ y A C) (s : Circle) :
    let t : maxCompact ε := diagTorusK ε fun i ↦ s ^ o i
    Matrix.principalMinorProd
        (w * (star ((t : GL ι ℂ) : Matrix ι ι ℂ) * y * ((t : GL ι ℂ) : Matrix ι ι ℂ))) μ =
      (w * A s).principalMinorProd μ * diagChar μ (C : Matrix ι ι ℂ) := by
  intro t
  have ht_val : ((t : GL ι ℂ) : Matrix ι ι ℂ) = diagonal fun i ↦ (s : ℂ) ^ o i := by
    simp [t, diagTorusK_val, Circle.coe_zpow]
  have ht_star : star ((t : GL ι ℂ) : Matrix ι ι ℂ) = diagonal fun i ↦ (s : ℂ) ^ (-o i) := by
    rw [ht_val, star_eq_conjTranspose, diagonal_conjTranspose]
    congr 1; ext i
    rw [Pi.star_apply, Complex.star_def, map_zpow₀, _root_.zpow_neg, ← Circle.coe_inv_eq_conj,
      Circle.coe_inv, _root_.inv_zpow]
  have h_factor : star ((t : GL ι ℂ) : Matrix ι ι ℂ) * y =
      A s * (star ((t : GL ι ℂ) : Matrix ι ι ℂ) * (C : Matrix ι ι ℂ)) := by
    simpa [ht_star] using hy.diagonal_mul_eq s
  have hC_diag : diagChar μ (star ((t : GL ι ℂ) : Matrix ι ι ℂ) * (C : Matrix ι ι ℂ) *
      ((t : GL ι ℂ) : Matrix ι ι ℂ)) = diagChar μ (C : Matrix ι ι ℂ) := by
    rw [ht_star, ht_val]
    simp only [diagChar_def, diagonal_mul, mul_diagonal]
    refine Finset.prod_congr rfl fun i _ ↦ ?_
    rw [mul_comm _ ((C : Matrix ι ι ℂ) i i), mul_assoc, ← zpow_add₀ (Circle.coe_ne_zero s),
      neg_add_cancel, zpow_zero, mul_one]
  have htri : (star ((t : GL ι ℂ) : Matrix ι ι ℂ) * (C : Matrix ι ι ℂ) *
      ((t : GL ι ℂ) : Matrix ι ι ℂ)).BlockTriangular (-o) := by
    have hC_tri := mem_blockTriangularGroup_iff.1 hy.mem_blockTriangularGroup
    intro a b hab
    rw [ht_star, ht_val, mul_diagonal, diagonal_mul, hC_tri hab, mul_zero, zero_mul]
  have hdiag_ne : ∀ i, (star ((t : GL ι ℂ) : Matrix ι ι ℂ) * (C : Matrix ι ι ℂ) *
      ((t : GL ι ℂ) : Matrix ι ι ℂ)) i i ≠ 0 := by
    intro i
    have hCi := apply_self_ne_zero_of_mem_blockTriangularGroup ℂ
      hy.mem_blockTriangularGroup (neg_injective.comp ho) i
    rw [ht_star, ht_val, mul_diagonal, diagonal_mul]
    exact mul_ne_zero (mul_ne_zero (zpow_ne_zero _ (Circle.coe_ne_zero s)) hCi)
      (zpow_ne_zero _ (Circle.coe_ne_zero s))
  rw [h_factor, Matrix.mul_assoc (A s), ← Matrix.mul_assoc w, ← hC_diag]
  exact hμ.principalMinorProd_mul_right (neg_injective.comp ho) (fun _ _ h ↦ absurd rfl h)
    htri hdiag_ne (w * A s)

private theorem conj_principalMinorProd_mul_diagTorusK (k : maxCompact ε) (o Λ : ι → ℤ)
    (s : Circle) :
    conj (Matrix.principalMinorProd
        (((k * diagTorusK ε (fun i ↦ s ^ o i) : maxCompact ε) : GL ι ℂ) : Matrix ι ι ℂ) Λ) =
      conj (((k : GL ι ℂ) : Matrix ι ι ℂ).principalMinorProd Λ) /
        ∏ i : ι, ((s : ℂ) ^ o i) ^ Λ i := by
  have hkt : (((k * diagTorusK ε (fun i ↦ s ^ o i) : maxCompact ε) : GL ι ℂ) : Matrix ι ι ℂ) =
      ((k : GL ι ℂ) : Matrix ι ι ℂ) * diagonal fun i ↦ (s : ℂ) ^ o i := by
    simp [diagTorusK_val, Circle.coe_zpow, Subgroup.coe_mul, Units.val_mul]
  have hmul : Matrix.principalMinorProd
      (((k * diagTorusK ε (fun i ↦ s ^ o i) : maxCompact ε) : GL ι ℂ) : Matrix ι ι ℂ) Λ =
      ((k : GL ι ℂ) : Matrix ι ι ℂ).principalMinorProd Λ *
        ∏ i : ι, ((s : ℂ) ^ o i) ^ Λ i := by
    rw [hkt, (blockTriangular_diagonal _).principalMinorProd_mul_right,
      principalMinorProd_diagonal (fun i ↦ zpow_ne_zero _ (Circle.coe_ne_zero s))]
  have hconj : conj (∏ i : ι, ((s : ℂ) ^ o i) ^ Λ i) = (∏ i : ι, ((s : ℂ) ^ o i) ^ Λ i)⁻¹ := by
    simpa only [Circle.coe_zpow] using
      Circle.starRingEnd_prod_coe Finset.univ fun i : ι ↦ (s ^ o i) ^ Λ i
  rw [hmul, map_mul, hconj, div_eq_mul_inv]

private theorem diffContOnCl_circleFactorization_quotient {o μ : ι → ℤ} {N : ℕ}
    (ho : o.Injective) (c : ℂ) {w y : Matrix ι ι ℂ} {A : ℂ → Matrix ι ι ℂ} {C : GL ι ℂ}
    (hy : IsCircleFactorization 1 (-o) μ y A C)
    (hA_acc : ∀ s : ℂ, ‖s‖ ≤ 1 → (w * A s).IsStrictlyAccretive) :
    DiffContOnCl ℂ (fun s : ℂ ↦ s ^ N * (c / (w * A s).principalMinorProd μ) /
      diagChar μ (C : Matrix ι ι ℂ)) (Metric.ball 0 1) := by
  have hq_an : AnalyticOnNhd ℂ (fun s : ℂ ↦ s ^ N * (c / (w * A s).principalMinorProd μ) /
      diagChar μ (C : Matrix ι ι ℂ)) (Metric.closedBall 0 1) := fun s hs ↦ by
    have hacc := hA_acc s (by simpa using hs)
    have hwA (a b : ι) : AnalyticAt ℂ (fun z ↦ (w * A z) a b) s := by
      simp only [Matrix.mul_apply]
      exact Finset.analyticAt_fun_sum _ fun c _ ↦ analyticAt_const.mul (hy.analyticAt c b s)
    exact ((analyticAt_id.pow N).mul (analyticAt_const.div
      (Matrix.analyticAt_principalMinorProd hwA hacc.det_ne_zero μ)
      (hacc.principalMinorProd_ne_zero μ))).div analyticAt_const (by
        simp only [diagChar_def, Finset.prod_ne_zero_iff]
        exact fun i _ ↦ zpow_ne_zero _ (apply_self_ne_zero_of_mem_blockTriangularGroup ℂ
          hy.mem_blockTriangularGroup (neg_injective.comp ho) i))
  exact hq_an.differentiableOn.diffContOnCl_ball subset_rfl

omit [DecidableEq ι] in
private theorem circle_pow_eq_prod_div_prod {o ν Λ : ι → ℤ} {N : ℕ}
    (hN : (N : ℤ) = o ⬝ᵥ (ν - Λ)) (s : Circle) :
    (s : ℂ) ^ N = (∏ i : ι, ((s : ℂ) ^ o i) ^ ν i) / (∏ i : ι, ((s : ℂ) ^ o i) ^ Λ i) := by
  classical
  have hp (v : ι → ℤ) : ∏ i : ι, ((s : ℂ) ^ o i) ^ v i = (s : ℂ) ^ (o ⬝ᵥ v) := by
    simp only [← _root_.zpow_mul, dotProduct]
    refine Finset.induction_on (Finset.univ : Finset ι) (by simp) fun a S ha ih ↦ ?_
    rw [Finset.prod_insert ha, Finset.sum_insert ha, zpow_add₀ (Circle.coe_ne_zero s), ih]
  rw [hp, hp, ← zpow_natCast, hN, dotProduct_sub, zpow_sub₀ (Circle.coe_ne_zero s)]

/-- Averaging over the circle `diag (θ ^ o)` splits the double integrand of the `K`-type
projection. -/
private theorem integral_circle_principalMinorProd_div {o ν Λ μ : ι → ℤ} {N : ℕ}
    (ho : o.Injective) (hν : IsKDominant ε o ν) (hμ : IsKDominant (1 : ι → ℤˣ) (-o) μ)
    (hN : (N : ℤ) = o ⬝ᵥ (ν - Λ)) (hN_zero : N = 0 ↔ ν = Λ) (j k : maxCompact ε) (u : ℂ)
    {w y : Matrix ι ι ℂ} {A : ℂ → Matrix ι ι ℂ} {C : GL ι ℂ}
    (hy : IsCircleFactorization 1 (-o) μ y A C)
    (hA_acc : ∀ s : ℂ, ‖s‖ ≤ 1 → (w * A s).IsStrictlyAccretive) :
    ∫ θ : UnitAddCircle,
        (let t : maxCompact ε := diagTorusK ε fun i : ι ↦ θ.toCircle ^ o i
        (((k * t * j⁻¹ : maxCompact ε) : GL ι ℂ) : Matrix ι ι ℂ).principalMinorProd ν *
          (u * conj ((((k * t : maxCompact ε) : GL ι ℂ) : Matrix ι ι ℂ).principalMinorProd Λ) /
            Matrix.principalMinorProd
              (w * (star ((t : GL ι ℂ) : Matrix ι ι ℂ) * y * ((t : GL ι ℂ) : Matrix ι ι ℂ))) μ))
        ∂AddCircle.haarAddCircle =
      u * conj (((j : GL ι ℂ) : Matrix ι ι ℂ).principalMinorProd Λ) / w.principalMinorProd μ *
        ((((k : GL ι ℂ) : Matrix ι ι ℂ).principalMinorProd Λ *
          conj (((k : GL ι ℂ) : Matrix ι ι ℂ).principalMinorProd Λ)) / y.principalMinorProd μ) *
        if ν = Λ then 1 else 0 := by
  let q (s : ℂ) : ℂ :=
    s ^ N * (u * conj (((k : GL ι ℂ) : Matrix ι ι ℂ).principalMinorProd Λ) /
      (w * A s).principalMinorProd μ) / diagChar μ (C : Matrix ι ι ℂ)
  have hhol : IsHolOfWeight ε o (fun _ : Unit ↦ ν)
      (fun g ↦ ∏ _ : Unit, (((k : GL ι ℂ) : Matrix ι ι ℂ) *
        ((g () : GL ι ℂ) : Matrix ι ι ℂ)).principalMinorProd ν) ε :=
    isHolOfWeight_principalMinorProd ho (fun _ ↦ hν) (k : GL ι ℂ).isUnit
  have hj_mem : (((j⁻¹ : maxCompact ε) : GL ι ℂ) : Matrix ι ι ℂ) ∈ blockDiagonalSubalgebra ε :=
    (mem_maxCompact_iff_mem_unitaryGroup_and_mem_blockDiagonalSubalgebra.1 j⁻¹.property).2
  have hcircle := hhol.integral_haarAddCircle_eq_mul_prod_principalMinorProd_mul ho (fun _ ↦ hν)
    (g := fun _ ↦ ⟨(j⁻¹ : maxCompact ε).val, maxCompact_le_unitaryGroup ε j⁻¹.property⟩)
    (fun _ ↦ hj_mem) (q := q)
    (diffContOnCl_circleFactorization_quotient (N := N) ho
      (u * conj (((k : GL ι ℂ) : Matrix ι ι ℂ).principalMinorProd Λ)) hy hA_acc)
  simp only [Fintype.prod_unique, Pi.one_apply, Subgroup.coe_one, Units.val_one,
    Matrix.mul_one] at hcircle
  refine (integral_congr_ae (ae_of_all _ fun θ ↦ ?_)).trans (hcircle.trans ?_)
  · set s : Circle := θ.toCircle
    have h_mat :
        (((k * diagTorusK ε (fun i ↦ s ^ o i) * j⁻¹ : maxCompact ε) : GL ι ℂ) : Matrix ι ι ℂ) =
          ((k : GL ι ℂ) : Matrix ι ι ℂ) * (((diagTorus ε (fun i ↦ s ^ o i) *
            ⟨(j⁻¹ : maxCompact ε).val, maxCompact_le_unitaryGroup ε j⁻¹.property⟩ :
              unitaryGroup ε) : GL ι ℂ) : Matrix ι ι ℂ) := by
      simp [diagTorusK_val, val_diagTorus, Subgroup.coe_mul, Units.val_mul, Matrix.mul_assoc]
    have hne (v : ι → ℤ) : (∏ i : ι, ((s : ℂ) ^ o i) ^ v i) ≠ 0 :=
      Finset.prod_ne_zero_iff.2 fun i _ ↦ zpow_ne_zero _ (zpow_ne_zero _ (Circle.coe_ne_zero s))
    dsimp only
    rw [h_mat]
    congr 1
    dsimp only [q]
    rw [conj_principalMinorProd_mul_diagTorusK,
      principalMinorProd_mul_circle_conj (ε := ε) ho hμ hy, circle_pow_eq_prod_div_prod hN]
    have hne1 := hne ν
    have hne2 := hne Λ
    field_simp
  · have hj_inv : (((j⁻¹ : maxCompact ε) : GL ι ℂ) : Matrix ι ι ℂ).principalMinorProd ν =
        conj (((j : GL ι ℂ) : Matrix ι ι ℂ).principalMinorProd ν) := by
      have hjU :=
        (mem_maxCompact_iff_mem_unitaryGroup_and_mem_blockDiagonalSubalgebra.1 j.property).1
      rw [Subgroup.coe_inv, Matrix.coe_units_inv, principalMinorProd_inv_of_mem_unitaryGroup hjU,
        Complex.star_def]
    by_cases heq : ν = Λ
    · subst heq
      simp only [q, hN_zero.2 rfl, pow_zero, one_mul, hy.apply_zero,
        ← hy.principalMinorProd_eq, hj_inv, ↓reduceIte, mul_one]
      ring
    · simp only [q, zero_pow (mt hN_zero.1 heq), zero_mul, zero_div, heq, ↓reduceIte, mul_zero]

private theorem eventually_forall_isStrictlyAccretive_circleFactorization {o μ : ι → ℤ}
    (ho : (-o).Injective) (hμ : IsKDominant (1 : ι → ℤˣ) (-o) μ) (x : unitaryGroup ε) :
    let S (y : Matrix ι ι ℂ) (k : maxCompact ε) : Matrix ι ι ℂ :=
      star ((k : GL ι ℂ) : Matrix ι ι ℂ) * y * ((k : GL ι ℂ) : Matrix ι ι ℂ)
    ∀ᶠ b : unitaryGroup ε in 𝓝 1, ∀ k : maxCompact ε,
      (∀ j : maxCompact ε,
        (S ((compactPart ε ((x : GL ι ℂ) : Matrix ι ι ℂ))⁻¹ * ((x : GL ι ℂ) : Matrix ι ι ℂ)) j *
          S ((b : GL ι ℂ) : Matrix ι ι ℂ) k).IsStrictlyAccretive) ∧
      (S ((b : GL ι ℂ) : Matrix ι ι ℂ) k).IsStrictlyAccretive ∧
      ∃ (A : ℂ → Matrix ι ι ℂ) (C : GL ι ℂ),
        IsCircleFactorization 1 (-o) μ (S ((b : GL ι ℂ) : Matrix ι ι ℂ) k) A C ∧
          ∀ s : ℂ, ‖s‖ ≤ 1 → ∀ j : maxCompact ε,
            (S ((compactPart ε ((x : GL ι ℂ) : Matrix ι ι ℂ))⁻¹ * ((x : GL ι ℂ) : Matrix ι ι ℂ)) j *
              A s).IsStrictlyAccretive := by
  intro S
  have hS_cont : Continuous fun p : Matrix ι ι ℂ × maxCompact ε ↦ S p.1 p.2 := by
    have hk : Continuous fun k : maxCompact ε ↦ ((k : GL ι ℂ) : Matrix ι ι ℂ) :=
      Units.continuous_val.comp continuous_subtypeVal
    exact ((continuous_star.comp (hk.comp continuous_snd)).mul continuous_fst).mul
      (hk.comp continuous_snd)
  have hS_one (k : maxCompact ε) : S 1 k = 1 := by
    simp only [S, Matrix.mul_one]
    exact mem_unitaryGroup_iff'.1
      (mem_maxCompact_iff_mem_unitaryGroup_and_mem_blockDiagonalSubalgebra.1 k.property).1
  have h_transfer {P : Matrix ι ι ℂ → Prop} (hP : ∀ᶠ y : Matrix ι ι ℂ in 𝓝 1, P y) :
      ∀ᶠ b : unitaryGroup ε in 𝓝 1, ∀ k : maxCompact ε, P (S ((b : GL ι ℂ) : Matrix ι ι ℂ) k) := by
    have hcont_b : Continuous fun b : unitaryGroup ε ↦ ((b : GL ι ℂ) : Matrix ι ι ℂ) :=
      Units.continuous_val.comp continuous_subtypeVal
    have hnear : ∀ᶠ y : Matrix ι ι ℂ in 𝓝 1, ∀ k : maxCompact ε, P (S y k) :=
      ((isCompact_univ (X := maxCompact ε)).eventually_forall_of_forall_eventually fun k _ ↦
        hS_cont.continuousAt (x := ((1 : Matrix ι ι ℂ), k)) |>.eventually
          (by simpa [hS_one k] using hP)).mono fun y hy k ↦ hy k (Set.mem_univ k)
    exact (hcont_b.tendsto' 1 1 rfl).eventually hnear
  have hacc_x (j : maxCompact ε) :
      Matrix.IsStrictlyAccretive (S ((compactPart ε ((x : GL ι ℂ) : Matrix ι ι ℂ))⁻¹ *
        ((x : GL ι ℂ) : Matrix ι ι ℂ)) j) := by
    simpa [S, star_eq_conjTranspose] using
      (isStrictlyAccretive_inv_compactPart_mul_coe x).conjTranspose_mul_mul_of_isUnit
        (j : GL ι ℂ).isUnit
  have h_acc_near : ∀ᶠ y : Matrix ι ι ℂ in 𝓝 1, ∀ j : maxCompact ε,
      Matrix.IsStrictlyAccretive
        (S ((compactPart ε ((x : GL ι ℂ) : Matrix ι ι ℂ))⁻¹ * ((x : GL ι ℂ) : Matrix ι ι ℂ)) j *
          y) := by
    have hcont : Continuous fun p : Matrix ι ι ℂ × maxCompact ε ↦
        S ((compactPart ε ((x : GL ι ℂ) : Matrix ι ι ℂ))⁻¹ * ((x : GL ι ℂ) : Matrix ι ι ℂ)) p.2 *
          p.1 :=
      (hS_cont.comp (continuous_const.prodMk continuous_snd)).mul continuous_fst
    exact ((isCompact_univ (X := maxCompact ε)).eventually_forall_of_forall_eventually fun j _ ↦
      hcont.continuousAt (x := ((1 : Matrix ι ι ℂ), j)) |>.eventually
        (by simpa [Matrix.mul_one] using (hacc_x j).eventually_nhds)).mono fun y hy j ↦
          hy j (Set.mem_univ j)
  filter_upwards [h_transfer h_acc_near,
    h_transfer (Matrix.PosDef.one.isStrictlyAccretive.eventually_nhds),
    h_transfer (eventually_exists_isCircleFactorization (ε' := 1) ho hμ h_acc_near)] with
      b hb_acc hb hb_fac
  intro k
  obtain ⟨A, C, hAC, hA_acc⟩ := hb_fac k (by simp)
  exact ⟨fun j ↦ hb_acc k j, hb k, A, C, hAC, fun s hs j ↦ hA_acc s (by simpa using hs) j⟩

private theorem continuous_kTypeProjectionIntegrand (x b : unitaryGroup ε) (ν : ι → ℤ)
    (h_acc : ∀ k j : maxCompact ε,
      (star ((j : GL ι ℂ) : Matrix ι ι ℂ) *
        ((compactPart ε ((x : GL ι ℂ) : Matrix ι ι ℂ))⁻¹ * ((x : GL ι ℂ) : Matrix ι ι ℂ)) *
        ((j : GL ι ℂ) : Matrix ι ι ℂ) *
        (star ((k : GL ι ℂ) : Matrix ι ι ℂ) * ((b : GL ι ℂ) : Matrix ι ι ℂ) *
          ((k : GL ι ℂ) : Matrix ι ι ℂ))).IsStrictlyAccretive) :
    Continuous fun p : maxCompact ε × maxCompact ε ↦
      (((p.2 * p.1⁻¹ : maxCompact ε) : GL ι ℂ) : Matrix ι ι ℂ).principalMinorProd ν *
        (Matrix.principalMinorProd (compactPart ε ((x : GL ι ℂ) : Matrix ι ι ℂ) *
            ((p.1 : GL ι ℂ) : Matrix ι ι ℂ)) (lowestKType ε l) *
          conj (((p.2 : GL ι ℂ) : Matrix ι ι ℂ).principalMinorProd (lowestKType ε l)) /
          (star ((p.1 : GL ι ℂ) : Matrix ι ι ℂ) *
            ((compactPart ε ((x : GL ι ℂ) : Matrix ι ι ℂ))⁻¹ * ((x : GL ι ℂ) : Matrix ι ι ℂ)) *
            ((p.1 : GL ι ℂ) : Matrix ι ι ℂ) *
            (star ((p.2 : GL ι ℂ) : Matrix ι ι ℂ) * ((b : GL ι ℂ) : Matrix ι ι ℂ) *
              ((p.2 : GL ι ℂ) : Matrix ι ι ℂ))).principalMinorProd (-paramAddRho l)) := by
  set ax : Matrix ι ι ℂ := compactPart ε ((x : GL ι ℂ) : Matrix ι ι ℂ)
  have hax_det : ax.det ≠ 0 :=
    (isStrictlyAccretive_inv_compactPart_mul_coe x).det_ne_zero_of_inv_mul
  let axGL : GL ι ℂ := GeneralLinearGroup.mkOfDetNeZero ax hax_det
  have h1 : Continuous fun p : maxCompact ε × maxCompact ε ↦
      (ax * ((p.1 : GL ι ℂ) : Matrix ι ι ℂ)).principalMinorProd (lowestKType ε l) :=
    ((Matrix.continuous_principalMinorProd (lowestKType ε l)).comp
      ((continuous_const (y := axGL)).mul (continuous_subtypeVal.comp continuous_fst))).congr
        fun p ↦ by simp [axGL]
  have h2 : Continuous fun p : maxCompact ε × maxCompact ε ↦
      (star ((p.1 : GL ι ℂ) : Matrix ι ι ℂ) * (ax⁻¹ * ((x : GL ι ℂ) : Matrix ι ι ℂ)) *
        ((p.1 : GL ι ℂ) : Matrix ι ι ℂ) *
        (star ((p.2 : GL ι ℂ) : Matrix ι ι ℂ) * ((b : GL ι ℂ) : Matrix ι ι ℂ) *
          ((p.2 : GL ι ℂ) : Matrix ι ι ℂ))).principalMinorProd (-paramAddRho l) := by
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
      simp [f, axGL, star_maxCompact_eq_inv, Matrix.coe_units_inv]
  exact ((continuous_principalMinorProd_maxCompact ε ν).comp
    (continuous_snd.mul (continuous_inv.comp continuous_fst))).mul
    ((h1.mul (Complex.continuous_conj.comp
      ((continuous_principalMinorProd_maxCompact ε _).comp continuous_snd))).div h2 fun p ↦
        (h_acc p.2 p.1).principalMinorProd_ne_zero _)

private theorem conj_principalMinorProd_mul_flenstedJensen_eq_integral (hl : l.Injective)
    (hpar : ∀ a b, Even (l a - l b)) (x b : unitaryGroup ε) (ν : ι → ℤ) (a : maxCompact ε)
    (h_acc : (star ((a : GL ι ℂ) : Matrix ι ι ℂ) *
        ((compactPart ε ((x : GL ι ℂ) : Matrix ι ι ℂ))⁻¹ * ((x : GL ι ℂ) : Matrix ι ι ℂ)) *
        ((a : GL ι ℂ) : Matrix ι ι ℂ) * ((b : GL ι ℂ) : Matrix ι ι ℂ)).IsStrictlyAccretive) :
    conj (((a : GL ι ℂ) : Matrix ι ι ℂ).principalMinorProd ν) *
        flenstedJensen ε l (((x * ⟨a.val, maxCompact_le_unitaryGroup ε a.property⟩ * b :
          unitaryGroup ε) : GL ι ℂ) : Matrix ι ι ℂ) *
        (kTypeNormSq ε (lowestKType ε l) : ℂ) =
      ∫ k : maxCompact ε,
        (((k * (a * k)⁻¹ : maxCompact ε) : GL ι ℂ) : Matrix ι ι ℂ).principalMinorProd ν *
          ((compactPart ε ((x : GL ι ℂ) : Matrix ι ι ℂ) * (((a * k : maxCompact ε) : GL ι ℂ) :
              Matrix ι ι ℂ)).principalMinorProd (lowestKType ε l) *
            conj (((k : GL ι ℂ) : Matrix ι ι ℂ).principalMinorProd (lowestKType ε l)) /
            (star (((a * k : maxCompact ε) : GL ι ℂ) : Matrix ι ι ℂ) *
              ((compactPart ε ((x : GL ι ℂ) : Matrix ι ι ℂ))⁻¹ * ((x : GL ι ℂ) : Matrix ι ι ℂ)) *
              (((a * k : maxCompact ε) : GL ι ℂ) : Matrix ι ι ℂ) *
              (star ((k : GL ι ℂ) : Matrix ι ι ℂ) * ((b : GL ι ℂ) : Matrix ι ι ℂ) *
                ((k : GL ι ℂ) : Matrix ι ι ℂ))).principalMinorProd (-paramAddRho l))
        ∂haarProb (maxCompact ε) := by
  set ax : Matrix ι ι ℂ := compactPart ε ((x : GL ι ℂ) : Matrix ι ι ℂ)
  have hc : (kTypeNormSq ε (lowestKType ε l) : ℂ) ≠ 0 :=
    Complex.ofReal_ne_zero.2 (kTypeNormSq_pos ε _).ne'
  have ha_mem : ax * ((a : GL ι ℂ) : Matrix ι ι ℂ) ∈ blockDiagonalSubalgebra ε :=
    mul_mem (compactPart_mem_blockDiagonalSubalgebra ε _)
      (mem_maxCompact_iff_mem_unitaryGroup_and_mem_blockDiagonalSubalgebra.1 a.property).2
  have ha_inv : ((a : GL ι ℂ) : Matrix ι ι ℂ)⁻¹ = star ((a : GL ι ℂ) : Matrix ι ι ℂ) := by
    rw [← Matrix.coe_units_inv, ← star_maxCompact_eq_inv]
  have h_inv_mul : (ax * ((a : GL ι ℂ) : Matrix ι ι ℂ))⁻¹ *
      (((x * ⟨a.val, maxCompact_le_unitaryGroup ε a.property⟩ * b :
        unitaryGroup ε) : GL ι ℂ) : Matrix ι ι ℂ) =
      star ((a : GL ι ℂ) : Matrix ι ι ℂ) * (ax⁻¹ * ((x : GL ι ℂ) : Matrix ι ι ℂ)) *
        ((a : GL ι ℂ) : Matrix ι ι ℂ) * ((b : GL ι ℂ) : Matrix ι ι ℂ) := by
    simp [Subgroup.coe_mul, Units.val_mul, Matrix.mul_inv_rev, ha_inv, Matrix.mul_assoc]
  rw [flenstedJensen_eq_flenstedJensenIntegral hl hpar
    (isStrictlyAccretive_inv_compactPart_mul_coe _) ha_mem (h_inv_mul ▸ h_acc),
    flenstedJensenIntegral_def, mul_assoc, div_mul_cancel₀ _ hc, ← integral_const_mul]
  refine integral_congr_ae (ae_of_all _ fun k ↦ ?_)
  have hk_inv : ((k * (a * k)⁻¹ : maxCompact ε) : GL ι ℂ) = (a⁻¹ : maxCompact ε) := by
    simp [_root_.mul_inv_rev]
  have ha_conj : (((a⁻¹ : maxCompact ε) : GL ι ℂ) : Matrix ι ι ℂ).principalMinorProd ν =
      conj (((a : GL ι ℂ) : Matrix ι ι ℂ).principalMinorProd ν) := by
    rw [Subgroup.coe_inv, Matrix.coe_units_inv,
      principalMinorProd_inv_of_mem_unitaryGroup
        (mem_maxCompact_iff_mem_unitaryGroup_and_mem_blockDiagonalSubalgebra.1 a.property).1,
      Complex.star_def]
  have hk_unit : ((k : GL ι ℂ) : Matrix ι ι ℂ) * star ((k : GL ι ℂ) : Matrix ι ι ℂ) = 1 :=
    mem_unitaryGroup_iff.1
      (mem_maxCompact_iff_mem_unitaryGroup_and_mem_blockDiagonalSubalgebra.1 k.property).1
  have hS_mul : star (((a * k : maxCompact ε) : GL ι ℂ) : Matrix ι ι ℂ) *
      (ax⁻¹ * ((x : GL ι ℂ) : Matrix ι ι ℂ)) * (((a * k : maxCompact ε) : GL ι ℂ) : Matrix ι ι ℂ) *
      (star ((k : GL ι ℂ) : Matrix ι ι ℂ) * ((b : GL ι ℂ) : Matrix ι ι ℂ) *
        ((k : GL ι ℂ) : Matrix ι ι ℂ)) =
      star ((k : GL ι ℂ) : Matrix ι ι ℂ) *
        (star ((a : GL ι ℂ) : Matrix ι ι ℂ) * (ax⁻¹ * ((x : GL ι ℂ) : Matrix ι ι ℂ)) *
          ((a : GL ι ℂ) : Matrix ι ι ℂ) * ((b : GL ι ℂ) : Matrix ι ι ℂ)) *
        ((k : GL ι ℂ) : Matrix ι ι ℂ) := by
    simp only [Subgroup.coe_mul, Units.val_mul, star_mul, Matrix.mul_assoc]
    rw [← Matrix.mul_assoc ((k : GL ι ℂ) : Matrix ι ι ℂ) (star ((k : GL ι ℂ) : Matrix ι ι ℂ)),
      hk_unit, Matrix.one_mul]
  dsimp only
  rw [hk_inv, ha_conj, h_inv_mul, hS_mul]
  simp only [Subgroup.coe_mul, Units.val_mul, Matrix.mul_assoc]

private theorem integral_mul_right_prod_maxCompact {H : maxCompact ε → maxCompact ε → ℂ}
    (hH : Continuous H.uncurry) :
    ∫ a : maxCompact ε, (∫ k : maxCompact ε, H (a * k) k ∂haarProb (maxCompact ε))
        ∂haarProb (maxCompact ε) =
      ∫ p, H.uncurry p ∂(haarProb (maxCompact ε)).prod (haarProb (maxCompact ε)) := by
  have : SecondCountableTopology (Matrix ι ι ℂ)ᵐᵒᵖ :=
    MulOpposite.opHomeomorph.symm.isInducing.secondCountableTopology
  have : SecondCountableTopology (maxCompact ε) :=
    Topology.IsInducing.secondCountableTopology
      (Units.isInducing_embedProduct.comp Topology.IsInducing.subtypeVal)
  have hH_int : Integrable H.uncurry
      ((haarProb (maxCompact ε)).prod (haarProb (maxCompact ε))) :=
    hH.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  have hcomp : Continuous fun p : maxCompact ε × maxCompact ε ↦ H (p.1 * p.2) p.2 :=
    hH.comp ((continuous_fst.mul continuous_snd).prodMk continuous_snd)
  rw [integral_prod _ hH_int, integral_integral_swap
    (hcomp.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _))]
  calc ∫ k, (∫ a, H (a * k) k ∂haarProb (maxCompact ε)) ∂haarProb (maxCompact ε)
    _ = ∫ k, (∫ a, H a k ∂haarProb (maxCompact ε)) ∂haarProb (maxCompact ε) :=
      integral_congr_ae (ae_of_all _ fun k ↦ integral_mul_right_eq_self (fun a ↦ H a k) k)
    _ = ∫ a, (∫ k, H a k ∂haarProb (maxCompact ε)) ∂haarProb (maxCompact ε) :=
      integral_integral_swap hH_int.swap

private theorem integral_prod_maxCompact_eq_of_circle_mean (o : ι → ℤ)
    {H : maxCompact ε → maxCompact ε → ℂ} {g : maxCompact ε × maxCompact ε → ℂ}
    (hH : Continuous H.uncurry)
    (hmean : ∀ j k : maxCompact ε,
      ∫ θ : UnitAddCircle, H j (k * diagTorusK ε fun i ↦ θ.toCircle ^ o i)
          ∂AddCircle.haarAddCircle = g (j, k)) :
    ∫ p, H.uncurry p ∂(haarProb (maxCompact ε)).prod (haarProb (maxCompact ε)) =
      ∫ p, g p ∂(haarProb (maxCompact ε)).prod (haarProb (maxCompact ε)) := by
  have : SecondCountableTopology (Matrix ι ι ℂ)ᵐᵒᵖ :=
    MulOpposite.opHomeomorph.symm.isInducing.secondCountableTopology
  have : SecondCountableTopology (maxCompact ε) :=
    Topology.IsInducing.secondCountableTopology
      (Units.isInducing_embedProduct.comp Topology.IsInducing.subtypeVal)
  let τ (θ : UnitAddCircle) : maxCompact ε := diagTorusK ε fun i ↦ θ.toCircle ^ o i
  have hτ_cont : Continuous τ := Continuous.subtype_mk
    ((continuous_subtypeVal.comp ((continuous_diagTorus ε).comp
      (continuous_pi fun i ↦ (continuous_zpow (o i)).comp AddCircle.continuous_toCircle))).congr
      fun θ ↦ Units.ext (by simp [diagTorusK_val, val_diagTorus])) _
  exact MeasureTheory.integral_eq_of_probability_mean (ν := AddCircle.haarAddCircle)
    (T := fun θ (p : maxCompact ε × maxCompact ε) ↦ p * (1, τ θ))
    (continuous_snd.mul (continuous_const.prodMk (hτ_cont.comp continuous_fst))).measurable
    (ae_of_all _ fun θ ↦
      (measurePreserving_mul_right ((haarProb (maxCompact ε)).prod (haarProb (maxCompact ε)))
        (1, τ θ)).map_eq)
    (hH.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _))
    (ae_of_all _ fun ⟨j, k⟩ ↦ by simpa [τ] using hmean j k)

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
  let S (y : Matrix ι ι ℂ) (k : maxCompact ε) :=
    star ((k : GL ι ℂ) : Matrix ι ι ℂ) * y * ((k : GL ι ℂ) : Matrix ι ι ℂ)
  filter_upwards [eventually_forall_isStrictlyAccretive_circleFactorization
    (neg_injective.comp ho_inj) hμ_dom x] with b hb
  choose h_acc hb_acc A C h_factor hA_acc using hb
  let ax := compactPart ε ((x : GL ι ℂ) : Matrix ι ι ℂ)
  let G (j k : maxCompact ε) (y : Matrix ι ι ℂ) :=
    (ax * ((j : GL ι ℂ) : Matrix ι ι ℂ)).principalMinorProd (lowestKType ε l) *
      conj (((k : GL ι ℂ) : Matrix ι ι ℂ).principalMinorProd (lowestKType ε l)) /
      (S (ax⁻¹ * ((x : GL ι ℂ) : Matrix ι ι ℂ)) j * y).principalMinorProd (-paramAddRho l)
  let H (j k : maxCompact ε) :=
    (((k * j⁻¹ : maxCompact ε) : GL ι ℂ) : Matrix ι ι ℂ).principalMinorProd ν *
      G j k (S ((b : GL ι ℂ) : Matrix ι ι ℂ) k)
  let F (k : maxCompact ε) :=
    ((k : GL ι ℂ) : Matrix ι ι ℂ).principalMinorProd (lowestKType ε l) *
      conj (((k : GL ι ℂ) : Matrix ι ι ℂ).principalMinorProd (lowestKType ε l)) /
      (S ((b : GL ι ℂ) : Matrix ι ι ℂ) k).principalMinorProd (-paramAddRho l)
  have hH_cont : Continuous H.uncurry := continuous_kTypeProjectionIntegrand x b ν h_acc
  let c : ℂ := kTypeNormSq ε (lowestKType ε l)
  have hc : c ≠ 0 := Complex.ofReal_ne_zero.2 (kTypeNormSq_pos ε _).ne'
  have h_x : flenstedJensen ε l ((x : GL ι ℂ) : Matrix ι ι ℂ) =
      (∫ j, G j j 1 ∂haarProb (maxCompact ε)) / c := by
    simp [flenstedJensen_def, flenstedJensenIntegral_def, G, S, c, ax]
  have h_b : flenstedJensen ε l ((b : GL ι ℂ) : Matrix ι ι ℂ) =
      (∫ k, F k ∂haarProb (maxCompact ε)) / c := by
    rw [flenstedJensen_eq_flenstedJensenIntegral hl hpar
      (isStrictlyAccretive_inv_compactPart_mul_coe b) (one_mem _) (by simpa [S] using hb_acc 1)]
    simp [flenstedJensenIntegral_def, F, S, c]
  have h_average := integral_prod_maxCompact_eq_of_circle_mean o hH_cont (g := fun p ↦
      G p.1 p.1 1 * F p.2 * if ν = lowestKType ε l then 1 else 0) fun j k ↦ by
    simpa [H, G, F, S, mul_assoc] using integral_circle_principalMinorProd_div ho_inj hν_dom hμ_dom
      hN hN_zero j k ((ax * ((j : GL ι ℂ) : Matrix ι ι ℂ)).principalMinorProd (lowestKType ε l))
      (h_factor k) (fun s hs ↦ hA_acc k s hs j)
  apply mul_right_cancel₀ hc
  rw [← integral_mul_const, integral_congr_ae (ae_of_all _ fun a ↦
      conj_principalMinorProd_mul_flenstedJensen_eq_integral hl hpar x b ν a
        (by simpa [S] using h_acc 1 a)),
    integral_mul_right_prod_maxCompact hH_cont, h_average, integral_mul_const,
    integral_prod_mul (fun j ↦ G j j 1) F, h_x, h_b]
  dsimp only [c] at hc ⊢
  field_simp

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
  obtain ⟨c, hc0, rfl, hcan_entry, -⟩ := exists_entrywise_analytic_path (ε' := 1) b (by simp)
  let e : (ι → ι → ℂ) ≃L[ℝ] Matrix ι ι ℂ := ofContinuousLinearEquiv ℝ
  have hcan (t : ℝ) : AnalyticAt ℝ (fun s : ℝ ↦ ((c s : GL ι ℂ) : Matrix ι ι ℂ)) t :=
    ((e.toContinuousLinearMap.analyticAt _).comp
      (analyticAt_pi_iff.2 fun i ↦ analyticAt_pi_iff.2 fun j ↦ hcan_entry i j t)).congr
        (.of_forall fun s ↦ congrFun (coe_ofContinuousLinearEquiv ℝ) _)
  let P (s : ℝ) : ℂ :=
    ∫ k : maxCompact ε,
      conj (((k : GL ι ℂ) : Matrix ι ι ℂ).principalMinorProd ν) *
        flenstedJensen ε l (((x : GL ι ℂ) : Matrix ι ι ℂ) * ((k : GL ι ℂ) : Matrix ι ι ℂ) *
          ((c s : GL ι ℂ) : Matrix ι ι ℂ))
      ∂haarProb (maxCompact ε)
  let Q (s : ℝ) : ℂ :=
    (kTypeNormSq ε (lowestKType ε l) : ℂ) *
      (flenstedJensen ε l ((x : GL ι ℂ) : Matrix ι ι ℂ) *
        flenstedJensen ε l ((c s : GL ι ℂ) : Matrix ι ι ℂ)) *
      if ν = lowestKType ε l then 1 else 0
  have hP (t : ℝ) : AnalyticAt ℝ P t :=
    (analyticAt_integral_conj_principalMinorProd_mul_flenstedJensen ν x (c t)).restrictScalars
      |>.comp_of_eq (hcan t) rfl
  have hQ (t : ℝ) : AnalyticAt ℝ Q t :=
    (analyticAt_const.mul (analyticAt_const.mul
      ((analyticAt_flenstedJensen_coe (ε := ε) (l := l) (c t)).restrictScalars.comp_of_eq
        (hcan t) rfl))).mul analyticAt_const
  have hc_val : Continuous fun t ↦ ((c t : GL ι ℂ) : Matrix ι ι ℂ) :=
    continuous_matrix fun i j ↦
      continuous_iff_continuousAt.2 fun t ↦ (hcan_entry i j t).continuousAt
  have hc_cont : Continuous c :=
    continuous_induced_rng.2 (Units.isInducing_embedProduct.continuous_iff.2
      (Continuous.prodMk hc_val
        (MulOpposite.continuous_op.comp (by
          have hinv : Continuous fun t ↦ ((c t : GL ι ℂ) : Matrix ι ι ℂ)⁻¹ :=
            Continuous.matrix_inv hc_val
              fun t ↦ (isUnit_iff_isUnit_det _ |>.1 (c t : GL ι ℂ).isUnit).ne_zero
          simpa [Matrix.coe_units_inv] using hinv))))
  have h_near : ∀ᶠ s : ℝ in 𝓝 0, P s = Q s := by
    filter_upwards [(hc_cont.tendsto' 0 1 hc0).eventually
      (eventually_integral_conj_principalMinorProd_mul_flenstedJensen hl hpar x hν h_cone)]
      with s hs
    simpa [P, Q, Subgroup.coe_mul, Units.val_mul] using hs
  simpa [P, Q, Subgroup.coe_mul, Units.val_mul] using
    congrFun (AnalyticOnNhd.eq_of_eventuallyEq (fun t _ ↦ hP t) (fun t _ ↦ hQ t) h_near) 1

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
