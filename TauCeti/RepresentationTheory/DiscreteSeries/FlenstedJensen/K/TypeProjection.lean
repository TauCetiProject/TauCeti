/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.Lie.GeneralLinear.Root.Cone
public import TauCeti.LinearAlgebra.Matrix.IndefiniteUnitaryGroup.KDominant
public import TauCeti.RepresentationTheory.DiscreteSeries.FlenstedJensen.Splitting
import Mathlib.MeasureTheory.Group.Prod
import Mathlib.Topology.Algebra.Group.ZPow
import TauCeti.Algebra.BigOperators.ZPow
import TauCeti.Analysis.Calculus.ContDiff.Matrix
import TauCeti.Analysis.Complex.CauchyIntegralPolydisc
import TauCeti.Analysis.Complex.Circle.BigOperators
import TauCeti.Analysis.HeisenbergModel.Fock.PrincipalMinorProd
import TauCeti.Analysis.Matrix.Normed
import TauCeti.Analysis.Matrix.PrincipalMinorProd
import TauCeti.Analysis.Matrix.UnitaryGroup.PrincipalMinor.ParametricIntegral
import TauCeti.MeasureTheory.Group.Integral
import TauCeti.MeasureTheory.Integral.Prod.Basic
import TauCeti.Order.Preorder.Finite
import TauCeti.RepresentationTheory.DiscreteSeries.CircleMean
import TauCeti.RepresentationTheory.DiscreteSeries.LowestKType.Order
import TauCeti.RepresentationTheory.DiscreteSeries.Unitary.Exp
import TauCeti.Topology.Algebra.Group.Subgroup

/-!
# Symmetries and `K`-type projections of Flensted-Jensen's function

Let `ε : ι → ℤˣ` be signs, `G = U(ε)` the unitary group of `diag(ε)` and `K = U(ε) ∩ U(ι)` its
maximal compact subgroup (`TauCeti.Fock.maxCompact ε`) with its Haar probability measure `dk`. For
a doubled parameter `l = 2λ` with lowest `K`-type `Λ = lowestKType ε l` and `μ = paramAddRho l`
(so `μ = λ + ρ` when every `l a + #ι - 1` is even), this file derives the symmetry, block-diagonal
evaluation, and `K`-type projection identities of Flensted-Jensen's function `c_λ`
(`TauCeti.DiscreteSeries.flenstedJensen`):

* the inversion symmetry `c_λ(g⁻¹) = conj c_λ(g)` (for injective same-parity `l`) and the negation
  symmetry `c_{-λ}(g) = conj c_λ(g)` (when `l` is injective and every `l a + #ι - 1` is even) for
  `g ∈ G`;
* evaluation on invertible block-diagonal matrices `c_λ(a) = m_Λ(a)` (for any `l`), in particular
  on `K`;
* the `K`-type projections (for injective same-parity `l`): for `x, b ∈ G`,
  `∫_K conj m_Λ(k) · c_λ(x k b) dk = ‖m_Λ‖²_K · c_λ(x) c_λ(b)`, and
  `∫_K conj m_ν(k) · c_λ(x k b) dk = 0` for every weight `ν` that is `K`-dominant for `-l` with
  `ν - Λ` outside the root cone `TauCeti.rootCone l`.

## Main results

* `TauCeti.DiscreteSeries.flenstedJensen_inv`: `c_λ(g⁻¹) = conj (c_λ(g))` for `g ∈ U(ε)`.
* `TauCeti.DiscreteSeries.flenstedJensen_neg`: `c_{-λ}(g) = conj (c_λ(g))` for `g ∈ U(ε)`.
* `TauCeti.DiscreteSeries.flenstedJensen_of_mem_blockDiagonalSubalgebra` and
  `TauCeti.DiscreteSeries.flenstedJensen_coe_maxCompact`: `c_λ(a) = m_Λ(a)` on invertible
  block-diagonal matrices and on `K`.
* `TauCeti.DiscreteSeries.integral_conj_principalMinorProd_lowestKType_mul_flenstedJensen`:
  projection of `c_λ(x k b)` to its lowest `K`-type `Λ`.
* `TauCeti.DiscreteSeries.integral_conj_principalMinorProd_mul_flenstedJensen_eq_zero`:
  vanishing of the `K`-type projection outside `Λ + rootCone l`.

## References

* M. Flensted-Jensen, *Discrete series for semisimple symmetric spaces*, Ann. of Math. 111 (1980),
  253–311.
* B. Sun, *Matrix coefficients of cohomologically induced representations*, Compositio Math. 143
  (2007), Theorem 1.1.
* A. Knapp, *Representation Theory of Semisimple Groups* (1986), ch. IX.
* The shorter formal proof of the Riemann hypothesis for Dirichlet `L`-functions,
  <https://github.com/lsernau/grh-lean/tree/72fead102f663d5c7a407964a13dc0cf9d977207/grh>
  (Apache 2.0, Copyright 2026 Anthropic, PBC): adapted from
  `src/Lib/DiscreteSeries/FlenstedJensen/PsiKTypes.lean` (`New.dsCoeff_inv`, `New.dsCoeff_neg`,
  `New.dsCoeff_of_mem_blockDiagAlg`, `New.dsCoeff_of_mem_maxCompactU`,
  `New.integral_conj_weightMinors_lowestKType_mul_dsCoeff`, and
  `New.integral_conj_weightMinors_mul_dsCoeff_eq_zero`), weakening the gap hypothesis to
  injectivity and parity of `l` (and dropping them for block-diagonal evaluation).
-/

public section

open MeasureTheory Matrix TauCeti.Fock
open scoped ComplexConjugate ComplexOrder Matrix.Norms.Operator Topology

namespace TauCeti.DiscreteSeries

variable {ι : Type*} [Fintype ι] [DecidableEq ι] {ε : ι → ℤˣ} {l : ι → ℤ}

/-! ### Symmetries and evaluation on block-diagonal matrices -/

/-- Conjugating `z ∈ U(ε)` by `u ∈ K_ε` inside `U(ε)` has underlying matrix `star u * z * u`. -/
private theorem coe_inv_mul_mul_maxCompact (u : maxCompact ε) (z : unitaryGroup ε) :
    let uU : unitaryGroup ε := ⟨u.val, maxCompact_le_unitaryGroup ε u.property⟩
    (((uU⁻¹ * z * uU : unitaryGroup ε) : GL ι ℂ) : Matrix ι ι ℂ) =
      star ((u : GL ι ℂ) : Matrix ι ι ℂ) * ((z : GL ι ℂ) : Matrix ι ι ℂ) *
        ((u : GL ι ℂ) : Matrix ι ι ℂ) := by
  simp [star_coe_maxCompact_eq_inv u, Matrix.mul_assoc]

/-- **Inversion symmetry**: for an injective same-parity parameter `l = 2λ` and `g ∈ U(ε)`,
`c_λ(g⁻¹) = conj (c_λ(g))`. -/
theorem flenstedJensen_inv (hl : l.Injective) (hpar : ∀ i j, Even (l i - l j))
    (g : unitaryGroup ε) :
    flenstedJensen ε l (((g⁻¹ : unitaryGroup ε) : GL ι ℂ) : Matrix ι ι ℂ) =
      conj (flenstedJensen ε l ((g : GL ι ℂ) : Matrix ι ι ℂ)) := by
  obtain ⟨k, z, hz, hgkz⟩ := exists_maxCompact_mul_posDef g
  let F (u : maxCompact ε) : ℂ :=
    (((k : GL ι ℂ) : Matrix ι ι ℂ) * ((u : GL ι ℂ) : Matrix ι ι ℂ)).principalMinorProd
        (lowestKType ε l) *
      conj (((u : GL ι ℂ) : Matrix ι ι ℂ).principalMinorProd (lowestKType ε l)) /
      (star ((u : GL ι ℂ) : Matrix ι ι ℂ) * ((z : GL ι ℂ) : Matrix ι ι ℂ) *
        ((u : GL ι ℂ) : Matrix ι ι ℂ)).principalMinorProd (-paramAddRho l)
  have hself : flenstedJensen ε l ((g : GL ι ℂ) : Matrix ι ι ℂ) =
      (∫ u, F u ∂haarProb (maxCompact ε)) / kTypeNormSq ε (lowestKType ε l) := by
    simpa [F, hgkz] using flenstedJensen_mul_mul_inv hl hpar k 1 hz.isStrictlyAccretive
  have hz_inv : (((z⁻¹ : unitaryGroup ε) : GL ι ℂ) : Matrix ι ι ℂ).PosDef := by
    simpa [Subgroup.coe_inv, Units.val_inv_eq_inv_val] using hz.inv
  have hginv : (((g⁻¹ : unitaryGroup ε) : GL ι ℂ) : Matrix ι ι ℂ) =
      (((1 : maxCompact ε) : GL ι ℂ) : Matrix ι ι ℂ) *
        (((z⁻¹ : unitaryGroup ε) : GL ι ℂ) : Matrix ι ι ℂ) *
        (((k⁻¹ : maxCompact ε) : GL ι ℂ) : Matrix ι ι ℂ) := by
    have h : (g : GL ι ℂ)⁻¹ = (z : GL ι ℂ)⁻¹ * (k : GL ι ℂ)⁻¹ := by
      rw [hgkz, _root_.mul_inv_rev]
    simpa [Subgroup.coe_inv, Units.val_mul] using congrArg Units.val h
  have hdenom (u : maxCompact ε) :
      (star ((u : GL ι ℂ) : Matrix ι ι ℂ) * (((z⁻¹ : unitaryGroup ε) : GL ι ℂ) : Matrix ι ι ℂ) *
        ((u : GL ι ℂ) : Matrix ι ι ℂ)).principalMinorProd (-paramAddRho l) =
      conj ((star ((u : GL ι ℂ) : Matrix ι ι ℂ) * ((z : GL ι ℂ) : Matrix ι ι ℂ) *
        ((u : GL ι ℂ) : Matrix ι ι ℂ)).principalMinorProd (-paramAddRho l)) := by
    let uU : unitaryGroup ε := ⟨u.val, maxCompact_le_unitaryGroup ε u.property⟩
    have hprod : star ((u : GL ι ℂ) : Matrix ι ι ℂ) *
        (((z⁻¹ : unitaryGroup ε) : GL ι ℂ) : Matrix ι ι ℂ) * ((u : GL ι ℂ) : Matrix ι ι ℂ) =
        ((((uU⁻¹ * z * uU : unitaryGroup ε) : GL ι ℂ) : Matrix ι ι ℂ)⁻¹) := by
      simp [uU, star_coe_maxCompact_eq_inv u, Matrix.mul_inv_rev, Matrix.mul_assoc]
    rw [hprod, principalMinorProd_inv_coe, coe_inv_mul_mul_maxCompact u z]
  have hinv : flenstedJensen ε l (((g⁻¹ : unitaryGroup ε) : GL ι ℂ) : Matrix ι ι ℂ) =
      (∫ u, conj (F u) ∂haarProb (maxCompact ε)) / kTypeNormSq ε (lowestKType ε l) := by
    rw [hginv, flenstedJensen_mul_mul_inv hl hpar 1 k hz_inv.isStrictlyAccretive]
    congr 1
    refine integral_congr_ae (ae_of_all _ fun u ↦ ?_)
    simp only [F, map_div₀, map_mul, Complex.conj_conj, hdenom, Subgroup.coe_one, Units.val_one,
      Matrix.one_mul, mul_comm]
  rw [hinv, hself, integral_conj, map_div₀, Complex.conj_ofReal]

/-- Helper: negating the weight of the polar integrand conjugates it pointwise. -/
private theorem polar_integrand_neg_eq_conj (k u : maxCompact ε) (z : unitaryGroup ε) :
    (((k : GL ι ℂ) : Matrix ι ι ℂ) * ((u : GL ι ℂ) : Matrix ι ι ℂ)).principalMinorProd
        (-lowestKType ε l) *
      conj (((u : GL ι ℂ) : Matrix ι ι ℂ).principalMinorProd (-lowestKType ε l)) /
      (star ((u : GL ι ℂ) : Matrix ι ι ℂ) * ((z : GL ι ℂ) : Matrix ι ι ℂ) *
        ((u : GL ι ℂ) : Matrix ι ι ℂ)).principalMinorProd (- -paramAddRho l) =
    conj ((((k : GL ι ℂ) : Matrix ι ι ℂ) * ((u : GL ι ℂ) : Matrix ι ι ℂ)).principalMinorProd
        (lowestKType ε l) *
      conj (((u : GL ι ℂ) : Matrix ι ι ℂ).principalMinorProd (lowestKType ε l)) /
      (star ((u : GL ι ℂ) : Matrix ι ι ℂ) * ((z : GL ι ℂ) : Matrix ι ι ℂ) *
        ((u : GL ι ℂ) : Matrix ι ι ℂ)).principalMinorProd (-paramAddRho l)) := by
  have hku : (((k : GL ι ℂ) : Matrix ι ι ℂ) * ((u : GL ι ℂ) : Matrix ι ι ℂ)).principalMinorProd
      (-lowestKType ε l) = conj ((((k : GL ι ℂ) : Matrix ι ι ℂ) *
        ((u : GL ι ℂ) : Matrix ι ι ℂ)).principalMinorProd (lowestKType ε l)) := by
    simpa only [Subgroup.coe_mul, Units.val_mul] using
      principalMinorProd_neg_coe_maxCompact (k * u) (lowestKType ε l)
  have huzu : (star ((u : GL ι ℂ) : Matrix ι ι ℂ) * ((z : GL ι ℂ) : Matrix ι ι ℂ) *
      ((u : GL ι ℂ) : Matrix ι ι ℂ)).principalMinorProd (- -paramAddRho l) =
      conj ((star ((u : GL ι ℂ) : Matrix ι ι ℂ) * ((z : GL ι ℂ) : Matrix ι ι ℂ) *
        ((u : GL ι ℂ) : Matrix ι ι ℂ)).principalMinorProd (-paramAddRho l)) := by
    rw [← coe_inv_mul_mul_maxCompact u z, principalMinorProd_neg_coe]
  have hu' : ((u : GL ι ℂ) : Matrix ι ι ℂ).principalMinorProd (-lowestKType ε l) =
      conj (((u : GL ι ℂ) : Matrix ι ι ℂ).principalMinorProd (lowestKType ε l)) :=
    principalMinorProd_neg_coe_maxCompact u (lowestKType ε l)
  simp only [hku, hu', huzu, map_div₀, map_mul, Complex.conj_conj]

/-- **Negation symmetry**: for an injective parameter `l = 2λ` with `l a + #ι - 1` even and
`g ∈ U(ε)`, `c_{-λ}(g) = conj (c_λ(g))`. -/
theorem flenstedJensen_neg (hl : l.Injective) (hpar : ∀ a, Even (l a + Fintype.card ι - 1))
    (g : unitaryGroup ε) :
    flenstedJensen ε (-l) ((g : GL ι ℂ) : Matrix ι ι ℂ) =
      conj (flenstedJensen ε l ((g : GL ι ℂ) : Matrix ι ι ℂ)) := by
  have hpar_diff : ∀ i j, Even (l i - l j) := fun i j ↦ by
    obtain ⟨m, hm⟩ := hpar i; obtain ⟨k, hk⟩ := hpar j
    exact ⟨m - k, by omega⟩
  have hpar_neg_diff : ∀ i j, Even ((-l) i - (-l) j) := fun i j ↦ by
    have h := hpar_diff j i
    rwa [show (-l) i - (-l) j = l j - l i by simp [Pi.neg_apply]; ring]
  have hμ : paramAddRho (-l) = -paramAddRho l := funext fun a ↦ paramAddRho_neg hl a (hpar a)
  have hΛ : lowestKType ε (-l) = -lowestKType ε l := funext fun a ↦ lowestKType_neg ε hl a (hpar a)
  obtain ⟨k, z, hz, hgkz⟩ := exists_maxCompact_mul_posDef g
  have hpos := flenstedJensen_mul_mul_inv hl hpar_diff k 1 hz.isStrictlyAccretive
  have hneg := flenstedJensen_mul_mul_inv (show Function.Injective (-l) from neg_injective.comp hl)
    hpar_neg_diff k 1 hz.isStrictlyAccretive
  simp only [inv_one, Subgroup.coe_one, Units.val_one, Matrix.mul_one, Matrix.one_mul] at hpos hneg
  rw [hgkz, Units.val_mul, hneg, hpos, hΛ, hμ, kTypeNormSq_neg, map_div₀, Complex.conj_ofReal,
    ← integral_conj]
  congr 1
  exact integral_congr_ae (ae_of_all _ fun u ↦ polar_integrand_neg_eq_conj k u z)

/-- On an invertible block-diagonal matrix `a`, `c_λ(a) = m_Λ(a)`. -/
theorem flenstedJensen_of_mem_blockDiagonalSubalgebra {a : Matrix ι ι ℂ}
    (ha : a ∈ blockDiagonalSubalgebra ε) (ha_det : a.det ≠ 0) :
    flenstedJensen ε l a = a.principalMinorProd (lowestKType ε l) := by
  obtain ⟨r, hr_inj, hr_lt⟩ := exists_injective_nat_lt_of_apply_lt (-lowestKType ε l)
  let o : ι → ℤ := fun i ↦ (r i : ℤ)
  have ho : o.Injective := Nat.cast_injective.comp hr_inj
  have hw : IsKDominant ε o (lowestKType ε l) := isKDominant_iff.2 fun i j _ hij ↦ by
    by_contra! hlt
    have h1 : r j < r i := hr_lt j i (show (-lowestKType ε l) j < (-lowestKType ε l) i by
      simpa using neg_lt_neg hlt)
    have h2 : r i < r j := Nat.cast_lt.1 hij
    exact h1.not_gt h2
  have hhol : IsHolOfWeight ε o (fun _ : Unit ↦ lowestKType ε l)
      (fun h ↦ ∏ _ : Unit, (a * ((h () : GL ι ℂ) : Matrix ι ι ℂ)).principalMinorProd
        (lowestKType ε l)) ε :=
    isHolOfWeight_principalMinorProd ho (fun _ ↦ hw) ((isUnit_iff_isUnit_det a).2 ha_det.isUnit)
  have hint := hhol.integral_mul_conj_principalMinorProd ho hw
  simp only [Fintype.prod_unique, Pi.one_apply, Subgroup.coe_one, Units.val_one,
    Matrix.mul_one] at hint
  have hku (k : maxCompact ε) :
      star ((k : GL ι ℂ) : Matrix ι ι ℂ) * 1 * ((k : GL ι ℂ) : Matrix ι ι ℂ) = 1 := by
    rw [Matrix.mul_one]
    exact mem_unitaryGroup_iff'.1 (coe_maxCompact_mem_unitaryGroup k)
  rw [flenstedJensen_def, Matrix.compactPart_eq_self_iff_mem_blockDiagonalSubalgebra.2 ha,
    nonsing_inv_mul a ha_det.isUnit, flenstedJensenIntegral_def]
  simp only [hku, principalMinorProd_one, div_one]
  rw [hint]
  exact mul_div_cancel_left₀ _ (by exact_mod_cast (kTypeNormSq_pos ε _).ne')

/-- On the maximal compact subgroup `K`, `c_λ(k) = m_Λ(k)`. -/
@[simp]
theorem flenstedJensen_coe_maxCompact (k : maxCompact ε) :
    flenstedJensen ε l ((k : GL ι ℂ) : Matrix ι ι ℂ) =
      ((k : GL ι ℂ) : Matrix ι ι ℂ).principalMinorProd (lowestKType ε l) :=
  flenstedJensen_of_mem_blockDiagonalSubalgebra
    ((mem_maxCompact_iff_mem_blockDiagonalSubalgebra ε
      (maxCompact_le_unitaryGroup ε k.property)).1 k.property)
    (GeneralLinearGroup.det_ne_zero (k : GL ι ℂ))

/-! ### `K`-type projections of `c_λ` -/

/-- The integral `∫_K conj (m_ν k) · c_λ(x k z) dk` is complex analytic in `z` at every
`b ∈ U(ε)`. -/
private theorem analyticAt_integral_conj_principalMinorProd_mul_flenstedJensen
    (ν : ι → ℤ) (x b : unitaryGroup ε) :
    AnalyticAt ℂ
      (fun z : Matrix ι ι ℂ ↦ ∫ k : maxCompact ε,
        conj (((k : GL ι ℂ) : Matrix ι ι ℂ).principalMinorProd ν) *
          flenstedJensen ε l (((x : GL ι ℂ) : Matrix ι ι ℂ) *
            ((k : GL ι ℂ) : Matrix ι ι ℂ) * z) ∂haarProb (maxCompact ε))
      ((b : GL ι ℂ) : Matrix ι ι ℂ) := by
  let g (k : maxCompact ε) : ℂ := conj (((k : GL ι ℂ) : Matrix ι ι ℂ).principalMinorProd ν)
  let φ (k : maxCompact ε) : Matrix ι ι ℂ :=
    ((x : GL ι ℂ) : Matrix ι ι ℂ) * ((k : GL ι ℂ) : Matrix ι ι ℂ)
  have hφ_cont : Continuous φ :=
    continuous_const.mul (Units.continuous_val.comp continuous_subtypeVal)
  have hK : IsCompact (Set.range φ) := isCompact_range hφ_cont
  have hg_int : Integrable g (haarProb (maxCompact ε)) :=
    (Complex.continuous_conj.comp
      (continuous_principalMinorProd_maxCompact ε ν)).integrable_of_hasCompactSupport
      (HasCompactSupport.of_compactSpace _)
  refine analyticAt_integral_smul (E := ℂ) (V := Matrix ι ι ℂ)
    (f := fun p : Matrix ι ι ℂ × Matrix ι ι ℂ ↦ flenstedJensen ε l (p.2 * p.1))
    hK hφ_cont (fun k ↦ Set.mem_range_self k) ?_ hg_int
  rintro _ ⟨k, rfl⟩
  let xkb : unitaryGroup ε := x * ⟨k.val, maxCompact_le_unitaryGroup ε k.property⟩ * b
  have h_an : AnalyticAt ℂ (flenstedJensen ε l) (φ k * ((b : GL ι ℂ) : Matrix ι ι ℂ)) := by
    simpa [xkb, φ, Matrix.mul_assoc] using analyticAt_flenstedJensen_coe (ε := ε) (l := l) xkb
  exact h_an.comp (f := fun p : Matrix ι ι ℂ × Matrix ι ι ℂ ↦ p.2 * p.1)
    (analyticAt_snd.mul analyticAt_fst)

/-- Helper: rewriting the circle-mean denominator using a circle factorization. -/
private theorem principalMinorProd_mul_circle_conj {o μ : ι → ℤ} (ho : o.Injective)
    (hμ : IsKDominant (1 : ι → ℤˣ) (-o) μ) {w y : Matrix ι ι ℂ} {A : ℂ → Matrix ι ι ℂ} {C : GL ι ℂ}
    (hy : IsCircleFactorization (1 : ι → ℤˣ) (-o) μ y A C) (s : Circle) :
    let t : maxCompact ε := diagTorusK ε fun i ↦ s ^ o i
    (w * (star ((t : GL ι ℂ) : Matrix ι ι ℂ) * y *
      ((t : GL ι ℂ) : Matrix ι ι ℂ))).principalMinorProd μ =
    (w * A s).principalMinorProd μ * diagChar μ (C : Matrix ι ι ℂ) := by
  intro t
  have ht_val : ((t : GL ι ℂ) : Matrix ι ι ℂ) = diagonal fun i ↦ (s : ℂ) ^ o i := by
    simp [t, diagTorusK_val, Circle.coe_zpow]
  have ht_star : star ((t : GL ι ℂ) : Matrix ι ι ℂ) = diagonal fun i ↦ (s : ℂ) ^ (-o i) := by
    rw [ht_val, star_eq_conjTranspose, diagonal_conjTranspose]
    congr 1; ext i
    rw [Pi.star_apply, Complex.star_def, map_zpow₀, ← Circle.coe_inv_eq_conj, Circle.coe_inv,
      _root_.inv_zpow', _root_.zpow_neg]
  have hfactor : (diagonal fun i ↦ (s : ℂ) ^ (-o i)) * y =
      A s * ((diagonal fun i ↦ (s : ℂ) ^ (-o i)) * (C : Matrix ι ι ℂ)) := by
    simpa [Circle.coe_zpow] using hy.diagonal_mul_eq s
  have hentry (i : ι) :
      ((diagonal fun a ↦ (s : ℂ) ^ (-o a)) * (C : Matrix ι ι ℂ) *
        (diagonal fun a ↦ (s : ℂ) ^ o a)) i i = (C : Matrix ι ι ℂ) i i := by
    simp only [Matrix.mul_diagonal, Matrix.diagonal_mul]
    rw [_root_.zpow_neg, mul_right_comm, inv_mul_cancel₀ (zpow_ne_zero _ s.coe_ne_zero), one_mul]
  have hdiag : diagChar μ ((diagonal fun i ↦ (s : ℂ) ^ (-o i)) * (C : Matrix ι ι ℂ) *
      (diagonal fun i ↦ (s : ℂ) ^ o i)) = diagChar μ (C : Matrix ι ι ℂ) := by
    simp only [diagChar_def, hentry]
  have hCtri : ((diagonal fun i ↦ (s : ℂ) ^ (-o i)) * (C : Matrix ι ι ℂ) *
      (diagonal fun i ↦ (s : ℂ) ^ o i)).BlockTriangular (-o) := fun i j hij ↦ by
    have hC := mem_blockTriangularGroup_iff.1 hy.mem_blockTriangularGroup
    simp only [Matrix.mul_diagonal, Matrix.diagonal_mul, hC hij, mul_zero, zero_mul]
  have hCdiag (i : ι) : ((diagonal fun a ↦ (s : ℂ) ^ (-o a)) * (C : Matrix ι ι ℂ) *
      (diagonal fun a ↦ (s : ℂ) ^ o a)) i i ≠ 0 := by
    rw [hentry]
    exact apply_self_ne_zero_of_mem_blockTriangularGroup ℂ
      hy.mem_blockTriangularGroup (neg_injective.comp ho) i
  rw [ht_star, ht_val, hfactor, Matrix.mul_assoc (A s), ← Matrix.mul_assoc w, ← hdiag]
  exact hμ.principalMinorProd_mul_right (neg_injective.comp ho)
    (fun _ _ h ↦ absurd rfl h) hCtri hCdiag (w * A s)

/-- Helper: matching the integrand of `integral_circle_principalMinorProd_div` with the circle
mean of a holomorphic function of weight `ν`. -/
private theorem circle_principalMinorProd_div_integrand {o ν Λ μ : ι → ℤ} {N : ℕ}
    (ho : o.Injective) (hμ : IsKDominant (1 : ι → ℤˣ) (-o) μ)
    (hN : (N : ℤ) = o ⬝ᵥ (ν - Λ)) (j k : maxCompact ε) (u : ℂ) {w y : Matrix ι ι ℂ}
    {A : ℂ → Matrix ι ι ℂ} {C : GL ι ℂ}
    (hy : IsCircleFactorization (1 : ι → ℤˣ) (-o) μ y A C) (θ : UnitAddCircle) :
    let s : Circle := θ.toCircle
    let t : maxCompact ε := diagTorusK ε fun i ↦ s ^ o i
    let q (z : ℂ) : ℂ :=
      z ^ N * (u * conj (((k : GL ι ℂ) : Matrix ι ι ℂ).principalMinorProd Λ) /
        (w * A z).principalMinorProd μ) / diagChar μ (C : Matrix ι ι ℂ)
    (((k * t * j⁻¹ : maxCompact ε) : GL ι ℂ) : Matrix ι ι ℂ).principalMinorProd ν *
        (u * conj ((((k * t : maxCompact ε) : GL ι ℂ) : Matrix ι ι ℂ).principalMinorProd Λ) /
          (w * (star ((t : GL ι ℂ) : Matrix ι ι ℂ) * y *
            ((t : GL ι ℂ) : Matrix ι ι ℂ))).principalMinorProd μ) =
      (((k : GL ι ℂ) : Matrix ι ι ℂ) *
        (((diagTorus ε (fun i ↦ s ^ o i) *
          ⟨j⁻¹.val, maxCompact_le_unitaryGroup ε j⁻¹.property⟩ : unitaryGroup ε) : GL ι ℂ) :
          Matrix ι ι ℂ)).principalMinorProd ν *
        ((∏ i, ((s : ℂ) ^ o i) ^ ν i)⁻¹ * q s) := by
  intro s t q
  have ht_val : ((t : GL ι ℂ) : Matrix ι ι ℂ) = diagonal fun i ↦ (s : ℂ) ^ o i := by
    simp [t, diagTorusK_val, Circle.coe_zpow]
  have hnum : conj ((((k * t : maxCompact ε) : GL ι ℂ) : Matrix ι ι ℂ).principalMinorProd Λ) =
      conj (((k : GL ι ℂ) : Matrix ι ι ℂ).principalMinorProd Λ) /
        ∏ i, ((s : ℂ) ^ o i) ^ Λ i := by
    have hkt : (((k * t : maxCompact ε) : GL ι ℂ) : Matrix ι ι ℂ) =
        ((k : GL ι ℂ) : Matrix ι ι ℂ) * diagonal fun i ↦ (s : ℂ) ^ o i := by
      simp [ht_val]
    rw [hkt, (Matrix.blockTriangular_diagonal _).principalMinorProd_mul_right,
      Matrix.principalMinorProd_diagonal (fun i ↦ zpow_ne_zero _ s.coe_ne_zero), map_mul,
      div_eq_mul_inv]
    congr 1
    simpa only [Circle.coe_zpow] using
      Circle.starRingEnd_prod_coe Finset.univ fun i : ι ↦ (s ^ o i) ^ Λ i
  have hpow : (s : ℂ) ^ N = (∏ i, ((s : ℂ) ^ o i) ^ ν i) / ∏ i, ((s : ℂ) ^ o i) ^ Λ i := by
    have hdot (w' : ι → ℤ) : ∏ i, ((s : ℂ) ^ o i) ^ w' i = (s : ℂ) ^ (o ⬝ᵥ w') := by
      simp only [dotProduct, ← _root_.zpow_mul]
      exact Finset.prod_zpow_eq_zpow_sum_of_isUnit Finset.univ s.coe_ne_zero.isUnit _
    rw [hdot ν, hdot Λ, ← zpow_sub₀ s.coe_ne_zero, ← dotProduct_sub, ← hN, zpow_natCast]
  have hktj : (((k * t * j⁻¹ : maxCompact ε) : GL ι ℂ) : Matrix ι ι ℂ) =
      ((k : GL ι ℂ) : Matrix ι ι ℂ) *
        (((diagTorus ε (fun i ↦ s ^ o i) *
          ⟨j⁻¹.val, maxCompact_le_unitaryGroup ε j⁻¹.property⟩ : unitaryGroup ε) : GL ι ℂ) :
          Matrix ι ι ℂ) := by
    simp [t, diagTorusK_val, val_diagTorus, Matrix.mul_assoc]
  have hdenom : (w * (star ((t : GL ι ℂ) : Matrix ι ι ℂ) * y *
      ((t : GL ι ℂ) : Matrix ι ι ℂ))).principalMinorProd μ =
      (w * A s).principalMinorProd μ * diagChar μ (C : Matrix ι ι ℂ) :=
    principalMinorProd_mul_circle_conj (ε := ε) ho hμ hy s
  rw [hktj]
  congr 1
  simp only [q, hnum, hdenom, hpow]
  have h1 : (∏ i, ((s : ℂ) ^ o i) ^ ν i) ≠ 0 :=
    Finset.prod_ne_zero_iff.2 fun i _ ↦ zpow_ne_zero _ (zpow_ne_zero _ s.coe_ne_zero)
  have h2 : (∏ i, ((s : ℂ) ^ o i) ^ Λ i) ≠ 0 :=
    Finset.prod_ne_zero_iff.2 fun i _ ↦ zpow_ne_zero _ (zpow_ne_zero _ s.coe_ne_zero)
  field_simp

/-- Circle-mean step for the `K`-type projection: averaging the integrand along the diagonal circle
`t_θ = diag (θ ^ o)` splits it into the product of the `j`-factor and the `k`-factor when `ν = Λ`
and kills it otherwise. -/
private theorem integral_circle_principalMinorProd_div {o ν Λ μ : ι → ℤ} {N : ℕ}
    (ho : o.Injective) (hν : IsKDominant ε o ν) (hμ : IsKDominant (1 : ι → ℤˣ) (-o) μ)
    (hN : (N : ℤ) = o ⬝ᵥ (ν - Λ)) (hN0 : N = 0 ↔ ν = Λ)
    (j k : maxCompact ε) (u : ℂ) {w y : Matrix ι ι ℂ} {A : ℂ → Matrix ι ι ℂ} {C : GL ι ℂ}
    (hy : IsCircleFactorization (1 : ι → ℤˣ) (-o) μ y A C)
    (hA_acc : ∀ s : ℂ, ‖s‖ ≤ 1 → (w * A s).IsStrictlyAccretive) :
    ∫ θ : UnitAddCircle,
        (let t : maxCompact ε := diagTorusK ε fun i ↦ θ.toCircle ^ o i
        (((k * t * j⁻¹ : maxCompact ε) : GL ι ℂ) : Matrix ι ι ℂ).principalMinorProd ν *
          (u * conj ((((k * t : maxCompact ε) : GL ι ℂ) : Matrix ι ι ℂ).principalMinorProd Λ) /
            (w * (star ((t : GL ι ℂ) : Matrix ι ι ℂ) * y *
              ((t : GL ι ℂ) : Matrix ι ι ℂ))).principalMinorProd μ)) ∂AddCircle.haarAddCircle =
      u * conj (((j : GL ι ℂ) : Matrix ι ι ℂ).principalMinorProd Λ) / w.principalMinorProd μ *
        ((((k : GL ι ℂ) : Matrix ι ι ℂ).principalMinorProd Λ *
          conj (((k : GL ι ℂ) : Matrix ι ι ℂ).principalMinorProd Λ)) / y.principalMinorProd μ) *
          if ν = Λ then 1 else 0 := by
  let q (s : ℂ) : ℂ :=
    s ^ N * (u * conj (((k : GL ι ℂ) : Matrix ι ι ℂ).principalMinorProd Λ) /
      (w * A s).principalMinorProd μ) / diagChar μ (C : Matrix ι ι ℂ)
  have hq_an : AnalyticOnNhd ℂ q (Metric.closedBall 0 1) := fun s hs ↦ by
    have hacc := hA_acc s (by simpa using hs)
    have hA_s : ∀ i j, AnalyticAt ℂ (fun z ↦ (w * A z) i j) s :=
      AnalyticAt.matrix_mul_apply (fun _ _ ↦ analyticAt_const) fun i j ↦ hy.analyticAt i j s
    have hinv : AnalyticAt ℂ (fun z ↦ ((w * A z).principalMinorProd μ)⁻¹) s :=
      Matrix.analyticAt_inv_principalMinorProd hA_s hacc μ
    have hq' : AnalyticAt ℂ
        (fun z : ℂ ↦ z ^ N * (u * conj (((k : GL ι ℂ) : Matrix ι ι ℂ).principalMinorProd Λ) *
          ((w * A z).principalMinorProd μ)⁻¹) / diagChar μ (C : Matrix ι ι ℂ)) s :=
      ((analyticAt_id.pow N).mul (analyticAt_const.mul hinv)).div_const
    exact hq'.congr (.of_forall fun z ↦ by simp only [q, div_eq_mul_inv])
  have hq : DiffContOnCl ℂ q (Metric.ball 0 1) := by
    refine ⟨hq_an.differentiableOn.mono Metric.ball_subset_closedBall, ?_⟩
    rw [closure_ball _ one_ne_zero]
    exact hq_an.continuousOn
  have hhol := isHolOfWeight_principalMinorProd (ε := ε) (ε' := ε) (Φ := Unit) ho (fun _ ↦ hν)
    ((isUnit_iff_isUnit_det _).2 (GeneralLinearGroup.det_ne_zero (k : GL ι ℂ)).isUnit)
  have hj_mem : (((j⁻¹ : maxCompact ε) : GL ι ℂ) : Matrix ι ι ℂ) ∈ blockDiagonalSubalgebra ε :=
    (mem_maxCompact_iff_mem_blockDiagonalSubalgebra ε
      (maxCompact_le_unitaryGroup ε j⁻¹.property)).1 j⁻¹.property
  have hcircle := hhol.integral_haarAddCircle_eq_mul_prod_principalMinorProd_mul ho (fun _ ↦ hν)
    (g := fun _ ↦ ⟨j⁻¹.val, maxCompact_le_unitaryGroup ε j⁻¹.property⟩) (fun _ ↦ hj_mem) hq
  simp only [Fintype.prod_unique, Pi.one_apply, Subgroup.coe_one, Units.val_one,
    Matrix.mul_one] at hcircle
  refine (integral_congr_ae (ae_of_all _ fun θ ↦
    circle_principalMinorProd_div_integrand ho hμ hN j k u hy θ)).trans (hcircle.trans ?_)
  by_cases heq : ν = Λ
  · subst heq
    have hN0' : N = 0 := hN0.2 rfl
    simp only [q, hN0', pow_zero, one_mul, hy.apply_zero, ← hy.principalMinorProd_eq,
      Subgroup.coe_inv, Matrix.coe_units_inv, principalMinorProd_inv_coe_maxCompact, ↓reduceIte,
      mul_one]
    ring
  · have hNne : N ≠ 0 := mt hN0.1 heq
    simp [q, hNne, heq]

/-- For `b ∈ U(ε)` near `1`, `b` is strictly accretive and, uniformly in `k ∈ K`, the products of
`j* (a_x⁻¹ x) j` with `k* b k` are strictly accretive and `k* b k` admits a circle factorization
whose curve keeps those products strictly accretive on the closed unit disc. -/
private theorem eventually_forall_accretive_circleFactorization {o μ : ι → ℤ}
    (ho : (-o).Injective) (hμ : IsKDominant (1 : ι → ℤˣ) (-o) μ) (x : unitaryGroup ε) :
    let S (y : Matrix ι ι ℂ) (k : maxCompact ε) : Matrix ι ι ℂ :=
      star ((k : GL ι ℂ) : Matrix ι ι ℂ) * y * ((k : GL ι ℂ) : Matrix ι ι ℂ)
    let ax : Matrix ι ι ℂ := (compactPart ε ((x : GL ι ℂ) : Matrix ι ι ℂ))⁻¹ *
      ((x : GL ι ℂ) : Matrix ι ι ℂ)
    ∀ᶠ b : unitaryGroup ε in 𝓝 1,
      ((b : GL ι ℂ) : Matrix ι ι ℂ).IsStrictlyAccretive ∧
      ∀ k : maxCompact ε,
        (∀ j : maxCompact ε, (S ax j * S ((b : GL ι ℂ) : Matrix ι ι ℂ) k).IsStrictlyAccretive) ∧
        ∃ (A : ℂ → Matrix ι ι ℂ) (C : GL ι ℂ),
          IsCircleFactorization (1 : ι → ℤˣ) (-o) μ (S ((b : GL ι ℂ) : Matrix ι ι ℂ) k) A C ∧
            ∀ s : ℂ, ‖s‖ ≤ 1 → ∀ j : maxCompact ε, (S ax j * A s).IsStrictlyAccretive := by
  intro S ax
  have hS_cont : Continuous fun p : Matrix ι ι ℂ × maxCompact ε ↦ S p.1 p.2 := by
    have hk : Continuous fun p : Matrix ι ι ℂ × maxCompact ε ↦
        ((p.2 : GL ι ℂ) : Matrix ι ι ℂ) :=
      Units.continuous_val.comp (continuous_subtypeVal.comp continuous_snd)
    exact ((continuous_star.comp hk).mul continuous_fst).mul hk
  have hS_one (k : maxCompact ε) : S 1 k = 1 := by
    simp only [S, Matrix.mul_one]
    exact mem_unitaryGroup_iff'.1 (coe_maxCompact_mem_unitaryGroup k)
  have hcont : Continuous fun b : unitaryGroup ε ↦ ((b : GL ι ℂ) : Matrix ι ι ℂ) :=
    Units.continuous_val.comp continuous_subtypeVal
  have htransfer {P : Matrix ι ι ℂ → Prop} (hP : ∀ᶠ y : Matrix ι ι ℂ in 𝓝 1, P y) :
      ∀ᶠ b : unitaryGroup ε in 𝓝 1, ∀ k : maxCompact ε, P (S ((b : GL ι ℂ) : Matrix ι ι ℂ) k) := by
    have h1 : ∀ᶠ y : Matrix ι ι ℂ in 𝓝 1, ∀ k ∈ (Set.univ : Set (maxCompact ε)), P (S y k) :=
      isCompact_univ.eventually_forall_of_forall_eventually fun k _ ↦
        (hS_cont.continuousAt (x := (1, k))).tendsto.eventually (by simpa [hS_one k] using hP)
    filter_upwards [(hcont.continuousAt (x := 1)).tendsto.eventually
      (by simpa only [Subgroup.coe_one, Units.val_one] using h1)] with b hb k
    exact hb k trivial
  have hacc_near : ∀ᶠ y : Matrix ι ι ℂ in 𝓝 1, ∀ j : maxCompact ε,
      (S ax j * y).IsStrictlyAccretive := by
    have h1 : ∀ᶠ y : Matrix ι ι ℂ in 𝓝 1, ∀ j ∈ (Set.univ : Set (maxCompact ε)),
        (S ax j * y).IsStrictlyAccretive :=
      isCompact_univ.eventually_forall_of_forall_eventually fun j _ ↦ by
        have hcont' : Continuous fun p : Matrix ι ι ℂ × maxCompact ε ↦ S ax p.2 * p.1 :=
          (hS_cont.comp (continuous_const.prodMk continuous_snd)).mul continuous_fst
        have hj_acc : (S ax j * 1).IsStrictlyAccretive := by
          rw [Matrix.mul_one]
          exact (isStrictlyAccretive_inv_compactPart_mul_coe x).conjTranspose_mul_mul_of_isUnit
            ((isUnit_iff_isUnit_det _).2 (GeneralLinearGroup.det_ne_zero (j : GL ι ℂ)).isUnit)
        exact (hcont'.continuousAt (x := (1, j))).tendsto.eventually hj_acc.eventually_nhds
    filter_upwards [h1] with y hy j using hy j trivial
  have hb_1 : ∀ᶠ b : unitaryGroup ε in 𝓝 1, ((b : GL ι ℂ) : Matrix ι ι ℂ).IsStrictlyAccretive :=
    (hcont.continuousAt (x := 1)).tendsto.eventually
      (by simpa only [Subgroup.coe_one, Units.val_one] using
        Matrix.PosDef.one.isStrictlyAccretive.eventually_nhds)
  have hcf := eventually_exists_isCircleFactorization (ε' := (1 : ι → ℤˣ)) ho hμ hacc_near
  filter_upwards [hb_1, htransfer hacc_near, htransfer hcf] with b hb1 hb_acc hb_cf
  refine ⟨hb1, fun k ↦ ?_⟩
  obtain ⟨A, C, hAC, hA_acc⟩ := hb_cf k (by
    rw [mem_blockDiagonalSubalgebra_iff_apply_eq_zero]; intro i j hij; exact absurd rfl hij)
  exact ⟨hb_acc k, A, C, hAC, fun s hs j ↦ hA_acc s (by simpa using hs) j⟩

/-- Helper: matrix identity for the denominator in `kTypeProjection_left_eq`. -/
private theorem kTypeProjection_denom_eq (x b : unitaryGroup ε) (a k : maxCompact ε) :
    star ((k : GL ι ℂ) : Matrix ι ι ℂ) *
      ((compactPart ε ((x : GL ι ℂ) : Matrix ι ι ℂ) * ((a : GL ι ℂ) : Matrix ι ι ℂ))⁻¹ *
        (((x : GL ι ℂ) : Matrix ι ι ℂ) * ((a : GL ι ℂ) : Matrix ι ι ℂ) *
          ((b : GL ι ℂ) : Matrix ι ι ℂ))) * ((k : GL ι ℂ) : Matrix ι ι ℂ) =
    star (((a * k : maxCompact ε) : GL ι ℂ) : Matrix ι ι ℂ) *
      ((compactPart ε ((x : GL ι ℂ) : Matrix ι ι ℂ))⁻¹ * ((x : GL ι ℂ) : Matrix ι ι ℂ)) *
      (((a * k : maxCompact ε) : GL ι ℂ) : Matrix ι ι ℂ) *
      (star ((k : GL ι ℂ) : Matrix ι ι ℂ) * ((b : GL ι ℂ) : Matrix ι ι ℂ) *
        ((k : GL ι ℂ) : Matrix ι ι ℂ)) := by
  simp only [Subgroup.coe_mul, Units.val_mul, star_mul, Matrix.mul_inv_rev,
    ← star_coe_maxCompact_eq_inv a, Matrix.mul_assoc]
  rw [star_coe_maxCompact_eq_inv k,
    Matrix.mul_nonsing_inv_cancel_left _ _ (GeneralLinearGroup.det_ne_zero (k : GL ι ℂ)).isUnit]

/-- Rewriting the `K`-type projection integrand for `x * a * b` as an integral over `k ∈ K`. -/
private theorem kTypeProjection_left_eq (hl : l.Injective) (hpar : ∀ i j, Even (l i - l j))
    (x b : unitaryGroup ε) (ν : ι → ℤ)
    (hacc : ∀ k j : maxCompact ε,
      (star ((j : GL ι ℂ) : Matrix ι ι ℂ) *
        ((compactPart ε ((x : GL ι ℂ) : Matrix ι ι ℂ))⁻¹ * ((x : GL ι ℂ) : Matrix ι ι ℂ)) *
        ((j : GL ι ℂ) : Matrix ι ι ℂ) *
        (star ((k : GL ι ℂ) : Matrix ι ι ℂ) * ((b : GL ι ℂ) : Matrix ι ι ℂ) *
          ((k : GL ι ℂ) : Matrix ι ι ℂ))).IsStrictlyAccretive)
    (a : maxCompact ε) :
    conj (((a : GL ι ℂ) : Matrix ι ι ℂ).principalMinorProd ν) *
        flenstedJensen ε l (((x : GL ι ℂ) : Matrix ι ι ℂ) *
          ((a : GL ι ℂ) : Matrix ι ι ℂ) * ((b : GL ι ℂ) : Matrix ι ι ℂ)) *
        (kTypeNormSq ε (lowestKType ε l) : ℂ) =
      ∫ k : maxCompact ε,
        (((k * (a * k)⁻¹ : maxCompact ε) : GL ι ℂ) : Matrix ι ι ℂ).principalMinorProd ν *
          ((compactPart ε ((x : GL ι ℂ) : Matrix ι ι ℂ) *
              (((a * k : maxCompact ε) : GL ι ℂ) : Matrix ι ι ℂ)).principalMinorProd
              (lowestKType ε l) *
            conj (((k : GL ι ℂ) : Matrix ι ι ℂ).principalMinorProd (lowestKType ε l)) /
            (star (((a * k : maxCompact ε) : GL ι ℂ) : Matrix ι ι ℂ) *
              ((compactPart ε ((x : GL ι ℂ) : Matrix ι ι ℂ))⁻¹ * ((x : GL ι ℂ) : Matrix ι ι ℂ)) *
              (((a * k : maxCompact ε) : GL ι ℂ) : Matrix ι ι ℂ) *
              (star ((k : GL ι ℂ) : Matrix ι ι ℂ) * ((b : GL ι ℂ) : Matrix ι ι ℂ) *
                ((k : GL ι ℂ) : Matrix ι ι ℂ))).principalMinorProd (-paramAddRho l))
        ∂haarProb (maxCompact ε) := by
  have hc : (kTypeNormSq ε (lowestKType ε l) : ℂ) ≠ 0 := by
    exact_mod_cast (kTypeNormSq_pos ε _).ne'
  have hxa_acc : ((compactPart ε ((x : GL ι ℂ) : Matrix ι ι ℂ) *
      ((a : GL ι ℂ) : Matrix ι ι ℂ))⁻¹ *
      (((x : GL ι ℂ) : Matrix ι ι ℂ) * ((a : GL ι ℂ) : Matrix ι ι ℂ) *
        ((b : GL ι ℂ) : Matrix ι ι ℂ))).IsStrictlyAccretive := by
    simpa [star_coe_maxCompact_eq_inv a, Matrix.mul_inv_rev, Matrix.mul_assoc] using hacc 1 a
  have hxab_acc : ((compactPart ε (((x : GL ι ℂ) : Matrix ι ι ℂ) *
      ((a : GL ι ℂ) : Matrix ι ι ℂ) * ((b : GL ι ℂ) : Matrix ι ι ℂ)))⁻¹ *
      (((x : GL ι ℂ) : Matrix ι ι ℂ) * ((a : GL ι ℂ) : Matrix ι ι ℂ) *
        ((b : GL ι ℂ) : Matrix ι ι ℂ))).IsStrictlyAccretive := by
    let xab : unitaryGroup ε := x * ⟨a.val, maxCompact_le_unitaryGroup ε a.property⟩ * b
    simpa [xab, Matrix.mul_assoc] using isStrictlyAccretive_inv_compactPart_mul_coe xab
  have hsplit := flenstedJensen_eq_flenstedJensenIntegral hl hpar hxab_acc
    (mul_mem (compactPart_mem_blockDiagonalSubalgebra ε _)
      ((mem_maxCompact_iff_mem_blockDiagonalSubalgebra ε
        (maxCompact_le_unitaryGroup ε a.property)).1 a.property))
    hxa_acc
  rw [hsplit, flenstedJensenIntegral_def, mul_assoc, div_mul_cancel₀ _ hc, ← integral_const_mul]
  refine integral_congr_ae (ae_of_all _ fun k ↦ ?_)
  dsimp only
  rw [show k * (a * k)⁻¹ = a⁻¹ by group, Subgroup.coe_inv, Matrix.coe_units_inv,
    principalMinorProd_inv_coe_maxCompact, ← kTypeProjection_denom_eq x b a k]
  simp only [Subgroup.coe_mul, Units.val_mul, Matrix.mul_assoc]

/-- Helper: continuity of the double-integral integrand in the local `K`-type projection. -/
private theorem continuous_kTypeProjectionIntegrand (x b : unitaryGroup ε) (ν : ι → ℤ)
    (hacc : ∀ k j : maxCompact ε,
      (star ((j : GL ι ℂ) : Matrix ι ι ℂ) *
        ((compactPart ε ((x : GL ι ℂ) : Matrix ι ι ℂ))⁻¹ * ((x : GL ι ℂ) : Matrix ι ι ℂ)) *
        ((j : GL ι ℂ) : Matrix ι ι ℂ) *
        (star ((k : GL ι ℂ) : Matrix ι ι ℂ) * ((b : GL ι ℂ) : Matrix ι ι ℂ) *
          ((k : GL ι ℂ) : Matrix ι ι ℂ))).IsStrictlyAccretive) :
    Continuous fun p : maxCompact ε × maxCompact ε ↦
      (((p.2 * p.1⁻¹ : maxCompact ε) : GL ι ℂ) : Matrix ι ι ℂ).principalMinorProd ν *
        ((compactPart ε ((x : GL ι ℂ) : Matrix ι ι ℂ) *
            ((p.1 : GL ι ℂ) : Matrix ι ι ℂ)).principalMinorProd (lowestKType ε l) *
          conj (((p.2 : GL ι ℂ) : Matrix ι ι ℂ).principalMinorProd (lowestKType ε l)) /
          (star ((p.1 : GL ι ℂ) : Matrix ι ι ℂ) *
            ((compactPart ε ((x : GL ι ℂ) : Matrix ι ι ℂ))⁻¹ * ((x : GL ι ℂ) : Matrix ι ι ℂ)) *
            ((p.1 : GL ι ℂ) : Matrix ι ι ℂ) *
            (star ((p.2 : GL ι ℂ) : Matrix ι ι ℂ) * ((b : GL ι ℂ) : Matrix ι ι ℂ) *
              ((p.2 : GL ι ℂ) : Matrix ι ι ℂ))).principalMinorProd (-paramAddRho l)) := by
  have hK_val : Continuous fun k : maxCompact ε ↦ ((k : GL ι ℂ) : Matrix ι ι ℂ) :=
    Units.continuous_val.comp continuous_subtypeVal
  have h1 := (continuous_principalMinorProd_maxCompact ε ν).comp
    (continuous_snd.mul continuous_fst.inv)
  have h2 : Continuous fun p : maxCompact ε × maxCompact ε ↦
      (compactPart ε ((x : GL ι ℂ) : Matrix ι ι ℂ) *
        ((p.1 : GL ι ℂ) : Matrix ι ι ℂ)).principalMinorProd (lowestKType ε l) := by
    have hdetx : (compactPart ε ((x : GL ι ℂ) : Matrix ι ι ℂ)).det ≠ 0 :=
      (isStrictlyAccretive_inv_compactPart_mul_coe x).det_ne_zero_of_inv_mul
    let axU : GL ι ℂ := GeneralLinearGroup.mkOfDetNeZero _ hdetx
    have hcont : Continuous fun p : maxCompact ε × maxCompact ε ↦
        ((axU * (p.1 : GL ι ℂ) : GL ι ℂ) : Matrix ι ι ℂ).principalMinorProd (lowestKType ε l) :=
      (continuous_principalMinorProd (lowestKType ε l)).comp
        (continuous_const.mul (continuous_subtypeVal.comp continuous_fst))
    simpa only [axU, Units.val_mul, GeneralLinearGroup.val_mkOfDetNeZero] using hcont
  have h3 : Continuous fun p : maxCompact ε × maxCompact ε ↦
      conj (((p.2 : GL ι ℂ) : Matrix ι ι ℂ).principalMinorProd (lowestKType ε l)) :=
    Complex.continuous_conj.comp
      ((continuous_principalMinorProd_maxCompact ε (lowestKType ε l)).comp continuous_snd)
  have hS (M : Matrix ι ι ℂ) : Continuous fun k : maxCompact ε ↦
      star ((k : GL ι ℂ) : Matrix ι ι ℂ) * M * ((k : GL ι ℂ) : Matrix ι ι ℂ) :=
    ((continuous_star.comp hK_val).mul continuous_const).mul hK_val
  let ax : Matrix ι ι ℂ :=
    (compactPart ε ((x : GL ι ℂ) : Matrix ι ι ℂ))⁻¹ * ((x : GL ι ℂ) : Matrix ι ι ℂ)
  have hprod : Continuous fun p : maxCompact ε × maxCompact ε ↦
      (star ((p.1 : GL ι ℂ) : Matrix ι ι ℂ) * ax * ((p.1 : GL ι ℂ) : Matrix ι ι ℂ)) *
        (star ((p.2 : GL ι ℂ) : Matrix ι ι ℂ) * ((b : GL ι ℂ) : Matrix ι ι ℂ) *
          ((p.2 : GL ι ℂ) : Matrix ι ι ℂ)) :=
    ((hS ax).comp continuous_fst).mul ((hS ((b : GL ι ℂ) : Matrix ι ι ℂ)).comp continuous_snd)
  have h4 : Continuous fun p : maxCompact ε × maxCompact ε ↦
      (star ((p.1 : GL ι ℂ) : Matrix ι ι ℂ) * ax * ((p.1 : GL ι ℂ) : Matrix ι ι ℂ) *
        (star ((p.2 : GL ι ℂ) : Matrix ι ι ℂ) * ((b : GL ι ℂ) : Matrix ι ι ℂ) *
          ((p.2 : GL ι ℂ) : Matrix ι ι ℂ))).principalMinorProd (-paramAddRho l) := by
    refine continuous_iff_continuousAt.2 fun p ↦ ?_
    have hf : AnalyticAt ℂ (fun M : Matrix ι ι ℂ ↦ M.principalMinorProd (-paramAddRho l)) _ :=
      Matrix.analyticAt_principalMinorProd
        (fun i j ↦ Matrix.analyticAt_apply_apply i j _) (hacc p.2 p.1).det_ne_zero (-paramAddRho l)
    exact ContinuousAt.comp (f := fun q : maxCompact ε × maxCompact ε ↦
      star ((q.1 : GL ι ℂ) : Matrix ι ι ℂ) * ax * ((q.1 : GL ι ℂ) : Matrix ι ι ℂ) *
        (star ((q.2 : GL ι ℂ) : Matrix ι ι ℂ) * ((b : GL ι ℂ) : Matrix ι ι ℂ) *
          ((q.2 : GL ι ℂ) : Matrix ι ι ℂ))) hf.continuousAt hprod.continuousAt
  exact h1.mul ((h2.mul h3).div h4 fun p ↦ (hacc p.2 p.1).principalMinorProd_ne_zero _)

/-- Helper: averaging the `K × K` projection integrand along the diagonal circle `diag (θ ^ o)`
separates the `j` and `k` variables. -/
private theorem kTypeProjection_prod_integral_eq (x b : unitaryGroup ε) {ν o : ι → ℤ} {N : ℕ}
    (ho_inj : o.Injective) (hν_dom : IsKDominant ε o ν)
    (hμ_dom : IsKDominant (1 : ι → ℤˣ) (-o) (-paramAddRho l))
    (hN : (N : ℤ) = o ⬝ᵥ (ν - lowestKType ε l)) (hN0 : N = 0 ↔ ν - lowestKType ε l = 0)
    (hacc : ∀ k j : maxCompact ε,
      (star ((j : GL ι ℂ) : Matrix ι ι ℂ) *
        ((compactPart ε ((x : GL ι ℂ) : Matrix ι ι ℂ))⁻¹ * ((x : GL ι ℂ) : Matrix ι ι ℂ)) *
        ((j : GL ι ℂ) : Matrix ι ι ℂ) *
        (star ((k : GL ι ℂ) : Matrix ι ι ℂ) * ((b : GL ι ℂ) : Matrix ι ι ℂ) *
          ((k : GL ι ℂ) : Matrix ι ι ℂ))).IsStrictlyAccretive)
    {A : maxCompact ε → ℂ → Matrix ι ι ℂ} {C : maxCompact ε → GL ι ℂ}
    (hfactor : ∀ k : maxCompact ε,
      IsCircleFactorization (1 : ι → ℤˣ) (-o) (-paramAddRho l)
        (star ((k : GL ι ℂ) : Matrix ι ι ℂ) * ((b : GL ι ℂ) : Matrix ι ι ℂ) *
          ((k : GL ι ℂ) : Matrix ι ι ℂ)) (A k) (C k))
    (hA_acc : ∀ k : maxCompact ε, ∀ s : ℂ, ‖s‖ ≤ 1 → ∀ j : maxCompact ε,
      (star ((j : GL ι ℂ) : Matrix ι ι ℂ) *
        ((compactPart ε ((x : GL ι ℂ) : Matrix ι ι ℂ))⁻¹ * ((x : GL ι ℂ) : Matrix ι ι ℂ)) *
        ((j : GL ι ℂ) : Matrix ι ι ℂ) * A k s).IsStrictlyAccretive) :
    let μ := haarProb (maxCompact ε)
    let S (y : Matrix ι ι ℂ) (k : maxCompact ε) : Matrix ι ι ℂ :=
      star ((k : GL ι ℂ) : Matrix ι ι ℂ) * y * ((k : GL ι ℂ) : Matrix ι ι ℂ)
    let ax := (compactPart ε ((x : GL ι ℂ) : Matrix ι ι ℂ))⁻¹ * ((x : GL ι ℂ) : Matrix ι ι ℂ)
    ∫ p : maxCompact ε × maxCompact ε,
        (((p.2 * p.1⁻¹ : maxCompact ε) : GL ι ℂ) : Matrix ι ι ℂ).principalMinorProd ν *
          ((compactPart ε ((x : GL ι ℂ) : Matrix ι ι ℂ) *
              ((p.1 : GL ι ℂ) : Matrix ι ι ℂ)).principalMinorProd (lowestKType ε l) *
            conj (((p.2 : GL ι ℂ) : Matrix ι ι ℂ).principalMinorProd (lowestKType ε l)) /
            (S ax p.1 * S ((b : GL ι ℂ) : Matrix ι ι ℂ) p.2).principalMinorProd (-paramAddRho l))
        ∂(μ.prod μ) =
      (∫ j : maxCompact ε,
          (compactPart ε ((x : GL ι ℂ) : Matrix ι ι ℂ) *
              ((j : GL ι ℂ) : Matrix ι ι ℂ)).principalMinorProd (lowestKType ε l) *
            conj (((j : GL ι ℂ) : Matrix ι ι ℂ).principalMinorProd (lowestKType ε l)) /
            (S ax j).principalMinorProd (-paramAddRho l) ∂μ) *
        (∫ k : maxCompact ε,
          (((k : GL ι ℂ) : Matrix ι ι ℂ).principalMinorProd (lowestKType ε l) *
            conj (((k : GL ι ℂ) : Matrix ι ι ℂ).principalMinorProd (lowestKType ε l))) /
            (S ((b : GL ι ℂ) : Matrix ι ι ℂ) k).principalMinorProd (-paramAddRho l) ∂μ) *
        if ν = lowestKType ε l then 1 else 0 := by
  intro μ S ax
  have hS_mul (y : Matrix ι ι ℂ) (k t : maxCompact ε) :
      S y (k * t) = star ((t : GL ι ℂ) : Matrix ι ι ℂ) * S y k * ((t : GL ι ℂ) : Matrix ι ι ℂ) := by
    simp only [S, Subgroup.coe_mul, Units.val_mul, star_mul, Matrix.mul_assoc]
  have hτ : Measurable fun θ : UnitAddCircle ↦ diagTorusK ε fun i ↦ θ.toCircle ^ o i :=
    ((continuous_diagTorusK ε).comp
      (continuous_pi fun i ↦ AddCircle.continuous_toCircle.zpow (o i))).measurable
  have hH_int : Integrable (fun p : maxCompact ε × maxCompact ε ↦
      (((p.2 * p.1⁻¹ : maxCompact ε) : GL ι ℂ) : Matrix ι ι ℂ).principalMinorProd ν *
        ((compactPart ε ((x : GL ι ℂ) : Matrix ι ι ℂ) *
            ((p.1 : GL ι ℂ) : Matrix ι ι ℂ)).principalMinorProd (lowestKType ε l) *
          conj (((p.2 : GL ι ℂ) : Matrix ι ι ℂ).principalMinorProd (lowestKType ε l)) /
          (S ax p.1 * S ((b : GL ι ℂ) : Matrix ι ι ℂ) p.2).principalMinorProd (-paramAddRho l)))
      (μ.prod μ) :=
    (continuous_kTypeProjectionIntegrand x b ν hacc).integrable_of_hasCompactSupport
      (HasCompactSupport.of_compactSpace _)
  have havg := TauCeti.integral_prod_eq_of_mul_right_mean (ν := AddCircle.haarAddCircle) hτ hH_int
    (g := fun p : maxCompact ε × maxCompact ε ↦
      ((compactPart ε ((x : GL ι ℂ) : Matrix ι ι ℂ) *
          ((p.1 : GL ι ℂ) : Matrix ι ι ℂ)).principalMinorProd (lowestKType ε l) *
        conj (((p.1 : GL ι ℂ) : Matrix ι ι ℂ).principalMinorProd (lowestKType ε l)) /
        (S ax p.1).principalMinorProd (-paramAddRho l)) *
      ((((p.2 : GL ι ℂ) : Matrix ι ι ℂ).principalMinorProd (lowestKType ε l) *
        conj (((p.2 : GL ι ℂ) : Matrix ι ι ℂ).principalMinorProd (lowestKType ε l))) /
        (S ((b : GL ι ℂ) : Matrix ι ι ℂ) p.2).principalMinorProd (-paramAddRho l)) *
      if ν = lowestKType ε l then 1 else 0)
    (ae_of_all _ fun p ↦ by
      have hcircle := integral_circle_principalMinorProd_div ho_inj hν_dom hμ_dom hN
        (by simpa only [sub_eq_zero] using hN0) p.1 p.2
        ((compactPart ε ((x : GL ι ℂ) : Matrix ι ι ℂ) *
          ((p.1 : GL ι ℂ) : Matrix ι ι ℂ)).principalMinorProd (lowestKType ε l))
        (hfactor p.2) fun s hs ↦ hA_acc p.2 s hs p.1
      simpa only [S, ax, hS_mul, Matrix.mul_one] using hcircle)
  rw [havg, integral_mul_const]
  exact congrArg (· * _) (integral_prod_mul
    (fun j : maxCompact ε ↦
      (compactPart ε ((x : GL ι ℂ) : Matrix ι ι ℂ) *
          ((j : GL ι ℂ) : Matrix ι ι ℂ)).principalMinorProd (lowestKType ε l) *
        conj (((j : GL ι ℂ) : Matrix ι ι ℂ).principalMinorProd (lowestKType ε l)) /
        (S ax j).principalMinorProd (-paramAddRho l))
    (fun k : maxCompact ε ↦
      (((k : GL ι ℂ) : Matrix ι ι ℂ).principalMinorProd (lowestKType ε l) *
        conj (((k : GL ι ℂ) : Matrix ι ι ℂ).principalMinorProd (lowestKType ε l))) /
        (S ((b : GL ι ℂ) : Matrix ι ι ℂ) k).principalMinorProd (-paramAddRho l)))

/-- Helper: Fubini and circle-mean step evaluating the local `K`-type projection for a fixed `b`
admitting the uniform accretive circle factorizations. -/
private theorem kTypeProjection_of_circleFactorization (hl : l.Injective)
    (hpar : ∀ i j, Even (l i - l j)) (x b : unitaryGroup ε) {ν o : ι → ℤ} {N : ℕ}
    (ho_inj : o.Injective) (hν_dom : IsKDominant ε o ν)
    (hμ_dom : IsKDominant (1 : ι → ℤˣ) (-o) (-paramAddRho l))
    (hN : (N : ℤ) = o ⬝ᵥ (ν - lowestKType ε l)) (hN0 : N = 0 ↔ ν - lowestKType ε l = 0)
    (hacc : ∀ k j : maxCompact ε,
      (star ((j : GL ι ℂ) : Matrix ι ι ℂ) *
        ((compactPart ε ((x : GL ι ℂ) : Matrix ι ι ℂ))⁻¹ * ((x : GL ι ℂ) : Matrix ι ι ℂ)) *
        ((j : GL ι ℂ) : Matrix ι ι ℂ) *
        (star ((k : GL ι ℂ) : Matrix ι ι ℂ) * ((b : GL ι ℂ) : Matrix ι ι ℂ) *
          ((k : GL ι ℂ) : Matrix ι ι ℂ))).IsStrictlyAccretive)
    (hb_acc : ((b : GL ι ℂ) : Matrix ι ι ℂ).IsStrictlyAccretive)
    {A : maxCompact ε → ℂ → Matrix ι ι ℂ} {C : maxCompact ε → GL ι ℂ}
    (hfactor : ∀ k : maxCompact ε,
      IsCircleFactorization (1 : ι → ℤˣ) (-o) (-paramAddRho l)
        (star ((k : GL ι ℂ) : Matrix ι ι ℂ) * ((b : GL ι ℂ) : Matrix ι ι ℂ) *
          ((k : GL ι ℂ) : Matrix ι ι ℂ)) (A k) (C k))
    (hA_acc : ∀ k : maxCompact ε, ∀ s : ℂ, ‖s‖ ≤ 1 → ∀ j : maxCompact ε,
      (star ((j : GL ι ℂ) : Matrix ι ι ℂ) *
        ((compactPart ε ((x : GL ι ℂ) : Matrix ι ι ℂ))⁻¹ * ((x : GL ι ℂ) : Matrix ι ι ℂ)) *
        ((j : GL ι ℂ) : Matrix ι ι ℂ) * A k s).IsStrictlyAccretive) :
    ∫ k : maxCompact ε,
        conj (((k : GL ι ℂ) : Matrix ι ι ℂ).principalMinorProd ν) *
          flenstedJensen ε l (((x : GL ι ℂ) : Matrix ι ι ℂ) *
            ((k : GL ι ℂ) : Matrix ι ι ℂ) * ((b : GL ι ℂ) : Matrix ι ι ℂ))
        ∂haarProb (maxCompact ε) =
      (kTypeNormSq ε (lowestKType ε l) : ℂ) *
        (flenstedJensen ε l ((x : GL ι ℂ) : Matrix ι ι ℂ) *
          flenstedJensen ε l ((b : GL ι ℂ) : Matrix ι ι ℂ)) *
        if ν = lowestKType ε l then 1 else 0 := by
  let μ := haarProb (maxCompact ε)
  let c : ℂ := kTypeNormSq ε (lowestKType ε l)
  have hH_int :=
    (continuous_kTypeProjectionIntegrand (l := l) x b ν hacc).integrable_of_hasCompactSupport
      (μ := μ.prod μ) (HasCompactSupport.of_compactSpace _)
  have hx_eq : flenstedJensen ε l ((x : GL ι ℂ) : Matrix ι ι ℂ) =
      (∫ j : maxCompact ε,
        (compactPart ε ((x : GL ι ℂ) : Matrix ι ι ℂ) *
            ((j : GL ι ℂ) : Matrix ι ι ℂ)).principalMinorProd (lowestKType ε l) *
          conj (((j : GL ι ℂ) : Matrix ι ι ℂ).principalMinorProd (lowestKType ε l)) /
          (star ((j : GL ι ℂ) : Matrix ι ι ℂ) *
            ((compactPart ε ((x : GL ι ℂ) : Matrix ι ι ℂ))⁻¹ * ((x : GL ι ℂ) : Matrix ι ι ℂ)) *
            ((j : GL ι ℂ) : Matrix ι ι ℂ)).principalMinorProd (-paramAddRho l) ∂μ) / c := by
    simp [flenstedJensen_def, flenstedJensenIntegral_def, c, μ, Matrix.mul_assoc]
  have hb_eq : flenstedJensen ε l ((b : GL ι ℂ) : Matrix ι ι ℂ) =
      (∫ k : maxCompact ε,
        (((k : GL ι ℂ) : Matrix ι ι ℂ).principalMinorProd (lowestKType ε l) *
          conj (((k : GL ι ℂ) : Matrix ι ι ℂ).principalMinorProd (lowestKType ε l))) /
          (star ((k : GL ι ℂ) : Matrix ι ι ℂ) * ((b : GL ι ℂ) : Matrix ι ι ℂ) *
            ((k : GL ι ℂ) : Matrix ι ι ℂ)).principalMinorProd (-paramAddRho l) ∂μ) / c := by
    simpa [flenstedJensenIntegral_def, c, μ] using
      flenstedJensen_eq_flenstedJensenIntegral hl hpar
        (isStrictlyAccretive_inv_compactPart_mul_coe b) (one_mem _) (by simpa using hb_acc)
  have hc : c ≠ 0 := Complex.ofReal_ne_zero.2 (kTypeNormSq_pos ε _).ne'
  apply mul_right_cancel₀ hc
  rw [← integral_mul_const,
    integral_congr_ae (ae_of_all _ fun a ↦ kTypeProjection_left_eq hl hpar x b ν hacc a),
    (measurePreserving_mul_prod μ μ).integral_integral_comp hH_int,
    kTypeProjection_prod_integral_eq x b ho_inj hν_dom hμ_dom hN hN0 hacc hfactor hA_acc,
    hx_eq, hb_eq]
  dsimp only [c, μ] at hc ⊢
  field_simp

/-- Local `K`-type projection formula for `b ∈ U(ε)` near `1`. -/
private theorem eventually_integral_conj_principalMinorProd_mul_flenstedJensen
    (hl : l.Injective) (hpar : ∀ i j, Even (l i - l j)) (x : unitaryGroup ε)
    {ν : ι → ℤ} (hν : IsKDominant ε (-l) ν)
    (hcone : ν ≠ lowestKType ε l → ν - lowestKType ε l ∉ rootCone l) :
    ∀ᶠ b : unitaryGroup ε in 𝓝 1,
      ∫ k : maxCompact ε,
          conj (((k : GL ι ℂ) : Matrix ι ι ℂ).principalMinorProd ν) *
            flenstedJensen ε l (((x : GL ι ℂ) : Matrix ι ι ℂ) *
              ((k : GL ι ℂ) : Matrix ι ι ℂ) * ((b : GL ι ℂ) : Matrix ι ι ℂ))
          ∂haarProb (maxCompact ε) =
        (kTypeNormSq ε (lowestKType ε l) : ℂ) *
          (flenstedJensen ε l ((x : GL ι ℂ) : Matrix ι ι ℂ) *
            flenstedJensen ε l ((b : GL ι ℂ) : Matrix ι ι ℂ)) *
          if ν = lowestKType ε l then 1 else 0 := by
  obtain ⟨o, N, ho, hN, hN0⟩ :=
    exists_dotProduct_eq_natCast_of_notMem_rootCone (l := l) fun hne ↦ hcone (sub_ne_zero.1 hne)
  have ho_lt (i j : ι) : o i < o j ↔ l j < l i :=
    ⟨fun hij ↦ lt_of_not_ge fun hle ↦ by
      rcases hle.eq_or_lt with heq | hlt
      · exact hij.ne (congrArg o (hl heq))
      · exact hij.not_gt (ho j i hlt),
    ho i j⟩
  have ho_inj : o.Injective := fun i j hij ↦
    hl <| le_antisymm (not_lt.1 fun h ↦ ((ho_lt i j).2 h).ne hij)
      (not_lt.1 fun h ↦ ((ho_lt j i).2 h).ne' hij)
  have hν_dom : IsKDominant ε o ν := isKDominant_iff.2 fun i j hs hij ↦
    isKDominant_iff.1 hν i j hs (neg_lt_neg ((ho_lt i j).1 hij))
  have hμ_dom : IsKDominant (1 : ι → ℤˣ) (-o) (-paramAddRho l) :=
    isKDominant_iff.2 fun i j _ hij ↦
      isKDominant_iff.1 (isKDominant_neg_paramAddRho (1 : ι → ℤˣ) l) i j rfl
        ((ho_lt j i).1 (neg_lt_neg_iff.1 hij))
  filter_upwards [eventually_forall_accretive_circleFactorization (neg_injective.comp ho_inj)
    hμ_dom x] with b ⟨hb_acc, hb⟩
  choose hacc A C hfactor hA_acc using hb
  exact kTypeProjection_of_circleFactorization hl hpar x b ho_inj hν_dom hμ_dom hN hN0
    hacc hb_acc hfactor hA_acc

omit [DecidableEq ι] in
/-- Pull back `ℂ`-analyticity on `Matrix ι ι ℂ` along `Matrix.of` to `ℝ`-analyticity on entry
functions `ι → ι → ℂ`. -/
private theorem analyticAt_comp_of {f : Matrix ι ι ℂ → ℂ} {g : Matrix ι ι ℂ}
    (hf : AnalyticAt ℂ f g) :
    AnalyticAt ℝ (fun z : ι → ι → ℂ ↦ f (Matrix.of z)) (fun i j ↦ g i j) := by
  have hof : ∀ z : ι → ι → ℂ,
      (Matrix.ofContinuousLinearEquiv ℝ).toContinuousLinearMap z = Matrix.of z := fun z ↦
    congrFun (Matrix.coe_ofContinuousLinearEquiv ℝ) z
  have hg : Matrix.of (fun i j ↦ g i j) = g := by ext i j; simp
  have hcomp := hf.restrictScalars.comp_of_eq
    ((Matrix.ofContinuousLinearEquiv ℝ).toContinuousLinearMap.analyticAt (fun i j ↦ g i j))
    ((hof _).trans hg)
  exact hcomp.congr (.of_forall fun z ↦ congrArg f (hof z))

/-- Combined `K`-type projection identity on all of `U(ε)`, by analytic continuation from a
neighbourhood of `1`. -/
private theorem integral_conj_principalMinorProd_mul_flenstedJensen_eq_mul_ite
    (hl : l.Injective) (hpar : ∀ i j, Even (l i - l j)) (x b : unitaryGroup ε)
    {ν : ι → ℤ} (hν : IsKDominant ε (-l) ν)
    (hcone : ν ≠ lowestKType ε l → ν - lowestKType ε l ∉ rootCone l) :
    ∫ k : maxCompact ε,
        conj (((k : GL ι ℂ) : Matrix ι ι ℂ).principalMinorProd ν) *
          flenstedJensen ε l (((x : GL ι ℂ) : Matrix ι ι ℂ) *
            ((k : GL ι ℂ) : Matrix ι ι ℂ) * ((b : GL ι ℂ) : Matrix ι ι ℂ))
        ∂haarProb (maxCompact ε) =
      (kTypeNormSq ε (lowestKType ε l) : ℂ) *
        (flenstedJensen ε l ((x : GL ι ℂ) : Matrix ι ι ℂ) *
          flenstedJensen ε l ((b : GL ι ℂ) : Matrix ι ι ℂ)) *
        if ν = lowestKType ε l then 1 else 0 := by
  let P (z : ι → ι → ℂ) : ℂ :=
    ∫ k : maxCompact ε,
      conj (((k : GL ι ℂ) : Matrix ι ι ℂ).principalMinorProd ν) *
        flenstedJensen ε l (((x : GL ι ℂ) : Matrix ι ι ℂ) *
          ((k : GL ι ℂ) : Matrix ι ι ℂ) * Matrix.of z) ∂haarProb (maxCompact ε)
  let Q (z : ι → ι → ℂ) : ℂ :=
    (kTypeNormSq ε (lowestKType ε l) : ℂ) *
      (flenstedJensen ε l ((x : GL ι ℂ) : Matrix ι ι ℂ) *
        flenstedJensen ε l (Matrix.of z)) *
      if ν = lowestKType ε l then 1 else 0
  have hP (g : unitaryGroup ε) :
      AnalyticAt ℝ P fun i j ↦ ((g : GL ι ℂ) : Matrix ι ι ℂ) i j :=
    analyticAt_comp_of (analyticAt_integral_conj_principalMinorProd_mul_flenstedJensen ν x g)
  have hQ (g : unitaryGroup ε) :
      AnalyticAt ℝ Q fun i j ↦ ((g : GL ι ℂ) : Matrix ι ι ℂ) i j :=
    analyticAt_comp_of ((analyticAt_const.mul (analyticAt_const.mul
      (analyticAt_flenstedJensen_coe (ε := ε) (l := l) g))).mul analyticAt_const)
  have h := eq_of_analyticAt_of_eventually_eq hP hQ
    (eventually_integral_conj_principalMinorProd_mul_flenstedJensen hl hpar x hν hcone) b
  have hb : Matrix.of (fun i j ↦ ((b : GL ι ℂ) : Matrix ι ι ℂ) i j) =
      ((b : GL ι ℂ) : Matrix ι ι ℂ) := by ext i j; simp
  simpa only [P, Q, hb] using h

/-- **Lowest `K`-type projection of Flensted-Jensen's function.** For an injective same-parity
parameter `l = 2λ` and `x, b ∈ U(ε)`,
`∫_K conj (m_Λ(k)) · c_λ(x k b) dk = ‖m_Λ‖²_K · c_λ(x) · c_λ(b)`. -/
theorem integral_conj_principalMinorProd_lowestKType_mul_flenstedJensen
    (hl : l.Injective) (hpar : ∀ i j, Even (l i - l j)) (x b : unitaryGroup ε) :
    ∫ k : maxCompact ε,
        conj (((k : GL ι ℂ) : Matrix ι ι ℂ).principalMinorProd (lowestKType ε l)) *
          flenstedJensen ε l (((x : GL ι ℂ) : Matrix ι ι ℂ) *
            ((k : GL ι ℂ) : Matrix ι ι ℂ) * ((b : GL ι ℂ) : Matrix ι ι ℂ))
        ∂haarProb (maxCompact ε) =
      (kTypeNormSq ε (lowestKType ε l) : ℂ) *
        (flenstedJensen ε l ((x : GL ι ℂ) : Matrix ι ι ℂ) *
          flenstedJensen ε l ((b : GL ι ℂ) : Matrix ι ι ℂ)) := by
  simpa using integral_conj_principalMinorProd_mul_flenstedJensen_eq_mul_ite hl hpar x b
    (isKDominant_lowestKType ε hl hpar) (absurd rfl)

/-- **Vanishing of `K`-type projections outside `Λ + rootCone l`.** For an injective same-parity
parameter `l = 2λ`, `x, b ∈ U(ε)`, and a weight `ν` that is `K`-dominant for `-l` with
`ν - Λ ∉ rootCone l`, `∫_K conj (m_ν(k)) · c_λ(x k b) dk = 0`. -/
theorem integral_conj_principalMinorProd_mul_flenstedJensen_eq_zero
    (hl : l.Injective) (hpar : ∀ i j, Even (l i - l j)) (x b : unitaryGroup ε)
    {ν : ι → ℤ} (hν : IsKDominant ε (-l) ν) (hcone : ν - lowestKType ε l ∉ rootCone l) :
    ∫ k : maxCompact ε,
        conj (((k : GL ι ℂ) : Matrix ι ι ℂ).principalMinorProd ν) *
          flenstedJensen ε l (((x : GL ι ℂ) : Matrix ι ι ℂ) *
            ((k : GL ι ℂ) : Matrix ι ι ℂ) * ((b : GL ι ℂ) : Matrix ι ι ℂ))
        ∂haarProb (maxCompact ε) = 0 := by
  have hne : ν ≠ lowestKType ε l := fun h ↦ hcone (by simp [h])
  rw [integral_conj_principalMinorProd_mul_flenstedJensen_eq_mul_ite hl hpar x b hν fun _ ↦ hcone,
    ite_eq_right hne, mul_zero]

end TauCeti.DiscreteSeries
