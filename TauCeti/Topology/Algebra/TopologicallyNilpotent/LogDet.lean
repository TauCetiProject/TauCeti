/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.LinearAlgebra.Matrix.Charpoly.Coeff
public import TauCeti.Topology.Algebra.TopologicallyNilpotent.ExpLog
import Mathlib.RingTheory.MvPowerSeries.Evaluation
import TauCeti.LinearAlgebra.Matrix.Charpoly.Zeta
import TauCeti.LinearAlgebra.Matrix.Determinant.Basic
import TauCeti.RingTheory.PowerSeries.Log.PiTopology

/-!
# The logarithm of `det (1 - A)`

Let `S` be a complete, separated, linearly topologized commutative `ℚ`-algebra and `A` a square
matrix over `S` whose entries are topologically nilpotent. Then `det (1 - A) - 1` is
topologically nilpotent, and the series of traces of the powers of `A` is the logarithm of
`det (1 - A)` (`Matrix.hasSum_log_det_one_sub`):

`log det (1 - A) = -∑ₖ tr (Aᵏ) / k`,  that is,  `exp (∑ₖ tr (Aᵏ) / k) = det (1 - A)⁻¹`

(`Matrix.exp_tsum_trace_mul_det_one_sub`). This is the trace–determinant identity behind the zeta
function of a linear map, the exponential of the logarithmic generating series of the traces of
its iterates, for a matrix whose entries are themselves series. For example, over a ring of
Novikov series in the homology of a space, the action of a lift of a map on the homology of a
covering space twisted by monomials of positive period has such a matrix, and the identity turns
the series of its traces into a determinant. For `A = a • B` with `a` topologically nilpotent and
`B` a matrix over a coefficient ring, it is the identity
`log det (1 - a B) = -∑ₖ tr (Bᵏ) aᵏ / k` (`IsTopologicallyNilpotent.hasSum_log_aeval_charpolyRev`).

The identity is first proved for the generic matrix `Y = (x_ij)` over the ring
`MvPowerSeries (n × n) S` of power series in its entries, and then evaluated at the entries of
`A` by Mathlib's continuous evaluation `MvPowerSeries.eval₂`. For the generic matrix, the
substitution `x_ij ↦ X x_ij` into a power series ring in one more variable `X` is a continuous
ring homomorphism which sends a series to the sum of its homogeneous components `f_m Xᵐ`. It is
injective, and it sends `det (1 - Y)` to the reversed characteristic polynomial
`det (1 - X Y) = Matrix.charpolyRev Y`, so the identity follows from the formal identity
`log det (1 - X Y) = -∑ₖ tr (Yᵏ) Xᵏ / k` (`Matrix.logOf_charpolyRev`), Newton's identities in
generating-function form. No eigenvalues are used, so the coefficients need not lie in a domain.

## Main results

* `Matrix.isTopologicallyNilpotent_det_one_sub_sub_one`: for `A` with topologically nilpotent
  entries, `det (1 - A) - 1` is topologically nilpotent.
* `Matrix.hasSum_log_det_one_sub`: `log det (1 - A) = -∑ₖ tr (Aᵏ⁺¹) / (k + 1)`.
* `Matrix.exp_tsum_trace_mul_det_one_sub`: `exp (∑ₖ tr (Aᵏ⁺¹) / (k + 1)) * det (1 - A) = 1`.
* `IsTopologicallyNilpotent.hasSum_log_aeval_charpolyRev`: for a topologically nilpotent `a` and
  a matrix `B` over a commutative ring with an algebra map to `S`,
  `log det (1 - a B) = -∑ₖ tr (Bᵏ⁺¹) aᵏ⁺¹ / (k + 1)`.

## References

* I. G. Macdonald, *Symmetric Functions and Hall Polynomials*, 2nd ed., Oxford (1995), Ch. I,
  §2, (2.10′).
* M. Hutchings and Y.-J. Lee, *Circle-valued Morse theory and Reidemeister torsion*,
  Geom. Topol. 3 (1999), 369–396.
-/

public section

noncomputable section

open Polynomial
open scoped MvPowerSeries.WithPiTopology

variable {S : Type*} [CommRing S] [UniformSpace S] [IsUniformAddGroup S]
  [IsTopologicalRing S] [IsLinearTopology S S] [T2Space S] [CompleteSpace S]

namespace Matrix

omit [UniformSpace S] [IsUniformAddGroup S] [IsTopologicalRing S] [IsLinearTopology S S]
  [T2Space S] [CompleteSpace S] in
/-- For a square matrix `A` with topologically nilpotent entries over a linearly topologized
commutative ring, `det (1 - A) - 1` is topologically nilpotent. -/
theorem isTopologicallyNilpotent_det_one_sub_sub_one [TopologicalSpace S] [IsLinearTopology S S]
    {n : Type*} [Fintype n] [DecidableEq n] {A : Matrix n n S}
    (hA : ∀ i j, IsTopologicallyNilpotent (A i j)) :
    IsTopologicallyNilpotent ((1 - A).det - 1) :=
  IsTopologicallyNilpotent.mem_topologicalNilradical_iff.1 <| det_one_sub_sub_one_mem fun i j ↦
    IsTopologicallyNilpotent.mem_topologicalNilradical_iff.2 (hA i j)

/-! ### Homogeneous components through the substitution `x ↦ X x` -/

section Scale

variable {σ : Type*} [Finite σ]

/-- The coefficients `S → (MvPowerSeries σ S)⟦X⟧` of the substitution `x ↦ X x`. -/
private abbrev scaleCoeff : S →+* PowerSeries (MvPowerSeries σ S) :=
  PowerSeries.C.comp MvPowerSeries.C

omit [IsUniformAddGroup S] [IsTopologicalRing S] [IsLinearTopology S S] [T2Space S]
  [CompleteSpace S] [Finite σ] in
private theorem continuous_scaleCoeff :
    Continuous (scaleCoeff (S := S) (σ := σ)) :=
  PowerSeries.WithPiTopology.continuous_C.comp MvPowerSeries.WithPiTopology.continuous_C

omit [IsUniformAddGroup S] [IsTopologicalRing S] [IsLinearTopology S S] [T2Space S]
  [CompleteSpace S] in
private theorem hasEval_scale : MvPowerSeries.HasEval fun s : σ ↦
    (PowerSeries.X : PowerSeries (MvPowerSeries σ S)) * PowerSeries.C (MvPowerSeries.X s) where
  hpow _ := PowerSeries.WithPiTopology.isTopologicallyNilpotent_of_constantCoeff_zero (by simp)
  tendsto_zero := by simp [Filter.cofinite_eq_bot]

/-- The substitution `x ↦ X x` from power series in `σ` to power series in one more variable `X`
over them. It sends a power series to the sum of its homogeneous components `f_m Xᵐ`
(`Matrix.coeff_coeff_scaleHom`). -/
private def scaleHom : MvPowerSeries σ S →+* PowerSeries (MvPowerSeries σ S) :=
  MvPowerSeries.eval₂Hom continuous_scaleCoeff hasEval_scale

private theorem continuous_scaleHom : Continuous (scaleHom (S := S) (σ := σ)) := by
  rw [scaleHom, MvPowerSeries.coe_eval₂Hom]
  exact MvPowerSeries.continuous_eval₂ continuous_scaleCoeff hasEval_scale

private theorem scaleHom_X (s : σ) :
    scaleHom (MvPowerSeries.X s : MvPowerSeries σ S) =
      PowerSeries.X * PowerSeries.C (MvPowerSeries.X s) := by
  rw [scaleHom, MvPowerSeries.coe_eval₂Hom, MvPowerSeries.eval₂_X]

omit [UniformSpace S] [IsUniformAddGroup S] [IsTopologicalRing S] [IsLinearTopology S S]
  [T2Space S] [CompleteSpace S] in
/-- The image of the monomial `c xᵈ` under `x ↦ X x` is `c xᵈ X ^ |d|`. -/
private theorem scaleCoeff_mul_prod (c : S) (d : σ →₀ ℕ) :
    scaleCoeff c * (d.prod fun s e ↦ ((PowerSeries.X : PowerSeries (MvPowerSeries σ S)) *
        PowerSeries.C (MvPowerSeries.X s)) ^ e) =
      PowerSeries.C (MvPowerSeries.monomial d c) * PowerSeries.X ^ d.degree := by
  classical
  have := Fintype.ofFinite σ
  rw [Finsupp.prod_fintype _ _ fun _ ↦ pow_zero _]
  simp only [mul_pow, Finset.prod_mul_distrib, Finset.prod_pow_eq_pow_sum, ← map_pow, ← map_prod,
    Finsupp.degree_eq_sum, MvPowerSeries.X_pow_eq, MvPowerSeries.prod_monomial,
    Finset.prod_const_one, Finsupp.univ_sum_single, scaleCoeff, RingHom.coe_comp,
    Function.comp_apply, ← MvPowerSeries.monomial_zero_eq_C_apply]
  rw [mul_comm (PowerSeries.X ^ _), ← mul_assoc, ← map_mul, MvPowerSeries.monomial_mul_monomial,
    zero_add, mul_one]

/-- The coefficient of `xᵈ Xᵐ` in the image of `f` under `x ↦ X x` is that of `xᵈ` in `f` when
`|d| = m`, and zero otherwise. -/
private theorem coeff_coeff_scaleHom (f : MvPowerSeries σ S) (m : ℕ) (d : σ →₀ ℕ) :
    MvPowerSeries.coeff d (PowerSeries.coeff m (scaleHom f)) =
      if d.degree = m then MvPowerSeries.coeff d f else 0 := by
  classical
  have h := (MvPowerSeries.hasSum_eval₂ continuous_scaleCoeff hasEval_scale f).map
    ((MvPowerSeries.coeff d).toAddMonoidHom.comp (PowerSeries.coeff m).toAddMonoidHom)
    ((MvPowerSeries.WithPiTopology.continuous_coeff S d).comp
      (PowerSeries.WithPiTopology.continuous_coeff _ m))
  rw [← MvPowerSeries.coe_eval₂Hom continuous_scaleCoeff hasEval_scale] at h
  refine h.unique ?_
  simp only [Function.comp_def, AddMonoidHom.coe_comp, LinearMap.toAddMonoidHom_coe,
    scaleCoeff_mul_prod, PowerSeries.coeff_C_mul_X_pow]
  -- Only the monomial `xᵈ` of `f` contributes to the coefficient of `xᵈ Xᵐ`.
  convert hasSum_ite_eq d (if d.degree = m then MvPowerSeries.coeff d f else 0) using 1
  funext e
  by_cases he : e = d
  · subst he
    by_cases hm : m = e.degree <;> simp [hm, eq_comm]
  · rw [ite_eq_right_iff.2 fun h ↦ absurd h he]
    split_ifs <;> simp [MvPowerSeries.coeff_monomial_ne (Ne.symm he)]

/-- A series `f` whose image under `x ↦ X x` is `f Xᵏ` is homogeneous of degree `k`. -/
private theorem coeff_eq_zero_of_scaleHom_eq {f : MvPowerSeries σ S} {k : ℕ}
    (hf : scaleHom f = PowerSeries.C f * PowerSeries.X ^ k) {d : σ →₀ ℕ} (hd : d.degree ≠ k) :
    MvPowerSeries.coeff d f = 0 := by
  have h := coeff_coeff_scaleHom f d.degree d
  simp only [hf, PowerSeries.coeff_C_mul_X_pow, hd, ↓reduceIte, map_zero] at h
  exact h.symm

end Scale

/-! ### The generic matrix -/

section Generic

variable {n : Type*} [Fintype n]

/-- The generic `n × n` matrix, whose entries are the variables of the power series ring in the
`n × n` entries. -/
private def genericMatrix : Matrix n n (MvPowerSeries (n × n) S) :=
  Matrix.of fun i j ↦ MvPowerSeries.X (i, j)

omit [Fintype n] in
private theorem map_genericMatrix_scaleHom [Finite n] :
    (genericMatrix (S := S) (n := n)).map scaleHom =
      (PowerSeries.X : PowerSeries (MvPowerSeries (n × n) S)) •
        genericMatrix.map PowerSeries.C := by
  ext i j
  simp [genericMatrix, scaleHom_X]

variable [DecidableEq n]

private theorem scaleHom_det_one_sub_genericMatrix :
    scaleHom (1 - genericMatrix (S := S) (n := n)).det =
      ((genericMatrix (S := S) (n := n)).charpolyRev : PowerSeries (MvPowerSeries (n × n) S)) := by
  rw [RingHom.map_det, RingHom.mapMatrix_apply, Matrix.map_sub,
    Matrix.map_one _ (map_zero _) (map_one _), map_genericMatrix_scaleHom, Matrix.charpolyRev,
    ← Polynomial.coeToPowerSeries.ringHom_apply, RingHom.map_det, RingHom.mapMatrix_apply,
    Matrix.map_sub, Matrix.map_one _ (map_zero _) (map_one _),
    Matrix.map_smul' _ _ _ (map_mul _), Matrix.map_map]
  · simp [Polynomial.coeToPowerSeries.ringHom_apply, Function.comp_def]
  all_goals exact map_sub _

private theorem scaleHom_trace_genericMatrix_pow (k : ℕ) :
    scaleHom ((genericMatrix (S := S) (n := n)) ^ k).trace =
      PowerSeries.C ((genericMatrix ^ k).trace) * PowerSeries.X ^ k := by
  rw [← AddMonoidHom.coe_ofClass, AddMonoidHom.map_trace, AddMonoidHom.coe_ofClass,
    Matrix.map_pow, map_genericMatrix_scaleHom, _root_.smul_pow, Matrix.trace_smul,
    ← Matrix.map_pow, ← AddMonoidHom.map_trace, smul_eq_mul, mul_comm]

omit [UniformSpace S] [IsUniformAddGroup S] [IsTopologicalRing S] [IsLinearTopology S S]
  [T2Space S] [CompleteSpace S] in
private theorem isTopologicallyNilpotent_det_one_sub_genericMatrix_sub_one [TopologicalSpace S] :
    IsTopologicallyNilpotent ((1 - genericMatrix (S := S) (n := n)).det - 1) := by
  refine MvPowerSeries.WithPiTopology.isTopologicallyNilpotent_of_constantCoeff_zero ?_
  rw [map_sub, map_one, RingHom.map_det, RingHom.mapMatrix_apply, Matrix.map_sub,
    Matrix.map_one _ (map_zero _) (map_one _)]
  · have : (genericMatrix (S := S) (n := n)).map MvPowerSeries.constantCoeff = 0 := by
      ext i j
      simp [genericMatrix]
    simp [this]
  · exact map_sub _

variable [Algebra ℚ S]

/-- The trace–determinant identity for the generic matrix. -/
private theorem hasSum_log_det_one_sub_genericMatrix :
    HasSum (fun k : ℕ ↦
        -(((k + 1 : ℕ) : ℚ)⁻¹ • ((genericMatrix (S := S) (n := n)) ^ (k + 1)).trace))
      (NormedSpace.log (1 - genericMatrix (S := S) (n := n)).det) := by
  -- The image of the logarithm under `x ↦ X x` is the formal logarithm of `det (1 - X Y)`.
  have hlog : scaleHom (NormedSpace.log (1 - genericMatrix (S := S) (n := n)).det) =
      PowerSeries.mk fun k ↦ (k : ℚ)⁻¹ • -((genericMatrix (S := S) (n := n)) ^ k).trace := by
    have h0 := isTopologicallyNilpotent_det_one_sub_genericMatrix_sub_one (S := S) (n := n)
    have h1 := IsTopologicallyNilpotent.map_log h0 _ (continuous_scaleHom (S := S))
    rw [h1, scaleHom_det_one_sub_genericMatrix,
      PowerSeries.WithPiTopology.log_eq_logOf (Matrix.constantCoeff_coe_charpolyRev _),
      Matrix.logOf_charpolyRev]
  -- Compare coefficients: `tr (Yᵏ)` is homogeneous of degree `k`, so only the term `k = |d|`
  -- contributes to the coefficient of `xᵈ`.
  rw [MvPowerSeries.WithPiTopology.hasSum_iff_hasSum_coeff]
  intro d
  have hd := coeff_coeff_scaleHom (NormedSpace.log (1 - genericMatrix (S := S) (n := n)).det)
    d.degree d
  simp only [↓reduceIte, hlog, PowerSeries.coeff_mk] at hd
  rw [← hd]
  have hzero (k : ℕ) (hk : d.degree ≠ k + 1) :
      MvPowerSeries.coeff d (-(((k + 1 : ℕ) : ℚ)⁻¹ •
        ((genericMatrix (S := S) (n := n)) ^ (k + 1)).trace)) = 0 := by
    rw [map_neg, map_rat_smul, coeff_eq_zero_of_scaleHom_eq
      (scaleHom_trace_genericMatrix_pow (k + 1)) hk, smul_zero, neg_zero]
  rcases hdeg : d.degree with _ | j
  · simpa using hasSum_zero.congr_fun fun k ↦ hzero k (by omega)
  · convert hasSum_single j fun k hk ↦ hzero k (by omega) using 1
    simp [map_neg, map_rat_smul]

end Generic

/-! ### Evaluation at a matrix with topologically nilpotent entries -/

variable {n : Type*} [Fintype n] {A : Matrix n n S}

omit [UniformSpace S] [IsUniformAddGroup S] [IsTopologicalRing S] [IsLinearTopology S S]
  [T2Space S] [CompleteSpace S] [Fintype n] in
private theorem hasEval_entries [TopologicalSpace S] [Finite n]
    (hA : ∀ i j, IsTopologicallyNilpotent (A i j)) :
    MvPowerSeries.HasEval fun s : n × n ↦ A s.1 s.2 where
  hpow s := hA s.1 s.2
  tendsto_zero := by simp [Filter.cofinite_eq_bot]

/-- Evaluation of power series in the `n × n` entries at the entries of `A`. -/
private def evalHom (hA : ∀ i j, IsTopologicallyNilpotent (A i j)) :
    MvPowerSeries (n × n) S →+* S :=
  MvPowerSeries.eval₂Hom (φ := RingHom.id S) continuous_id (hasEval_entries hA)

private theorem continuous_evalHom (hA : ∀ i j, IsTopologicallyNilpotent (A i j)) :
    Continuous (evalHom hA) := by
  rw [evalHom, MvPowerSeries.coe_eval₂Hom]
  exact MvPowerSeries.continuous_eval₂ continuous_id (hasEval_entries hA)

private theorem map_genericMatrix_evalHom (hA : ∀ i j, IsTopologicallyNilpotent (A i j)) :
    (genericMatrix (S := S) (n := n)).map (evalHom hA) = A := by
  ext i j
  simp [genericMatrix, evalHom, MvPowerSeries.coe_eval₂Hom, MvPowerSeries.eval₂_X]

variable [DecidableEq n]

private theorem evalHom_det_one_sub_genericMatrix (hA : ∀ i j, IsTopologicallyNilpotent (A i j)) :
    evalHom hA (1 - genericMatrix (S := S) (n := n)).det = (1 - A).det := by
  rw [RingHom.map_det, RingHom.mapMatrix_apply, Matrix.map_sub,
    Matrix.map_one _ (map_zero _) (map_one _), map_genericMatrix_evalHom]
  exact map_sub _

variable [Algebra ℚ S]

/-- **The logarithm of `det (1 - A)`.** For a square matrix `A` with topologically nilpotent
entries over a complete, separated, linearly topologized commutative `ℚ`-algebra, the logarithm
of `det (1 - A)` is `-∑ₖ tr (Aᵏ⁺¹) / (k + 1)`. -/
theorem hasSum_log_det_one_sub (hA : ∀ i j, IsTopologicallyNilpotent (A i j)) :
    HasSum (fun k : ℕ ↦ -(((k + 1 : ℕ) : ℚ)⁻¹ • (A ^ (k + 1)).trace))
      (NormedSpace.log (1 - A).det) := by
  have h0 := isTopologicallyNilpotent_det_one_sub_genericMatrix_sub_one (S := S) (n := n)
  have h1 := IsTopologicallyNilpotent.map_log h0 _ (continuous_evalHom hA)
  have h := hasSum_log_det_one_sub_genericMatrix.map (evalHom hA) (continuous_evalHom hA)
  rw [h1, evalHom_det_one_sub_genericMatrix hA] at h
  refine h.congr_fun fun k ↦ ?_
  rw [Function.comp_apply, map_neg, map_rat_smul, ← AddMonoidHom.coe_ofClass,
    AddMonoidHom.map_trace, AddMonoidHom.coe_ofClass, Matrix.map_pow, map_genericMatrix_evalHom]

/-- **The trace–determinant identity.** For a square matrix `A` with topologically nilpotent
entries over a complete, separated, linearly topologized commutative `ℚ`-algebra,
`exp (∑ₖ tr (Aᵏ⁺¹) / (k + 1))` is the inverse of `det (1 - A)`. -/
theorem exp_tsum_trace_mul_det_one_sub (hA : ∀ i j, IsTopologicallyNilpotent (A i j)) :
    NormedSpace.exp (∑' k : ℕ, ((k + 1 : ℕ) : ℚ)⁻¹ • (A ^ (k + 1)).trace) * (1 - A).det = 1 := by
  set u := (1 - A).det
  have hu := isTopologicallyNilpotent_det_one_sub_sub_one hA
  have hsum : HasSum (fun k : ℕ ↦ ((k + 1 : ℕ) : ℚ)⁻¹ • (A ^ (k + 1)).trace)
      (-NormedSpace.log u) := by
    simpa using (hasSum_log_det_one_sub hA).neg
  rw [hsum.tsum_eq]
  -- `exp (-log u) * u = exp (-log u) * exp (log u) = 1`.
  calc NormedSpace.exp (-NormedSpace.log u) * u
      = NormedSpace.exp (-NormedSpace.log u) * NormedSpace.exp (NormedSpace.log u) := by
        rw [hu.exp_log]
    _ = 1 := by rw [← hu.log.neg.exp_add hu.log, neg_add_cancel, NormedSpace.exp_zero]

end Matrix

namespace IsTopologicallyNilpotent

variable [Algebra ℚ S] {a : S}

/-- **The logarithm of `det (1 - a B)`.** For a square matrix `B` over a commutative ring `K`
with an algebra map to `S` and a topologically nilpotent `a`, the logarithm of
`det (1 - a B)` is `-∑ₖ tr (Bᵏ⁺¹) aᵏ⁺¹ / (k + 1)`. -/
theorem hasSum_log_aeval_charpolyRev {K : Type*} [CommRing K] [Algebra K S] {n : Type*}
    [Fintype n] [DecidableEq n] (ha : IsTopologicallyNilpotent a) (B : Matrix n n K) :
    HasSum (fun k : ℕ ↦ -(((k + 1 : ℕ) : ℚ)⁻¹ • ((B ^ (k + 1)).trace • a ^ (k + 1))))
      (NormedSpace.log (aeval a B.charpolyRev)) := by
  set A := a • B.map (algebraMap K S)
  have hA (i j : n) : IsTopologicallyNilpotent (A i j) := by
    simpa [A] using ha.mul_right (algebraMap K S (B i j))
  have hdet : aeval a B.charpolyRev = (1 - A).det := by
    rw [Matrix.charpolyRev, AlgHom.map_det, AlgHom.mapMatrix_apply, Matrix.map_sub,
      Matrix.map_one _ (map_zero _) (map_one _)]
    · congr 2
      ext i j
      simpa [A, aeval_C] using mul_comm _ _
    · exact map_sub _
  rw [hdet]
  refine (Matrix.hasSum_log_det_one_sub hA).congr_fun fun k ↦ ?_
  have htr : (A ^ (k + 1)).trace = (B ^ (k + 1)).trace • a ^ (k + 1) := by
    rw [_root_.smul_pow, Matrix.trace_smul, ← Matrix.map_pow,
      ← AddMonoidHom.coe_ofClass (algebraMap K S), ← AddMonoidHom.map_trace,
      AddMonoidHom.coe_ofClass, smul_eq_mul, Algebra.smul_def, mul_comm]
  rw [htr]

end IsTopologicallyNilpotent
