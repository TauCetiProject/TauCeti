/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.LinearAlgebra.Charpoly.Basic
public import Mathlib.RingTheory.PowerBasis
public import TauCeti.Algebra.MvPolynomial.Equiv
public import TauCeti.RingTheory.MvPolynomial.ZeroDimensional.Multiplicity
public import TauCeti.RingTheory.MvPolynomial.ZeroDimensional.TraceForm
import Mathlib.RingTheory.Artinian.Ring
import Mathlib.RingTheory.Trace.Basic
import TauCeti.RingTheory.MvPolynomial.ZeroDimensional.Monogenic
import TauCeti.RingTheory.PowerBasis

/-!
# Zero-dimensional ideals in one variable

Let `K` be a field and `σ` a type with a single element, so that `MvPolynomial σ K` is the
polynomial ring in one variable `x`, identified with `K[T]` by `MvPolynomial.uniqueAlgEquiv`. A
nonzero `f` corresponds to the univariate polynomial `p = uniqueAlgEquiv K σ f`, and the quotient
`A = MvPolynomial σ K ⧸ (f)` is `AdjoinRoot p` (`MvPolynomial.quotientSpanAlgEquivAdjoinRoot`).
In this case every invariant of a zero-dimensional ideal can be read off `p`.

## Main results

* `MvPolynomial.quotientSpanPowerBasis`: the power basis `1, x, …, x ^ (d - 1)` of `A`, with
  `d` the degree of `p`; so `A` is finite-dimensional
  (`MvPolynomial.moduleFinite_quotient_span_singleton`) of dimension `d`
  (`MvPolynomial.finrank_quotient_span_singleton`).
* `MvPolynomial.minpoly_mk_X_span_singleton`: the minimal polynomial of the class `x` is `p`
  divided by its leading coefficient.
* `MvPolynomial.charpoly_lmul_mk_X_span_singleton`: so is the characteristic polynomial of
  multiplication by `x`, the companion matrix of `p`.
* `MvPolynomial.zeroLocus_span_singleton`: the points of `(f)` with coordinates in an extension
  of `K` are the roots of `p`.
* `MvPolynomial.pointMultiplicity_span_singleton`: the multiplicity of a point `a` is the
  multiplicity of `a` as a root of `p`, and `0` when `a` is not a root; this holds for `f = 0`
  too, as the local ring of `K[x]` at a point is infinite-dimensional.

These make the theorems on multiplicities and multiplication maps explicit. For
`(x ^ 2 * (x - 1))` the multiplicities are `2` at `0`, `1` at `1` and `0` elsewhere
(`TauCeti.pointMultiplicity_span_X_sq_mul_X_sub_one_zero` and its neighbours), multiplication by
`x` has characteristic polynomial `X ^ 2 * (X - 1)` and trace `1 = 2 · 0 + 1 · 1`, as
Stickelberger's formula `MvPolynomial.charpoly_lmul_eq_finprod` predicts, and over `ℝ` the trace
form has signature `2`, the number of real points, although `dim A = 3`: the count of real
solutions `Ideal.signature_traceFormOf` ignores multiplicities. For `(x - b)`, for instance
`(x - 2)`, the algebra is `K`, the point `b` has multiplicity `1`, and multiplication by `x` has
characteristic polynomial `X - C b`: Mathlib's `LinearMap.charpoly` is the monic `det (X - m_x)`,
not `det (m_x - X) = C b - X`.

## References

* D. A. Cox, *Stickelberger and the Eigenvalue Theorem*, arXiv:2007.12573, Theorem 1.2 and
  formulas (1.2) and (1.3).
* B. Sturmfels, *Solving Systems of Polynomial Equations*, CBMS Regional Conference Series in
  Mathematics 97, AMS, 2002, §2.3 (companion matrices) and Theorem 2.8 (the count of real
  solutions).
-/

public section

namespace MvPolynomial

variable {σ K : Type*} [Field K] [Unique σ] {f : MvPolynomial σ K}

/-- In one variable, `quotientSpanAlgEquivAdjoinRoot` sends the class of the variable to the
root. -/
private theorem quotientSpanAlgEquivAdjoinRoot_mk_X (f : MvPolynomial σ K) :
    quotientSpanAlgEquivAdjoinRoot f (Ideal.Quotient.mk _ (X default)) = AdjoinRoot.root _ := by
  simp [AdjoinRoot.mk_X]

/-- `MvPolynomial.uniqueAlgEquiv` sends `x - b` to the univariate `X - C b`. -/
private theorem uniqueAlgEquiv_X_sub_C (b : K) :
    uniqueAlgEquiv K σ (X default - C b) = Polynomial.X - Polynomial.C b := by
  rw [map_sub]
  simp

private theorem X_sub_C_ne_zero (b : K) : (X default - C b : MvPolynomial σ K) ≠ 0 := by
  rw [← map_ne_zero_iff _ (uniqueAlgEquiv K σ).injective, uniqueAlgEquiv_X_sub_C]
  exact Polynomial.X_sub_C_ne_zero b

/-- In one variable, the power basis `1, x, …, x ^ (d - 1)` of `MvPolynomial σ K ⧸ (f)`, `f ≠ 0`,
where `x` is the class of the variable and `d` the degree of `uniqueAlgEquiv K σ f`. -/
noncomputable def quotientSpanPowerBasis (hf : f ≠ 0) :
    PowerBasis K (MvPolynomial σ K ⧸ Ideal.span {f}) :=
  (AdjoinRoot.powerBasis ((map_ne_zero_iff _ (uniqueAlgEquiv K σ).injective).2 hf)).map
    (quotientSpanAlgEquivAdjoinRoot f).symm

/-- The generator of `MvPolynomial.quotientSpanPowerBasis` is the class of the variable. -/
@[simp]
theorem quotientSpanPowerBasis_gen (hf : f ≠ 0) :
    (quotientSpanPowerBasis hf).gen = Ideal.Quotient.mk _ (X default) := by
  rw [quotientSpanPowerBasis, PowerBasis.map_gen, AdjoinRoot.powerBasis_gen,
    AlgEquiv.symm_apply_eq, quotientSpanAlgEquivAdjoinRoot_mk_X]

/-- The dimension of `MvPolynomial.quotientSpanPowerBasis` is the degree of
`uniqueAlgEquiv K σ f`. -/
@[simp]
theorem quotientSpanPowerBasis_dim (hf : f ≠ 0) :
    (quotientSpanPowerBasis hf).dim = (uniqueAlgEquiv K σ f).natDegree := by
  rw [quotientSpanPowerBasis, PowerBasis.map_dim, AdjoinRoot.powerBasis_dim]

/-- In one variable, the quotient by a nonzero principal ideal is finite-dimensional. -/
theorem moduleFinite_quotient_span_singleton (hf : f ≠ 0) :
    Module.Finite K (MvPolynomial σ K ⧸ Ideal.span {f}) :=
  (quotientSpanPowerBasis hf).finite

/-- In one variable, the quotient by `(f)` has dimension the degree of the univariate polynomial
`uniqueAlgEquiv K σ f`. For `f = 0` both sides are `0`. -/
theorem finrank_quotient_span_singleton (f : MvPolynomial σ K) :
    Module.finrank K (MvPolynomial σ K ⧸ Ideal.span {f}) = (uniqueAlgEquiv K σ f).natDegree :=
  (quotientSpanAlgEquivAdjoinRoot f).toLinearEquiv.finrank_eq.trans
    finrank_quotient_span_eq_natDegree

/-- In one variable, the minimal polynomial of the class `x` of the variable in
`MvPolynomial σ K ⧸ (f)`, `f ≠ 0`, is the univariate polynomial `uniqueAlgEquiv K σ f` divided by
its leading coefficient. -/
theorem minpoly_mk_X_span_singleton (hf : f ≠ 0) :
    minpoly K (Ideal.Quotient.mk (Ideal.span {f}) (X default)) =
      uniqueAlgEquiv K σ f * Polynomial.C (uniqueAlgEquiv K σ f).leadingCoeff⁻¹ := by
  rw [← minpoly.algEquiv_eq (quotientSpanAlgEquivAdjoinRoot f),
    quotientSpanAlgEquivAdjoinRoot_mk_X,
    AdjoinRoot.minpoly_root ((map_ne_zero_iff _ (uniqueAlgEquiv K σ).injective).2 hf)]

/-- In one variable, a finite-dimensional quotient `MvPolynomial σ K ⧸ (f)` has `f ≠ 0`: the
quotient by `0` is `K[x]`, of dimension `0` but nonzero. -/
private theorem ne_zero_of_moduleFinite [Module.Finite K (MvPolynomial σ K ⧸ Ideal.span {f})] :
    f ≠ 0 := by
  rintro rfl
  have h := finrank_quotient_span_singleton (σ := σ) (0 : MvPolynomial σ K)
  rw [map_zero, Polynomial.natDegree_zero, Module.finrank_eq_zero_iff_of_free,
    Ideal.Quotient.subsingleton_iff, Ideal.span_singleton_eq_top] at h
  exact not_isUnit_zero h

/-- **The companion matrix.** In one variable, the characteristic polynomial of multiplication by
the class `x` of the variable on a finite-dimensional quotient `MvPolynomial σ K ⧸ (f)` is the
univariate polynomial `uniqueAlgEquiv K σ f` divided by its leading coefficient. -/
theorem charpoly_lmul_mk_X_span_singleton [Module.Finite K (MvPolynomial σ K ⧸ Ideal.span {f})] :
    (Algebra.lmul K (MvPolynomial σ K ⧸ Ideal.span {f})
        (Ideal.Quotient.mk _ (X default))).charpoly =
      uniqueAlgEquiv K σ f * Polynomial.C (uniqueAlgEquiv K σ f).leadingCoeff⁻¹ := by
  have hf : f ≠ 0 := ne_zero_of_moduleFinite
  rw [← quotientSpanPowerBasis_gen hf, PowerBasis.charpoly_lmul_gen, quotientSpanPowerBasis_gen,
    minpoly_mk_X_span_singleton hf]

omit [Field K] in
/-- In one variable, the class of the variable generates every quotient of `MvPolynomial σ R` as
an `R`-algebra. -/
theorem aeval_mk_X_surjective {R : Type*} [CommRing R] (I : Ideal (MvPolynomial σ R)) :
    Function.Surjective (Polynomial.aeval (R := R) (Ideal.Quotient.mk I (X default))) := by
  intro y
  obtain ⟨g, rfl⟩ := Ideal.Quotient.mk_surjective y
  refine ⟨uniqueAlgEquiv R σ g, ?_⟩
  rw [← Ideal.Quotient.mkₐ_eq_mk R, Polynomial.aeval_algHom_apply]
  congr 1
  simpa [Polynomial.aeval_def] using (uniqueAlgEquiv R σ).symm_apply_apply g

variable (K) in
/-- In one variable, the points of `(f)` with coordinates in an extension `L` of `K` are the
roots in `L` of the univariate polynomial `uniqueAlgEquiv K σ f`. -/
theorem zeroLocus_span_singleton (L : Type*) [Field L] [Algebra K L] (f : MvPolynomial σ K) :
    zeroLocus L (Ideal.span {f}) =
      {a | Polynomial.aeval (a default) (uniqueAlgEquiv K σ f) = 0} := by
  ext a
  rw [zeroLocus_span, Set.mem_ofPred_eq, Set.mem_ofPred_eq, Set.forall_mem_singleton,
    Polynomial.aeval_def, eval₂_uniqueAlgEquiv, aeval_def]

/-- In one variable, every `a` has multiplicity `0` for the zero ideal: the local ring of
`MvPolynomial σ K` at `a` is a domain but not a field, so it is not finite-dimensional. -/
private theorem pointMultiplicity_span_zero (a : σ → K) :
    pointMultiplicity (Ideal.span {(0 : MvPolynomial σ K)}) a = 0 := by
  set 𝔪 : Ideal (MvPolynomial σ K) := vanishingIdeal K {a}
  let S := Localization.AtPrime 𝔪
  rw [pointMultiplicity_def, Ideal.span_singleton_eq_bot.2 rfl, Ideal.map_bot,
    ((Submodule.quotEquivOfEqBot _ rfl).restrictScalars K).finrank_eq]
  by_contra h
  have : Module.Finite K S := Module.finite_of_finrank_pos (Nat.pos_of_ne_zero h)
  have : IsArtinianRing S := IsArtinianRing.of_finite K S
  -- The image of `x - a` in the local ring is nonzero and lies in the maximal ideal, but a
  -- finite-dimensional local domain is a field.
  have hmem : algebraMap _ S (X default - C (a default)) ∈ IsLocalRing.maximalIdeal S :=
    (IsLocalization.AtPrime.to_map_mem_maximal_iff S 𝔪 _).2 (by
      simp [𝔪])
  have hne : algebraMap _ S (X default - C (a default)) ≠ 0 :=
    (map_ne_zero_iff _ (IsLocalization.injective S 𝔪.primeCompl_le_nonZeroDivisors)).2
      (X_sub_C_ne_zero _)
  obtain ⟨b, hb⟩ := (IsArtinianRing.isField_of_isReduced_of_isLocalRing S).mul_inv_cancel hne
  exact (IsLocalRing.mem_maximalIdeal _).1 hmem (.of_mul_eq_one _ hb)

/-- **Multiplicities in one variable.** The multiplicity of a point `a` of `(f)` is the
multiplicity of `a` as a root of the univariate polynomial `uniqueAlgEquiv K σ f`. Both are `0`
when `a` is not a point, and for `f = 0`. -/
theorem pointMultiplicity_span_singleton (f : MvPolynomial σ K) (a : σ → K) :
    pointMultiplicity (Ideal.span {f}) a =
      Polynomial.rootMultiplicity (a default) (uniqueAlgEquiv K σ f) := by
  rcases eq_or_ne f 0 with rfl | hf
  · rw [pointMultiplicity_span_zero, map_zero, Polynomial.rootMultiplicity_zero]
  by_cases ha : a ∈ zeroLocus K (Ideal.span {f})
  · have := moduleFinite_quotient_span_singleton hf
    rw [Ideal.pointMultiplicity_eq_rootMultiplicity_of_aeval_mk_surjective _
      (aeval_mk_X_surjective _) ha, minpoly_mk_X_span_singleton hf, mul_comm,
      Polynomial.rootMultiplicity_C_mul (inv_ne_zero (Polynomial.leadingCoeff_ne_zero.2
        ((map_ne_zero_iff _ (uniqueAlgEquiv K σ).injective).2 hf)))]
  · rw [pointMultiplicity_eq_zero_of_notMem ha, eq_comm, Polynomial.rootMultiplicity_eq_zero]
    rwa [zeroLocus_span_singleton, Set.mem_ofPred_eq, Polynomial.aeval_def, Algebra.algebraMap_self,
      Polynomial.eval₂_id] at ha

section XSubC

instance (b : K) : Module.Finite K (MvPolynomial σ K ⧸ Ideal.span {X default - C b}) :=
  moduleFinite_quotient_span_singleton (X_sub_C_ne_zero b)

/-- In one variable, the quotient by `(x - b)` is one-dimensional: it is `K`. -/
theorem finrank_quotient_span_X_sub_C (b : K) :
    Module.finrank K (MvPolynomial σ K ⧸ Ideal.span {X default - C b}) = 1 := by
  rw [finrank_quotient_span_singleton, uniqueAlgEquiv_X_sub_C, Polynomial.natDegree_X_sub_C]

/-- In one variable, the point `b` of `(x - b)` has multiplicity `1`, and every other point of `K`
has multiplicity `0`. -/
theorem pointMultiplicity_span_X_sub_C [DecidableEq K] (b : K) (a : σ → K) :
    pointMultiplicity (Ideal.span {X default - C b}) a = if a default = b then 1 else 0 := by
  rw [pointMultiplicity_span_singleton, uniqueAlgEquiv_X_sub_C,
    Polynomial.rootMultiplicity_X_sub_C]

/-- In one variable, multiplication by `x` on `K[x] ⧸ (x - b)` is multiplication by `b` on `K`,
with characteristic polynomial `X - C b`: Mathlib's `LinearMap.charpoly` is the monic
`det (X - m_x)`, while `det (m_x - X)` would be `C b - X`. -/
theorem charpoly_lmul_mk_X_span_X_sub_C (b : K) :
    (Algebra.lmul K (MvPolynomial σ K ⧸ Ideal.span {X default - C b})
        (Ideal.Quotient.mk _ (X default))).charpoly = Polynomial.X - Polynomial.C b := by
  rw [charpoly_lmul_mk_X_span_singleton, uniqueAlgEquiv_X_sub_C, Polynomial.leadingCoeff_X_sub_C,
    inv_one, map_one, mul_one]

end XSubC

end MvPolynomial

namespace TauCeti

open MvPolynomial

section XSqMulXSubOne

variable {K : Type*} [Field K]

/-- The univariate polynomial of `x ^ 2 * (x - 1)` is `X ^ 2 * (X - 1)`. -/
private theorem uniqueAlgEquiv_X_sq_mul_X_sub_one :
    uniqueAlgEquiv K Unit (X () ^ 2 * (X () - 1)) =
      (Polynomial.X - Polynomial.C 0) ^ 2 * (Polynomial.X - Polynomial.C 1) := by
  rw [map_mul, map_pow, map_sub, map_one]
  simp

private theorem X_sq_mul_X_sub_one_ne_zero :
    (X () ^ 2 * (X () - 1) : MvPolynomial Unit K) ≠ 0 := by
  rw [← map_ne_zero_iff _ (uniqueAlgEquiv K Unit).injective, uniqueAlgEquiv_X_sq_mul_X_sub_one]
  exact mul_ne_zero (pow_ne_zero _ (Polynomial.X_sub_C_ne_zero _)) (Polynomial.X_sub_C_ne_zero _)

/-- The point `0` of `(x ^ 2 * (x - 1))` has multiplicity `2`. -/
theorem pointMultiplicity_span_X_sq_mul_X_sub_one_zero :
    pointMultiplicity (Ideal.span {(X () ^ 2 * (X () - 1) : MvPolynomial Unit K)}) 0 = 2 := by
  rw [pointMultiplicity_span_singleton,
    uniqueAlgEquiv_X_sq_mul_X_sub_one, Polynomial.rootMultiplicity_mul
      (mul_ne_zero (pow_ne_zero _ (Polynomial.X_sub_C_ne_zero _))
        (Polynomial.X_sub_C_ne_zero _)), Pi.zero_apply,
    Polynomial.rootMultiplicity_X_sub_C_pow, Polynomial.rootMultiplicity_eq_zero (by simp)]

/-- The point `1` of `(x ^ 2 * (x - 1))` has multiplicity `1`. -/
theorem pointMultiplicity_span_X_sq_mul_X_sub_one_one :
    pointMultiplicity (Ideal.span {(X () ^ 2 * (X () - 1) : MvPolynomial Unit K)}) 1 = 1 := by
  rw [pointMultiplicity_span_singleton,
    uniqueAlgEquiv_X_sq_mul_X_sub_one, Polynomial.rootMultiplicity_mul
      (mul_ne_zero (pow_ne_zero _ (Polynomial.X_sub_C_ne_zero _))
        (Polynomial.X_sub_C_ne_zero _)), Pi.one_apply,
    Polynomial.rootMultiplicity_eq_zero (by simp), Polynomial.rootMultiplicity_X_sub_C_self]

/-- A point of `K` other than `0` and `1` has multiplicity `0` for `(x ^ 2 * (x - 1))`. -/
theorem pointMultiplicity_span_X_sq_mul_X_sub_one_of_ne {a : Unit → K} (h₀ : a () ≠ 0)
    (h₁ : a () ≠ 1) :
    pointMultiplicity (Ideal.span {(X () ^ 2 * (X () - 1) : MvPolynomial Unit K)}) a = 0 := by
  rw [pointMultiplicity_span_singleton,
    uniqueAlgEquiv_X_sq_mul_X_sub_one, Polynomial.rootMultiplicity_eq_zero]
  simp [h₀, sub_eq_zero, h₁]

instance : Module.Finite K
    (MvPolynomial Unit K ⧸ Ideal.span {(X () ^ 2 * (X () - 1) : MvPolynomial Unit K)}) :=
  moduleFinite_quotient_span_singleton X_sq_mul_X_sub_one_ne_zero

/-- Multiplication by `x` on `K[x] ⧸ (x ^ 2 * (x - 1))` has characteristic polynomial
`X ^ 2 * (X - 1)`. -/
theorem charpoly_lmul_mk_X_span_X_sq_mul_X_sub_one :
    (Algebra.lmul K (MvPolynomial Unit K ⧸ Ideal.span {X () ^ 2 * (X () - 1)})
        (Ideal.Quotient.mk _ (X ()))).charpoly =
      (Polynomial.X ^ 2 * (Polynomial.X - 1) : Polynomial K) := by
  rw [charpoly_lmul_mk_X_span_singleton, uniqueAlgEquiv_X_sq_mul_X_sub_one,
    (((Polynomial.monic_X_sub_C 0).pow 2).mul (Polynomial.monic_X_sub_C 1)).leadingCoeff]
  simp

/-- The quotient `K[x] ⧸ (x ^ 2 * (x - 1))` has dimension `3`. -/
theorem finrank_quotient_span_X_sq_mul_X_sub_one :
    Module.finrank K
      (MvPolynomial Unit K ⧸ Ideal.span {(X () ^ 2 * (X () - 1) : MvPolynomial Unit K)}) = 3 := by
  rw [finrank_quotient_span_singleton, uniqueAlgEquiv_X_sq_mul_X_sub_one,
    Polynomial.natDegree_mul (pow_ne_zero _ (Polynomial.X_sub_C_ne_zero _))
      (Polynomial.X_sub_C_ne_zero _), Polynomial.natDegree_pow, Polynomial.natDegree_X_sub_C,
    Polynomial.natDegree_X_sub_C]

/-- Multiplication by `x` on `K[x] ⧸ (x ^ 2 * (x - 1))` has trace `1`, which is `2 · 0 + 1 · 1`,
the sum of the points weighted by their multiplicities. -/
theorem trace_mk_X_span_X_sq_mul_X_sub_one :
    Algebra.trace K
      (MvPolynomial Unit K ⧸ Ideal.span {(X () ^ 2 * (X () - 1) : MvPolynomial Unit K)})
      (Ideal.Quotient.mk _ (X ())) = 1 := by
  have := Module.nontrivial_of_finrank_pos (R := K)
    (finrank_quotient_span_X_sq_mul_X_sub_one (K := K) ▸ three_pos)
  have h₁ : (Polynomial.X - 1 : Polynomial K).Monic := by
    simpa using Polynomial.monic_X_sub_C (1 : K)
  rw [← quotientSpanPowerBasis_gen X_sq_mul_X_sub_one_ne_zero,
    PowerBasis.trace_gen_eq_nextCoeff_minpoly, ← PowerBasis.charpoly_lmul_gen,
    quotientSpanPowerBasis_gen, charpoly_lmul_mk_X_span_X_sq_mul_X_sub_one,
    Polynomial.Monic.nextCoeff_mul (Polynomial.monic_X_pow 2) h₁,
    Polynomial.Monic.nextCoeff_pow Polynomial.monic_X]
  have hX : (Polynomial.X : Polynomial K).nextCoeff = 0 := by
    simpa using Polynomial.nextCoeff_X_sub_C (0 : K)
  have hX₁ : (Polynomial.X - 1 : Polynomial K).nextCoeff = -1 := by
    simpa using Polynomial.nextCoeff_X_sub_C (1 : K)
  simp [hX, hX₁]

end XSqMulXSubOne

/-- The real points of `(x ^ 2 * (x - 1))` are `0` and `1`. -/
private theorem zeroLocus_span_X_sq_mul_X_sub_one :
    zeroLocus ℝ (Ideal.span {(X () ^ 2 * (X () - 1) : MvPolynomial Unit ℝ)}) = {0, 1} := by
  ext a
  rw [zeroLocus_span_singleton, uniqueAlgEquiv_X_sq_mul_X_sub_one]
  simp [funext_iff, Unique.forall_iff, sub_eq_zero]

/-- **Multiplicities are not counted by the real trace form.** Over `ℝ` the trace form of `h = 1`
on `ℝ[x] ⧸ (x ^ 2 * (x - 1))` has signature `2`, the number of real points `0` and `1`, while
the quotient has dimension `3` (`TauCeti.finrank_quotient_span_X_sq_mul_X_sub_one`), the number
of points counted with multiplicity. -/
theorem signature_traceFormOf_span_X_sq_mul_X_sub_one :
    (sigPos ((Ideal.span {(X () ^ 2 * (X () - 1) : MvPolynomial Unit ℝ)}).traceFormOf
        1).toQuadraticMap : ℤ) -
      sigNeg ((Ideal.span {(X () ^ 2 * (X () - 1) : MvPolynomial Unit ℝ)}).traceFormOf
        1).toQuadraticMap = 2 := by
  rw [Ideal.signature_traceFormOf, zeroLocus_span_X_sq_mul_X_sub_one]
  simp only [map_one, zero_lt_one, Set.sep_true, show ¬(1 : ℝ) < 0 by norm_num, Set.sep_false,
    Set.ncard_pair (zero_ne_one (α := Unit → ℝ)), Set.ncard_empty]
  norm_num

end TauCeti
