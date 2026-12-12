/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.LinearAlgebra.Charpoly.Basic
public import TauCeti.Algebra.MvPolynomial.Equiv
import Mathlib.RingTheory.Polynomial.Quotient
import TauCeti.RingTheory.AdjoinRoot.Minpoly
import TauCeti.RingTheory.PowerBasis

/-!
# Principal quotients of a polynomial ring in one variable

For a single variable, `MvPolynomial.quotientSpanAlgEquivAdjoinRoot` identifies the quotient by
`(f)` with `AdjoinRoot p`, where `p = MvPolynomial.uniqueAlgEquiv R σ f`.

## Main results

* `MvPolynomial.quotientSpanPowerBasisOfMonic` and `MvPolynomial.quotientSpanPowerBasis` transport
  Mathlib's power basis of `AdjoinRoot` for monic generators over a ring and nonzero generators
  over a field. In both cases the basis consists of powers of the variable class.
* `MvPolynomial.moduleFinite_quotient_span_singleton_iff` characterizes finiteness over a field.
* `MvPolynomial.minpoly_mk_X_span_singleton` and
  `MvPolynomial.charpoly_lmul_mk_X_span_singleton` identify the minimal polynomial of the variable
  class and the characteristic polynomial of multiplication by it with the normalized generator.
* `TauCeti.quotientSpanXSubCAlgEquiv` identifies the linear quotient with the base ring by
  evaluation.

The constructions use Mathlib's `AdjoinRoot.powerBasis'`, `AdjoinRoot.minpoly_root`,
`finrank_quotient_span_eq_natDegree` and `Polynomial.quotientSpanXSubCAlgEquiv`, and Tau Ceti's
`AdjoinRoot.minpoly_root_of_monic` and `PowerBasis.charpoly_lmul_gen`.
-/

public section

namespace MvPolynomial

variable {σ R : Type*} [Unique σ] [CommRing R]

/-- For a monic univariate generator, the quotient has a power basis whose generator is
the variable class. -/
noncomputable def quotientSpanPowerBasisOfMonic (f : MvPolynomial σ R)
    (hf : (uniqueAlgEquiv R σ f).Monic) : PowerBasis R (MvPolynomial σ R ⧸ Ideal.span {f}) :=
  (AdjoinRoot.powerBasis' hf).map (quotientSpanAlgEquivAdjoinRoot f).symm

/-- The generator of the monic quotient's power basis is the variable class. -/
@[simp]
theorem quotientSpanPowerBasisOfMonic_gen (f : MvPolynomial σ R)
    (hf : (uniqueAlgEquiv R σ f).Monic) :
    (f.quotientSpanPowerBasisOfMonic hf).gen = Ideal.Quotient.mk _ (X default) := by
  rw [quotientSpanPowerBasisOfMonic, PowerBasis.map_gen, AdjoinRoot.powerBasis'_gen,
    AlgEquiv.symm_apply_eq, quotientSpanAlgEquivAdjoinRoot_mk_X]

/-- The dimension of the monic quotient's power basis is the degree of the generator. -/
@[simp]
theorem quotientSpanPowerBasisOfMonic_dim (f : MvPolynomial σ R)
    (hf : (uniqueAlgEquiv R σ f).Monic) :
    (f.quotientSpanPowerBasisOfMonic hf).dim = (uniqueAlgEquiv R σ f).natDegree := by
  rw [quotientSpanPowerBasisOfMonic, PowerBasis.map_dim, AdjoinRoot.powerBasis'_dim]

/-- The coordinates of a polynomial class are the coefficients of its univariate remainder. -/
theorem quotientSpanPowerBasisOfMonic_repr_mk (f : MvPolynomial σ R)
    (hf : (uniqueAlgEquiv R σ f).Monic) (g : MvPolynomial σ R)
    (i : Fin (f.quotientSpanPowerBasisOfMonic hf).dim) :
    (f.quotientSpanPowerBasisOfMonic hf).basis.repr (Ideal.Quotient.mk _ g) i =
      (uniqueAlgEquiv R σ g %ₘ uniqueAlgEquiv R σ f).coeff i := by
  let j : Fin (uniqueAlgEquiv R σ f).natDegree := ⟨i.val, i.isLt⟩
  -- Unfold the transported basis coordinates; the source index has the same value and bound.
  -- This exposes AdjoinRoot's remainder-coordinate formula without expanding its linear maps.
  change (AdjoinRoot.powerBasisAux' hf).repr
    (quotientSpanAlgEquivAdjoinRoot f (Ideal.Quotient.mk _ g)) j = _
  rw [quotientSpanAlgEquivAdjoinRoot_mk, AdjoinRoot.powerBasisAux'_repr_apply_to_fun,
    AdjoinRoot.modByMonicHom_mk]

/-- The quotient by a monic univariate generator has rank equal to its degree. -/
theorem finrank_quotient_span_singleton_of_monic [StrongRankCondition R] (f : MvPolynomial σ R)
    (hf : (uniqueAlgEquiv R σ f).Monic) :
    Module.finrank R (MvPolynomial σ R ⧸ Ideal.span {f}) = (uniqueAlgEquiv R σ f).natDegree := by
  exact (f.quotientSpanPowerBasisOfMonic hf).finrank.trans
    (quotientSpanPowerBasisOfMonic_dim f hf)

/-- A monic generator is the minimal polynomial of the variable class. -/
theorem minpoly_mk_X_span_singleton_of_monic (f : MvPolynomial σ R)
    (hf : (uniqueAlgEquiv R σ f).Monic) :
    minpoly R (Ideal.Quotient.mk (Ideal.span {f}) (X default)) = uniqueAlgEquiv R σ f := by
  rw [← minpoly.algEquiv_eq (quotientSpanAlgEquivAdjoinRoot f),
    quotientSpanAlgEquivAdjoinRoot_mk_X]
  exact AdjoinRoot.minpoly_root_of_monic hf

/-- The characteristic polynomial of multiplication by the variable class in a monic quotient
is its generator. -/
theorem charpoly_lmul_mk_X_span_singleton_of_monic (f : MvPolynomial σ R)
    [Module.Free R (MvPolynomial σ R ⧸ Ideal.span {f})]
    [Module.Finite R (MvPolynomial σ R ⧸ Ideal.span {f})]
    (hf : (uniqueAlgEquiv R σ f).Monic) :
    (Algebra.lmul R (MvPolynomial σ R ⧸ Ideal.span {f})
        (Ideal.Quotient.mk _ (X default))).charpoly = uniqueAlgEquiv R σ f := by
  simpa only [quotientSpanPowerBasisOfMonic_gen, minpoly_mk_X_span_singleton_of_monic f hf]
    using (f.quotientSpanPowerBasisOfMonic hf).charpoly_lmul_gen

variable {K : Type*} [Field K]

private noncomputable def quotientSpanAlgEquivMonic (f : MvPolynomial σ K) (hf : f ≠ 0) :
    (MvPolynomial σ K ⧸ Ideal.span {f}) ≃ₐ[K]
      AdjoinRoot (uniqueAlgEquiv K σ f * Polynomial.C (uniqueAlgEquiv K σ f).leadingCoeff⁻¹) :=
  (quotientSpanAlgEquivAdjoinRoot f).trans <| AdjoinRoot.algEquivOfAssociated K _ _
    (associated_mul_unit_right _ _ <| (inv_ne_zero <| Polynomial.leadingCoeff_ne_zero.mpr
      (EmbeddingLike.map_ne_zero_iff.mpr hf)).isUnit.map Polynomial.C)

/-- For a nonzero generator over a field, the quotient has a power basis whose generator is
the variable class. -/
noncomputable def quotientSpanPowerBasis (f : MvPolynomial σ K) (hf : f ≠ 0) :
    PowerBasis K (MvPolynomial σ K ⧸ Ideal.span {f}) :=
  (AdjoinRoot.powerBasis' (Polynomial.monic_mul_leadingCoeff_inv
    (EmbeddingLike.map_ne_zero_iff.mpr hf))).map
    (quotientSpanAlgEquivMonic f hf).symm

/-- The generator of the quotient's power basis is the variable class. -/
@[simp]
theorem quotientSpanPowerBasis_gen (f : MvPolynomial σ K) (hf : f ≠ 0) :
    (f.quotientSpanPowerBasis hf).gen = Ideal.Quotient.mk _ (X default) := by
  rw [quotientSpanPowerBasis, PowerBasis.map_gen, AdjoinRoot.powerBasis'_gen,
    AlgEquiv.symm_apply_eq, quotientSpanAlgEquivMonic, AlgEquiv.trans_apply,
    quotientSpanAlgEquivAdjoinRoot_mk_X, AdjoinRoot.algEquivOfAssociated_root]

/-- The dimension of the quotient's power basis is the degree of the generator. -/
@[simp]
theorem quotientSpanPowerBasis_dim (f : MvPolynomial σ K) (hf : f ≠ 0) :
    (f.quotientSpanPowerBasis hf).dim = (uniqueAlgEquiv K σ f).natDegree := by
  rw [quotientSpanPowerBasis, PowerBasis.map_dim, AdjoinRoot.powerBasis'_dim,
    Polynomial.natDegree_mul_C (inv_ne_zero (Polynomial.leadingCoeff_ne_zero.mpr
      (EmbeddingLike.map_ne_zero_iff.mpr hf)))]

/-- The coordinates of a polynomial class are the coefficients of the univariate remainder
modulo the monic normalization of the generator. -/
theorem quotientSpanPowerBasis_repr_mk (f : MvPolynomial σ K) (hf : f ≠ 0) (g : MvPolynomial σ K)
    (i : Fin (f.quotientSpanPowerBasis hf).dim) :
    (f.quotientSpanPowerBasis hf).basis.repr (Ideal.Quotient.mk _ g) i =
      (uniqueAlgEquiv K σ g %ₘ
        (uniqueAlgEquiv K σ f * Polynomial.C (uniqueAlgEquiv K σ f).leadingCoeff⁻¹)).coeff i := by
  let p := uniqueAlgEquiv K σ f
  let j : Fin (p * Polynomial.C p.leadingCoeff⁻¹).natDegree := ⟨i.val, i.isLt⟩
  -- As in the monic case, unfold the transported coordinates and their definitionally equal
  -- Fin index so that AdjoinRoot's remainder-coordinate formula applies.
  change (AdjoinRoot.powerBasisAux' _).repr
    (quotientSpanAlgEquivMonic f hf (Ideal.Quotient.mk _ g)) j = _
  rw [AdjoinRoot.powerBasisAux'_repr_apply_to_fun, quotientSpanAlgEquivMonic, AlgEquiv.trans_apply,
    quotientSpanAlgEquivAdjoinRoot_mk]
  let q := p * Polynomial.C p.leadingCoeff⁻¹
  have he (h : Associated p q) :
      (AdjoinRoot.algEquivOfAssociated K p q h).toAlgHom.comp (AdjoinRoot.mkₐ p) =
        AdjoinRoot.mkₐ q := by
    apply Polynomial.algHom_ext
    simp [AdjoinRoot.mk_X]
  have hm (h : Associated p q) (g' : Polynomial K) :
      AdjoinRoot.algEquivOfAssociated K p q h (AdjoinRoot.mk p g') = AdjoinRoot.mk q g' :=
    DFunLike.congr_fun (he h) g'
  rw [hm, AdjoinRoot.modByMonicHom_mk]

/-- Over a field the principal quotient is finite-dimensional exactly when its generator is
nonzero. At zero the quotient is the full univariate polynomial ring. -/
theorem moduleFinite_quotient_span_singleton_iff (f : MvPolynomial σ K) :
    Module.Finite K (MvPolynomial σ K ⧸ Ideal.span {f}) ↔ f ≠ 0 := by
  refine ⟨fun h hf ↦ ?_, fun hf ↦ (f.quotientSpanPowerBasis hf).finite⟩
  subst f
  rw [Ideal.span_singleton_eq_bot.mpr rfl] at h
  exact Polynomial.not_finite (Module.Finite.equiv
    ((AlgEquiv.quotientBot K (MvPolynomial σ K)).trans (uniqueAlgEquiv K σ)).toLinearEquiv)

/-- Over a field the quotient's `Module.finrank` is the generator's univariate degree.
For `f = 0` the quotient is infinite-dimensional and
`Module.finrank` returns `0` by convention. -/
theorem finrank_quotient_span_singleton (f : MvPolynomial σ K) :
    Module.finrank K (MvPolynomial σ K ⧸ Ideal.span {f}) = (uniqueAlgEquiv K σ f).natDegree := by
  rw [(quotientSpanAlgEquivAdjoinRoot f).toLinearEquiv.finrank_eq]
  -- AdjoinRoot is the polynomial quotient by the generator; exposing that definition lets
  -- the quotient finrank theorem apply uniformly, including when the generator is zero.
  unfold AdjoinRoot
  exact finrank_quotient_span_eq_natDegree

/-- Over a field the minimal polynomial of the variable class is the generator divided by
its leading coefficient. At zero the variable is transcendental
and the minimal polynomial is zero. -/
theorem minpoly_mk_X_span_singleton (f : MvPolynomial σ K) :
    minpoly K (Ideal.Quotient.mk (Ideal.span {f}) (X default)) =
      uniqueAlgEquiv K σ f * Polynomial.C (uniqueAlgEquiv K σ f).leadingCoeff⁻¹ := by
  rw [← minpoly.algEquiv_eq (quotientSpanAlgEquivAdjoinRoot f),
    quotientSpanAlgEquivAdjoinRoot_mk_X]
  rcases eq_or_ne f 0 with rfl | hf
  · simp only [map_zero, zero_mul]
    exact eq_zero_of_zero_dvd (AdjoinRoot.mk_eq_zero.mp <| (AdjoinRoot.aeval_eq _).symm.trans
      (minpoly.aeval K (AdjoinRoot.root 0)))
  · exact AdjoinRoot.minpoly_root (EmbeddingLike.map_ne_zero_iff.mpr hf)

/-- In a finite-dimensional principal quotient over a field, the characteristic polynomial of
multiplication by the variable class is the normalized generator. -/
theorem charpoly_lmul_mk_X_span_singleton (f : MvPolynomial σ K)
    [Module.Finite K (MvPolynomial σ K ⧸ Ideal.span {f})] :
    (Algebra.lmul K (MvPolynomial σ K ⧸ Ideal.span {f})
        (Ideal.Quotient.mk _ (X default))).charpoly =
      uniqueAlgEquiv K σ f * Polynomial.C (uniqueAlgEquiv K σ f).leadingCoeff⁻¹ := by
  have hf := (f.moduleFinite_quotient_span_singleton_iff).mp inferInstance
  simpa only [quotientSpanPowerBasis_gen, minpoly_mk_X_span_singleton] using
    (f.quotientSpanPowerBasis hf).charpoly_lmul_gen

end MvPolynomial

namespace TauCeti

open MvPolynomial

variable {σ R : Type*} [Unique σ] [CommRing R]

/-- Evaluation at `b` identifies the one-variable quotient by `(x - b)` with the base ring. -/
noncomputable def quotientSpanXSubCAlgEquiv (b : R) :
    (MvPolynomial σ R ⧸ Ideal.span {X default - C b}) ≃ₐ[R] R :=
  (Ideal.quotientEquivAlg _ _ (uniqueAlgEquiv R σ) (by
    rw [Ideal.map_span, Set.image_singleton, RingHom.coe_coe, uniqueAlgEquiv_X_sub_C])).trans
    (Polynomial.quotientSpanXSubCAlgEquiv b)

/-- The evaluation equivalence sends a polynomial class to its value at `b`. -/
@[simp]
theorem quotientSpanXSubCAlgEquiv_mk (b : R) (g : MvPolynomial σ R) :
    quotientSpanXSubCAlgEquiv b (Ideal.Quotient.mk _ g) = MvPolynomial.eval (fun _ ↦ b) g := by
  rw [quotientSpanXSubCAlgEquiv, AlgEquiv.trans_apply, Ideal.quotientEquivAlg_mk,
    Polynomial.quotientSpanXSubCAlgEquiv_mk]
  exact eval_uniqueAlgEquiv (fun _ ↦ b) g

/-- The inverse evaluation equivalence sends a scalar to its class in the quotient. -/
@[simp]
theorem quotientSpanXSubCAlgEquiv_symm_apply (b y : R) :
    (quotientSpanXSubCAlgEquiv (σ := σ) b).symm y = algebraMap R _ y :=
  (quotientSpanXSubCAlgEquiv (σ := σ) b).symm.commutes y

/-- The quotient by `(x - b)` is a finite module over the base ring. -/
instance (b : R) : Module.Finite R (MvPolynomial σ R ⧸ Ideal.span {X default - C b}) :=
  .equiv (quotientSpanXSubCAlgEquiv (σ := σ) b).symm.toLinearEquiv

/-- The quotient by `(x - b)` is a free module over the base ring. -/
instance (b : R) : Module.Free R (MvPolynomial σ R ⧸ Ideal.span {X default - C b}) :=
  .of_basis ((Module.Basis.singleton (Fin 1) R).map
    (quotientSpanXSubCAlgEquiv (σ := σ) b).symm.toLinearEquiv)

/-- The quotient by `(x - b)` has rank one. -/
theorem finrank_quotient_span_X_sub_C [StrongRankCondition R] (b : R) :
    Module.finrank R (MvPolynomial σ R ⧸ Ideal.span {X default - C b}) = 1 :=
  (quotientSpanXSubCAlgEquiv (σ := σ) b).toLinearEquiv.finrank_eq.trans (Module.finrank_self R)

/-- Multiplication by the variable class in the quotient by `(x - b)` has characteristic
polynomial `X - C b`, using the monic convention `det (X - m_x)`. -/
theorem charpoly_lmul_mk_X_span_X_sub_C (b : R) :
    (Algebra.lmul R (MvPolynomial σ R ⧸ Ideal.span {X default - C b})
        (Ideal.Quotient.mk _ (X default))).charpoly = Polynomial.X - Polynomial.C b := by
  have h := uniqueAlgEquiv_X_sub_C (default : σ) b
  rw [charpoly_lmul_mk_X_span_singleton_of_monic _ (h.symm ▸ Polynomial.monic_X_sub_C b), h]

end TauCeti
