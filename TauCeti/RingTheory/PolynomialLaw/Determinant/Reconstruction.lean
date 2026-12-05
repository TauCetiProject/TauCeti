/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RingTheory.PolynomialLaw.Determinant
public import Mathlib.Algebra.MonoidAlgebra.Basic
import Mathlib.Algebra.MonoidAlgebra.Support
import TauCeti.LinearAlgebra.TensorProduct.Basic
import TauCeti.RingTheory.Nilpotent.Span
import TauCeti.RingTheory.Polynomial.Truncated.Basic
import TauCeti.RingTheory.PolynomialLaw.Determinant.Newton
import TauCeti.RingTheory.TensorProduct.Maps

/-!
# Reconstruction of determinants from characteristic polynomials

Two determinants of the same degree agree as polynomial laws if their characteristic
polynomials agree on a set spanning the algebra as a module. In particular the polynomials
at the individual monoid elements determine a determinant on a monoid algebra, including
its mixed coefficients in positive characteristic. On a group these polynomials form a class
function (`charpoly_of_mul_mul_inv`). By the integral Newton identities
(`TauCeti.Determinant.mul_charCoeff_eq_sum_trace_pow`), `TauCeti.Determinant.injective_trace`
recovers a determinant from its trace when multiplication by the degree factorial is injective.

At a nilpotent scalar `t`, the elements `1 + t • x` are products of elementary factors
from the spanning set. Applying this in every truncated polynomial ring gives equality
along the whole polynomial line through `1`. The analogous spanning-set argument for
matrix representations appears in `AlgHom.charpoly_coeff_mem_range_of_span`.

## References

* G. Chenevier, [*The p-adic analytic space of pseudocharacters of a profinite group and
  pseudorepresentations over arbitrary rings*](https://arxiv.org/abs/0809.0415),
  Lemma 1.12(ii) and Corollary 1.14.
* S. A. Amitsur, *On the characteristic polynomial of a sum of matrices*,
  Linear and Multilinear Algebra **8** (1980), 177–182.
-/

public section

open TensorProduct Polynomial

namespace TauCeti.Determinant

universe u

variable {A : Type u} [CommRing A] {R : Type*} [Semiring R] [Algebra A R] {d : ℕ}
  (D E : Determinant A R d) {s : Set R}

/-- Agreement of characteristic polynomials on a module-spanning set implies agreement at
`1 + t • x` after any scalar extension, for every nilpotent scalar `t`. -/
theorem toFun_one_add_smul_eq_of_isNilpotent_of_span_eq_top
    (hs : Submodule.span A s = ⊤) (h : Set.EqOn D.charpoly E.charpoly s)
    {S : Type*} [CommSemiring S] [Algebra A S] {t : S} (ht : IsNilpotent t) (x : S ⊗[A] R) :
    D.toLaw.toFun S (1 + t • x) = E.toLaw.toFun S (1 + t • x) := by
  let : CommRing S := (algebraMap A S).commSemiringToCommRing
  have hs' : Submodule.span S (TensorProduct.mk A S R 1 '' s) = ⊤ := by
    rw [← Submodule.baseChange_span, hs, Submodule.baseChange_top]
  rw [← D.coe_toFunMonoidHom S, ← E.coe_toFunMonoidHom S]
  refine MonoidHom.mem_eqLocusM.mp
    (Submonoid.one_add_smul_mem_of_isNilpotent_of_span_eq_top
      ((D.toFunMonoidHom S).eqLocusM (E.toFunMonoidHom S)) ht hs' ?_ x)
  rintro _ ⟨b, hb, rfl⟩ c
  refine MonoidHom.mem_eqLocusM.mpr ?_
  simp only [coe_toFunMonoidHom, TensorProduct.mk_apply]
  rw [smul_tmul', smul_eq_mul, mul_one, Algebra.TensorProduct.one_def, add_comm (1 ⊗ₜ[A] (1 : R)),
    D.toFun_tmul_add_tmul_one, E.toFun_tmul_add_tmul_one]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [(D.charpoly_eq_iff_charCoeff_eq E).mp (h hb) i]

private theorem toFun_one_add_X_smul_eq
    (hs : Submodule.span A s = ⊤) (h : Set.EqOn D.charpoly E.charpoly s)
    {S : Type*} [CommSemiring S] [Algebra A S] (y : S[X] ⊗[A] R) :
    D.toLaw.toFun S[X] (1 + (X : S[X]) • y) = E.toLaw.toFun S[X] (1 + (X : S[X]) • y) := by
  let : CommRing S := (algebraMap A S).commSemiringToCommRing
  apply (TensorProduct.rid A S[X]).injective
  ext k
  refine (AdjoinRoot.mk_X_pow_eq_mk_iff (n := k + 1)).mp ?_ k k.lt_succ_self
  let T := AdjoinRoot (X ^ (k + 1) : S[X])
  let q : S[X] →ₐ[A] T := (AdjoinRoot.mkₐ (X ^ (k + 1) : S[X])).restrictScalars A
  let z := 1 + (X : S[X]) • y
  -- The image of X is nilpotent modulo X^(k+1).
  have hq : Algebra.TensorProduct.rTensor R q z = 1 + AdjoinRoot.root (X ^ (k + 1) : S[X]) •
      Algebra.TensorProduct.rTensor R q y := by
    rw [map_add, _root_.map_one, Algebra.smul_def (X : S[X]) y, _root_.map_mul, Algebra.smul_def]
    simp [Algebra.TensorProduct.rTensor, q, T, AdjoinRoot.mk_X]
  have he : D.toLaw.toFun T (Algebra.TensorProduct.rTensor R q z) =
      E.toLaw.toFun T (Algebra.TensorProduct.rTensor R q z) := by
    rw [hq]
    exact D.toFun_one_add_smul_eq_of_isNilpotent_of_span_eq_top E hs h
      (isNilpotent_root_X_pow (k + 1)) _
  simp only [← AlgHom.rTensor_toLinearMap_apply, ← PolynomialLaw.isCompat_apply] at he
  simpa only [LinearMap.rid_rTensor_apply, AlgHom.toLinearMap_apply, q, z,
    AlgHom.restrictScalars_apply, AdjoinRoot.coe_mkₐ] using congrArg (TensorProduct.rid A T) he

/-- Two determinants with the same characteristic polynomials on a module-spanning set
are equal after every scalar extension. -/
theorem eq_of_charpoly_eq_of_span_eq_top
    (hs : Submodule.span A s = ⊤) (h : Set.EqOn D.charpoly E.charpoly s) : D = E := by
  ext S _ _ x
  let : Ring (S ⊗[A] R) := Algebra.semiringToRing A
  let Cₐ := IsScalarTower.toAlgHom A S S[X]
  let y := Algebra.TensorProduct.rTensor R Cₐ (x - 1)
  -- Evaluation at 1 sends 1 + X(x - 1) back to x.
  let ev := (aeval (R := S) (1 : S)).restrictScalars A
  have hcomp : ev.comp Cₐ = AlgHom.id A S := by ext a; simp [ev, Cₐ]
  have hy : Algebra.TensorProduct.rTensor R ev y = x - 1 := by
    simp only [y, Algebra.TensorProduct.rTensor, ← AlgHom.comp_apply,
      ← Algebra.TensorProduct.map_comp, hcomp, AlgHom.id_comp, Algebra.TensorProduct.map_id,
      AlgHom.id_apply]
  have hev : Algebra.TensorProduct.rTensor R ev (1 + (X : S[X]) • y) = x := by
    rw [map_add, _root_.map_one, Algebra.smul_def, _root_.map_mul, hy]
    simp [Algebra.TensorProduct.rTensor, ev, ← Algebra.TensorProduct.one_def]
  rw [← AlgHom.rTensor_toLinearMap_apply] at hev
  rw [PolynomialLaw.toFun'_eq_toFun, PolynomialLaw.toFun'_eq_toFun, ← hev,
    ← PolynomialLaw.isCompat_apply, ← PolynomialLaw.isCompat_apply,
    D.toFun_one_add_X_smul_eq E hs h]

/-- A determinant on a monoid algebra is determined by its characteristic polynomials
at monoid elements, over any commutative coefficient ring. -/
theorem eq_of_charpoly_eq {G : Type*} [Monoid G] (D E : Determinant A (MonoidAlgebra A G) d)
    (h : ∀ g : G, D.charpoly (MonoidAlgebra.of A G g) = E.charpoly (MonoidAlgebra.of A G g)) :
    D = E := by
  apply D.eq_of_charpoly_eq_of_span_eq_top E (s := Set.range (MonoidAlgebra.of A G))
  · refine top_unique fun x _ ↦ Submodule.span_mono ?_ x.mem_span_support_coeff
    exact Set.image_subset_range _ _
  · rintro _ ⟨g, rfl⟩
    exact h g

/-- On a group `G`, the characteristic polynomial `g ↦ χ_D(g, X)` of a determinant on `A[G]` is a
class function. -/
theorem charpoly_of_mul_mul_inv {G : Type*} [Group G] (D : Determinant A (MonoidAlgebra A G) d)
    (k g : G) :
    D.charpoly (MonoidAlgebra.of A G (k * g * k⁻¹)) = D.charpoly (MonoidAlgebra.of A G g) := by
  -- `of (k * g * k⁻¹)` is the conjugate of `of g` by the unit `of k`.
  have hconj : MonoidAlgebra.of A G (k * g * k⁻¹) =
      ↑(Units.map (MonoidAlgebra.of A G) (toUnits k)) * MonoidAlgebra.of A G g *
        ↑(Units.map (MonoidAlgebra.of A G) (toUnits k))⁻¹ := by
    simp
  rw [hconj, charpoly_units_conj]

/-- Degree-`d` determinants are determined by their trace if multiplication by `d!` in `A`
is injective, in particular if `d!` is a unit. See Chenevier, Proposition 1.27. -/
theorem injective_trace (hd : IsRegular (d.factorial : A)) :
    Function.Injective (trace : Determinant A R d → R →ₗ[A] A) := by
  intro D E htrace
  apply D.eq_of_charpoly_eq_of_span_eq_top E (s := Set.univ) Submodule.span_univ
  intro x _
  exact (D.charpoly_eq_iff_charCoeff_eq E).mpr
    (D.charCoeff_eq_of_trace_eq hd htrace x)

end TauCeti.Determinant
