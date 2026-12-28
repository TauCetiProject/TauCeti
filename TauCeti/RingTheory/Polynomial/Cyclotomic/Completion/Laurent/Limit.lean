/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RingTheory.Polynomial.Cyclotomic.Completion.Cofinal
public import TauCeti.RingTheory.Polynomial.Cyclotomic.Completion.Laurent
public import TauCeti.RingTheory.Polynomial.FamilyLimit.Laurent

/-!
# The Laurent presentation of a cyclotomic completion

The cyclotomic completion of the Laurent polynomial ring at a set of orders `S`,
`R[q,q⁻¹]^S = lim_f R[q,q⁻¹]/(f)`, is the limit along the same indices `f ∈ cycloIndex R S`, the
products of cyclotomic polynomials with orders in `S`, as the completion
`R[q]^S = lim_f R[q]/(f)` of the polynomial ring. As cyclotomic polynomials have unit constant
coefficients, the two agree: `TauCeti.CycloCompletion.laurentEquiv` is an isomorphism of
topological `R`-algebras `R[q]^S ≃ R[q,q⁻¹]^S`. It carries the Laurent map `R[q,q⁻¹] → R[q]^S` to
the completion map of `R[q,q⁻¹]`, so it preserves `q` and `q⁻¹`, and its coordinates are the finite
comparisons `R[q]/(f) ≃ R[q,q⁻¹]/(f)`. It commutes with restriction of orders and with change of
coefficients.

For the set of all positive orders, the factorial polynomials `P_N = (1 - q) ⋯ (1 - q ^ N)` are
cofinal among the indices, and `R[q]^{ℕ_{>0}}` is also the limit `lim_N R[q,q⁻¹]/(P_N)`.

## Main definitions

* `TauCeti.LaurentCycloCompletion R S`: the cyclotomic completion `lim_f R[q,q⁻¹]/(f)`.
* `TauCeti.CycloCompletion.laurentEquiv R S`: the isomorphism `R[q]^S ≃ R[q,q⁻¹]^S`.
* `TauCeti.CycloCompletion.laurentFactorialEquiv R`: the isomorphism
  `R[q]^{ℕ_{>0}} ≃ lim_N R[q,q⁻¹]/(P_N)`.

## Main results

* `TauCeti.CycloCompletion.proj_laurentEquiv`, `TauCeti.CycloCompletion.proj_laurentEquiv_symm`:
  the coordinates of the isomorphism and of its inverse.
* `TauCeti.CycloCompletion.laurentEquiv_fromLaurent`,
  `TauCeti.CycloCompletion.laurentEquiv_val_unitX_zpow`: the isomorphism is the identity on Laurent
  polynomials, and in particular preserves every integer power of `q`.
* `TauCeti.CycloCompletion.proj_laurentEquiv_restrict`,
  `TauCeti.CycloCompletion.proj_laurentEquiv_map`: compatibility with restriction of orders and with
  change of coefficients.

## References

* K. Habiro, *Cyclotomic completions of polynomial rings*, Publ. Res. Inst. Math. Sci. **40**
  (2004), 1127–1146, §7.1, Proposition 7.1 and its proof, pp. 1141–1142.
-/

public section

open LaurentPolynomial Polynomial

namespace TauCeti

/-- The cyclotomic completion `R[q,q⁻¹]^S = lim_f R[q,q⁻¹]/(f)` of the Laurent polynomial ring, the
limit along the products `f ∈ cycloIndex R S` of cyclotomic polynomials with orders in `S`. -/
abbrev LaurentCycloCompletion (R : Type*) [CommRing R] (S : Set ℕ) :=
  IdealFamilyLimit (laurentSpan fun f : cycloIndex R S ↦ (f : R[X]))

namespace CycloCompletion

open PolyFamilyLimit

variable {R : Type*} [CommRing R] {R' : Type*} [CommRing R'] {S U : Set ℕ}

variable (R S) in
/-- **The Laurent presentation of the cyclotomic completion**, the isomorphism of topological
`R`-algebras `R[q]^S ≃ R[q,q⁻¹]^S`. -/
noncomputable def laurentEquiv : CycloCompletion R S ≃A[R] LaurentCycloCompletion R S :=
  PolyFamilyLimit.laurentEquiv fun f ↦ isUnit_coeff_zero_of_mem_cycloIndex f.property

/-- The coordinate at an index `f` of the Laurent presentation is the finite comparison
`R[q]/(f) ≃ R[q,q⁻¹]/(f)`. -/
@[simp]
theorem proj_laurentEquiv (f : cycloIndex R S) (x : CycloCompletion R S) :
    IdealFamilyLimit.proj f (laurentEquiv R S x) =
      (quotientSpanToLaurentAlgEquiv (isUnit_coeff_zero_of_mem_cycloIndex f.property)).symm
        (proj f x) :=
  PolyFamilyLimit.proj_laurentEquiv _ f x

/-- The coordinate at an index `f` of the inverse of the Laurent presentation is the finite
comparison `R[q,q⁻¹]/(f) ≃ R[q]/(f)`. -/
@[simp]
theorem proj_laurentEquiv_symm (f : cycloIndex R S) (y : LaurentCycloCompletion R S) :
    proj f ((laurentEquiv R S).symm y) =
      quotientSpanToLaurentAlgEquiv (isUnit_coeff_zero_of_mem_cycloIndex f.property)
        (IdealFamilyLimit.proj (I := laurentSpan fun f : cycloIndex R S ↦ (f : R[X])) f y) :=
  PolyFamilyLimit.proj_laurentEquiv_symm _ f y

/-- The Laurent presentation carries the Laurent map `R[q,q⁻¹] → R[q]^S` to the completion map of
`R[q,q⁻¹]`. -/
@[simp]
theorem laurentEquiv_fromLaurent (p : R[T;T⁻¹]) :
    laurentEquiv R S (fromLaurent R S p) = algebraMap R[T;T⁻¹] (LaurentCycloCompletion R S) p := by
  rw [fromLaurent_def]
  exact laurentEquiv_laurentEval _ val_unitX p

/-- The inverse of the Laurent presentation carries the completion map of `R[q,q⁻¹]` to the Laurent
map `R[q,q⁻¹] → R[q]^S`. -/
@[simp]
theorem laurentEquiv_symm_algebraMap (p : R[T;T⁻¹]) :
    (laurentEquiv R S).symm (algebraMap R[T;T⁻¹] (LaurentCycloCompletion R S) p) =
      fromLaurent R S p := by
  rw [ContinuousAlgEquiv.symm_apply_eq, laurentEquiv_fromLaurent]

/-- The Laurent presentation sends the image of a polynomial to its image as a Laurent
polynomial. -/
@[simp]
theorem laurentEquiv_fromPoly (p : R[X]) :
    laurentEquiv R S (fromPoly R S p) =
      algebraMap R[T;T⁻¹] (LaurentCycloCompletion R S) (toLaurent p) := by
  rw [← fromLaurent_toLaurent, laurentEquiv_fromLaurent]

/-- The Laurent presentation preserves `q ^ n` for every integer `n`. -/
@[simp]
theorem laurentEquiv_val_unitX_zpow (n : ℤ) :
    laurentEquiv R S ↑(unitX R S ^ n) = algebraMap R[T;T⁻¹] (LaurentCycloCompletion R S) (T n) := by
  rw [← fromLaurent_T, laurentEquiv_fromLaurent]

/-- The Laurent presentation preserves `q⁻¹`. -/
@[simp]
theorem laurentEquiv_val_inv_unitX :
    laurentEquiv R S ↑(unitX R S)⁻¹ =
      algebraMap R[T;T⁻¹] (LaurentCycloCompletion R S) (T (-1)) := by
  rw [← laurentEquiv_val_unitX_zpow, zpow_neg_one]

/-- **Compatibility with restriction of orders.** For `U ⊆ S`, the coordinate at an index `f` of `U`
of the restriction of `x` is the coordinate of `x` at `f`, as an index of `S`. -/
theorem proj_laurentEquiv_restrict (hUS : U ⊆ S) (f : cycloIndex R U) (x : CycloCompletion R S) :
    IdealFamilyLimit.proj f (laurentEquiv R U (restrict R hUS x)) =
      IdealFamilyLimit.proj (I := laurentSpan fun f : cycloIndex R S ↦ (f : R[X]))
        (Submonoid.inclusion (cycloIndex_mono hUS) f) (laurentEquiv R S x) := by
  rw [proj_laurentEquiv, proj_laurentEquiv, proj_restrict]
  -- The two finite comparisons are at the same polynomial `f`.
  rfl

/-- **Compatibility with change of coefficients.** If the index `f'` over `R'` divides the image of
the index `f` over `R`, then the coordinate at `f'` of the coefficient change of `x` is the
coefficient change `R[q,q⁻¹]/(f) → R'[q,q⁻¹]/(f')` of the coordinate of `x` at `f`. -/
theorem proj_laurentEquiv_map (φ : R →+* R') {f : cycloIndex R S} {f' : cycloIndex R' S}
    (h : (f' : R'[X]) ∣ (f : R[X]).map φ) (x : CycloCompletion R S) :
    IdealFamilyLimit.proj f' (laurentEquiv R' S (map φ S x)) =
      Ideal.quotientMap _ (AddMonoidAlgebra.mapRingHom ℤ φ)
        (span_toLaurent_le_comap_mapRingHom h)
        (IdealFamilyLimit.proj (I := laurentSpan fun f : cycloIndex R S ↦ (f : R[X])) f
          (laurentEquiv R S x)) := by
  rw [proj_laurentEquiv, proj_laurentEquiv, proj_map φ h, AlgEquiv.symm_apply_eq,
    ← map_quotientSpanToLaurentAlgEquiv φ (isUnit_coeff_zero_of_mem_cycloIndex f.property) _ h,
    AlgEquiv.apply_symm_apply]

variable (R) in
/-- **The factorial Laurent presentation.** For the set of all positive orders, the cyclotomic
completion is the limit `lim_N R[q,q⁻¹]/(P_N)` along the factorial polynomials
`P_N = (1 - q) ⋯ (1 - q ^ N)`. -/
noncomputable def laurentFactorialEquiv :
    CycloCompletion R {n | 0 < n} ≃A[R] IdealFamilyLimit (laurentSpan (factorialPoly R)) :=
  (factorialEquiv R).trans <| PolyFamilyLimit.laurentEquiv fun N ↦ by simp

/-- The coordinate at `N` of the factorial Laurent presentation is the reduction modulo `P_N` of the
coordinate of the Laurent presentation at any index `f` which `P_N` divides. -/
theorem proj_laurentFactorialEquiv {N : ℕ} {f : cycloIndex R {n | 0 < n}}
    (hf : factorialPoly R N ∣ f) (x : CycloCompletion R {n | 0 < n}) :
    IdealFamilyLimit.proj N (laurentFactorialEquiv R x) =
      Ideal.Quotient.factor (Ideal.span_singleton_le_span_singleton.2 (map_dvd toLaurent hf))
        (IdealFamilyLimit.proj (I := laurentSpan fun f : cycloIndex R {n | 0 < n} ↦ (f : R[X])) f
          (laurentEquiv R {n | 0 < n} x)) := by
  rw [laurentFactorialEquiv, ContinuousAlgEquiv.trans_apply, PolyFamilyLimit.proj_laurentEquiv,
    proj_laurentEquiv, proj_factorialEquiv hf, AlgEquiv.symm_apply_eq,
    ← algHomOfDvd_quotientSpanToLaurentAlgEquiv _
      (isUnit_coeff_zero_of_mem_cycloIndex f.property) hf, AlgEquiv.apply_symm_apply]

/-- The coordinate at an index `f` of the inverse of the factorial Laurent presentation is the
reduction modulo `f` of the finite comparison `R[q,q⁻¹]/(P_N) ≃ R[q]/(P_N)`, for any `P_N` which `f`
divides. -/
theorem proj_laurentFactorialEquiv_symm {N : ℕ} {f : cycloIndex R {n | 0 < n}}
    (hf : (f : R[X]) ∣ factorialPoly R N)
    (y : IdealFamilyLimit (laurentSpan (factorialPoly R))) :
    proj f ((laurentFactorialEquiv R).symm y) =
      AdjoinRoot.algHomOfDvd R (factorialPoly R N) (f : R[X]) hf
        (quotientSpanToLaurentAlgEquiv (by simp)
          (IdealFamilyLimit.proj (I := laurentSpan (factorialPoly R)) N y)) := by
  rw [laurentFactorialEquiv, ContinuousAlgEquiv.symm_trans_apply, proj_factorialEquiv_symm hf,
    PolyFamilyLimit.proj_laurentEquiv_symm]

/-- The factorial Laurent presentation carries the Laurent map `R[q,q⁻¹] → R[q]^{ℕ_{>0}}` to the
canonical map `R[q,q⁻¹] → lim_N R[q,q⁻¹]/(P_N)`. -/
@[simp]
theorem laurentFactorialEquiv_fromLaurent (p : R[T;T⁻¹]) :
    laurentFactorialEquiv R (fromLaurent R {n | 0 < n} p) =
      algebraMap R[T;T⁻¹] (IdealFamilyLimit (laurentSpan (factorialPoly R))) p :=
  IdealFamilyLimit.ext fun N ↦ by
    have hf : factorialPoly R N ∣ factorialIndex R N := by simp
    rw [proj_laurentFactorialEquiv hf, laurentEquiv_fromLaurent, IdealFamilyLimit.proj_algebraMap,
      IdealFamilyLimit.proj_algebraMap, Ideal.Quotient.factor_mk]

/-- The inverse of the factorial Laurent presentation carries the canonical map
`R[q,q⁻¹] → lim_N R[q,q⁻¹]/(P_N)` to the Laurent map `R[q,q⁻¹] → R[q]^{ℕ_{>0}}`. -/
@[simp]
theorem laurentFactorialEquiv_symm_algebraMap (p : R[T;T⁻¹]) :
    (laurentFactorialEquiv R).symm
        (algebraMap R[T;T⁻¹] (IdealFamilyLimit (laurentSpan (factorialPoly R))) p) =
      fromLaurent R {n | 0 < n} p := by
  rw [ContinuousAlgEquiv.symm_apply_eq, laurentFactorialEquiv_fromLaurent]

/-- The factorial Laurent presentation sends the image of a polynomial to its image as a Laurent
polynomial. -/
@[simp]
theorem laurentFactorialEquiv_fromPoly (p : R[X]) :
    laurentFactorialEquiv R (fromPoly R {n | 0 < n} p) =
      algebraMap R[T;T⁻¹] (IdealFamilyLimit (laurentSpan (factorialPoly R))) (toLaurent p) := by
  rw [← fromLaurent_toLaurent, laurentFactorialEquiv_fromLaurent]

/-- The factorial Laurent presentation preserves `q ^ n` for every integer `n`. -/
@[simp]
theorem laurentFactorialEquiv_val_unitX_zpow (n : ℤ) :
    laurentFactorialEquiv R ↑(unitX R {n | 0 < n} ^ n) =
      algebraMap R[T;T⁻¹] (IdealFamilyLimit (laurentSpan (factorialPoly R))) (T n) := by
  rw [← fromLaurent_T, laurentFactorialEquiv_fromLaurent]

/-- The factorial Laurent presentation preserves `q⁻¹`. -/
@[simp]
theorem laurentFactorialEquiv_val_inv_unitX :
    laurentFactorialEquiv R ↑(unitX R {n | 0 < n})⁻¹ =
      algebraMap R[T;T⁻¹] (IdealFamilyLimit (laurentSpan (factorialPoly R))) (T (-1)) := by
  rw [← laurentFactorialEquiv_val_unitX_zpow, zpow_neg_one]

end CycloCompletion

end TauCeti
