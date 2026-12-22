/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.Polynomial.Module.Laurent
public import TauCeti.RingTheory.Polynomial.Cyclotomic.Completion.Laurent
public import TauCeti.RingTheory.Polynomial.Cyclotomic.Completion.Module

/-!
# The Laurent map of a completed polynomial module

Let `M` be a module over a commutative ring `R`, let `S` be a set of orders, and let
`M[q]^S = CycloCompletionModule R S M` be the cyclotomic completion of the polynomial module `M[q]`.
The variable `q` is a unit of the completed ring `R[q]^S`, so it acts invertibly on `M[q]^S`, and
the map `M[q] → M[q]^S` extends uniquely to an `R[q]`-linear map from the Laurent module
`M[q,q⁻¹] = R[q,q⁻¹] ⊗[R] M`, the localization of `M[q]` at the powers of `q`. This is the Laurent
map `TauCeti.CycloCompletionModule.fromLaurent R S M`. It sends `p ⊗ m` to `p · m`, is semilinear
over the Laurent map `R[q,q⁻¹] → R[q]^S` of the completed ring, and is natural in `M`.

## Main definitions

* `TauCeti.CycloCompletionModule.fromLaurent R S M`: the Laurent map `M[q,q⁻¹] → M[q]^S`.

## Main results

* `TauCeti.CycloCompletionModule.fromLaurent_toLaurent`,
  `TauCeti.CycloCompletionModule.eq_fromLaurent`: the Laurent map extends the map from `M[q]`, and
  is the only `R[q]`-linear map that does.
* `TauCeti.CycloCompletionModule.fromLaurent_tmul`,
  `TauCeti.CycloCompletionModule.fromLaurent_smul`: its values on pure tensors, and its
  semilinearity over the Laurent map of `R[q]^S`.
* `TauCeti.CycloCompletionModule.map_fromLaurent`: naturality in the module.
* `TauCeti.CycloCompletionModule.restrict_fromLaurent`: compatibility with order restriction.

## References

* K. Habiro, *Cyclotomic completions of polynomial rings*, Publ. RIMS Kyoto Univ. 40 (2004), §7.1
  and §7.3.
-/

public section

open LaurentPolynomial Polynomial TensorProduct

namespace TauCeti.CycloCompletionModule

open PolyFamilyLimitModule

variable {R : Type*} [CommRing R] {S U : Set ℕ} {M : Type*} [AddCommGroup M] [Module R M]

/-- Every power of `q` acts invertibly on `M[q]^S`. -/
theorem isUnit_algebraMap_X_pow (n : ℕ) :
    IsUnit (algebraMap R[X] (Module.End R[X] (CycloCompletionModule R S M)) (X ^ n)) := by
  rw [map_pow]
  refine IsUnit.pow n ((Module.End.isUnit_iff _).2 ?_)
  have h (x : CycloCompletionModule R S M) :
      algebraMap R[X] (Module.End R[X] (CycloCompletionModule R S M)) X x =
        CycloCompletion.unitX R S • x := by
    rw [Module.algebraMap_end_apply, Units.smul_def, CycloCompletion.val_unitX, fromPoly_smul]
  rw [funext h]
  exact MulAction.bijective _

variable (R S M) in
/-- The **Laurent map** `M[q,q⁻¹] → M[q]^S`, the unique `R[q]`-linear extension of the map
`M[q] → M[q]^S`. -/
noncomputable def fromLaurent : R[T;T⁻¹] ⊗[R] M →ₗ[R[X]] CycloCompletionModule R S M :=
  IsLocalizedModule.lift (.powers (X : R[X])) (PolynomialModule.toLaurent R M) (of _ _) <| by
    rintro ⟨_, n, rfl⟩
    exact isUnit_algebraMap_X_pow n

/-- The Laurent map extends the map `M[q] → M[q]^S`. -/
@[simp]
theorem fromLaurent_toLaurent (v : PolynomialModule R M) :
    fromLaurent R S M (PolynomialModule.toLaurent R M v) = of _ _ v :=
  IsLocalizedModule.lift_apply _ _ _ _ _

/-- The Laurent map sends `p ⊗ m` to the image of `p` in `R[q]^S` acting on the constant `m`. -/
@[simp]
theorem fromLaurent_tmul (p : R[T;T⁻¹]) (m : M) :
    fromLaurent R S M (p ⊗ₜ m) =
      CycloCompletion.fromLaurent R S p • of _ _ (PolynomialModule.single R 0 m) := by
  -- Write `p * T ^ n = q` with `q` a polynomial. As `X ^ n` acts invertibly on `M[q]^S`, it is
  -- enough to compare the two sides after multiplying by it, where both are the image of `q • m`.
  obtain ⟨n, q, hq⟩ := p.exists_T_pow
  refine ((Module.End.isUnit_iff _).1 (isUnit_algebraMap_X_pow n)).1 ?_
  rw [Module.algebraMap_end_apply, Module.algebraMap_end_apply, ← map_smul]
  have h1 : (X ^ n : R[X]) • (p ⊗ₜ[R] m) =
      PolynomialModule.toLaurent R M (q • PolynomialModule.single R 0 m) := by
    rw [map_smul, PolynomialModule.toLaurent_single, smul_tmul', smul_tmul']
    simp [Algebra.smul_def, hq, mul_comm]
  have h2 : CycloCompletion.fromPoly R S q =
      CycloCompletion.fromPoly R S (X ^ n) * CycloCompletion.fromLaurent R S p := by
    simp only [← CycloCompletion.fromLaurent_toLaurent, hq, map_mul, toLaurent_X_pow, mul_comm]
  rw [h1, fromLaurent_toLaurent, map_smul, ← fromPoly_smul, h2, mul_smul, fromPoly_smul]

/-- The Laurent map is semilinear over the Laurent map `R[q,q⁻¹] → R[q]^S` of the completed ring. -/
@[simp]
theorem fromLaurent_smul (p : R[T;T⁻¹]) (x : R[T;T⁻¹] ⊗[R] M) :
    fromLaurent R S M (p • x) = CycloCompletion.fromLaurent R S p • fromLaurent R S M x := by
  induction x with
  | add x y hx hy => rw [smul_add, map_add, hx, hy, map_add, smul_add]
  | tmul a m => rw [smul_tmul', fromLaurent_tmul, fromLaurent_tmul, smul_eq_mul, map_mul, mul_smul]

/-- The Laurent map is the only `R[q]`-linear map that extends the map `M[q] → M[q]^S`. -/
theorem eq_fromLaurent {ψ : R[T;T⁻¹] ⊗[R] M →ₗ[R[X]] CycloCompletionModule R S M}
    (h : ∀ v, ψ (PolynomialModule.toLaurent R M v) = of _ _ v) : ψ = fromLaurent R S M := by
  refine IsLocalizedModule.ext (.powers (X : R[X])) (PolynomialModule.toLaurent R M) ?_
    (LinearMap.ext fun v ↦ (h v).trans (fromLaurent_toLaurent v).symm)
  rintro ⟨_, n, rfl⟩
  exact isUnit_algebraMap_X_pow n

/-- The Laurent map is natural: it commutes with the maps induced by an `R`-linear map
`φ : M → M'`. -/
@[simp]
theorem map_fromLaurent {M' : Type*} [AddCommGroup M'] [Module R M'] (φ : M →ₗ[R] M')
    (x : R[T;T⁻¹] ⊗[R] M) :
    map φ (fromLaurent R S M x) =
      fromLaurent R S M' (φ.lTensor R[T;T⁻¹] x) := by
  induction x with
  | add x y hx hy => rw [map_add, map_add, hx, hy, map_add, map_add]
  | tmul a m => rw [LinearMap.lTensor_tmul, fromLaurent_tmul, fromLaurent_tmul, map_smul,
      map_of, PolynomialModule.map_single]

/-- Order restriction commutes with the Laurent maps. -/
@[simp]
theorem restrict_fromLaurent (hUS : U ⊆ S) (x : R[T;T⁻¹] ⊗[R] M) :
    restrict hUS (fromLaurent R S M x) = fromLaurent R U M x := by
  induction x with
  | add x y hx hy => rw [map_add, map_add, hx, hy, map_add]
  | tmul a m => rw [fromLaurent_tmul, fromLaurent_tmul, map_smulₛₗ, restrict_of,
      AlgHom.coe_toRingHom, CycloCompletion.restrict_fromLaurent]

end TauCeti.CycloCompletionModule
