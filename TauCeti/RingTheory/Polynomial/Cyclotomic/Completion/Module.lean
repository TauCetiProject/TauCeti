/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RingTheory.Polynomial.Cyclotomic.Completion.Basic
public import TauCeti.RingTheory.Polynomial.FamilyLimit.Module
import TauCeti.Algebra.Polynomial.Module.Regular

/-!
# The cyclotomic completion of a polynomial module

For an `R`-module `M` and a set `S` of orders, Habiro's cyclotomic completion of the polynomial
module `M[q] = PolynomialModule R M` is the inverse limit
`M[q]^S = lim_{f ∈ cycloIndex R S} M[q]/f M[q]`
over the products `f` of cyclotomic polynomials of orders in `S`
(`TauCeti.CycloCompletionModule R S M`). It is the polynomial-family limit module
`TauCeti.PolyFamilyLimitModule` along the index family of the cyclotomic completion
`R[q]^S = TauCeti.CycloCompletion R S`. So it is an `R[q]^S`-module whose action commutes with
every projection, and the projections `TauCeti.PolyFamilyLimitModule.proj`, the polynomial map
`TauCeti.PolyFamilyLimitModule.of`, extensionality and the universal property of that limit apply
to it directly.

The main result is the completed kernel theorem `TauCeti.CycloCompletionModule.ker_proj`: the
kernel of the projection `M[q]^S → M[q]/f M[q]` is `f M[q]^S`. It holds for every `R`-module `M`,
with no torsion-freeness assumption, because every index is monic and a monic polynomial acts
injectively on every polynomial module (`PolynomialModule.isSMulRegular_of_monic`). It is the case
of the kernel theorem `TauCeti.PolyFamilyLimitModule.ker_proj_of_isSMulRegular` for the products of
cyclotomic polynomials, which form a monoid of monic polynomials.

For `M = R`, the scalar-module comparison `TauCeti.CycloCompletionModule.scalarEquiv` identifies
the completion of `R[q]` with the ring completion `R[q]^S`, linearly over `R[q]^S`. It sends the
image of a vector of `R[q]` to the image of the same polynomial. At the index `f` it is the inverse
of the identification `LinearEquiv.quotientSMulTopEquiv` of `R[q]/(f)` with the quotient of the
polynomial module `R[q]` by `f`.

The completion is zero when `M` is zero, and when `S` contains no positive order.

## Main definitions

* `TauCeti.CycloCompletionModule R S M`: the completion `M[q]^S`.

## Main results

* `TauCeti.CycloCompletionModule.scalarEquiv`, `TauCeti.CycloCompletionModule.scalarEquiv_of`,
  `TauCeti.CycloCompletionModule.proj_scalarEquiv`: for `M = R`, the scalar-module comparison of
  `M[q]^S` with the ring completion `R[q]^S`. It sends the image of a vector of `R[q]` to the image
  of the same polynomial, and is coordinatewise the identification of the quotient of `R[q]` by `f`
  with `R[q]/(f)`.
* `TauCeti.CycloCompletionModule.ker_proj`, `TauCeti.CycloCompletionModule.proj_eq_zero_iff`: the
  completed kernel theorem.
* `TauCeti.CycloCompletionModule.subsingleton_of_subset_zero`: without positive orders the
  completion is zero.

## References

* K. Habiro, *Cyclotomic completions of polynomial rings*, Publ. RIMS Kyoto Univ. 40 (2004), §7.3.
-/

public section

noncomputable section

open Polynomial

namespace TauCeti

variable (R : Type*) [CommRing R] (S : Set ℕ) (M : Type*) [AddCommGroup M] [Module R M]

/-- Habiro's completion `M[q]^S = lim_f M[q]/f M[q]` of the polynomial module
`M[q] = PolynomialModule R M`, over the products `f` of cyclotomic polynomials of orders in `S`. -/
abbrev CycloCompletionModule : Type _ :=
  PolyFamilyLimitModule (fun f : cycloIndex R S ↦ (f : R[X])) (PolynomialModule R M)

namespace CycloCompletionModule

open PolyFamilyLimitModule

variable {R S M}

/-- **Completed kernel theorem.** The kernel of the projection `M[q]^S → M[q]/f M[q]` is
`f M[q]^S`. -/
theorem ker_proj (f : cycloIndex R S) :
    LinearMap.ker (proj f) =
      Ideal.span {(f : R[X])} • (⊤ : Submodule R[X] (CycloCompletionModule R S M)) :=
  ker_proj_of_isSMulRegular (fun g ↦ ⟨f * g, Submonoid.coe_mul _ f g⟩)
    (PolynomialModule.isSMulRegular_of_monic (monic_of_mem_cycloIndex f.property))

/-- An element of `M[q]^S` projects to zero modulo the index `f` exactly when it is `f` times an
element of `M[q]^S`. -/
theorem proj_eq_zero_iff (f : cycloIndex R S) (x : CycloCompletionModule R S M) :
    proj f x = 0 ↔ ∃ y, (f : R[X]) • y = x :=
  proj_eq_zero_iff_of_isSMulRegular (fun g ↦ ⟨f * g, Submonoid.coe_mul _ f g⟩)
    (PolynomialModule.isSMulRegular_of_monic (monic_of_mem_cycloIndex f.property)) x

/-- Without positive orders, `M[q]^S` is zero: it is a module over the zero ring `R[q]^S`. -/
theorem subsingleton_of_subset_zero (hS : S ⊆ {0}) : Subsingleton (CycloCompletionModule R S M) :=
  have := CycloCompletion.subsingleton_of_subset_zero (R := R) hS
  Module.subsingleton (CycloCompletion R S) _

instance : Subsingleton (CycloCompletionModule R ∅ M) :=
  subsingleton_of_subset_zero (Set.empty_subset _)

instance : Subsingleton (CycloCompletionModule R {0} M) :=
  subsingleton_of_subset_zero subset_rfl

end CycloCompletionModule

/-! ### The scalar-module comparison -/

namespace CycloCompletionModule

open PolyFamilyLimitModule

variable {R S}

/-- **Scalar-module comparison.** For `M = R`, the completion `M[q]^S` of the polynomial module
`R[q]` is the ring completion `R[q]^S`, linearly over `R[q]^S`. -/
noncomputable def scalarEquiv :
    CycloCompletionModule R S R ≃ₗ[CycloCompletion R S] CycloCompletion R S :=
  PolynomialModule.equivPolynomialSelf.symm.polyFamilyLimitModuleEquiv.symm

/-- The comparison sends the image of a vector `v` of `R[q]` to the image of `v` as a
polynomial. -/
@[simp]
theorem scalarEquiv_of (v : PolynomialModule R R) :
    scalarEquiv (of _ _ v : CycloCompletionModule R S R) =
      CycloCompletion.fromPoly R S (PolynomialModule.equivPolynomialSelf v) := by
  rw [scalarEquiv, LinearEquiv.polyFamilyLimitModuleEquiv_symm_of, LinearEquiv.symm_symm]

/-- The inverse comparison sends the image of a polynomial `p` to the image of `p` as a vector of
`R[q]`. -/
@[simp]
theorem scalarEquiv_symm_fromPoly (p : R[X]) :
    scalarEquiv.symm (CycloCompletion.fromPoly R S p) =
      (of _ _ (PolynomialModule.equivPolynomialSelf.symm p) : CycloCompletionModule R S R) := by
  rw [scalarEquiv, LinearEquiv.symm_symm, LinearEquiv.polyFamilyLimitModuleEquiv_fromPoly]

/-- The inverse comparison sends `a` to `a` acting on the image of the constant vector `1`. -/
theorem scalarEquiv_symm_apply (a : CycloCompletion R S) :
    scalarEquiv.symm a = a • of _ _ (PolynomialModule.single R 0 1) := by
  have h1 :
      PolynomialModule.equivPolynomialSelf.symm (1 : R[X]) = PolynomialModule.single R 0 1 := by
    simp [LinearEquiv.symm_apply_eq]
  rw [scalarEquiv, LinearEquiv.symm_symm, LinearEquiv.polyFamilyLimitModuleEquiv_apply, h1]

/-- The coordinate at `f` of the inverse image of `a` is the image of the coordinate of `a` under
the identification of `R[q]/(f)` with the quotient of the polynomial module `R[q]` by `f`. -/
@[simp]
theorem proj_scalarEquiv_symm (f : cycloIndex R S) (a : CycloCompletion R S) :
    proj f (scalarEquiv.symm a) =
      PolynomialModule.equivPolynomialSelf.symm.quotientSMulTopEquiv (f : R[X])
        (PolyFamilyLimit.proj f a) := by
  rw [scalarEquiv, LinearEquiv.symm_symm, LinearEquiv.proj_polyFamilyLimitModuleEquiv]

/-- The coordinate at `f` of the image of `x` is the inverse image of the coordinate of `x` under
the identification of `R[q]/(f)` with the quotient of the polynomial module `R[q]` by `f`. -/
@[simp]
theorem proj_scalarEquiv (f : cycloIndex R S) (x : CycloCompletionModule R S R) :
    PolyFamilyLimit.proj f (scalarEquiv x) =
      (PolynomialModule.equivPolynomialSelf.symm.quotientSMulTopEquiv (f : R[X])).symm
        (proj f x) := by
  rw [scalarEquiv, LinearEquiv.proj_polyFamilyLimitModuleEquiv_symm]

end CycloCompletionModule

end TauCeti
