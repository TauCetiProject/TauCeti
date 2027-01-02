/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.RingTheory.HahnSeries.Summable
public import TauCeti.RingTheory.HahnSeries.Map

/-!
# Hahn series over a monoid algebra

A family of Hahn series over `R` indexed by `M` is summable exactly when its members are the
coefficients, at the elements of `M`, of one Hahn series over the monoid algebra `R[M]`: finiteness
at each exponent `g : Γ` says that the coefficient at `g` is finitely supported.

An element of `S[M]` whose coefficients are mapped to Hahn series over `R` has finitely many
coefficients, so it can always be read as a Hahn series over `R[M]`. When `M` is an additive monoid
this is a ring homomorphism. The cases `M = ℕ` and `M = σ →₀ ℕ` are the homomorphisms from `S[X]` to
`R[X]⟦Γ⟧` and from `MvPolynomial σ S` to `(MvPolynomial σ R)⟦Γ⟧`.

## Main definitions

* `HahnSeries.summableFamilyEquivAddMonoidAlgebra`: the correspondence between summable families
  indexed by `M` and Hahn series over `R[M]`.
* `AddMonoidAlgebra.toHahnSeries f`: the ring homomorphism from `S[M]` to `R[M]⟦Γ⟧` that maps the
  coefficients to `R⟦Γ⟧` by `f : S →+* R⟦Γ⟧` and exchanges the two kinds of coefficients.
-/

public section

open scoped AddMonoidAlgebra

namespace HahnSeries

variable {Γ R M : Type*} [PartialOrder Γ] [Semiring R]

/-- Summable families of Hahn series over `R` indexed by `M` are the same as Hahn series over
`R[M]`: the member at `m` consists of the coefficients at `m`. -/
noncomputable def summableFamilyEquivAddMonoidAlgebra : SummableFamily Γ R M ≃+ R[M]⟦Γ⟧ where
  toFun s :=
    { coeff g := .ofCoeff (s.coeff g)
      isPWO_support' := s.isPWO_iUnion_support.mono fun g hg ↦ by
        obtain ⟨m, hm⟩ := DFunLike.ne_iff.mp (AddMonoidAlgebra.coeff_eq_zero.not.mpr hg)
        exact Set.mem_iUnion.mpr ⟨m, hm⟩ }
  invFun x :=
    { toFun m := x.map ((FunLike.evalAddMonoidHom (M →₀ R) m).comp
        (AddMonoidAlgebra.coeffAddEquiv : R[M] ≃+ _).toAddMonoidHom)
      isPWO_iUnion_support' := x.isPWO_support.mono <|
        Set.iUnion_subset fun m ↦ support_map_subset x _
      finite_co_support' g := (x.coeff g).coeff.hasFiniteSupport }
  -- both sides are the same coefficients, by the definitions of `toFun` and `invFun`
  left_inv s := by ext; rfl
  right_inv x := by ext; rfl
  map_add' s t := by ext; simp

@[simp]
theorem SummableFamily.coeff_coeff_summableFamilyEquivAddMonoidAlgebra (s : SummableFamily Γ R M)
    (g : Γ) (m : M) :
    ((summableFamilyEquivAddMonoidAlgebra s).coeff g).coeff m = (s m).coeff g :=
  (rfl)

@[simp]
theorem coeff_summableFamilyEquivAddMonoidAlgebra_symm_apply (x : R[M]⟦Γ⟧) (m : M)
    (g : Γ) :
    (summableFamilyEquivAddMonoidAlgebra.symm x m).coeff g = (x.coeff g).coeff m :=
  (rfl)

end HahnSeries

open HahnSeries

variable {Γ R S M : Type*} [AddCommMonoid Γ] [PartialOrder Γ] [IsOrderedCancelAddMonoid Γ]

namespace AddMonoidAlgebra

variable [Semiring R] [Semiring S] [AddMonoid M] (f : S →+* R⟦Γ⟧)

/-- Reading an element of the monoid algebra `S[M]`, with its coefficients mapped to `R⟦Γ⟧` by `f`,
as a Hahn series over `R[M]`, by exchanging the two kinds of coefficients. For `M = ℕ` and
`M = σ →₀ ℕ` this reads polynomials as Hahn series of polynomials. -/
noncomputable def toHahnSeries : S[M] →+* R[M]⟦Γ⟧ :=
  liftNCRingHom ((HahnSeries.mapRingHom singleZeroRingHom).comp f)
    ((HahnSeries.C : R[M] →+* R[M]⟦Γ⟧).toMonoidHom.comp (of R M)) fun a m ↦
      commute_C_iff.mpr fun g ↦ by simp [commute_iff_eq, single_mul_single]

/-- The coefficients of the Hahn series of `r xᵐ` are monomials with exponent `m`. -/
@[simp]
theorem toHahnSeries_single (m : M) (r : S) :
    toHahnSeries f (single m r) = (f r).map (singleAddHom m) := by
  ext1
  ext1 g
  simp [toHahnSeries, single_mul_single]

/-- The coefficients of the Hahn series of `p` are those of the images under `f` of the coefficients
of `p`. -/
@[simp]
theorem coeff_coeff_toHahnSeries (p : S[M]) (g : Γ) (m : M) :
    ((toHahnSeries f p).coeff g).coeff m = (f (p.coeff m)).coeff g := by
  induction p using AddMonoidAlgebra.induction_linear with
  | zero => simp
  | add p q hp hq => simp [hp, hq]
  | single k r => by_cases h : k = m <;> simp [h]

end AddMonoidAlgebra

namespace Polynomial

variable [Semiring R] [Semiring S] (f : S →+* R⟦Γ⟧)

@[simp]
theorem toHahnSeries_C (r : S) :
    AddMonoidAlgebra.toHahnSeries f (C r) = HahnSeries.mapRingHom C (f r) := by
  ext g n
  rw [AddMonoidAlgebra.coeff_coeff_toHahnSeries, coeff_mapRingHom, coeff_C, coeff_C]
  split_ifs <;> simp

@[simp]
theorem toHahnSeries_X : AddMonoidAlgebra.toHahnSeries f X = single 0 X := by
  classical
  ext g n
  rw [AddMonoidAlgebra.coeff_coeff_toHahnSeries, coeff_X, HahnSeries.coeff_single]
  split_ifs <;> simp_all [coeff_X]

end Polynomial
