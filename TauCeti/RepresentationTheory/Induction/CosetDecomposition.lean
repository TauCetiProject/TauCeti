/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.SetTheory.Cardinal.Finsupp
public import TauCeti.RepresentationTheory.Coset
public import TauCeti.RepresentationTheory.Induction.Basic

/-!
# Coset decomposition of algebraically induced representations

Given a commutative ring `k`, an injective homomorphism of groups `φ : G →* H`, and a
`k`-linear representation `ρ : Representation k G A`, the underlying `k`-module `IndV φ ρ` of
the induced representation `k[H] ⊗_{k[G]} A` is linearly equivalent to a direct sum
`Quotient (QuotientGroup.rightRel φ.range) →₀ A` of copies of `A` indexed by the right cosets
of `φ.range` in `H` (`Representation.indVEquivFinsupp`).

The inverse sends the singleton `Finsupp.single q a` to the generator `IndV.mk φ ρ q.out a` at
the chosen representative `q.out` of `q` (`Representation.indVEquivFinsupp_symm_single`), while
the forward map sends an arbitrary generator `IndV.mk φ ρ h a` to the singleton at its right
coset with coefficient `ρ (TauCeti.Rep.rightCosetFactorHom hφ h) a`
(`Representation.indVEquivFinsupp_mk`). This decomposition is natural in intertwining maps
(`Representation.IntertwiningMap.indVEquivFinsupp_comp_ind`), turning `f.ind φ` into
`Finsupp.mapRange.linearMap f.toLinearMap`.

## Main definitions

* `Representation.indVEquivFinsupp`: for an injective `φ : G →* H`, a `k`-linear equivalence
  `IndV φ ρ ≃ₗ[k] (Quotient (QuotientGroup.rightRel φ.range) →₀ A)` using chosen coset
  representatives `q.out`.

## Main statements

* `Representation.indVEquivFinsupp_mk`: evaluation of `indVEquivFinsupp` on a generator
  `IndV.mk φ ρ h a`.
* `Representation.indVEquivFinsupp_symm_single`: formula for `(indVEquivFinsupp ρ hφ).symm` on
  singletons `Finsupp.single q a`.
* `Representation.IntertwiningMap.indVEquivFinsupp_comp_ind` and
  `Representation.IntertwiningMap.indVEquivFinsupp_ind_apply`: naturality of `indVEquivFinsupp`
  with respect to `Representation.IntertwiningMap.ind`.
* `Representation.small_indV`: `IndV φ ρ` is `w`-small whenever `A` and the right coset space
  `Quotient (QuotientGroup.rightRel φ.range)` are `w`-small.

## References

* Generalizes the finite-index coset model `TauCeti.Rep.indSubtypeEquivPi` (and its coinvariant
  counterpart `Rep.indLeftCosetCoinvariantEquiv`), which in turn builds on Mathlib's
  `Rep.indToCoindAux`, `Rep.indToCoind`, and `Rep.coindToInd`.
-/

public section

open TauCeti.Rep
open scoped MonoidAlgebra

universe w u v₁ v₂ w'

namespace Representation

variable {k : Type u} {G : Type v₁} {H : Type v₂} [CommRing k] [Group G] [Group H]
  {φ : G →* H} {A : Type w'} [AddCommGroup A] [Module k A]

private noncomputable def indToFinsupp (ρ : Representation k G A) (hφ : Function.Injective φ) :
    IndV φ ρ →ₗ[k] (Quotient (QuotientGroup.rightRel φ.range) →₀ A) :=
  Coinvariants.lift _
    (TensorProduct.lift <|
      (Finsupp.lift _ _ _ fun h ↦
        Finsupp.lsingle (Quotient.mk (QuotientGroup.rightRel φ.range) h) ∘ₗ
          ρ (rightCosetFactorHom hφ h)) ∘ₗ
        (MonoidAlgebra.coeffLinearEquiv k).toLinearMap)
    fun g ↦ by
      ext h a
      simp only [LinearMap.coe_comp, Function.comp_apply, MonoidAlgebra.lsingle_apply]
      simp [map_mul]

private theorem indToFinsupp_mk (ρ : Representation k G A) (hφ : Function.Injective φ)
    (h : H) (a : A) :
    indToFinsupp ρ hφ (IndV.mk φ ρ h a) =
      Finsupp.single (Quotient.mk (QuotientGroup.rightRel φ.range) h)
        (ρ (rightCosetFactorHom hφ h) a) := by
  simp [indToFinsupp]

private theorem indV_mk_rightCosetFactorHom (hφ : Function.Injective φ)
    (ρ : Representation k G A) (h : H) (a : A) :
    IndV.mk φ ρ (Quotient.mk (QuotientGroup.rightRel φ.range) h).out
        (ρ (rightCosetFactorHom hφ h) a) =
      IndV.mk φ ρ h a := by
  rw [← map_rightCosetFactorHom_mul hφ h]
  have hrel := Coinvariants.mk_self_apply (ρ := tprod ((leftRegular k H).comp φ) ρ)
    (rightCosetFactorHom hφ h) (MonoidAlgebra.single (R := k) h 1 ⊗ₜ[k] a)
  simpa [IndV.mk, ofMulAction_single] using hrel

/-- **Coset decomposition of algebraic induction along an injective homomorphism.** For an
injective group homomorphism `φ : G →* H`, the `k`-module underlying `IndV φ ρ` is linearly
equivalent to the direct sum `Quotient (QuotientGroup.rightRel φ.range) →₀ A` of copies of `A`,
using the chosen representative `q.out` for each right coset `q`.

See `Representation.indVEquivFinsupp_mk` for the forward formula on generators and
`Representation.indVEquivFinsupp_symm_single` for the inverse formula on singletons. -/
noncomputable def indVEquivFinsupp (ρ : Representation k G A) (hφ : Function.Injective φ) :
    IndV φ ρ ≃ₗ[k] (Quotient (QuotientGroup.rightRel φ.range) →₀ A) :=
  LinearEquiv.ofLinearMap (indToFinsupp ρ hφ)
    (Finsupp.lsum k fun q ↦ IndV.mk φ ρ q.out)
    (Finsupp.lhom_ext' fun q ↦ LinearMap.ext fun a ↦ by
      simp [indToFinsupp, Quotient.out_eq])
    (IndV.hom_ext φ ρ fun h ↦ LinearMap.ext fun a ↦ by
      rw [LinearMap.comp_apply, LinearMap.comp_apply, indToFinsupp_mk, Finsupp.lsum_single,
        indV_mk_rightCosetFactorHom]
      conv_rhs => rw [LinearMap.comp_apply, LinearMap.id_apply])

/-- Evaluating `Representation.indVEquivFinsupp` on a generator `IndV.mk φ ρ h a` places
`ρ (TauCeti.Rep.rightCosetFactorHom hφ h) a` at the right coset of `h`. -/
@[simp↓]
theorem indVEquivFinsupp_mk (ρ : Representation k G A) (hφ : Function.Injective φ)
    (h : H) (a : A) :
    indVEquivFinsupp ρ hφ (IndV.mk φ ρ h a) =
      Finsupp.single (Quotient.mk (QuotientGroup.rightRel φ.range) h)
        (ρ (rightCosetFactorHom hφ h) a) :=
  indToFinsupp_mk ρ hφ h a

/-- Evaluating the inverse of `Representation.indVEquivFinsupp` on a singleton
`Finsupp.single q a` yields the generator at the chosen representative `q.out`. -/
@[simp]
theorem indVEquivFinsupp_symm_single (ρ : Representation k G A) (hφ : Function.Injective φ)
    (q : Quotient (QuotientGroup.rightRel φ.range)) (a : A) :
    (indVEquivFinsupp ρ hφ).symm (Finsupp.single q a) = IndV.mk φ ρ q.out a := by
  simp [indVEquivFinsupp]

/-- For an injective homomorphism `φ : G →* H`, `IndV φ ρ` is `w`-small whenever `A` and the
right coset space `Quotient (QuotientGroup.rightRel φ.range)` are `w`-small. -/
theorem small_indV (ρ : Representation k G A) (hφ : Function.Injective φ)
    [Small.{w} A] [Small.{w} (Quotient (QuotientGroup.rightRel φ.range))] :
    Small.{w} (IndV φ ρ) :=
  small_of_injective (indVEquivFinsupp ρ hφ).injective

namespace IntertwiningMap

variable {B : Type*} [AddCommGroup B] [Module k B] {ρ : Representation k G A}
  {σ : Representation k G B}

/-- `Representation.indVEquivFinsupp` intertwines `f.ind φ` with `Finsupp.mapRange.linearMap f`. -/
theorem indVEquivFinsupp_comp_ind (f : ρ.IntertwiningMap σ) (hφ : Function.Injective φ) :
    (indVEquivFinsupp σ hφ).toLinearMap ∘ₗ (f.ind φ).toLinearMap =
      Finsupp.mapRange.linearMap f.toLinearMap ∘ₗ (indVEquivFinsupp ρ hφ).toLinearMap := by
  refine IndV.hom_ext φ ρ fun h ↦ LinearMap.ext fun a ↦ ?_
  rw [LinearMap.comp_apply, LinearMap.comp_apply, LinearEquiv.coe_coe]
  conv_rhs => rw [LinearMap.comp_apply, LinearMap.comp_apply, LinearEquiv.coe_coe]
  rw [IntertwiningMap.coe_toLinearMap, IntertwiningMap.ind_mk, indVEquivFinsupp_mk,
    indVEquivFinsupp_mk, Finsupp.mapRange.linearMap_apply, Finsupp.mapRange_single]
  exact congrArg (Finsupp.single _) (LinearMap.congr_fun (f.isIntertwining' _) a).symm

/-- Pointwise form of `Representation.IntertwiningMap.indVEquivFinsupp_comp_ind`. -/
@[simp]
theorem indVEquivFinsupp_ind_apply (f : ρ.IntertwiningMap σ) (hφ : Function.Injective φ)
    (x : IndV φ ρ) :
    indVEquivFinsupp σ hφ (f.ind φ x) =
      Finsupp.mapRange f (map_zero _) (indVEquivFinsupp ρ hφ x) :=
  LinearMap.congr_fun (f.indVEquivFinsupp_comp_ind hφ) x

end IntertwiningMap

end Representation
