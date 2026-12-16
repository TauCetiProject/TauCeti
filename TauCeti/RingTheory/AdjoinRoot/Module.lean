/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Module.Torsion.Basic
public import Mathlib.RingTheory.AdjoinRoot
public import TauCeti.Algebra.Module.Submodule.Pointwise
import TauCeti.LinearAlgebra.Quotient.Map
import TauCeti.RingTheory.AdjoinRoot.Basic

/-!
# Quotient modules over `AdjoinRoot`

Let `f` be a polynomial over a commutative ring `R` and `N` an `R[X]`-module. The quotient
`R[X]/(f) = AdjoinRoot f` acts on `N/(f)N` (`Polynomial.instModuleAdjoinRootQuotientSMulTop`),
through Mathlib's action `Module.instQuotientIdealSubmoduleHSMulTop` of `R[X]/I` on `N/IN`.

For an ideal `I` of `R`, the class of `p` in the `R`-module `R[X]/(f)` lies in `I · R[X]/(f)`
exactly when `p` lies in `(f) + I[X]` (`AdjoinRoot.mk_mem_smul_top_iff`), as for the quotients of
`R`-modules in `Submodule.Quotient.mk_mem_smul_top_iff`.

For `g ∣ f`, the reduction `N/(f)N → N/(g)N` is semilinear over the reduction
`AdjoinRoot.algHomOfDvd : R[X]/(f) → R[X]/(g)` (`AdjoinRoot.factor_smul`). This is the case of
principal ideals of `Submodule.factor_smul`, for the reductions of ideal quotients. Bundled as a
semilinear map, the reduction is `AdjoinRoot.factorSemilinearMap`.

## Main definitions

* `Polynomial.instModuleAdjoinRootQuotientSMulTop`: the action of `R[X]/(f)` on `N/(f)N`.
* `AdjoinRoot.factorSemilinearMap`: for `g ∣ f`, the reduction `N/(f)N → N/(g)N`, semilinear over
  `AdjoinRoot.algHomOfDvd`.

## Main results

* `AdjoinRoot.mk_smul`: the class of `p` in `R[X]/(f)` acts on `N/(f)N` as `p`.
* `AdjoinRoot.mk_mem_smul_top_iff`: the class of `p` in `R[X]/(f)` lies in `I · R[X]/(f)`, for an
  ideal `I` of `R`, exactly when `p ∈ (f) + I[X]`.
* `AdjoinRoot.factor_smul`: the reduction `N/(f)N → N/(g)N` sends `c • y` to the reduction of `c`
  times that of `y`.
-/

public section

open Polynomial

variable {R : Type*} [CommRing R] {N : Type*} [AddCommGroup N] [Module R[X] N]

namespace Polynomial

/-- The quotient `R[X]/(f)` acts on `N/(f)N`, through Mathlib's action
`Module.instQuotientIdealSubmoduleHSMulTop` of `R[X]/I` on `N/IN`. -/
noncomputable instance instModuleAdjoinRootQuotientSMulTop (f : R[X]) :
    Module (AdjoinRoot f) (N ⧸ (Ideal.span {f} • ⊤ : Submodule R[X] N)) :=
  inferInstanceAs (Module (R[X] ⧸ Ideal.span {f}) _)

end Polynomial

namespace AdjoinRoot

/-- The class of `p` in `AdjoinRoot f = R[X]/(f)` acts on `N/(f)N` as `p`. -/
@[simp]
theorem mk_smul (f p : R[X]) (y : N ⧸ (Ideal.span {f} • ⊤ : Submodule R[X] N)) :
    mk f p • y = p • y :=
  Module.IsTorsionBySet.mk_smul (Module.isTorsionBySet_quotient_ideal_smul N _) p y

/-- For an ideal `I` of `R`, the class of `p` in `R[X]/(f)` lies in `I · R[X]/(f)` exactly when `p`
lies in `(f) + I[X]`. -/
theorem mk_mem_smul_top_iff {f p : R[X]} {I : Ideal R} :
    mk f p ∈ (I • ⊤ : Submodule R (AdjoinRoot f)) ↔ p ∈ Ideal.span {f} ⊔ I.map C := by
  -- `I · R[X]/(f)` is the image of `I[X]` under `mk f`, the quotient map by `(f)`.
  rw [Ideal.smul_top_eq_map, Submodule.restrictScalars_mem, algebraMap_eq, of, ← Ideal.map_map,
    sup_comm]
  exact Ideal.mem_quotient_iff_mem_sup

/-- For `g ∣ f`, the reduction `N/(f)N → N/(g)N` is semilinear over the reduction
`AdjoinRoot.algHomOfDvd : R[X]/(f) → R[X]/(g)`. -/
@[simp]
theorem factor_smul {f g : R[X]} (h : g ∣ f) (c : AdjoinRoot f)
    (y : N ⧸ (Ideal.span {f} • ⊤ : Submodule R[X] N)) :
    Submodule.factor (Submodule.ideal_span_singleton_smul_le_of_dvd h ⊤) (c • y) =
      algHomOfDvd R f g h c •
        Submodule.factor (Submodule.ideal_span_singleton_smul_le_of_dvd h ⊤) y := by
  have hle := Ideal.span_singleton_le_span_singleton.2 h
  -- `AdjoinRoot.algHomOfDvd` is the reduction of ideal quotients `R[X]/(f) → R[X]/(g)`, as
  -- `AdjoinRoot.mk f` is the quotient map by `(f)`.
  have hc : algHomOfDvd R f g h c = Ideal.Quotient.factor hle c := by
    induction c using AdjoinRoot.induction_on with
    | ih p => exact (algHomOfDvd_mk h p).trans (Ideal.Quotient.factor_mk hle p).symm
  rw [hc]
  exact Submodule.factor_smul hle c y

variable (N) in
/-- For `g ∣ f`, the reduction `N/(f)N → N/(g)N` as a semilinear map over the reduction
`AdjoinRoot.algHomOfDvd : R[X]/(f) → R[X]/(g)`. -/
noncomputable def factorSemilinearMap {f g : R[X]} (h : g ∣ f) :
    N ⧸ (Ideal.span {f} • ⊤ : Submodule R[X] N)
      →ₛₗ[(algHomOfDvd R f g h : AdjoinRoot f →+* AdjoinRoot g)]
      N ⧸ (Ideal.span {g} • ⊤ : Submodule R[X] N) where
  toFun := Submodule.factor (Submodule.ideal_span_singleton_smul_le_of_dvd h ⊤)
  map_add' := map_add _
  map_smul' := factor_smul h

/-- The bundled reduction is the reduction `Submodule.factor` of quotient modules. -/
@[simp]
theorem factorSemilinearMap_apply {f g : R[X]} (h : g ∣ f)
    (y : N ⧸ (Ideal.span {f} • ⊤ : Submodule R[X] N)) :
    factorSemilinearMap N h y =
      Submodule.factor (Submodule.ideal_span_singleton_smul_le_of_dvd h ⊤) y :=
  (rfl)

end AdjoinRoot
