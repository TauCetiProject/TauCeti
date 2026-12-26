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
`R`-modules in `Submodule.Quotient.mk_mem_smul_top_iff`. Hence such a `p` sends `N/(f)N` into
`I · N/(f)N`, for every `R[X]`-module `N` (`AdjoinRoot.smul_mem_smul_top_of_mem_span_sup`).

For `g ∣ f`, the reduction `N/(f)N → N/(g)N` is semilinear over the reduction
`AdjoinRoot.algHomOfDvd : R[X]/(f) → R[X]/(g)` (`AdjoinRoot.factor_smul`). This is the case of
principal ideals of `Submodule.factor_smul`, for the reductions of ideal quotients. Bundled as a
semilinear map, the reduction is `AdjoinRoot.factorSemilinearMap`.

An `R[X]`-linear equivalence `e : R[X] ≃ N` identifies `R[X]/(f)` with `N/(f)N`, linearly over
`R[X]/(f)` (`LinearEquiv.quotientSMulTopEquiv`): a residue goes to its action on the class of `e 1`
in `N/(f)N`. This is Mathlib's equivalence `Submodule.Quotient.equiv` of the quotients induced by
`e`, and it commutes with the reductions modulo divisors of `f`.

## Main definitions

* `Polynomial.instModuleAdjoinRootQuotientSMulTop`: the action of `R[X]/(f)` on `N/(f)N`.
* `AdjoinRoot.factorSemilinearMap`: for `g ∣ f`, the reduction `N/(f)N → N/(g)N`, semilinear over
  `AdjoinRoot.algHomOfDvd`.
* `LinearEquiv.quotientSMulTopEquiv e f`: the identification of `R[X]/(f)` with `N/(f)N` induced by
  a linear equivalence `e : R[X] ≃ N`.

## Main results

* `AdjoinRoot.mk_smul`: the class of `p` in `R[X]/(f)` acts on `N/(f)N` as `p`.
* `AdjoinRoot.mk_mem_smul_top_iff`: the class of `p` in `R[X]/(f)` lies in `I · R[X]/(f)`, for an
  ideal `I` of `R`, exactly when `p ∈ (f) + I[X]`.
* `AdjoinRoot.smul_mem_smul_top_of_mem_span_sup`: such a `p` sends `N/(f)N` into `I · N/(f)N`.
* `AdjoinRoot.factor_smul`: the reduction `N/(f)N → N/(g)N` sends `c • y` to the reduction of `c`
  times that of `y`.
* `LinearEquiv.quotientSMulTopEquiv_mk`, `LinearEquiv.factor_quotientSMulTopEquiv`: the
  identification induced by `e` sends the class of `p` to the class of `e p`, and commutes with the
  reductions modulo divisors of `f`.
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

/-- If `N` is also an `R`-module compatibly with the action of `R[X]`, the actions of `R` and of
`R[X]/(f)` on `N/(f)N` are compatible. -/
instance [Module R N] [IsScalarTower R R[X] N] (f : R[X]) :
    IsScalarTower R (AdjoinRoot f) (N ⧸ (Ideal.span {f} • ⊤ : Submodule R[X] N)) :=
  .of_algebraMap_smul fun r y ↦ by
    rw [algebraMap_eq, ← mk_C, mk_smul, ← Polynomial.algebraMap_eq, algebraMap_smul]

/-- For an ideal `I` of `R`, a polynomial in `(f) + I[X]` sends `N/(f)N` into `I · N/(f)N`. -/
theorem smul_mem_smul_top_of_mem_span_sup [Module R N] [IsScalarTower R R[X] N] {f p : R[X]}
    {I : Ideal R} (hp : p ∈ Ideal.span {f} ⊔ I.map C)
    (y : N ⧸ (Ideal.span {f} • ⊤ : Submodule R[X] N)) :
    p • y ∈ (I • ⊤ : Submodule R (N ⧸ (Ideal.span {f} • ⊤ : Submodule R[X] N))) := by
  rw [← mk_smul f p y]
  exact Submodule.smul_top_le_comap_smul_top I
    ((LinearMap.toSpanSingleton (AdjoinRoot f) _ y).restrictScalars R)
    (mk_mem_smul_top_iff.2 hp)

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

/-! ### Free modules of rank one -/

namespace LinearEquiv

variable (e : R[X] ≃ₗ[R[X]] N)

/-- An `R[X]`-linear equivalence `e : R[X] ≃ N` identifies `R[X]/(f)` with `N/(f)N`, linearly over
`R[X]/(f)`: a residue `c` goes to `c` acting on the class of `e 1` in `N/(f)N`. -/
noncomputable def quotientSMulTopEquiv (f : R[X]) :
    AdjoinRoot f ≃ₗ[AdjoinRoot f] N ⧸ (Ideal.span {f} • ⊤ : Submodule R[X] N) :=
  LinearEquiv.ofBijective (LinearMap.toSpanSingleton _ _ (Submodule.Quotient.mk (e 1))) <| by
    -- The map is Mathlib's equivalence `R[X]/(f) ≃ N/(f)N` induced by `e`, which sends the class
    -- of `p` to the class of `e p = p • e 1`.
    have hmap : Submodule.map (e : R[X] →ₗ[R[X]] N) (Ideal.span {f}) = Ideal.span {f} • ⊤ := by
      conv_lhs => rw [← Ideal.mul_top (Ideal.span {f}), ← smul_eq_mul]
      rw [Submodule.map_smul'', Submodule.map_top, LinearEquiv.range]
    have hE : ⇑(LinearMap.toSpanSingleton (AdjoinRoot f) _ (Submodule.Quotient.mk (e 1))) =
        Submodule.Quotient.equiv _ _ e hmap := funext fun c ↦ by
      induction c using AdjoinRoot.induction_on with
      | ih p =>
        -- `AdjoinRoot f` is by definition the quotient `R[X] ⧸ Ideal.span {f}`, in which
        -- `AdjoinRoot.mk f p` is the class `Submodule.Quotient.mk p` of `p`.
        change _ = Submodule.Quotient.equiv _ _ e hmap (Submodule.Quotient.mk p)
        rw [Submodule.Quotient.equiv_apply, Submodule.mapQ_apply, LinearEquiv.coe_toLinearMap]
        simp [← Submodule.Quotient.mk_smul, ← map_smul]
    rw [hE]
    exact (Submodule.Quotient.equiv _ _ e hmap).bijective

/-- The identification induced by `e` sends a residue `c` to `c` acting on the class of `e 1`. -/
theorem quotientSMulTopEquiv_apply {f : R[X]} (c : AdjoinRoot f) :
    e.quotientSMulTopEquiv f c = c • Submodule.Quotient.mk (e 1) := by
  rw [quotientSMulTopEquiv, LinearEquiv.ofBijective_apply, LinearMap.toSpanSingleton_apply]

/-- The identification induced by `e` sends the class of `p` to the class of `e p`. -/
@[simp]
theorem quotientSMulTopEquiv_mk (f p : R[X]) :
    e.quotientSMulTopEquiv f (AdjoinRoot.mk f p) = Submodule.Quotient.mk (e p) := by
  simp [quotientSMulTopEquiv_apply, ← Submodule.Quotient.mk_smul, ← map_smul]

/-- The inverse identification sends the class of `n` to the class of `e.symm n`. -/
@[simp]
theorem quotientSMulTopEquiv_symm_mk (f : R[X]) (n : N) :
    (e.quotientSMulTopEquiv f).symm (Submodule.Quotient.mk n) = AdjoinRoot.mk f (e.symm n) := by
  rw [LinearEquiv.symm_apply_eq, quotientSMulTopEquiv_mk, LinearEquiv.apply_symm_apply]

/-- For `g ∣ f`, the identifications induced by `e` commute with the reductions modulo `g`. -/
@[simp]
theorem factor_quotientSMulTopEquiv {f g : R[X]} (h : g ∣ f) (c : AdjoinRoot f) :
    Submodule.factor (Submodule.ideal_span_singleton_smul_le_of_dvd h ⊤)
        (e.quotientSMulTopEquiv f c) =
      e.quotientSMulTopEquiv g (AdjoinRoot.algHomOfDvd R f g h c) := by
  rw [quotientSMulTopEquiv_apply, quotientSMulTopEquiv_apply, AdjoinRoot.factor_smul,
    ← Submodule.mkQ_apply, Submodule.factor_mk, Submodule.mkQ_apply]

end LinearEquiv
