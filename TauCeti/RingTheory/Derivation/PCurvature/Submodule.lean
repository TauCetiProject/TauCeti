/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RingTheory.Connection.Submodule
public import TauCeti.RingTheory.Derivation.PCurvature.Basic

/-!
# `p`-curvature of horizontal submodules and kernel connections

Katz defines `p`-curvature in [Kat70, (5.0.4)]. For a connection
`c : ModuleConnection (KaehlerDifferential.D R A) M` and a horizontal submodule `P : Submodule A M`,
assume that `P.subtype.rTensor Ω[A⁄R]` is injective. Applying `IsHorizontal.pCurvature` to the
horizontal inclusion of `P` shows that the `p`-curvature of `c.restrict P hP h` is the restriction
of `c.pCurvature p D` to `P`. This also applies to the kernel connection `hf.kerConnection hr hk`
of a horizontal linear map `f`.

The restriction API follows the model of `pCurvature_quotient_mk` and
`pCurvature_quotient_eq_zero_iff` in `PCurvature/Quotient.lean`.

## Main results

* `TauCeti.ModuleConnection.coe_pCurvature_restrict`,
  `TauCeti.ModuleConnection.pCurvature_restrict_eq_zero_iff`: `p`-curvature on a horizontal
  submodule and its vanishing criterion.
* `TauCeti.ModuleConnection.IsHorizontal.coe_pCurvature_kerConnection`,
  `TauCeti.ModuleConnection.IsHorizontal.pCurvature_kerConnection_eq_zero_iff`: `p`-curvature on
  the kernel of a horizontal map and its vanishing criterion.

## References

* [Kat70] N. M. Katz, *Nilpotent connections and the monodromy theorem: applications of a
  result of Turrittin*, Publ. Math. IHÉS **39** (1970), 175–232, (5.0.4).
  <https://www.numdam.org/item/PMIHES_1970__39__175_0/>
-/

public section

open scoped KaehlerDifferential

namespace TauCeti.ModuleConnection

variable {R A M : Type*} [CommRing R] [CommRing A] [Algebra R A]
  [AddCommGroup M] [Module A M] [Module R M] [IsScalarTower R A M]

/-- The `p`-curvature of `c.restrict P hP h` is the restriction of `c.pCurvature p D` to `P`. -/
@[simp↓]
theorem coe_pCurvature_restrict (c : ModuleConnection (KaehlerDifferential.D R A) M)
    (P : Submodule A M) (hP : Function.Injective (P.subtype.rTensor Ω[A⁄R]))
    (h : ∀ x ∈ P, c x ∈ LinearMap.range (P.subtype.rTensor Ω[A⁄R]))
    (p : ℕ) [ExpChar A p] (D : Derivation R A A) (m : P) :
    ((c.restrict P hP h).pCurvature p D m : M) = c.pCurvature p D m :=
  ((isHorizontal_subtype_restrict hP h).pCurvature p D m).symm

/-- The `p`-curvature of `c.restrict P hP h` along `D` vanishes if and only if `c.pCurvature p D`
vanishes on `P`. -/
theorem pCurvature_restrict_eq_zero_iff (c : ModuleConnection (KaehlerDifferential.D R A) M)
    (P : Submodule A M) (hP : Function.Injective (P.subtype.rTensor Ω[A⁄R]))
    (h : ∀ x ∈ P, c x ∈ LinearMap.range (P.subtype.rTensor Ω[A⁄R]))
    (p : ℕ) [ExpChar A p] (D : Derivation R A A) :
    (c.restrict P hP h).pCurvature p D = 0 ↔ ∀ m ∈ P, c.pCurvature p D m = 0 := by
  refine ⟨fun h0 m hm ↦ ?_, fun h0 ↦ LinearMap.ext fun m ↦ Subtype.ext ?_⟩
  · have := congrArg Subtype.val (LinearMap.congr_fun h0 ⟨m, hm⟩)
    simpa only [coe_pCurvature_restrict, LinearMap.zero_apply, ZeroMemClass.coe_zero] using this
  · simpa only [coe_pCurvature_restrict, LinearMap.zero_apply, ZeroMemClass.coe_zero] using
      h0 m m.property

/-- The `p`-curvature of `hf.kerConnection hr hk` is the restriction of `c.pCurvature p D` to
`ker f`. -/
@[simp↓]
theorem IsHorizontal.coe_pCurvature_kerConnection {N : Type*} [AddCommGroup N] [Module A N]
    {c : ModuleConnection (KaehlerDifferential.D R A) M}
    {c' : ModuleConnection (KaehlerDifferential.D R A) N} {f : M →ₗ[A] N}
    (hf : c.IsHorizontal c' f)
    (hr : Function.Injective ((LinearMap.range f).subtype.rTensor Ω[A⁄R]))
    (hk : Function.Injective ((LinearMap.ker f).subtype.rTensor Ω[A⁄R]))
    (p : ℕ) [ExpChar A p] (D : Derivation R A A) (m : LinearMap.ker f) :
    ((hf.kerConnection hr hk).pCurvature p D m : M) = c.pCurvature p D m :=
  ((hf.isHorizontal_subtype_kerConnection hr hk).pCurvature p D m).symm

/-- The `p`-curvature of `hf.kerConnection hr hk` along `D` vanishes if and only if
`c.pCurvature p D` vanishes on `ker f`. -/
theorem IsHorizontal.pCurvature_kerConnection_eq_zero_iff {N : Type*} [AddCommGroup N] [Module A N]
    {c : ModuleConnection (KaehlerDifferential.D R A) M}
    {c' : ModuleConnection (KaehlerDifferential.D R A) N} {f : M →ₗ[A] N}
    (hf : c.IsHorizontal c' f)
    (hr : Function.Injective ((LinearMap.range f).subtype.rTensor Ω[A⁄R]))
    (hk : Function.Injective ((LinearMap.ker f).subtype.rTensor Ω[A⁄R]))
    (p : ℕ) [ExpChar A p] (D : Derivation R A A) :
    (hf.kerConnection hr hk).pCurvature p D = 0 ↔
      ∀ m ∈ LinearMap.ker f, c.pCurvature p D m = 0 := by
  have heq : hf.kerConnection hr hk =
      c.restrict (LinearMap.ker f) hk (fun _ ↦ hf.apply_mem_range_rTensor_ker hr) :=
    ((hf.eq_kerConnection_iff hr hk _).2
      (isHorizontal_subtype_restrict hk (fun _ ↦ hf.apply_mem_range_rTensor_ker hr))).symm
  rw [heq]
  exact c.pCurvature_restrict_eq_zero_iff (LinearMap.ker f) hk
    (fun _ ↦ hf.apply_mem_range_rTensor_ker hr) p D

end TauCeti.ModuleConnection
