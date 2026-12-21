/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.SpecialFunctions.Complex.Circle
public import Mathlib.Topology.Algebra.Group.Matrix
public import TauCeti.NumberTheory.LocalField.Topology
public import TauCeti.RepresentationTheory.Smooth.CompactInduction.TwistedCoinvariants
public import TauCeti.LinearAlgebra.Matrix.GeneralLinearGroup.UpperUnitriangular.FinTwo
public import TauCeti.Topology.Algebra.Group.Units.TotallyDisconnected
public import TauCeti.Topology.Algebra.Matrix.GeneralLinearGroup.UpperUnitriangular
import TauCeti.Topology.Algebra.AddChar
import TauCeti.Topology.Algebra.Group.OpenSubgroup.Compact
import TauCeti.Topology.Instances.Matrix

/-!
# The Whittaker unit for `GL₂`

Let `K` be a nonarchimedean local field, `G = GL₂(K)`, `U = {!![1, b; 0, 1]}` the
upper-unitriangular subgroup (`TauCeti.upperUnitriangularGroup (Fin 2) K`) and `e` a continuous
additive character of `K`, giving the character `θ(!![1, b; 0, 1]) = e(b)` of `U`
(`TauCeti.whittakerCharacter`). The **Whittaker unit**
`I_unit` (`TauCeti.whittakerUnit`) is the quotient of `C_c^∞(G, ℂ)` by the span of the functions
`x ↦ f(u x) - θ(u) f(x)`, with `G` acting by right translation. For a nontrivial `e`, Dor shows
that it is the unit object of the exotic tensor product of smooth representations of `G`
(Construction 3.10); that unit property is not proved here.

By the general comparison of twisted coinvariants with compact induction
(`TauCeti.twistedCoinvariantsEquiv`), `I_unit` is isomorphic to `c-Ind_U^G θ`, the smooth functions
`W` on `G` with `W(u g) = θ(u) W(g)` and compact support modulo `U`, the isomorphism sending the
class of `f` to its Whittaker function `g ↦ ∫_U θ(u)⁻¹ f(u g) du` (`TauCeti.whittakerUnitEquiv`).
This uses that compact open subgroups of `U` have invertible pro-order in `ℂ`, as `ℂ` has
characteristic zero.

## Main definitions

* `TauCeti.whittakerCharacter e`: the character `!![1, b; 0, 1] ↦ e(b)` of the
  upper-unitriangular subgroup.
* `TauCeti.whittakerUnit e`: the Whittaker unit `I_unit`.
* `TauCeti.whittakerUnitEquiv e he μ hμ`: the isomorphism `I_unit ≃ c-Ind_U^G θ`.

## Main results

* `TauCeti.coe_whittakerCharacter_upperRightHom`: `θ(!![1, b; 0, 1]) = e(b)`.
* `TauCeti.isSmoothCharacter_whittakerCharacter`: `θ` is smooth.
* `TauCeti.whittakerUnitEquiv_mk`, `TauCeti.whittakerUnitEquiv_mk_apply`: the isomorphism sends
  `f` to its Whittaker function.

## References

* Gal Dor, *Exotic Monoidal Structures and Abstractly Automorphic Representations for GL(2)*,
  Forum of Mathematics, Pi 11 (2023), e20, Construction 3.10 and Remark 3.11.
-/

public section

noncomputable section

open Matrix Representation LocallyConstant

namespace TauCeti

section Character

variable {R : Type*} [Ring R] (e : AddChar R Circle)

/-- The **Whittaker character** `θ(!![1, b; 0, 1]) = e(b)` of the upper-unitriangular
subgroup of `GL₂(R)` attached to an additive character `e` of `R`. -/
def whittakerCharacter : upperUnitriangularGroup (Fin 2) R →* ℂˣ :=
  Circle.toUnits.comp (e.toMonoidHom.comp UpperUnitriangularGroup.finTwoCoord)

@[simp]
theorem coe_whittakerCharacter_apply (u : upperUnitriangularGroup (Fin 2) R) :
    (whittakerCharacter e u : ℂ) = e (((u : GL (Fin 2) R) : Matrix (Fin 2) (Fin 2) R) 0 1) := by
  simp [whittakerCharacter]

/-- The Whittaker character takes the value `e(b)` at `!![1, b; 0, 1]`. -/
theorem coe_whittakerCharacter_upperRightHom (b : R) :
    (whittakerCharacter e ⟨GeneralLinearGroup.upperRightHom b,
      UpperUnitriangularGroup.upperRightHom_mem_upperUnitriangularGroup b⟩ : ℂ) = e b := by
  simp

/-- The Whittaker character of a continuous additive character of a nonarchimedean ring is
smooth. -/
theorem isSmoothCharacter_whittakerCharacter [TopologicalSpace R] [IsTopologicalRing R]
    [NonarchimedeanAddGroup R] (he : Continuous e) :
    IsSmoothCharacter (whittakerCharacter e) := by
  refine isSmoothCharacter_iff.2 (Subgroup.isOpen_of_mem_nhds (g := 1) _ ?_)
  have hc : Continuous fun u : upperUnitriangularGroup (Fin 2) R ↦
      ((u : GL (Fin 2) R) : Matrix (Fin 2) (Fin 2) R) 0 1 :=
    (Units.continuous_val.comp continuous_subtypeVal).matrix_elem 0 1
  refine Filter.mem_of_superset (hc.continuousAt (x := 1) |>.preimage_mem_nhds
    (by simpa using AddChar.setOf_eq_one_mem_nhds_zero he)) fun u hu ↦ ?_
  rw [Set.mem_preimage, Set.mem_ofPred_eq] at hu
  rw [SetLike.mem_coe, MonoidHom.mem_ker, ← Units.val_inj]
  simp [hu]

end Character

section Whittaker

variable {K : Type*} [Field K] [ValuativeRel K] [TopologicalSpace K] [IsNonarchimedeanLocalField K]
  (e : AddChar K Circle)

/-- The **Whittaker unit** `I_unit`: the `θ`-twisted coinvariant quotient of `C_c^∞(GL₂(K), ℂ)`
by the span of the functions `x ↦ f(u x) - θ(u) f(x)` for `u` upper unitriangular, with `GL₂(K)`
acting by right translation. For nontrivial `e`, Dor shows that this is the unit of the exotic
product on smooth representations of `GL₂(K)` (Construction 3.10); that is not proved here. -/
abbrev whittakerUnit : Representation ℂ (GL (Fin 2) K)
    (compactlySupported ℂ (GL (Fin 2) K) ℂ ⧸
      (twistedCoinvariantsKer (whittakerCharacter e)).toSubmodule) :=
  twistedCoinvariants (whittakerCharacter e)

/-- **The Whittaker unit is compactly induced**: for a continuous additive character `e` and a
nonzero Haar measure `μ` on the upper-unitriangular subgroup `U`, the integral
`f ↦ (g ↦ ∫_U θ(u)⁻¹ f(u g) dμ(u))` identifies `I_unit` with `c-Ind_U^{GL₂(K)} θ`. -/
def whittakerUnitEquiv (he : Continuous e)
    (μ : HaarMeasureWithValues ℂ (upperUnitriangularGroup (Fin 2) K)) (hμ : μ ≠ 0) :
    (whittakerUnit e).Equiv
      (ofLinearCharacter (whittakerCharacter e)).compactInduction.toRepresentation :=
  twistedCoinvariantsEquiv _ (isClosed_upperUnitriangularGroup (Fin 2) K)
    (isSmoothCharacter_whittakerCharacter e he) μ
    (fun _ hU ↦ have := isCompact_iff_compactSpace.mp hU; hasUnitProOrder_of_algebra ℂ) hμ

/-- The class of a test function `f` is sent to its twisted integral over `U`. -/
@[simp]
theorem whittakerUnitEquiv_mk (he : Continuous e)
    (μ : HaarMeasureWithValues ℂ (upperUnitriangularGroup (Fin 2) K)) (hμ : μ ≠ 0)
    (f : compactlySupported ℂ (GL (Fin 2) K) ℂ) :
    whittakerUnitEquiv e he μ hμ (Submodule.Quotient.mk f) =
      twistedIntegral (whittakerCharacter e) (isClosed_upperUnitriangularGroup (Fin 2) K)
        (isSmoothCharacter_whittakerCharacter e he) μ f :=
  twistedCoinvariantsEquiv_mk ..

/-- The class of a test function `f` is sent to its Whittaker function
`g ↦ ∫_U θ(u)⁻¹ f(u g) dμ(u)`. -/
theorem whittakerUnitEquiv_mk_apply (he : Continuous e)
    (μ : HaarMeasureWithValues ℂ (upperUnitriangularGroup (Fin 2) K)) (hμ : μ ≠ 0)
    (f : compactlySupported ℂ (GL (Fin 2) K) ℂ) (g : GL (Fin 2) K) :
    (whittakerUnitEquiv e he μ hμ (Submodule.Quotient.mk f) :
      (ofLinearCharacter (whittakerCharacter e)).coindV
        (upperUnitriangularGroup (Fin 2) K).subtype) g =
      μ.integral (twistedIntegrand (whittakerCharacter e)
        (isClosed_upperUnitriangularGroup (Fin 2) K)
        (isSmoothCharacter_whittakerCharacter e he) f g) := by
  rw [whittakerUnitEquiv_mk, twistedIntegral_apply]

end Whittaker

end TauCeti
