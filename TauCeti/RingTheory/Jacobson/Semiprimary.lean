/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Module.Torsion.Basic
public import Mathlib.RingTheory.Jacobson.Semiprimary
public import TauCeti.RingTheory.Jacobson.Module.Filtration
public import TauCeti.RingTheory.Jacobson.Semilocal
import TauCeti.RingTheory.Ideal.Maps

/-!
# The radical quotient of a module

Let `I` be a two-sided ideal of `R` with `R ⧸ I` a semisimple ring. Then for *any* `R`-module `M`
the quotient `M ⧸ I • M` is a semisimple module: it is a module over `R ⧸ I`, annihilated by `I`,
and semisimplicity does not depend on which of the two rings the scalars are read in. Nothing about
`I` beyond semisimplicity of the quotient ring enters.

A ring is **semiprimary** when its Jacobson radical is nilpotent and the quotient by it is a
semisimple ring. Mathlib records that the ring `R ⧸ Ring.jacobson R` is then semisimple; the
special case of the above at `I = Ring.jacobson R` is the module-level consequence, that the
radical quotient of any module over a semiprimary ring is semisimple.

The radical quotient also sees every map into a semisimple module, since the Jacobson radical
annihilates semisimple modules (`IsSemisimpleModule.jacobson_le_annihilator`, to be fed to
`TauCeti.linearMapQuotientSMulTopEquiv`); and when `R ⧸ Ring.jacobson R` is finite, so is every
simple module, being cyclic and annihilated by the radical. Together these let the radical quotient
of a module be read off from the finite sets of maps into simple modules.

## Main results

* `TauCeti.isSemisimpleModule_quotient_smul_top`: `M ⧸ I • M` is a semisimple `R`-module whenever
  `R ⧸ I` is a semisimple ring.
* `TauCeti.isSemisimpleModule_quotient_jacobson_smul_top`: the radical quotient of any module over
  a semiprimary ring is a semisimple module.
* `TauCeti.jacobson_eq_jacobson_smul_top`: over a semilocal ring, the module Jacobson radical
  is the product of the ring Jacobson radical with the module.
* `Submodule.map_subtype_jacobson_eq_jacobson_smul`: over a semilocal ring, the radical of a
  submodule `U`, viewed in the ambient module, is `Ring.jacobson R • U`.
* `TauCeti.radicalPower_eq_jacobson_pow_smul_top`: over a semilocal ring the module radical
  filtration is given by powers of the ring Jacobson radical.
* `TauCeti.IsSimpleModule.finite_of_finite_quotient_jacobson`: a simple module over a ring with
  finite radical quotient is finite.
* `RingHom.isSemiprimaryRing_of_surjective` and `TwoSidedIdeal.Quotient.isSemiprimaryRing`:
  surjective images and quotients by two-sided ideals preserve semiprimarity.
-/

public section

namespace TauCeti

universe u v w

variable (R : Type u) [Ring R]

/-- **A module quotient by a semisimple ideal multiple is semisimple.** If `R ⧸ I` is a semisimple
ring then `M ⧸ I • M` is a semisimple `R`-module: it is a module over `R ⧸ I`, and semisimplicity
is insensitive to which of the two rings the scalars are read in. -/
theorem isSemisimpleModule_quotient_smul_top (I : Ideal R) [I.IsTwoSided] [IsSemisimpleRing (R ⧸ I)]
    (M : Type v) [AddCommGroup M] [Module R M] :
    IsSemisimpleModule R (M ⧸ I • (⊤ : Submodule R M)) :=
  (Module.isTorsionBySet_quotient_ideal_smul M I).isSemisimpleModule_iff.mp inferInstance

/-- **The radical quotient of a module over a semiprimary ring is semisimple.** The radical
quotient of a semiprimary ring is a semisimple ring, so this is
`TauCeti.isSemisimpleModule_quotient_smul_top` for the Jacobson radical. -/
theorem isSemisimpleModule_quotient_jacobson_smul_top (M : Type v) [AddCommGroup M] [Module R M]
    [IsSemiprimaryRing R] :
    IsSemisimpleModule R (M ⧸ Ring.jacobson R • (⊤ : Submodule R M)) :=
  isSemisimpleModule_quotient_smul_top R (Ring.jacobson R) M

/-- If the quotient by the ring Jacobson radical is semisimple, the module Jacobson radical
is the product of the ring Jacobson radical with the module. -/
theorem jacobson_eq_jacobson_smul_top (M : Type v) [AddCommGroup M] [Module R M]
    [IsSemilocalRing R] :
    Module.jacobson R M = Ring.jacobson R • (⊤ : Submodule R M) := by
  let := isSemisimpleModule_quotient_smul_top R (Ring.jacobson R) M
  exact le_antisymm (Module.jacobson_le_of_eq_bot (IsSemisimpleModule.jacobson_eq_bot R _))
    (Ring.jacobson_smul_top_le R M)

variable {R} in
/-- If the quotient of `R` by its Jacobson radical is semisimple, the image of the module
Jacobson radical of `U` under the inclusion into `M` is the product of the ring radical with `U`. -/
theorem _root_.Submodule.map_subtype_jacobson_eq_jacobson_smul
    {M : Type v} [AddCommGroup M] [Module R M]
    [IsSemilocalRing R] (U : Submodule R M) :
    (Module.jacobson R U).map U.subtype = Ring.jacobson R • U := by
  rw [jacobson_eq_jacobson_smul_top, Submodule.map_smul'', Submodule.map_subtype_top]

/-- If the quotient by the ring Jacobson radical is semisimple, as for a semiprimary ring,
iterating the module radical agrees with multiplication by powers of the ring radical. -/
theorem radicalPower_eq_jacobson_pow_smul_top (M : Type v) [AddCommGroup M] [Module R M]
    [IsSemilocalRing R] (n : ℕ) :
    radicalPower R M n = (Ring.jacobson R) ^ n • (⊤ : Submodule R M) := by
  induction n with
  | zero => rw [radicalPower_zero, Submodule.pow_zero, Ideal.one_eq_top, Submodule.top_smul]
  | succ n ih =>
    rw [radicalPower_succ, Submodule.map_subtype_jacobson_eq_jacobson_smul, ih,
      Ideal.IsTwoSided.pow_succ, Submodule.mul_smul]

variable {R}

/-- **A simple module over a ring with finite radical quotient is finite.** The Jacobson radical
annihilates a simple module, which is cyclic, so the module is a quotient of `R ⧸ J`. -/
theorem IsSimpleModule.finite_of_finite_quotient_jacobson [Finite (R ⧸ Ring.jacobson R)]
    (S : Type w) [AddCommGroup S] [Module R S] [IsSimpleModule R S] : Finite S := by
  have := IsSimpleModule.nontrivial R S
  obtain ⟨s, hs⟩ := exists_ne (0 : S)
  have hle : Ring.jacobson R ≤ LinearMap.ker (LinearMap.toSpanSingleton R S s) := fun r hr ↦ by
    rw [LinearMap.mem_ker, LinearMap.toSpanSingleton_apply]
    exact Module.mem_annihilator.mp (IsSemisimpleModule.jacobson_le_annihilator R S hr) s
  refine Finite.of_surjective ((Ring.jacobson R).liftQ _ hle) fun y ↦ ?_
  obtain ⟨x, rfl⟩ := IsSimpleModule.toSpanSingleton_surjective R hs y
  exact ⟨Submodule.Quotient.mk x, Submodule.liftQ_apply _ _ _⟩

/-- **A surjective image of a semiprimary ring is semiprimary.** Its radical quotient is a quotient
of the semisimple radical quotient of the source, and its Jacobson radical is the image of the
nilpotent radical of the source. -/
theorem _root_.RingHom.isSemiprimaryRing_of_surjective {S : Type*} [Ring S] [IsSemiprimaryRing R]
    (f : R →+* S) (hf : Function.Surjective f) : IsSemiprimaryRing S where
  isSemisimpleRing := (f.isSemilocalRing_of_surjective hf).isSemisimpleRing
  isNilpotent := by
    obtain ⟨n, hn⟩ := IsSemiprimaryRing.isNilpotent (R := R)
    refine ⟨n, ?_⟩
    rw [Submodule.zero_eq_bot, ← le_bot_iff, ← f.map_jacobson_of_surjective hf]
    refine (Ideal.pow_map_le_map_pow_of_surjective hf (Ring.jacobson R) n).trans ?_
    rw [hn, Submodule.zero_eq_bot, Ideal.map_bot]

open TwoSidedIdeal in
/-- A quotient of a semiprimary ring by a two-sided ideal is semiprimary. -/
instance _root_.TwoSidedIdeal.Quotient.isSemiprimaryRing [IsSemiprimaryRing R]
    (I : TwoSidedIdeal R) : IsSemiprimaryRing (R ⧸ I) :=
  (Quotient.mkRingHom I).isSemiprimaryRing_of_surjective (by
    rw [Quotient.coe_mkRingHom]
    exact TwoSidedIdeal.Quotient.mk_surjective I)

end TauCeti
