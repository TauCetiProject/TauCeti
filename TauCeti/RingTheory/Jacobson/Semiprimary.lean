/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Module.Torsion.Basic
public import Mathlib.RingTheory.Jacobson.Semiprimary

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
* `TauCeti.IsSimpleModule.finite_of_finite_quotient_jacobson`: a simple module over a ring with
  finite radical quotient is finite.
* `TauCeti.Ring.mem_jacobson_iff_forall_smul_eq_zero`: the Jacobson radical is the set of elements
  acting by zero on every simple module.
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

/-- **The Jacobson radical is the common annihilator of the simple modules.** An element of `R`
lies in the Jacobson radical if and only if it acts by zero on every simple `R`-module. It suffices
to test the simple modules in the universe of `R`, the quotients of `R` by its maximal left
ideals. -/
theorem Ring.mem_jacobson_iff_forall_smul_eq_zero {x : R} :
    x ∈ Ring.jacobson R ↔ ∀ (S : Type u) [AddCommGroup S] [Module R S] [IsSimpleModule R S]
      (s : S), x • s = 0 := by
  refine ⟨fun hx S _ _ _ s ↦
    Module.mem_annihilator.mp (IsSemisimpleModule.jacobson_le_annihilator R S hx) s, fun h ↦ ?_⟩
  rw [Ring.jacobson, Module.jacobson, Submodule.mem_sInf]
  intro I hI
  have : IsSimpleModule R (R ⧸ I) := (isSimpleModule_iff_isCoatom).mpr hI
  simpa [← Submodule.Quotient.mk_smul, Submodule.Quotient.mk_eq_zero] using
    h (R ⧸ I) (Submodule.Quotient.mk 1)

end TauCeti
