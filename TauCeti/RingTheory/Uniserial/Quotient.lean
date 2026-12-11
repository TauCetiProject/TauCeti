/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RingTheory.Jacobson.Module.Filtration
public import TauCeti.RingTheory.Uniserial.Basic

import Mathlib.LinearAlgebra.Isomorphisms

/-!
# Radical filtrations of quotients of uniserial modules

A surjection from a uniserial module carries its module Jacobson radical onto the radical
of its target. Iterating this statement on the radical layers shows that the entire descending
radical filtration commutes with quotients. These statements do not require finite length.

The quotient-top equivalence also applies to any submodule contained in the module Jacobson
radical. Together with the subquotient length formula `TauCeti.length_radicalPower_quotient`
in `TauCeti.RingTheory.Uniserial.Radical`, these results supply the top and length invariants
for the radical quotients in the Nakayama classification.

## References

* W. Crawley-Boevey, *Representations of Algebras* (2025), Section 1.11, Lemma (3).
-/

public section

namespace LinearMap

open TauCeti

variable {R S M N : Type*} [Ring R] [Ring S] [AddCommGroup M] [Module R M]
  [AddCommGroup N] [Module S N] {σ : R →+* S} [RingHomSurjective σ]

/-- A semilinear surjection from a uniserial module carries the module Jacobson radical onto the
radical of its target, including when the target is zero. -/
theorem map_jacobson_of_surjective_of_total
    [Std.Total (α := Submodule R M) (· ≤ ·)]
    (f : M →ₛₗ[σ] N) (hf : Function.Surjective f) :
    (Module.jacobson R M).map f = Module.jacobson S N := by
  rcases subsingleton_or_nontrivial N with hN | hN
  · let := hN
    exact Subsingleton.elim _ _
  · let := hN
    apply Module.map_jacobson_of_ker_le hf
    apply (LinearMap.ker f).le_jacobson_of_ne_top_of_total
    exact fun hker ↦ LinearMap.ne_zero_of_surjective hf (LinearMap.ker_eq_top.mp hker)

/-- Semilinear surjections from uniserial modules preserve every term of the descending module
radical filtration. The surjectivity hypothesis is expressed as a range equality so the
simplifier can discharge it for quotient maps. -/
@[simp] theorem map_radicalPower_of_surjective_of_total
    [Std.Total (α := Submodule R M) (· ≤ ·)]
    (f : M →ₛₗ[σ] N) (hf : f.range = ⊤) (n : ℕ) :
    (radicalPower R M n).map f = radicalPower S N n := by
  induction n with
  | zero => simp [hf]
  | succ n ih =>
    let U := radicalPower R M n
    let := U.submodule_le_total_of_total
    have hcomp : (U.map f).subtype.comp (f.submoduleMap U) = f.comp U.subtype := by
      ext x
      simp only [LinearMap.comp_apply, Submodule.subtype_apply, LinearMap.submoduleMap_coe_apply]
    calc
      (radicalPower R M (n + 1)).map f =
          ((Module.jacobson R U).map (f.submoduleMap U)).map (U.map f).subtype := by
        rw [radicalPower_succ, ← Submodule.map_comp, ← hcomp, Submodule.map_comp]
      _ = radicalPower S N (n + 1) := by
        rw [(f.submoduleMap U).map_jacobson_of_surjective_of_total (f.submoduleMap_surjective U),
          radicalPower_succ]
        exact congrArg (fun V : Submodule S N ↦ (Module.jacobson S V).map V.subtype) ih

end LinearMap

namespace Submodule

variable {R M : Type*} [Ring R] [AddCommGroup M] [Module R M]

/-- Quotienting by a submodule of the Jacobson radical preserves the module's top.
The equivalence is induced by the quotient maps. -/
noncomputable def quotientTopEquivOfLeJacobson
    (U : Submodule R M) (hU : U ≤ Module.jacobson R M) :
    ((M ⧸ U) ⧸ Module.jacobson R (M ⧸ U)) ≃ₗ[R] M ⧸ Module.jacobson R M :=
  (quotEquivOfEq _ _ (Module.jacobson_quotient_of_le hU)).trans
    (quotientQuotientEquivQuotient U (Module.jacobson R M) hU)

/-- The top comparison sends the class of the class of an element to its class in the original
top. -/
@[simp] theorem quotientTopEquivOfLeJacobson_apply_mk_mk
    (U : Submodule R M) (hU : U ≤ Module.jacobson R M) (x : M) :
    U.quotientTopEquivOfLeJacobson hU (Quotient.mk (Quotient.mk x)) = Quotient.mk x := by
  rw [quotientTopEquivOfLeJacobson, LinearEquiv.trans_apply, quotEquivOfEq_mk]
  exact quotientQuotientEquivQuotientAux_mk_mk U (Module.jacobson R M) hU x

/-- The inverse top comparison takes the class of an element to its iterated quotient class. -/
@[simp] theorem quotientTopEquivOfLeJacobson_symm_apply_mk
    (U : Submodule R M) (hU : U ≤ Module.jacobson R M) (x : M) :
    (U.quotientTopEquivOfLeJacobson hU).symm (Quotient.mk x) = Quotient.mk (Quotient.mk x) := by
  rw [← U.quotientTopEquivOfLeJacobson_apply_mk_mk hU x, LinearEquiv.symm_apply_apply]

end Submodule
