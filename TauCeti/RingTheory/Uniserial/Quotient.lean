/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RingTheory.Jacobson.Module.Filtration
public import TauCeti.RingTheory.Uniserial.Basic

/-!
# Radical filtrations of quotients of uniserial modules

A surjective semilinear map from a uniserial module carries its module Jacobson radical onto
the radical of its target when the scalar homomorphism is surjective. Iterating this statement
on the radical layers shows that such maps preserve every term of the descending radical
filtration. These statements do not require finite length.

## References

* W. Crawley-Boevey, *Representations of Algebras* (2025), Section 1.11, Lemma (3).
-/

public section

namespace LinearMap

open TauCeti

variable {R S M N : Type*} [Ring R] [Ring S] [AddCommGroup M] [Module R M]
  [AddCommGroup N] [Module S N] {σ : R →+* S} [RingHomSurjective σ]

/-- If the scalar homomorphism `σ` is surjective, a surjective semilinear map `f` from a uniserial
module carries the module Jacobson radical onto the radical of its target, including when the
target is zero. -/
theorem map_jacobson_of_surjective_of_total
    [Std.Total (α := Submodule R M) (· ≤ ·)]
    (f : M →ₛₗ[σ] N) (hf : Function.Surjective f) :
    (Module.jacobson R M).map f = Module.jacobson S N := by
  rcases subsingleton_or_nontrivial N with hN | hN
  · exact Subsingleton.elim _ _
  · apply Module.map_jacobson_of_ker_le hf
    apply (LinearMap.ker f).le_jacobson_of_ne_top_of_total
    exact fun hker ↦ LinearMap.ne_zero_of_surjective hf (LinearMap.ker_eq_top.mp hker)

/-- If the scalar homomorphism `σ` is surjective, a surjective semilinear map `f` from a uniserial
module preserves every term of the descending module radical filtration. The surjectivity of `f`
is expressed as `f.range = ⊤` so the simplifier can discharge it for quotient maps. -/
@[simp] theorem map_radicalPower_of_range_eq_top_of_total
    [Std.Total (α := Submodule R M) (· ≤ ·)]
    (f : M →ₛₗ[σ] N) (hf : f.range = ⊤) (n : ℕ) :
    (radicalPower R M n).map f = radicalPower S N n := by
  induction n with
  | zero => simp [hf]
  | succ n ih =>
    let U := radicalPower R M n
    calc
      (radicalPower R M (n + 1)).map f =
          ((Module.jacobson R U).map (f.submoduleMap U)).map (U.map f).subtype :=
        f.map_radicalPower_succ n
      _ = radicalPower S N (n + 1) := by
        rw [(f.submoduleMap U).map_jacobson_of_surjective_of_total (f.submoduleMap_surjective U),
          radicalPower_succ]
        exact congrArg (fun V : Submodule S N ↦ (Module.jacobson S V).map V.subtype) ih

end LinearMap
