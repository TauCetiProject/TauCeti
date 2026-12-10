/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.LinearAlgebra.Isomorphisms
public import TauCeti.RingTheory.Uniserial.Radical

/-!
# Radical filtrations of quotients of uniserial modules

A surjection from a uniserial module carries its module Jacobson radical onto the radical
of its target. Iterating this statement on the radical layers shows that the entire descending
radical filtration commutes with quotients. These statements do not require finite length.

Uniseriality is expressed by the native totality of the submodule order. Together with the
length computations in `TauCeti.RingTheory.Uniserial.Radical`, the quotient comparison supplies
the top and length invariants for the radical quotients in the Nakayama classification.

## References

* W. Crawley-Boevey, *Representations of Algebras* (2025), Section 1.11, Lemma (3).
* Biserial algebras roadmap, Sections 0.1 and 1.1.
-/

public section

namespace TauCeti

variable {R M N : Type*} [Ring R] [AddCommGroup M] [Module R M]
  [AddCommGroup N] [Module R N]

/-- A surjection from a uniserial module carries the module Jacobson radical onto the radical
of its target, including when the target is zero. -/
theorem map_jacobson_of_surjective_of_total
    [Std.Total (α := Submodule R M) (· ≤ ·)]
    (f : M →ₗ[R] N) (hf : Function.Surjective f) :
    (Module.jacobson R M).map f = Module.jacobson R N := by
  rcases subsingleton_or_nontrivial N with hN | hN
  · let := hN
    exact Subsingleton.elim _ _
  · let := hN
    apply Module.map_jacobson_of_ker_le hf
    apply le_jacobson_of_ne_top_of_total
    exact fun hker ↦ LinearMap.ne_zero_of_surjective hf (LinearMap.ker_eq_top.mp hker)

/-- Surjections from uniserial modules preserve every term of the descending module radical
filtration. No finiteness hypothesis is required. -/
theorem map_radicalPower_of_surjective_of_total
    [Std.Total (α := Submodule R M) (· ≤ ·)]
    (f : M →ₗ[R] N) (hf : Function.Surjective f) (n : ℕ) :
    (radicalPower R M n).map f = radicalPower R N n := by
  induction n with
  | zero => simp [LinearMap.range_eq_top.mpr hf]
  | succ n ih =>
    let g : radicalPower R M n →ₗ[R] radicalPower R N n :=
      f.restrict fun x hx ↦ by
        rw [← ih]
        exact Submodule.mem_map_of_mem hx
    have hg : Function.Surjective g := by
      intro y
      have hy : (y : N) ∈ (radicalPower R M n).map f := by
        rw [ih]
        exact y.property
      obtain ⟨x, hx, hxy⟩ := Submodule.mem_map.mp hy
      exact ⟨⟨x, hx⟩, Subtype.ext hxy⟩
    let := submodule_le_total_of_total (radicalPower R M n)
    have hcomp : (radicalPower R N n).subtype.comp g =
        f.comp (radicalPower R M n).subtype := rfl
    rw [radicalPower_succ, radicalPower_succ, ← Submodule.map_comp, ← hcomp,
      Submodule.map_comp, map_jacobson_of_surjective_of_total g hg]

/-- The radical filtration of any quotient of a uniserial module is the image of its radical
filtration under the quotient map. -/
theorem map_radicalPower_mkQ_of_total
    [Std.Total (α := Submodule R M) (· ≤ ·)] (U : Submodule R M) (n : ℕ) :
    (radicalPower R M n).map U.mkQ = radicalPower R (M ⧸ U) n :=
  map_radicalPower_of_surjective_of_total U.mkQ U.mkQ_surjective n

/-- Every nonzero quotient of a uniserial module has the same top as the original module.
The equivalence is induced by the quotient maps. -/
noncomputable def quotientTopEquivOfTotal
    [Std.Total (α := Submodule R M) (· ≤ ·)] (U : Submodule R M) (hU : U ≠ ⊤) :
    ((M ⧸ U) ⧸ Module.jacobson R (M ⧸ U)) ≃ₗ[R] M ⧸ Module.jacobson R M :=
  (Submodule.quotEquivOfEq _ _
    (map_jacobson_of_surjective_of_total U.mkQ U.mkQ_surjective).symm).trans
      (Submodule.quotientQuotientEquivQuotient U (Module.jacobson R M)
        (le_jacobson_of_ne_top_of_total U hU))

/-- The top comparison sends the class of the class of an element to its class in the
original top. -/
@[simp] theorem quotientTopEquivOfTotal_apply_mk_mk
    [Std.Total (α := Submodule R M) (· ≤ ·)]
    (U : Submodule R M) (hU : U ≠ ⊤) (x : M) :
    quotientTopEquivOfTotal U hU
      (Submodule.Quotient.mk (Submodule.Quotient.mk x)) = Submodule.Quotient.mk x := by
  rfl

/-- The length of a subquotient between two radical terms is the difference of their indices,
truncated at the composition length. The formula also includes reversed or oversized indices. -/
theorem length_radicalPower_quotient
    [Std.Total (α := Submodule R M) (· ≤ ·)] [IsNoetherian R M] [IsArtinian R M]
    (i j : ℕ) :
    Module.length R (radicalPower R M i ⧸
      (radicalPower R M j).comap (radicalPower R M i).subtype) =
      ↑(min j (Module.length R M).toNat - min i (Module.length R M).toNat) := by
  obtain hij | hji := le_total i j
  · let K := (radicalPower R M j).comap (radicalPower R M i).subtype
    have hK : Module.length R K = Module.length R (radicalPower R M j) :=
      (Submodule.submoduleOfEquivOfLe (radicalPower_antitone R M hij)).length_eq
    have h := Module.length_eq_add_of_exact K.subtype K.mkQ K.subtype_injective
      K.mkQ_surjective (LinearMap.exact_subtype_mkQ K)
    have ht := congrArg ENat.toNat h
    rw [ENat.toNat_add Module.length_ne_top Module.length_ne_top, hK,
      length_radicalPower, length_radicalPower] at ht
    simp only [ENat.toNat_natCast] at ht
    rw [← ENat.natCast_toNat
      (n := Module.length R (radicalPower R M i ⧸ K)) Module.length_ne_top]
    congr 1
    omega
  · have hK : (radicalPower R M j).comap (radicalPower R M i).subtype = ⊤ :=
      Submodule.comap_subtype_eq_top.mpr (radicalPower_antitone R M hji)
    simp [hK, Nat.sub_eq_zero_of_le (min_le_min_right _ hji)]

end TauCeti
