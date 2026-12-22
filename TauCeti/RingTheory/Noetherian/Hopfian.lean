/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.RingTheory.Ideal.Maps
public import Mathlib.RingTheory.Noetherian.Defs

/-!
# Surjective endomorphisms of Noetherian rings

A surjective ring endomorphism `f` of a Noetherian ring is injective: the kernels of the iterates
`f ^ n` form an increasing chain of ideals, which stabilizes, and an element of `ker f` is
`f ^ n y` for some `y` in `ker (f ^ (n + 1)) = ker (f ^ n)`.

This is the ring counterpart of Mathlib's `IsNoetherian.injective_of_surjective_endomorphism` for
modules: a ring endomorphism is semilinear over itself rather than linear, so the module statement
does not apply.

## Main declarations

* `RingHom.injective_of_surjective_of_isNoetherianRing`: a surjective endomorphism of a Noetherian
  ring is injective.
-/

public section

namespace RingHom

variable {S : Type*} [Ring S] [IsNoetherianRing S]

/-- **Noetherian rings are Hopfian.** A surjective ring endomorphism of a (left) Noetherian ring
is injective. -/
theorem injective_of_surjective_of_isNoetherianRing (f : S →+* S)
    (hf : Function.Surjective f) : Function.Injective f := by
  let ker : ℕ →o Ideal S := ⟨fun n ↦ RingHom.ker (f ^ n), monotone_nat_of_le_succ fun n x hx ↦ by
    rw [RingHom.mem_ker] at hx ⊢
    rw [pow_succ', RingHom.coe_mul, Function.comp_apply, hx, map_zero]⟩
  obtain ⟨n, hn⟩ := monotone_stabilizes_iff_noetherian.mpr (inferInstance : IsNoetherian S S) ker
  refine (injective_iff_map_eq_zero f).mpr fun x hx ↦ ?_
  obtain ⟨y, rfl⟩ := hf.iterate n x
  have hy : y ∈ ker (n + 1) := by
    rw [← coe_pow] at hx
    rw [OrderHom.coe_mk, RingHom.mem_ker, pow_succ', RingHom.coe_mul, Function.comp_apply, hx]
  rw [← hn (n + 1) n.le_succ, OrderHom.coe_mk, RingHom.mem_ker] at hy
  rwa [← coe_pow]

/-- A surjective ring endomorphism of a (left) Noetherian ring is bijective. -/
theorem bijective_of_surjective_of_isNoetherianRing (f : S →+* S)
    (hf : Function.Surjective f) : Function.Bijective f :=
  ⟨f.injective_of_surjective_of_isNoetherianRing hf, hf⟩

end RingHom
