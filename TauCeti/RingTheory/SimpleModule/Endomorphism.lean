/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.LinearAlgebra.FiniteDimensional.Basic
public import Mathlib.RingTheory.SimpleModule.Basic
public import TauCeti.RingTheory.KrullSchmidt.Indecomposable

/-!
# Simple modules from one-dimensional endomorphism rings

General module theory, originally proved inside
`TauCeti/RepresentationTheory/BaseChange/AbsoluteSimplicity.lean` for the
absolute-simplicity assembly and moved here in fix round 1 of that PR: a
semisimple module whose endomorphism ring is one-dimensional over a field
acting compatibly is simple.

The proof separates into two steps. First, a one-dimensional endomorphism
ring has no idempotents other than `0` and `1`
(`TauCeti.eq_zero_or_eq_one_of_finrank_end_eq_one_of_mul_self`): every
endomorphism is a scalar multiple of the identity, since
`finrank_eq_one_iff_of_ne_zero'` applied to the identity says the identity
spans the endomorphism ring, and a scalar idempotent in a field is `0` or
`1` (`IsIdempotentElem.iff_eq_zero_or_one`), with scalar cancellation by
`smul_left_injective K one_ne_zero`. Second, a nonzero semisimple module
with no nontrivial idempotent endomorphisms is simple
(`TauCeti.isSimpleModule_of_isSemisimpleModule_of_forall_idempotent_end`):
a submodule that is neither zero nor everything has a complement by
semisimplicity, and the projection onto it along that complement is an
idempotent endomorphism that is neither `0` nor `1`; equivalently, such a
module is indecomposable
(`TauCeti.isIndecomposableModule_of_forall_isIdempotentElem`), and an
indecomposable semisimple module is simple. The zero module is a
counterexample to the second step without the nonzero hypothesis: it is
semisimple and has no nontrivial idempotent endomorphisms, but it is not
simple.

## Main results

* `TauCeti.eq_zero_or_eq_one_of_finrank_end_eq_one_of_mul_self`: a
  one-dimensional endomorphism ring has no idempotents other than `0`
  and `1`.
* `TauCeti.isSimpleModule_of_isSemisimpleModule_of_forall_idempotent_end`:
  a nonzero semisimple module with no nontrivial idempotent
  endomorphisms is simple.
* `TauCeti.isSimpleModule_of_isSemisimpleModule_of_finrank_end_eq_one`:
  a semisimple module with a one-dimensional endomorphism ring is
  simple.
-/

public section

namespace TauCeti

section EndIdempotents

variable {K A W : Type*} [Field K] [Ring A] [AddCommGroup W] [Module A W]
  [Module K W] [SMulCommClass A K W]

/-- **A one-dimensional endomorphism ring has no nontrivial idempotents.**
Let `W` be a module over a ring `A`, also a module over a field `K` whose
action commutes with the `A`-action, and suppose the endomorphism ring of
`W` over `A` has dimension one over `K`. Then every idempotent
endomorphism of `W` is `0` or `1`. -/
theorem eq_zero_or_eq_one_of_finrank_end_eq_one_of_mul_self
    (h : Module.finrank K (Module.End A W) = 1) (e : Module.End A W) (he : e * e = e) :
    e = 0 ∨ e = 1 := by
  have h1 : (1 : Module.End A W) ≠ 0 := by
    intro h10
    have hf : ∀ f : Module.End A W, f = 0 := fun f ↦ by
      rw [← mul_one f, h10, mul_zero]
    have : Subsingleton (Module.End A W) := ⟨fun f g ↦ (hf f).trans (hf g).symm⟩
    rw [Module.finrank_zero_of_subsingleton] at h
    exact zero_ne_one h
  obtain ⟨c, hc⟩ := (finrank_eq_one_iff_of_ne_zero' _ h1).mp h e
  have hcc : IsIdempotentElem c := by
    refine smul_left_injective K h1 ?_
    calc (c * c) • (1 : Module.End A W) = c • (c • (1 : Module.End A W)) :=
          (smul_smul c c _).symm
      _ = c • e := by rw [hc]
      _ = (c • (1 : Module.End A W)) * e := (smul_one_mul c e).symm
      _ = e * e := by rw [hc]
      _ = e := he
      _ = c • (1 : Module.End A W) := hc.symm
  rcases IsIdempotentElem.iff_eq_zero_or_one.mp hcc with rfl | rfl
  · exact Or.inl (by rw [← hc, zero_smul])
  · exact Or.inr (by rw [← hc, one_smul])

end EndIdempotents

section SemisimpleSimple

variable {K A W : Type*} [Field K] [Ring A] [AddCommGroup W] [Module A W]
  [Module K W] [SMulCommClass A K W]

/-- **A nonzero semisimple module with no nontrivial idempotent
endomorphisms is simple.** If `W` is a nonzero semisimple module over a
ring `A` and every idempotent endomorphism of `W` is `0` or `1`, then
`W` is a simple `A`-module. -/
theorem isSimpleModule_of_isSemisimpleModule_of_forall_idempotent_end
    [IsSemisimpleModule A W] [Nontrivial W]
    (h : ∀ e : Module.End A W, e * e = e → e = 0 ∨ e = 1) : IsSimpleModule A W :=
  (isIndecomposableModule_of_forall_isIdempotentElem fun e he ↦ h e he).isSimpleModule

/-- **A semisimple module with a one-dimensional endomorphism ring is
simple.** Let `W` be a semisimple module over a ring `A`, also a module
over a field `K` whose action commutes with the `A`-action, and suppose
the endomorphism ring of `W` over `A` has dimension one over `K`. Then
`W` is a simple `A`-module. -/
theorem isSimpleModule_of_isSemisimpleModule_of_finrank_end_eq_one
    [IsSemisimpleModule A W]
    (h : Module.finrank K (Module.End A W) = 1) : IsSimpleModule A W := by
  have hW : Nontrivial W := by
    by_contra hW
    rw [not_nontrivial_iff_subsingleton] at hW
    have : Subsingleton (Module.End A W) :=
      ⟨fun f g ↦ LinearMap.ext fun x ↦ Subsingleton.elim _ _⟩
    rw [Module.finrank_zero_of_subsingleton] at h
    exact zero_ne_one h
  have := hW
  exact isSimpleModule_of_isSemisimpleModule_of_forall_idempotent_end fun e he ↦
    eq_zero_or_eq_one_of_finrank_end_eq_one_of_mul_self h e he

end SemisimpleSimple

end TauCeti
