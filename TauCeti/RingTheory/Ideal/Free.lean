/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.LinearAlgebra.FreeModule.Basic
public import Mathlib.RingTheory.Ideal.Defs
import Mathlib.RingTheory.PrincipalIdealDomain

/-!
# Free ideals are principal

An ideal of a commutative semiring that is free as a module is principal: two elements `x` and
`y` of the ideal satisfy the relation `y • x = x • y`, so a basis has at most one element.

## Main statements

* `Ideal.isPrincipal_of_free`: an ideal that is a free module is principal.
-/

public section

namespace Ideal

/-- An ideal that is a free module is principal. -/
theorem isPrincipal_of_free {R : Type*} [CommSemiring R] (I : Ideal R) [Module.Free R I] :
    I.IsPrincipal := by
  cases subsingleton_or_nontrivial R
  · rw [Subsingleton.elim I ⊥]
    exact bot_isPrincipal
  let b := Module.Free.chooseBasis R I
  -- Two basis vectors satisfy `b j • b i = b i • b j`; comparing `i`-th coordinates gives
  -- `b j = 0` unless `i = j`.
  have hsub : Subsingleton (Module.Free.ChooseBasisIndex R I) := ⟨fun i j => by
    by_contra hij
    have h : (b j : R) • b i = (b i : R) • b j := Subtype.ext (mul_comm _ _)
    have h' := congrArg (fun x => b.repr x i) h
    simp only [map_smul, Module.Basis.repr_self, Finsupp.smul_apply, Finsupp.single_eq_same,
      Finsupp.single_eq_of_ne hij, smul_eq_mul, mul_one, mul_zero] at h'
    exact b.ne_zero j (Subtype.ext h')⟩
  cases isEmpty_or_nonempty (Module.Free.ChooseBasisIndex R I) with
  | inl _ =>
    rw [(Submodule.eq_bot_iff I).2 fun x hx => by
      simpa using congrArg Subtype.val (b.ext_elem isEmptyElim : (⟨x, hx⟩ : I) = 0)]
    exact bot_isPrincipal
  | inr hne =>
    obtain ⟨i⟩ := hne
    refine ⟨b i, le_antisymm (fun x hx => Submodule.mem_span_singleton.2 ⟨b.repr ⟨x, hx⟩ i, ?_⟩)
      (Submodule.span_le.2 (Set.singleton_subset_iff.2 (b i).property))⟩
    -- With one basis vector, every element of `I` is a multiple of it.
    have hx : (⟨x, hx⟩ : I) = b.repr ⟨x, hx⟩ i • b i :=
      b.ext_elem fun j => by simp [Subsingleton.elim j i]
    simpa using congrArg Subtype.val hx.symm

end Ideal
