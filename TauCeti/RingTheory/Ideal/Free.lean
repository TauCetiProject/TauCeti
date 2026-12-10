/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.LinearAlgebra.FreeModule.Basic
public import Mathlib.RingTheory.Flat.Basic
public import Mathlib.RingTheory.Ideal.Defs
public import Mathlib.RingTheory.LocalRing.Defs
import Mathlib.RingTheory.LocalRing.Module
import Mathlib.RingTheory.PrincipalIdealDomain

/-!
# Free ideals are principal

An ideal of a commutative semiring that is free as a module is principal: two elements `x` and
`y` of the ideal satisfy the relation `y • x = x • y`, so a basis has at most one element.

Over a local ring a finite flat module is free (`Module.free_of_flat_of_isLocalRing`), so a
finitely generated flat ideal of a local ring is principal.

## Main statements

* `Ideal.isPrincipal_of_free`: an ideal that is a free module is principal.
* `Ideal.isPrincipal_of_flat_of_isLocalRing`: a finitely generated flat ideal of a local ring is
  principal.

## References

* H. Lombardi and C. Quitté, *Commutative algebra: constructive methods. Finite projective
  modules*, [arXiv:1605.04832v4](https://arxiv.org/abs/1605.04832v4): Proposition VIII-4.1
  (p. 460).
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
    have h : (b j : R) • b i = (b i : R) • b j := Subtype.ext (by simp [mul_comm])
    have h' : (b j : R) = 0 := by
      simpa [Finsupp.single_eq_of_ne hij] using congrArg (fun x => b.repr x i) h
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

/-- A finitely generated flat ideal of a local ring is principal. -/
theorem isPrincipal_of_flat_of_isLocalRing {R : Type*} [CommRing R] [IsLocalRing R] {I : Ideal R}
    (hI : I.FG) [Module.Flat R I] : I.IsPrincipal :=
  have : Module.Finite R I := Module.Finite.iff_fg.2 hI
  have : Module.Free R I := Module.free_of_flat_of_isLocalRing
  I.isPrincipal_of_free

end Ideal
