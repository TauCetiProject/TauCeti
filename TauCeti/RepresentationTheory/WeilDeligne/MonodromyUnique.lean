/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RepresentationTheory.WeilDeligne.Pure
import TauCeti.RepresentationTheory.Intertwining.MonodromyGrading
import TauCeti.RepresentationTheory.WeilDeligne.Geometric

/-!
# The monodromy operator of a pure Weil–Deligne parameter is unique

Let `(V, r, N)` be a raw Weil–Deligne parameter of a group `W` over a field `E` of characteristic
zero, with finite inertia image, and let `Φ` be a geometric Frobenius lift. This file proves that if
`(V, r, N)` is pure, then its isomorphism class is determined by the representation `r`: two pure
parameters with isomorphic Weil actions are isomorphic, and they have the same weight if the space
is nonzero. In particular, for two monodromy operators `N` and `N'` which complete the same `r` to a
pure parameter, there is an automorphism of `V` commuting with `r` which conjugates `N` to `N'`.

The proof reads purity off the weight decomposition of `r(Φ)`. The parts of `V` of a given weight do
not depend on the lift `Φ`, so they are stable under `W`
(`TauCeti.WeilDeligneParameter.weightPart_r_le_comap`), and for a pure parameter they are a
monodromy grading of `N` (`TauCeti.WeilDeligneParameter.IsPure.isMonodromyGrading`). This grading is
defined by `r` alone, and it determines `N` up to conjugation by
`Representation.exists_equiv_apply_eq_of_isMonodromyGrading`. The representation `r` is not assumed
to be semisimple.

## Main results

* `TauCeti.WeilDeligneParameter.IsPure.eq_of_equiv`: the weight of a pure parameter on a nonzero
  space is determined by its Weil action.
* `TauCeti.WeilDeligneParameter.IsPure.nonempty_iso_iff`: two pure parameters are isomorphic exactly
  when their Weil actions are.
* `TauCeti.WeilDeligneParameter.IsPure.exists_equiv_apply_N`: two monodromy operators completing the
  same Weil action to a pure parameter are conjugate by an automorphism of the Weil action.

## References

* R. Taylor, T. Yoshida, *Compatibility of local and global Langlands correspondences*, J. Amer.
  Math. Soc. 20 (2007), Lemma 1.4 (4), for semisimple `r`.
* W. T. Gan, M. Harris, W. Sawin, *Local parameters of supercuspidal representations*, §3.1,
  Lemma 3.5, for parameters with values in an `L`-group.
-/

public section

namespace TauCeti.WeilDeligneParameter

open Module

variable {E W V V' : Type*} [Field E] [Algebra ℚ E] [Group W] [TopologicalSpace W]
  [AddCommGroup V] [Module E V] [FiniteDimensional E V] [AddCommGroup V'] [Module E V']
  [FiniteDimensional E V'] {deg : W →* Multiplicative ℤ} {q : ℕ} {w w' : ℤ}
  {D : WeilDeligneParameter E W V deg q} {D' : WeilDeligneParameter E W V' deg q} {Φ : W}

/-- **The weight of a pure parameter is determined by its Weil action.** If the group has a
geometric Frobenius lift `Φ`, two pure parameters on nonzero spaces with isomorphic Weil actions
have the same weight. -/
theorem IsPure.eq_of_equiv [Nontrivial V] (h : D.IsPure w) (h' : D'.IsPure w')
    (e : D.r.Equiv D'.r) (hΦ : deg Φ = Multiplicative.ofAdd (-1)) : w = w' := by
  -- Transport the second parameter to the space of the first.
  have h₁ := ((D'.transportIso e.toLinearEquiv.symm).isPure_iff.1 h').isMonodromyGrading hΦ
  rw [transport_toLinearEquiv_symm_r] at h₁
  exact (h.isMonodromyGrading hΦ).eq_of_isMonodromyGrading h₁

/-- **The monodromy operator of a pure parameter is unique.** Let `D` and `D'` be pure parameters on
the same space with the same Weil action, whose inertia image is finite, and suppose that the group
has a geometric Frobenius lift `Φ`. Then an automorphism of the Weil action conjugates the monodromy
operator of `D` to that of `D'`. The Weil action need not be semisimple, and the weights are not
assumed to agree. -/
theorem IsPure.exists_equiv_apply_N {D' : WeilDeligneParameter E W V deg q} (h : D.IsPure w)
    (h' : D'.IsPure w') (hr : D'.r = D.r) (hI : (D.r '' (deg.ker : Set W)).Finite)
    (hΦ : deg Φ = Multiplicative.ofAdd (-1)) :
    ∃ e : D.r.Equiv D.r, ∀ v, e (D.N v) = D'.N (e v) := by
  rcases subsingleton_or_nontrivial V with hV | hV
  · exact ⟨.refl _, fun _ ↦ Subsingleton.elim _ _⟩
  have hq : (q : E) ≠ 0 := by
    have := algebraRat.charZero E
    exact_mod_cast (zero_lt_one.trans (h.one_lt hΦ)).ne'
  have hG := h'.isMonodromyGrading hΦ
  rw [hr] at hG
  -- Both operators are rescaled by the character `omega deg hq`, `x ↦ q ^ deg x`.
  refine Representation.exists_equiv_apply_eq_of_isMonodromyGrading
    (χ := omega deg hq)
    (isFiniteLength_iff_isNoetherian_isArtinian.2 ⟨inferInstance, inferInstance⟩)
    (fun x ↦ ?_) (fun x ↦ ?_) (fun k y ↦ D.weightPart_r_le_comap hI Φ y k)
    (h.isMonodromyGrading hΦ) hG
  · simpa using D.r_mul_N x
  · simpa [hr] using D'.r_mul_N x

/-- **A pure Weil–Deligne parameter is determined by its Weil action.** If the group has a geometric
Frobenius lift `Φ`, two pure parameters with finite inertia image are isomorphic exactly when their
Weil actions are isomorphic representations. The Weil actions need not be semisimple, and the
weights are not assumed to agree. -/
theorem IsPure.nonempty_iso_iff (h : D.IsPure w) (h' : D'.IsPure w')
    (hI : (D.r '' (deg.ker : Set W)).Finite) (hΦ : deg Φ = Multiplicative.ofAdd (-1)) :
    Nonempty (Iso D D') ↔ Nonempty (D.r.Equiv D'.r) := by
  refine ⟨fun ⟨f⟩ ↦ ⟨f.toRepresentationEquiv⟩, fun ⟨e⟩ ↦ ?_⟩
  -- Transport `D'` to the space of `D` and compose the resulting automorphism with `e`.
  obtain ⟨a, ha⟩ := h.exists_equiv_apply_N ((D'.transportIso e.toLinearEquiv.symm).isPure_iff.1 h')
    (transport_toLinearEquiv_symm_r e) hI hΦ
  refine ⟨⟨a.trans e, LinearMap.ext fun v ↦ ?_⟩⟩
  have hv := congrArg e (ha v)
  rw [transport_N_apply, LinearEquiv.symm_symm, Representation.Equiv.coe_symm,
    Representation.Equiv.apply_symm_apply] at hv
  simpa using hv

end TauCeti.WeilDeligneParameter
