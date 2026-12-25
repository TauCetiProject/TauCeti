/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RepresentationTheory.WeilDeligne.Local.Basic
public import TauCeti.RepresentationTheory.WeilDeligne.Pure
import TauCeti.RepresentationTheory.WeilDeligne.MonodromyUnique

/-!
# Pure Weil–Deligne parameters of a local field are determined by their Weil action

Let `K` be a nonarchimedean local field, with local Weil group `W_K`, and let `E` be a field of
characteristic zero. This file specializes the uniqueness of the monodromy operator of a pure
parameter (`TauCeti.WeilDeligneParameter.IsPure.nonempty_iso_iff`) to the parameters `(V, r, N)` of
`W_K`: a pure parameter is determined up to isomorphism by the representation `r` of `W_K`, and so
is its weight when the space is nonzero. Finiteness of the inertia image and the existence of a
geometric Frobenius lift, which are hypotheses for a general group with a degree, hold for `W_K`.
The representation `r` need not be semisimple.

## Main results

* `TauCeti.LocalWeilDeligneParameter.eq_of_isPure_of_equiv`: pure parameters on nonzero spaces with
  isomorphic Weil actions have the same weight.
* `TauCeti.LocalWeilDeligneParameter.exists_equiv_apply_N_of_isPure`: two monodromy operators
  completing the same representation of `W_K` to a pure parameter are conjugate by an automorphism
  of that representation.
* `TauCeti.LocalWeilDeligneParameter.nonempty_iso_iff_of_isPure`: two pure parameters are isomorphic
  exactly when their Weil actions are.

## References

* R. Taylor, T. Yoshida, *Compatibility of local and global Langlands correspondences*, J. Amer.
  Math. Soc. 20 (2007), Lemma 1.4 (4), for semisimple `r`.
-/

public section

namespace TauCeti.LocalWeilDeligneParameter

open ClassFieldTheory

variable {K : Type*} [Field K] [ValuativeRel K] [TopologicalSpace K] [IsNonarchimedeanLocalField K]
  {E V V' : Type*} [Field E] [Algebra ℚ E] [AddCommGroup V] [Module E V] [FiniteDimensional E V]
  [AddCommGroup V'] [Module E V'] [FiniteDimensional E V'] {w w' : ℤ}
  {D : LocalWeilDeligneParameter K E V}

/-- **The weight of a pure parameter of a local field on a nonzero space is determined by its Weil
action.** -/
theorem eq_of_isPure_of_equiv [Nontrivial V] {D' : LocalWeilDeligneParameter K E V'}
    (h : D.IsPure w) (h' : D'.IsPure w') (e : D.r.Equiv D'.r) : w = w' := by
  obtain ⟨Φ, hΦ⟩ := surjective_weilDegree K (Multiplicative.ofAdd (-1))
  exact h.eq_of_equiv h' e hΦ

/-- **The monodromy operator of a pure parameter of a local field is unique**: if two pure
parameters on the same space have the same Weil action, an automorphism of this action conjugates
one monodromy operator to the other. -/
theorem exists_equiv_apply_N_of_isPure {D' : LocalWeilDeligneParameter K E V} (h : D.IsPure w)
    (h' : D'.IsPure w') (hr : D'.r = D.r) :
    ∃ e : D.r.Equiv D.r, ∀ v, e (D.N v) = D'.N (e v) := by
  obtain ⟨Φ, hΦ⟩ := surjective_weilDegree K (Multiplicative.ofAdd (-1))
  exact h.exists_equiv_apply_N h' hr D.finite_image_ker hΦ

/-- **A pure Weil–Deligne parameter of a local field is determined by its Weil action**: two pure
parameters are isomorphic exactly when their Weil actions are isomorphic representations. -/
theorem nonempty_iso_iff_of_isPure {D' : LocalWeilDeligneParameter K E V'} (h : D.IsPure w)
    (h' : D'.IsPure w') :
    Nonempty (WeilDeligneParameter.Iso D D') ↔ Nonempty (D.r.Equiv D'.r) := by
  obtain ⟨Φ, hΦ⟩ := surjective_weilDegree K (Multiplicative.ofAdd (-1))
  exact h.nonempty_iso_iff h' D.finite_image_ker hΦ

end TauCeti.LocalWeilDeligneParameter
