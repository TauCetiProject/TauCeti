/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.SetTheory.Forcing.CodedPreorder.Axioms
public import TauCeti.SetTheory.Forcing.CodedPreorder.PowerSet
public import TauCeti.SetTheory.Forcing.CodedPreorder.Replacement

/-!
# The generic extension is a model of ZF

Let `P` be a preorder of forcing conditions coded in a transitive model `M` of ZF, and `G` a filter
of conditions generic over `M`. This file collects the axioms proved for the extension `M[G]`, the
valuations at `G` of the ground names (`TauCeti.Forcing.CodedPreorder.groundNames`), into the
theorem that `M[G]` is a model of ZF (`TauCeti.Forcing.CodedPreorder.model_zf_extension`).

The axioms have the following sources, with the hypotheses each needs.

* Extensionality and Foundation hold in the extension by the ground names at any set of conditions
  over a transitive set `M` (`TauCeti.Forcing.CodedPreorder.realize_extensionality_extension`,
  `TauCeti.Forcing.CodedPreorder.realize_foundation_extension`).
* Empty Set, Pairing, Union and Infinity hold at any nonempty set of conditions, such as a filter,
  over a transitive model of ZF (`TauCeti.Forcing.CodedPreorder.realize_emptySet_extension`,
  `TauCeti.Forcing.CodedPreorder.realize_pairing_extension`,
  `TauCeti.Forcing.CodedPreorder.realize_union_extension`,
  `TauCeti.Forcing.CodedPreorder.realize_infinity_extension`).
* Separation, Power Set and Replacement use that `G` is generic over `M`, through the truth lemma
  (`TauCeti.Forcing.CodedPreorder.realize_separation_extension`,
  `TauCeti.Forcing.CodedPreorder.realize_powerSet_extension`,
  `TauCeti.Forcing.CodedPreorder.realize_replacement_extension`).

## Main declarations

* `TauCeti.Forcing.CodedPreorder.model_zf_extension`: the generic extension of a transitive model
  of ZF is a model of ZF.

## References

* Kenneth Kunen, *Set Theory: An Introduction to Independence Proofs*, North-Holland (1980),
  Chapter VII, §4 (the generic extension of a countable transitive model of ZF is a model of
  ZF).
* Thomas Jech, *Set Theory*, third millennium edition, Springer (2003), Chapter 14, the Generic
  Model Theorem (Theorem 14.5).
-/

public section

universe u

namespace TauCeti.Forcing.CodedPreorder

open FirstOrder Language ZFSet Order

variable {M : ZFSet.{u}} {P : CodedPreorder M}

/-- **The generic extension is a model of ZF.** Let `M` be a transitive model of ZF, `P` a
preorder coded in `M`, and `G` a filter generic over `M`. The extension `M[G]`, the valuations at
`G` of the ground names, is a model of ZF. -/
theorem model_zf_extension (hM : M.IsTransitive) [M ⊨ Theory.zf] {G : PFilter P.Cond}
    (hG : G.IsGeneric P.codedDenseSets) : PName.extension P.groundNames G ⊨ Theory.zf :=
  Theory.zf_model_iff.2 ⟨realize_extensionality_extension hM _,
    realize_emptySet_extension hM.empty_mem _,
    realize_pairing_extension hM (fun _ φ ↦ set.realize_separation_of_model_zf φ)
      (Theory.realize_sentence_of_mem Theory.zf (by simp)) G.nonempty,
    realize_union_extension hM (fun _ φ ↦ set.realize_separation_of_model_zf φ)
      (Theory.realize_sentence_of_mem Theory.zf (by simp)) _,
    realize_powerSet_extension hM hG, realize_infinity_extension hM G.nonempty,
    realize_foundation_extension _, fun _ φ ↦ realize_separation_extension hM hG φ,
    fun _ φ ↦ realize_replacement_extension hM hG φ⟩

end TauCeti.Forcing.CodedPreorder
