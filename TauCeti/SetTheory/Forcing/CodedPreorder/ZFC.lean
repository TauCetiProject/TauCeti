/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.SetTheory.Forcing.CodedPreorder.Choice
public import TauCeti.SetTheory.Forcing.CodedPreorder.PowerSet
public import TauCeti.SetTheory.Forcing.CodedPreorder.Replacement

/-!
# The generic extension of a model of ZF is a model of ZF

Let `P` be a preorder of forcing conditions coded in a transitive model `M` of ZF, and `G` a filter
of conditions generic over `M`. This file collects the axiom-by-axiom development into the
statement that the extension `M[G]`, the valuations at `G` of the ground names
(`TauCeti.Forcing.CodedPreorder.groundNames`), is a model of the first-order theory ZF
(`TauCeti.Forcing.CodedPreorder.model_zf_extension`), and of ZFC when `M` satisfies the Axiom of
Choice (`TauCeti.Forcing.CodedPreorder.model_zfc_extension`).

The axioms come from the following results.

* Extensionality, Empty Set, Pairing, Union, Infinity and Foundation hold in the extension at any
  nonempty set of conditions (`TauCeti.Forcing.CodedPreorder.realize_extensionality_extension`
  and its siblings).
* Separation and Power Set use the definability of forcing and the truth lemma
  (`TauCeti.Forcing.CodedPreorder.realize_separation_extension`,
  `TauCeti.Forcing.CodedPreorder.realize_powerSet_extension`).
* Replacement uses, besides, Collection in `M`
  (`TauCeti.Forcing.CodedPreorder.realize_replacement_extension`).
* Choice in the extension uses Choice in `M`
  (`TauCeti.Forcing.CodedPreorder.realize_choice_extension`).

Results about every model of ZF then hold in `M[G]`; for instance, the image of an element of
`M[G]` under a function defined by a formula over `M[G]` is an element of `M[G]`
(`FirstOrder.Language.set.exists_forall_mem_iff_exists_mem_realize_of_model_zf`).

## Main declarations

* `TauCeti.Forcing.CodedPreorder.model_zf_extension`: the generic extension of a transitive model
  of ZF is a model of ZF.
* `TauCeti.Forcing.CodedPreorder.model_zfc_extension`: the generic extension of a transitive model
  of ZFC is a model of ZFC.

## References

* Kenneth Kunen, *Set Theory: An Introduction to Independence Proofs*, North-Holland (1980),
  Chapter VII, §4 (the generic extension of a countable transitive model of ZF, or of ZFC, is a
  model of ZF, or of ZFC). Countability of the ground is used there only to obtain a generic
  filter; here the filter is given.
* Thomas Jech, *Set Theory*, third millennium edition, Springer (2003), Chapter 14, the Generic
  Model Theorem (Theorem 14.5).
* Asaf Karagila, *Forcing and Symmetric Extensions*, version of 24 August 2026, Theorem 2.22.
-/

public section

universe u

namespace TauCeti.Forcing.CodedPreorder

open FirstOrder Language ZFSet Order

variable {M : ZFSet.{u}} {P : CodedPreorder M} (hM : M.IsTransitive) [M ⊨ Theory.zf]
  {G : PFilter P.Cond} (hG : G.IsGeneric P.codedDenseSets)
include hM hG

/-- **The generic extension of a model of ZF is a model of ZF.** Let `M` be a transitive model of
ZF, `P` a preorder coded in `M`, and `G` a filter generic over `M`. The extension `M[G]`, the
valuations at `G` of the ground names, is a model of ZF. -/
theorem model_zf_extension : PName.extension P.groundNames G ⊨ Theory.zf := by
  have hsep : ∀ n (φ : Language.set.Formula (Fin n ⊕ Fin 1)), M ⊨ set.separation φ :=
    fun _ φ ↦ set.realize_separation_of_model_zf φ
  exact Theory.zf_model_iff.2 ⟨realize_extensionality_extension hM _,
    realize_emptySet_extension hM.empty_mem _,
    realize_pairing_extension hM hsep (Theory.realize_sentence_of_mem Theory.zf (by simp))
      G.nonempty,
    realize_union_extension hM hsep (Theory.realize_sentence_of_mem Theory.zf (by simp)) _,
    realize_powerSet_extension hM hG, realize_infinity_extension hM G.nonempty,
    realize_foundation_extension _, fun _ φ ↦ realize_separation_extension hM hG φ,
    fun _ φ ↦ realize_replacement_extension hM hG φ⟩

/-- **The generic extension of a model of ZFC is a model of ZFC.** Let `M` be a transitive model
of ZF satisfying the Axiom of Choice, `P` a preorder coded in `M`, and `G` a filter generic over
`M`. The extension `M[G]`, the valuations at `G` of the ground names, is a model of ZFC. -/
theorem model_zfc_extension (hC : M ⊨ set.choice) :
    PName.extension P.groundNames G ⊨ Theory.zfc :=
  Theory.zfc_model_iff.2 ⟨realize_choice_extension hM hC hG, model_zf_extension hM hG⟩

end TauCeti.Forcing.CodedPreorder
