/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.SetTheory.Forcing.BName.FilterQuotient
public import TauCeti.SetTheory.Forcing.CodedPreorder.InternalTruth
public import TauCeti.SetTheory.Forcing.CodedPreorder.Mixing

/-!
# Fullness of the ground names

Let `P` be a preorder of forcing conditions coded in a transitive model `M` of ZFC. The witness
principle for an unbounded quantifier
(`TauCeti.Forcing.CodedPreorder.exists_forall_forces_ex_iff`) gives, for a formula `∃ x, φ(x)`
with parameters assigned ground names, one ground name `σ` such that a condition forces
`∃ x, φ(x)` exactly when it forces `φ(σ)`. This file records what it says about Boolean values
and about generic extensions.

* **Attained Boolean values.** The ground-internal Boolean value of `∃ x, φ(x)`, the join in
  `RO(P)^M` of the values of the instances of `φ` at the ground names
  (`TauCeti.Forcing.CodedPreorder.isLUB_internalTruth_ex`), is the value of one instance
  (`TauCeti.Forcing.CodedPreorder.exists_internalTruth_ex_eq`).
* **Fullness.** For every completion map `e` of the decoded preorder into a complete Boolean
  algebra `B`, the relabellings along `e` of the ground names form a full domain of the
  Boolean-valued universe over `B` (`TauCeti.Forcing.CodedPreorder.isFull_image_relabel`): each
  existential formula with parameters from the domain attains its Boolean value at a member of the
  domain, in the sense of `TauCeti.Forcing.BName.IsFull`. This is the hypothesis under which an
  ultrafilter quotient of the domain satisfies Łoś's theorem
  (`TauCeti.Forcing.BName.FilterQuotient.realize_mk_iff_truth_mem`). The domain need not be closed
  under the mixtures of arbitrary external families, and `B` need not be small, so the external
  maximum principle (`TauCeti.Forcing.BName.isFull_of_forall_mix_mem`) is not available: the
  witnesses are mixtures formed in the ground.
* **Witnesses in the extension.** For a filter `G` generic over `M`, an existential formula with
  parameters the valuations of ground names holds in the extension `M[G]` exactly when its instance
  at the valuation of `σ` does (`TauCeti.Forcing.CodedPreorder.exists_forall_realize_ex_iff`); the
  name `σ` does not depend on `G`.

## Main declarations

* `TauCeti.Forcing.CodedPreorder.exists_internalTruth_ex_eq`: the ground-internal Boolean value of
  an existential formula is attained.
* `TauCeti.Forcing.CodedPreorder.isFull_image_relabel`: the relabelled ground names form a full
  domain of Boolean names.
* `TauCeti.Forcing.CodedPreorder.exists_forall_realize_ex_iff`: one ground name witnesses an
  existential formula in every generic extension in which it holds.

## References

* John L. Bell, *Set Theory: Boolean-Valued Models and Independence Proofs*, third edition,
  Oxford Logic Guides 47, Oxford University Press (2005), Chapter 1 (fullness of Boolean-valued
  models and the maximum principle).
* Joel David Hamkins and Daniel E. Seabold, *Well-founded Boolean ultrapowers as large cardinal
  embeddings*, arXiv:1206.6075 (2012), §1, Lemma 2 (fullness of the Boolean-valued universe by
  mixing along antichains).
* Thomas Jech, *Set Theory*, third millennium edition, Springer (2003), Chapter 14 (the maximal
  principle for forcing over a ground model).
-/

public section

universe u v

namespace TauCeti.Forcing.CodedPreorder

open FirstOrder Language ZFSet Set

variable {M : ZFSet.{u}} {P : CodedPreorder M} (hM : M.IsTransitive) [M ⊨ Theory.zf]
  (hC : M ⊨ set.choice) {α : Type*} {n : ℕ}
include hM hC

/-- **The ground-internal Boolean value of an existential formula is attained.** Over a transitive
model `M` of ZFC, for a formula `φ` with finitely many free variables, assigned the ground names
`v`, and its bound variables other than the last one assigned the ground names `xs`, the
ground-internal Boolean value of `∃ x, φ(x)` is the value of `φ(σ)` for some ground name `σ`. -/
theorem exists_internalTruth_ex_eq [Finite α] (φ : Language.set.BoundedFormula α (n + 1))
    (v : α → P.groundNames) (xs : Fin n → P.groundNames) :
    ∃ σ : P.groundNames,
      P.internalTruth hM φ.ex v xs = P.internalTruth hM φ v (Fin.snoc xs σ) := by
  obtain ⟨σ, hσ⟩ := exists_forall_forces_ex_iff hM hC φ v xs
  refine ⟨σ, le_antisymm ((P.internalCompletionMap hM).le_of_forall_le_imp_le fun p hp ↦ ?_)
    ((P.internalCompletionMap hM).le_of_forall_le_imp_le fun p hp ↦ ?_)⟩
  · rw [internalCompletionMap_le_internalTruth_iff] at hp ⊢
    exact (hσ p).1 hp
  · rw [internalCompletionMap_le_internalTruth_iff] at hp ⊢
    exact (hσ p).2 hp

/-- **The relabelled ground names are full.** Let `M` be a transitive model of ZFC, `P` a
preorder coded in `M`, and `e` a completion map of the decoded preorder into a complete Boolean
algebra `B`. The relabellings along `e` of the ground names form a full domain of Boolean names
over `B`: the Boolean value of each existential formula with parameters from the domain, the
quantifiers ranging over the domain, is attained at a member of the domain. -/
theorem isFull_image_relabel {B : Type v} [CompleteBooleanAlgebra B]
    (e : CompletionMap P.Cond B) : BName.IsFull (PName.relabel e '' P.groundNames) := by
  refine BName.isFull_iff.2 fun m φ xs ↦ ?_
  -- Each relabelled name is the relabelling of a chosen ground name.
  set r := imageFactorization (PName.relabel e) P.groundNames
  set s := Function.surjInv (imageFactorization_surjective (f := PName.relabel e)
    (s := P.groundNames))
  have hrs : r ∘ s = id := funext (Function.rightInverse_surjInv _)
  obtain ⟨σ, hσ⟩ := exists_forall_forces_ex_iff hM hC φ s (s ∘ xs)
  refine ⟨r σ, le_antisymm (le_iSup (fun d ↦ BName.truth _ φ id (Fin.snoc xs d)) (r σ)) ?_⟩
  rw [← BName.truth_ex]
  -- The assignments `s` and `s ∘ xs` relabel to the identity and to `xs`.
  have h (p : P.Cond) (ψ : Language.set.BoundedFormula _ m) :
      PName.Forces P.groundNames ψ s (s ∘ xs) p ↔ e p ≤ BName.truth _ ψ id xs := by
    rw [e.forces_iff_le_truth, hrs, ← Function.comp_assoc, hrs, Function.id_comp]
  refine e.le_of_forall_le_imp_le fun p hp ↦ ?_
  have hF := (hσ p).1 ((h p φ.ex).2 hp)
  rwa [e.forces_iff_le_truth, hrs, Fin.comp_snoc, ← Function.comp_assoc, hrs,
    Function.id_comp] at hF

/-- **Witnesses in the generic extension.** Over a transitive model `M` of ZFC, for a formula `φ`
with finitely many free variables, assigned the ground names `v`, and its bound variables other
than the last one assigned the ground names `xs`, there is one ground name `σ` such that in every
generic extension `M[G]`, the formula `∃ x, φ(x)` holds at the valuations of `v` and `xs` exactly
when `φ` holds at the valuations of `v`, `xs` and `σ`. -/
theorem exists_forall_realize_ex_iff [Finite α] (φ : Language.set.BoundedFormula α (n + 1))
    (v : α → P.groundNames) (xs : Fin n → P.groundNames) :
    ∃ σ : P.groundNames, ∀ G : Order.PFilter P.Cond, G.IsGeneric P.codedDenseSets →
      (φ.ex.Realize (PName.toExtension (G : Set P.Cond) ∘ v)
          (PName.toExtension (G : Set P.Cond) ∘ xs) ↔
        φ.Realize (PName.toExtension (G : Set P.Cond) ∘ v)
          (PName.toExtension (G : Set P.Cond) ∘ Fin.snoc xs σ)) := by
  obtain ⟨σ, hσ⟩ := exists_forall_forces_ex_iff hM hC φ v xs
  refine ⟨σ, fun G hG ↦ ?_⟩
  rw [realize_toExtension_iff_exists_forces hM hG, realize_toExtension_iff_exists_forces hM hG]
  exact exists_congr fun p ↦ and_congr_right fun _ ↦ hσ p

end TauCeti.Forcing.CodedPreorder
