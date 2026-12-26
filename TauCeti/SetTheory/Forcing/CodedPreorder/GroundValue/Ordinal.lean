/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.ModelTheory.SetTheory.Collapse
public import TauCeti.SetTheory.Forcing.CodedPreorder.GroundValue

/-!
# Names for ordinals below a regular cardinal of the ground

Let `P` be a preorder of forcing conditions coded in a transitive model `M` of ZF satisfying the
Axiom of Choice, with the `κ`-chain condition in `M` for an ordinal `κ`. Let `μ ⊇ κ` be an ordinal
of `M` that `M` regards as regular: every function in `M` from an ordinal smaller than `μ` to `μ`
has its values bounded below `μ`. This file shows that a ground name forced to be an ordinal smaller
than `μ` is already forced to be smaller than a fixed ordinal `γ < μ`
(`TauCeti.Forcing.CodedPreorder.IsChainCondition.exists_mem_forcesMem_decodeName_checkCode`).

The possible values of the name form a set `Y ∈ M` of ordinals smaller than `μ` into which `M` has
no injection of `κ`
(`TauCeti.Forcing.CodedPreorder.IsChainCondition.exists_mem_subset_forcesMem_not_isInjFunc`).
So the order type of `Y`, computed in `M`, is smaller than `κ`
(`ZFSet.IsTransitive.mostowskiCollapse_self_mem_of_forall_not_isInjFunc`), hence than `μ`, and the
increasing enumeration of `Y`, which `M` contains
(`ZFSet.IsTransitive.exists_mem_isFunc_mostowskiCollapse`), is a function in `M` from an ordinal
smaller than `μ` onto `Y`. By the regularity of `μ` in `M`, its values, the elements of `Y`, are
bounded below `μ`.

This is the bound by which a forcing with the `κ`-chain condition in the ground preserves the
regularity, in the ground, of ordinals `μ ⊇ κ`: the name of each value of a function in the
extension from a smaller ordinal into `μ` is bounded below `μ`.

## Main declarations

* `TauCeti.Forcing.CodedPreorder.IsChainCondition.exists_mem_forcesMem_decodeName_checkCode`:
  under the `κ`-chain condition in the ground, a name forced below an ordinal `μ ⊇ κ` that is
  regular in the ground is forced below a smaller ordinal.

## References

* Kenneth Kunen, *Set Theory: An Introduction to Independence Proofs*, North-Holland (1980),
  Chapter VII, §5 (a forcing with the `κ`-chain condition in the ground preserves cofinalities at
  least `κ`, through the approximation lemma, Lemma 5.5).
* Thomas Jech, *Set Theory*, third millennium edition, Springer (2003), Chapter 14 (the
  `κ`-chain condition and the preservation of cardinals and cofinalities).
-/

public section

universe u

namespace TauCeti.Forcing.CodedPreorder

open FirstOrder Language ZFSet

variable {M : ZFSet.{u}} {P : CodedPreorder M} {τ : PName.{u + 1, u} P.Cond} {o p : P.Cond}
  {κ μ : ZFSet.{u}}

/-- **Names for ordinals below a regular cardinal of the ground are bounded.** Let `M` be a
transitive model of ZF satisfying the Axiom of Choice, `κ` an ordinal such that `P` has the
`κ`-chain condition in `M`, and `μ ⊇ κ` an ordinal of `M` such that every function in `M` from an
ordinal smaller than `μ` to `μ` has its values bounded below `μ`. If a condition `p` forces a
ground name `τ` to belong to the canonical name of `μ` built from a condition `o`, then `p` forces
`τ` to belong to the canonical name of some ordinal `γ < μ` built from `o`. -/
theorem IsChainCondition.exists_mem_forcesMem_decodeName_checkCode (hM : M.IsTransitive)
    [M ⊨ Theory.zf] (hC : M ⊨ set.choice) (hκ : P.IsChainCondition κ) (hκo : κ.IsOrdinal)
    (hμ : μ.IsOrdinal) (hμM : μ ∈ M) (hκμ : κ ⊆ μ)
    (hreg : ∀ β ∈ μ, ∀ f ∈ M, IsFunc β μ f → ∃ γ ∈ μ, ∀ ξ η, pair ξ η ∈ f → η ∈ γ)
    (hτ : τ ∈ P.groundNames) (h : τ.ForcesMem (P.decodeName (checkCode o.val μ)) p) :
    ∃ γ ∈ μ, τ.ForcesMem (P.decodeName (checkCode o.val γ)) p := by
  obtain ⟨Y, hYM, hYμ, hY, hYκ⟩ := hκ.exists_mem_subset_forcesMem_not_isInjFunc hM hC hτ hμM h
  have hYo (y : ZFSet.{u}) (hy : y ∈ Y) : y.IsOrdinal := hμ.mem (hYμ hy)
  -- The order type of the possible values `Y` is smaller than `κ`, hence than `μ`, and the
  -- enumeration of `Y` by it is bounded below `μ`.
  have hβ : mostowskiCollapse Y Y ∈ μ :=
    hκμ (hM.mostowskiCollapse_self_mem_of_forall_not_isInjFunc hYM hYo hκo hYκ)
  obtain ⟨f, hfM, hf, hfY⟩ := hM.exists_mem_isFunc_mostowskiCollapse hYM hYo
  have hfμ : IsFunc (mostowskiCollapse Y Y) μ f := ⟨fun w hw ↦ by
    obtain ⟨ξ, hξ, a, ha, rfl⟩ := mem_prod.1 (hf.1 hw)
    exact pair_mem_prod.2 ⟨hξ, hYμ ha⟩, hf.2⟩
  obtain ⟨γ, hγ, hfγ⟩ := hreg _ hβ f hfM hfμ
  refine ⟨γ, hγ, forcesMem_decodeName_checkCode_iff.2 fun r hr ↦ ?_⟩
  obtain ⟨q, hqr, hqo, z, hz, hF⟩ := forcesMem_decodeName_checkCode_iff.1 hY r hr
  exact ⟨q, hqr, hqo, z, hfγ _ _ (hfY z hz), hF⟩

end TauCeti.Forcing.CodedPreorder
