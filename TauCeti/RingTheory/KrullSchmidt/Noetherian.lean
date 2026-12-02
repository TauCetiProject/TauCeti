/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RingTheory.KrullSchmidt.Cancellation
public import TauCeti.RingTheory.KrullSchmidt.Existence

/-!
# Cancellation of a Noetherian summand

A Noetherian module `P` cancels from direct sums, `M × P ≃ N × P → M ≃ N`, as soon as each of its
indecomposable direct summands has a local endomorphism ring. The summands with local endomorphism
ring cancel one at a time by Azumaya's argument
`TauCeti.nonempty_linearEquiv_of_prod_linearEquiv_of_isLocalRing_end`; the ascending chain
condition makes the splitting of `P` into indecomposable summands terminate.

Cancellation proceeds by induction on proper direct summands, using
`Submodule.IsProperDirectSummand.acc_of_isNoetherian`. If a summand `Q` with complement `K` is
neither zero nor indecomposable, split it as `Q₁ ⊕ Q₂`. The two parts have complements `Q₂ ⊔ K`
and `Q₁ ⊔ K` respectively, and the induction cancels them in turn.

This is the form in which Krull-Schmidt cancellation is applied to finitely generated modules over
a finite algebra over a complete Noetherian local ring, where the endomorphism rings of
indecomposable modules are local but the modules need not have finite length.

## Main results

* `TauCeti.nonempty_linearEquiv_of_prod_linearEquiv_of_isNoetherian`: a Noetherian module whose
  indecomposable direct summands have local endomorphism rings cancels from a linear equivalence.

## References

* C. W. Curtis, I. Reiner, *Methods of Representation Theory, Vol. I*, §6.
* J. Neukirch, A. Schmidt, K. Wingberg, *Cohomology of Number Fields*, second edition,
  Proposition (5.6.10)(i).
-/

public section

namespace TauCeti

universe u v w x y

variable {A : Type u} [Ring A] {P : Type x} [AddCommGroup P] [Module A P]

/-- The induction behind `TauCeti.nonempty_linearEquiv_of_prod_linearEquiv_of_isNoetherian`, run
over the proper direct summands of `Q`. The modules being cancelled from live in a universe that
also contains `P`, so that the recursive calls, which enlarge them by summands of `P`, stay
inside it. -/
private theorem nonempty_linearEquiv_of_prod_linearEquiv_of_isCompl [IsNoetherian A P]
    (hP : ∀ Q K : Submodule A P, IsCompl Q K → IsIndecomposableModule A Q →
      IsLocalRing (Module.End A Q))
    (Q : Submodule A P) : ∀ (K : Submodule A P), IsCompl Q K →
      ∀ (M N : Type (max y x)) [AddCommGroup M] [Module A M] [AddCommGroup N] [Module A N],
        Nonempty ((M × Q) ≃ₗ[A] (N × Q)) → Nonempty (M ≃ₗ[A] N) := by
  induction Submodule.IsProperDirectSummand.acc_of_isNoetherian Q with
  | intro Q _ ih =>
  intro K hQK M N _ _ _ _ ⟨e⟩
  rcases eq_or_ne Q ⊥ with rfl | hQ
  · exact ⟨(LinearEquiv.prodUnique.symm.trans e).trans LinearEquiv.prodUnique⟩
  by_cases hind : IsIndecomposableModule A Q
  · have := hP Q K hQK hind
    exact nonempty_linearEquiv_of_prod_linearEquiv_of_isLocalRing_end ⟨e⟩
  obtain ⟨Q₁, Q₂, hQ₁, hQ₂, hd, hs⟩ := exists_lt_lt_of_not_isIndecomposableModule hQ hind
  have hcompl₁ : IsCompl Q₁ (Q₂ ⊔ K) :=
    hd.isCompl_sup_right_of_isCompl_sup_left (hs ▸ hQK)
  have hcompl₂ : IsCompl Q₂ (Q₁ ⊔ K) :=
    hd.symm.isCompl_sup_right_of_isCompl_sup_left ((sup_comm Q₂ Q₁).trans hs ▸ hQK)
  -- Split `Q ≃ Q₁ × Q₂` by the sum map, then cancel `Q₂` and afterwards `Q₁`.
  have hinj : Function.Injective (Q₁.subtype.coprod Q₂.subtype) := by
    rw [← LinearMap.ker_eq_bot, LinearMap.ker_coprod_of_disjoint_range] <;> simp [hd]
  let eQ : (Q₁ × Q₂) ≃ₗ[A] Q := (LinearEquiv.ofInjective _ hinj).trans
    (LinearEquiv.ofEq _ _ (by rw [LinearMap.range_coprod, Submodule.range_subtype,
      Submodule.range_subtype, hs]))
  let split (L : Type (max y x)) [AddCommGroup L] [Module A L] : ((L × Q₁) × Q₂) ≃ₗ[A] (L × Q) :=
    (LinearEquiv.prodAssoc A L Q₁ Q₂).trans ((LinearEquiv.refl A L).prodCongr eQ)
  obtain ⟨e₁⟩ := ih Q₂ ⟨hQ₂, Q₁, hd.symm, (sup_comm Q₂ Q₁).trans hs⟩
    (Q₁ ⊔ K) hcompl₂ (M × Q₁) (N × Q₁) ⟨(split M).trans (e.trans (split N).symm)⟩
  exact ih Q₁ ⟨hQ₁, Q₂, hd, hs⟩ (Q₂ ⊔ K) hcompl₁ M N ⟨e₁⟩

/-- **Cancellation of a Noetherian summand.** If `P` is a Noetherian module each of whose
indecomposable direct summands has a local endomorphism ring, then a linear equivalence
`M × P ≃ N × P` induces a linear equivalence `M ≃ N`. No hypothesis is placed on `M` and `N`. -/
theorem nonempty_linearEquiv_of_prod_linearEquiv_of_isNoetherian {M : Type v} {N : Type w}
    [AddCommGroup M] [Module A M] [AddCommGroup N] [Module A N] [IsNoetherian A P]
    (hP : ∀ Q K : Submodule A P, IsCompl Q K → IsIndecomposableModule A Q →
      IsLocalRing (Module.End A Q))
    (h : Nonempty ((M × P) ≃ₗ[A] (N × P))) : Nonempty (M ≃ₗ[A] N) := by
  obtain ⟨e⟩ := h
  let eTop : (⊤ : Submodule A P) ≃ₗ[A] P := Submodule.topEquiv
  let eM : (ULift.{max v w x} M × (⊤ : Submodule A P)) ≃ₗ[A] (M × P) :=
    ULift.moduleEquiv.prodCongr eTop
  let eN : (ULift.{max v w x} N × (⊤ : Submodule A P)) ≃ₗ[A] (N × P) :=
    ULift.moduleEquiv.prodCongr eTop
  obtain ⟨f⟩ := nonempty_linearEquiv_of_prod_linearEquiv_of_isCompl.{u, x, max v w} hP ⊤ ⊥
    isCompl_top_bot (ULift.{max v w x} M) (ULift.{max v w x} N) ⟨eM.trans (e.trans eN.symm)⟩
  exact ⟨ULift.moduleEquiv.symm.trans (f.trans ULift.moduleEquiv)⟩

end TauCeti
