/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RingTheory.MennickeSymbol.Kubota
import TauCeti.RingTheory.MennickeSymbol.RelativeK1.Equiv

/-!
# Kubota's homomorphism in every rank

Let `A` be a Dedekind domain, `I` an ideal of `A` and `s` a Mennicke symbol at level `I`. Through
the isomorphism of the universal Mennicke group with `SK₁(A, I)`, the symbol gives a homomorphism
`κₙ : SLₙ(A, I) → C` in every rank `n`. For `n = 2` it is Kubota's homomorphism
`[[a, b], [c, d]] ↦ [b/a]`, and for all `n` it is compatible with extension by the identity and
invariant under conjugation by `SLₙ(A)`.

If `s` is not trivial then, for `n ≥ 2`, the kernel of `κₙ` contains no principal congruence
subgroup of nonzero level.

## Main definitions

* `Ideal.IsMennickeSymbol.stableKubotaSL`: the homomorphism `κₙ : SLₙ(A, I) → C`.

## Main results

* `Ideal.IsMennickeSymbol.stableKubotaSL_two`: `κ₂` is Kubota's homomorphism.
* `Ideal.IsMennickeSymbol.stableKubotaSL_extendSLKer_castLEEmb`: compatibility with extension by the
  identity.
* `Ideal.IsMennickeSymbol.stableKubotaSL_conjNormal`: invariance under conjugation.
* `Ideal.IsMennickeSymbol.eq_one_of_ker_map_le_map_ker_stableKubotaSL`: if `ker κₙ` contains a
  principal congruence subgroup of nonzero level, then `s` is trivial.

## References

* H. Bass, J. Milnor and J.-P. Serre, *Solution of the congruence subgroup problem for `SLₙ`
  (`n ≥ 3`) and `Sp₂ₙ` (`n ≥ 2`)*, Publ. Math. IHÉS 33 (1967), Theorem 4.1, Corollary 4.3 and
  Theorem 6.1.
-/

public section

open Matrix (SpecialLinearGroup)
open TauCeti TauCeti.specialIdealAlgebraicK1

namespace Ideal.IsMennickeSymbol

variable {A : Type*} [CommRing A] [IsDedekindDomain A] {I : Ideal A} {C : Type*} [Group C]
  {s : MennickePair I → C} (hs : IsMennickeSymbol s)

/-- **Kubota's homomorphism in rank `n`**: the homomorphism `SLₙ(A, I) →* C` of a Mennicke symbol
`s` over a Dedekind domain. It is the class map `SLₙ(A, I) →* SK₁(A, I)` followed by the
homomorphism `SK₁(A, I) →* C` that sends `[b/a]` to `s (a, b)`. -/
noncomputable def stableKubotaSL (n : ℕ) :
    (SpecialLinearGroup.map (n := Fin n) (Ideal.Quotient.mk I)).ker →* C :=
  ((MennickeGroup.lift ⟨s, hs⟩).comp (mennickeGroupEquiv I).symm.toMonoidHom).comp (mkSL n I)

/-- In rank two, `Ideal.IsMennickeSymbol.stableKubotaSL` is Kubota's homomorphism. -/
@[simp]
theorem stableKubotaSL_two : hs.stableKubotaSL 2 = hs.kubotaSL :=
  MonoidHom.ext fun g ↦ by simp [stableKubotaSL]

/-- Kubota's homomorphism does not change under extension by the identity. -/
@[simp]
theorem stableKubotaSL_extendSLKer_castLEEmb {m n : ℕ} (hmn : m ≤ n)
    (g : (SpecialLinearGroup.map (n := Fin m) (Ideal.Quotient.mk I)).ker) :
    hs.stableKubotaSL n ((Fin.castLEEmb hmn).extendSLKer (Ideal.Quotient.mk I) g) =
      hs.stableKubotaSL m g := by
  simp only [stableKubotaSL, MonoidHom.comp_apply, mkSL_extendSLKer_castLEEmb]

/-- Kubota's homomorphism in rank `n` is invariant under conjugation by `SLₙ(A)`. -/
@[simp]
theorem stableKubotaSL_conjNormal {n : ℕ} (x : SpecialLinearGroup (Fin n) A)
    (g : (SpecialLinearGroup.map (n := Fin n) (Ideal.Quotient.mk I)).ker) :
    hs.stableKubotaSL n (MulAut.conjNormal x g) = hs.stableKubotaSL n g := by
  simp only [stableKubotaSL, MonoidHom.comp_apply, mkSL_conjNormal]

/-- **A nontrivial symbol has a noncongruence kernel in every rank `n ≥ 2`**: if the kernel of
Kubota's homomorphism on `SLₙ(A, I)` contains the principal congruence subgroup of some nonzero
level `J`, then the symbol is trivial. -/
theorem eq_one_of_ker_map_le_map_ker_stableKubotaSL {n : ℕ} (hn : 2 ≤ n) {J : Ideal A}
    (hJ : J ≠ ⊥) (h : (SpecialLinearGroup.map (n := Fin n) (Ideal.Quotient.mk J)).ker ≤
      (hs.stableKubotaSL n).ker.map (Subgroup.subtype _)) : s = 1 := by
  refine hs.eq_one_of_ker_map_le_map_ker_kubotaSL hJ fun g hg ↦ ?_
  obtain ⟨y, hy, hyg⟩ := h ((Fin.castLEEmb hn).extendSLKer (Ideal.Quotient.mk J) ⟨g, hg⟩).property
  have hgI : g ∈ (SpecialLinearGroup.map (n := Fin 2) (Ideal.Quotient.mk I)).ker := by
    have := y.property
    rw [← Subgroup.subtype_apply, hyg, Function.Embedding.coe_extendSLKer, MonoidHom.mem_ker,
      Function.Embedding.map_extendSL] at this
    exact (Fin.castLEEmb hn).extendSL_injective _
      (this.trans (_root_.map_one _).symm)
  have hy' : (Fin.castLEEmb hn).extendSLKer (Ideal.Quotient.mk I) ⟨g, hgI⟩ = y :=
    Subtype.ext (by simpa using hyg.symm)
  refine ⟨⟨g, hgI⟩, ?_, rfl⟩
  rw [SetLike.mem_coe, MonoidHom.mem_ker, ← stableKubotaSL_two,
    ← hs.stableKubotaSL_extendSLKer_castLEEmb hn, hy']
  exact hy

end Ideal.IsMennickeSymbol
