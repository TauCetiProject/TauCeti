/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RingTheory.MennickeSymbol.Kubota
public import TauCeti.RingTheory.MennickeSymbol.RelativeK1.Equiv
import TauCeti.RingTheory.StableRange.Commutative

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

* `Ideal.IsMennickeSymbol.stableKubotaSL_apply`: `κₙ g` is the image of the class of `g` in
  `SK₁(A, I)`.
* `Ideal.IsMennickeSymbol.stableKubotaSL_two`: `κ₂` is Kubota's homomorphism.
* `Ideal.IsMennickeSymbol.stableKubotaSL_extendSLKer_castLEEmb`: compatibility with extension by the
  identity.
* `Ideal.IsMennickeSymbol.stableKubotaSL_conjNormal`: invariance under conjugation.
* `Ideal.IsMennickeSymbol.coe_range_stableKubotaSL`,
  `Ideal.IsMennickeSymbol.range_stableKubotaSL_comp_inclusion`: for `n ≥ 2` the image of `κₙ` is the
  set of values of `s`, also after restriction to a deeper nonzero level.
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

/-- Kubota's homomorphism in rank `n` depends only on the class in `SK₁(A, I)`: its value at `g` is
the image of the class of `g` under the homomorphism `SK₁(A, I) ≃* C_I →* C` that sends `[b/a]` to
`s (a, b)`. -/
theorem stableKubotaSL_apply {n : ℕ}
    (g : (SpecialLinearGroup.map (n := Fin n) (Ideal.Quotient.mk I)).ker) :
    hs.stableKubotaSL n g =
      MennickeGroup.lift ⟨s, hs⟩ ((mennickeGroupEquiv I).symm (mkSL n I g)) :=
  (rfl)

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

/-- Kubota's homomorphism in rank `n` kills the elementary matrices `eᵢⱼ(t)` with `t ∈ I`. -/
@[simp]
theorem stableKubotaSL_transvectionKer {n : ℕ} {i j : Fin n} (hij : i ≠ j) {t : A} (ht : t ∈ I) :
    hs.stableKubotaSL n (SpecialLinearGroup.transvectionKer hij ht) = 1 := by
  rw [stableKubotaSL_apply, mkSL_transvectionKer, _root_.map_one, _root_.map_one]

/-- Kubota's homomorphism in rank `n` is natural in the group of values of the symbol. -/
theorem comp_stableKubotaSL {E : Type*} [Group E] (φ : C →* E) (n : ℕ) :
    φ.comp (hs.stableKubotaSL n) = (hs.monoidHom_comp φ).stableKubotaSL n := by
  have h : φ.comp (MennickeGroup.lift ⟨s, hs⟩) = MennickeGroup.lift ⟨φ ∘ s, hs.monoidHom_comp φ⟩ :=
    MennickeGroup.hom_ext fun p ↦ by simp
  ext g
  rw [MonoidHom.comp_apply, stableKubotaSL_apply, stableKubotaSL_apply, ← h, MonoidHom.comp_apply]

/-- The restriction of Kubota's homomorphism in rank `n` to a deeper level `J ≤ I` is Kubota's
homomorphism of the restricted symbol. -/
theorem stableKubotaSL_comp_inclusion {J : Ideal A} (hJI : J ≤ I) (n : ℕ) :
    (hs.stableKubotaSL n).comp
        (Subgroup.inclusion (SpecialLinearGroup.ker_map_quotientMk_mono hJI)) =
      (hs.comp_map (RingHom.id A) (hJI.trans (comap_id I).ge)).stableKubotaSL n := by
  have h : (MennickeGroup.lift ⟨s, hs⟩).comp
      (MennickeGroup.map (RingHom.id A) (hJI.trans (comap_id I).ge)) =
        MennickeGroup.lift ⟨_, hs.comp_map (RingHom.id A) (hJI.trans (comap_id I).ge)⟩ :=
    MennickeGroup.hom_ext fun p ↦ by simp
  ext g
  rw [MonoidHom.comp_apply, stableKubotaSL_apply, stableKubotaSL_apply, ← h, MonoidHom.comp_apply,
    ← mennickeGroupEquiv_symm_map (RingHom.id A)
      (toTwoSided_le_comap_toTwoSided_iff.2 (hJI.trans (comap_id I).ge)),
    map_mkSL_of_coe_eq_map (RingHom.id A) _ (x := g)
      (y := Subgroup.inclusion (SpecialLinearGroup.ker_map_quotientMk_mono hJI) g) (by ext; simp)]

/-- **The image in rank `n ≥ 2`**: the image of Kubota's homomorphism on `SLₙ(A, I)` is the set of
values of the symbol. -/
theorem coe_range_stableKubotaSL {n : ℕ} (hn : 2 ≤ n) :
    ((hs.stableKubotaSL n).range : Set C) = Set.range s := by
  rw [← hs.coe_range_kubotaSL, ← hs.range_lift_eq_range_kubotaSL, MonoidHom.coe_range,
    MonoidHom.coe_range, ← ((mennickeGroupEquiv I).symm.surjective.comp
      (mkSL_surjective (hasStableRangeLE_two_of_dimensionLEOne A) hn)).range_comp]
  exact congrArg Set.range (funext hs.stableKubotaSL_apply)

/-- For `n ≥ 2` the image of Kubota's homomorphism does not depend on the level: its restriction to
the principal congruence subgroup of a nonzero level `J ≤ I` has the same image as on
`SLₙ(A, I)`. -/
theorem range_stableKubotaSL_comp_inclusion {n : ℕ} (hn : 2 ≤ n) {J : Ideal A} (hJI : J ≤ I)
    (hJ : J ≠ ⊥) :
    ((hs.stableKubotaSL n).comp
      (Subgroup.inclusion (SpecialLinearGroup.ker_map_quotientMk_mono hJI))).range =
      (hs.stableKubotaSL n).range := by
  refine SetLike.coe_injective ?_
  have hs' := hs.comp_map (RingHom.id A) (hJI.trans (comap_id I).ge)
  rw [hs.stableKubotaSL_comp_inclusion hJI, hs'.coe_range_stableKubotaSL hn,
    hs.coe_range_stableKubotaSL hn, ← hs'.coe_range_kubotaSL, ← hs.kubotaSL_comp_inclusion hJI,
    hs.range_kubotaSL_comp_inclusion hJI hJ, hs.coe_range_kubotaSL]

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
