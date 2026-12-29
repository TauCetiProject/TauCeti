/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RingTheory.MennickeSymbol.RelativeK1.Basic
import TauCeti.LinearAlgebra.Matrix.GeneralLinearGroup.StandardForm.RelativeK1
import TauCeti.LinearAlgebra.Matrix.GeneralLinearGroup.StandardForm.SpecialLinear
import TauCeti.RingTheory.MennickeSymbol.RankThree
import TauCeti.RingTheory.MennickeSymbol.SpecialLinear
import TauCeti.RingTheory.StableRange.Commutative

/-!
# The universal Mennicke group is `SK₁(A, I)`

Let `A` be a Dedekind domain and `I` an ideal of `A`. The homomorphism `C_I →* SK₁(A, I)` from the
universal Mennicke group, sending `[b/a]` to the class of a matrix of `SL₂(A, I)` with first row
`(a, b)`, is an isomorphism. It is surjective because `A` has stable range at most two. For
injectivity, Kubota's homomorphism `GL₂(A, I) →* C_I` of the universal Mennicke symbol satisfies the
conditions `Ideal.ExtensionConditions` of Bass, Milnor and Serre, so it extends to every finite
rank and induces a homomorphism `K₁(A, I) →* C_I`, whose restriction to `SK₁(A, I)` is a left
inverse.

It follows that `SK₁(A, I)` is also computed in every rank `n ≥ 3`. Let
`κ : SLₙ(A, I) →* C` be a homomorphism to a group that is invariant under conjugation by elementary
matrices. Its first-row symbol is a Mennicke symbol, and so gives a homomorphism
`SK₁(A, I) →* C`. The composite with the class map `SLₙ(A, I) →* SK₁(A, I)` agrees with `κ` on the
upper left copy of `SL₂(A, I)`, hence everywhere. So every such `κ` factors uniquely through
`SK₁(A, I)`. For the quotient map by a commutator subgroup this says that the kernel of the class
map is `⁅Eₙ(A), SLₙ(A, I)⁆ = ⁅SLₙ(A), SLₙ(A, I)⁆`.

## Main definitions

* `TauCeti.specialIdealAlgebraicK1.mennickeGroupEquiv`: the isomorphism `C_I ≃* SK₁(A, I)`.
* `TauCeti.specialIdealAlgebraicK1.liftSL`: the homomorphism `SK₁(A, I) →* C` induced by a
  homomorphism on `SLₙ(A, I)`, `n ≥ 3`, invariant under conjugation by elementary matrices.
* `TauCeti.specialIdealAlgebraicK1.commutatorQuotientEquiv`: the isomorphism
  `SLₙ(A, I) ⧸ ⁅SLₙ(A), SLₙ(A, I)⁆ ≃* SK₁(A, I)` for `n ≥ 3`.

## Main results

* `TauCeti.specialIdealAlgebraicK1.ofMennickeGroup_injective`: `C_I →* SK₁(A, I)` is injective.
* `Ideal.MennickeGroup.of_surjective`: every element of `C_I` is a symbol `[b/a]`, and
  `Ideal.MennickeGroup.exists_snd_ne_zero`: one with `b ≠ 0` if `I ≠ 0`.
* `TauCeti.specialIdealAlgebraicK1.mkSL_two_eq_one_iff`: the class of a matrix of `SL₂(A, I)` is
  trivial exactly when the generator of `C_I` attached to its first row is trivial.
* `TauCeti.specialIdealAlgebraicK1.mennickeGroupEquiv_symm_map`: the isomorphism is natural in the
  pair `(A, I)`.
* `TauCeti.specialIdealAlgebraicK1.map_id_surjective`: `SK₁(A, J) →* SK₁(A, I)` is surjective for
  `0 ≠ J ≤ I`.
* `TauCeti.specialIdealAlgebraicK1.liftSL_mkSL`, `TauCeti.specialIdealAlgebraicK1.eq_liftSL`: the
  universal property of the class map `SLₙ(A, I) →* SK₁(A, I)`, `n ≥ 3`.
* `TauCeti.specialIdealAlgebraicK1.map_ker_mkSL`,
  `TauCeti.specialIdealAlgebraicK1.mkSL_eq_one_iff_mem_commutator`: its kernel is
  `⁅Eₙ(A), SLₙ(A, I)⁆`.
* `TauCeti.specialIdealAlgebraicK1.extendSLKer_mem_commutator_iff`: injective stability, membership
  in these commutator subgroups is detected after extension by the identity.

## References

* H. Bass, J. Milnor and J.-P. Serre, *Solution of the congruence subgroup problem for `SLₙ`
  (`n ≥ 3`) and `Sp₂ₙ` (`n ≥ 2`)*, Publ. Math. IHÉS 33 (1967), 59–137, Theorem 4.1, Corollary 4.2
  and §11.
-/

public section

noncomputable section

open Ideal (MennickePair MennickeGroup)
open Matrix (GeneralLinearGroup SpecialLinearGroup)
open scoped MatrixGroups commutatorElement

namespace TauCeti.specialIdealAlgebraicK1

variable {A B : Type*} [CommRing A] [IsDedekindDomain A] [CommRing B] [IsDedekindDomain B]
  {I : Ideal A}

/-! ### The comparison with the universal Mennicke group -/

/-- **The homomorphism `C_I →* SK₁(A, I)` is injective** over a Dedekind domain: the homomorphism
induced on `K₁(A, I)` by Kubota's homomorphism of the universal Mennicke symbol is a left
inverse. -/
theorem ofMennickeGroup_injective : Function.Injective (ofMennickeGroup I) := by
  have hs := MennickeGroup.isMennickeSymbol_of (I := I)
  let φ : specialIdealAlgebraicK1 I.toTwoSided →* MennickeGroup I :=
    (hs.extensionConditions_kubotaGL.liftK1 (hasStableRangeLE_two_of_dimensionLEOne A) le_rfl
      hs.elementarySubgroup_le_conjStabilizer_kubotaGL).comp (Subgroup.subtype _)
  have hφ : φ.comp (ofMennickeGroup I) = MonoidHom.id _ := MennickeGroup.hom_ext fun p ↦ by
    simp [φ, mennickeSymbol_def]
  exact Function.LeftInverse.injective (g := φ) fun x ↦ DFunLike.congr_fun hφ x

variable (I) in
/-- **The universal Mennicke group is `SK₁(A, I)`** over a Dedekind domain. The isomorphism sends
the generator `[b/a]` to the class of a matrix of `SL₂(A, I)` with first row `(a, b)`. -/
def mennickeGroupEquiv : MennickeGroup I ≃* specialIdealAlgebraicK1 I.toTwoSided :=
  MulEquiv.ofBijective (ofMennickeGroup I)
    ⟨ofMennickeGroup_injective,
      ofMennickeGroup_surjective (hasStableRangeLE_two_of_dimensionLEOne A)⟩

/-- The isomorphism `C_I ≃* SK₁(A, I)` is the homomorphism
`TauCeti.specialIdealAlgebraicK1.ofMennickeGroup`. -/
@[simp]
theorem mennickeGroupEquiv_apply (x : MennickeGroup I) :
    mennickeGroupEquiv I x = ofMennickeGroup I x :=
  (rfl)

/-- **Every element of the universal Mennicke group is a symbol** `[b/a]` over a Dedekind domain.
-/
theorem _root_.Ideal.MennickeGroup.of_surjective :
    Function.Surjective (MennickeGroup.of : MennickePair I → MennickeGroup I) := fun x ↦ by
  obtain ⟨p, hp⟩ := mennickeSymbol_surjective_of_dimensionLEOne (mennickeGroupEquiv I x)
  exact ⟨p, (mennickeGroupEquiv I).injective (by rw [← hp, mennickeGroupEquiv_apply,
    ofMennickeGroup_of])⟩

/-- Over a Dedekind domain, every element of the universal Mennicke group of a nonzero ideal is a
symbol `[b/a]` with `b ≠ 0`. For the zero ideal the only pair is `(1, 0)`. -/
theorem _root_.Ideal.MennickeGroup.exists_snd_ne_zero (hI : I ≠ ⊥) (x : MennickeGroup I) :
    ∃ p : MennickePair I, p.snd ≠ 0 ∧ MennickeGroup.of p = x := by
  obtain ⟨p, rfl⟩ := MennickeGroup.of_surjective x
  by_cases hp : p.snd = 0
  · -- Here `a` is a unit, and `[0/a] = [t a/a]` for any nonzero `t ∈ I`.
    obtain ⟨t, ht, ht0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hI
    have h := p.isCoprime
    rw [hp, isCoprime_zero_right] at h
    exact ⟨p.shiftSnd t ht, by simpa [hp] using ⟨ht0, h.ne_zero⟩,
      MennickeGroup.isMennickeSymbol_of.map_shiftSnd _ _ _⟩
  · exact ⟨p, hp, rfl⟩

/-- `SK₁(A, I) ≃* C_I` is a left inverse of `C_I →* SK₁(A, I)`. -/
@[simp]
theorem mennickeGroupEquiv_symm_ofMennickeGroup (x : MennickeGroup I) :
    (mennickeGroupEquiv I).symm (ofMennickeGroup I x) = x := by
  rw [← mennickeGroupEquiv_apply, MulEquiv.symm_apply_apply]

/-- `SK₁(A, I) ≃* C_I` is a right inverse of `C_I →* SK₁(A, I)`. -/
@[simp]
theorem ofMennickeGroup_mennickeGroupEquiv_symm (y : specialIdealAlgebraicK1 I.toTwoSided) :
    ofMennickeGroup I ((mennickeGroupEquiv I).symm y) = y := by
  rw [← mennickeGroupEquiv_apply, MulEquiv.apply_symm_apply]

/-- The isomorphism `SK₁(A, I) ≃* C_I` sends the symbol `[b/a]` to the generator `[b/a]`. -/
@[simp]
theorem mennickeGroupEquiv_symm_mennickeSymbol (p : MennickePair I) :
    (mennickeGroupEquiv I).symm (mennickeSymbol I p) = .of p := by
  rw [MulEquiv.symm_apply_eq, mennickeGroupEquiv_apply, ofMennickeGroup_of]

/-- The isomorphism `SK₁(A, I) ≃* C_I` sends the class of a matrix of `SL₂(A, I)` to the generator
attached to its first row. -/
@[simp]
theorem mennickeGroupEquiv_symm_mkSL_two
    (g : (SpecialLinearGroup.map (n := Fin 2) (Ideal.Quotient.mk I)).ker) :
    (mennickeGroupEquiv I).symm (mkSL 2 I g) = .of (.ofSL g) := by
  rw [← mennickeSymbol_ofSL, mennickeGroupEquiv_symm_mennickeSymbol]

/-- The class in `SK₁(A, I)` of a matrix of `SL₂(A, I)` is trivial exactly when the generator of
the universal Mennicke group attached to its first row is trivial. -/
theorem mkSL_two_eq_one_iff
    {g : (SpecialLinearGroup.map (n := Fin 2) (Ideal.Quotient.mk I)).ker} :
    mkSL 2 I g = 1 ↔ MennickeGroup.of (.ofSL g) = 1 := by
  rw [← mennickeGroupEquiv_symm_mkSL_two, MulEquiv.map_eq_one_iff]

/-- The isomorphism `SK₁(A, I) ≃* C_I` is natural in the pair `(A, I)`. -/
@[simp]
theorem mennickeGroupEquiv_symm_map {J : Ideal B} (f : A →+* B)
    (h : I.toTwoSided ≤ J.toTwoSided.comap f) (x : specialIdealAlgebraicK1 I.toTwoSided) :
    (mennickeGroupEquiv J).symm (map f h x) =
      MennickeGroup.map f (Ideal.toTwoSided_le_comap_toTwoSided_iff.1 h)
        ((mennickeGroupEquiv I).symm x) := by
  obtain ⟨y, rfl⟩ := (mennickeGroupEquiv I).surjective x
  rw [MulEquiv.symm_apply_eq, MulEquiv.symm_apply_apply, mennickeGroupEquiv_apply,
    mennickeGroupEquiv_apply, map_ofMennickeGroup]

/-- For ideals `0 ≠ J ≤ I` of a Dedekind domain, the homomorphism `SK₁(A, J) →* SK₁(A, I)` is
surjective. -/
theorem map_id_surjective {J : Ideal A} (hJI : J ≤ I) (hJ : J ≠ ⊥) :
    Function.Surjective (map (RingHom.id A) (Ideal.toTwoSided_le_comap_toTwoSided_iff.2
      (hJI.trans (Ideal.comap_id I).ge))) := by
  refine Function.Surjective.of_comp (g := ofMennickeGroup J) ?_
  rw [← MonoidHom.coe_comp, map_id_comp_ofMennickeGroup hJI, MonoidHom.coe_comp]
  exact (mennickeGroupEquiv I).surjective.comp (MennickeGroup.ofLE_surjective hJI hJ)

/-! ### Homomorphisms on `SLₙ(A, I)` in finite rank -/

section FiniteRank

variable {n : ℕ} (hn : 3 ≤ n) {C : Type*} [Group C]
  {κ : (SpecialLinearGroup.map (n := Fin n) (Ideal.Quotient.mk I)).ker →* C}
  (hκ : ∀ x : SpecialLinearGroup (Fin n) A,
    SpecialLinearGroup.toGL x ∈ elementarySubgroup (Fin n) A →
      ∀ g, κ (MulAut.conjNormal x g) = κ g)

/-- **The homomorphism induced on `SK₁(A, I)`** by a homomorphism `κ : SLₙ(A, I) →* C`, `n ≥ 3`,
that is invariant under conjugation by elementary matrices, over a Dedekind domain. It sends
`[b/a]` to the value of `κ` at the extension by the identity of a matrix of `SL₂(A, I)` with first
row `(a, b)`, and its value at the class of any `g ∈ SLₙ(A, I)` is `κ g`
(`TauCeti.specialIdealAlgebraicK1.liftSL_mkSL`). -/
def liftSL : specialIdealAlgebraicK1 I.toTwoSided →* C :=
  (MennickeGroup.lift ⟨I.mennickeSymbolOfSL (Fin.castLEEmb (Nat.le_of_succ_le hn)) κ,
    Ideal.isMennickeSymbol_mennickeSymbolOfSL (by rwa [Fintype.card_fin]) hκ⟩).comp
      (mennickeGroupEquiv I).symm.toMonoidHom

/-- The homomorphism induced by `κ` on `SK₁(A, I)` takes the value `κ g` at the class of `g`. -/
@[simp]
theorem liftSL_mkSL (g : (SpecialLinearGroup.map (n := Fin n) (Ideal.Quotient.mk I)).ker) :
    liftSL hn hκ (mkSL n I g) = κ g := by
  refine DFunLike.congr_fun ((hasStableRangeLE_two_of_dimensionLEOne A)
    |>.monoidHom_ext_of_forall_extendSLKer (Nat.le_of_succ_le hn)
      (κ := (liftSL hn hκ).comp (mkSL n I)) (fun x _ g ↦ by simp) hκ fun g ↦ ?_) g
  simp [liftSL, Ideal.mennickeSymbolOfSL_ofSL (by rwa [Fintype.card_fin]) hκ]

/-- The homomorphism induced by `κ` on `SK₁(A, I)` sends the symbol `[b/a]` to the value of `κ` at
the extension by the identity of the matrix of `SL₂(A, I)` with first row `(a, b)` chosen in
`Ideal.MennickePair.toSL`. -/
@[simp]
theorem liftSL_mennickeSymbol (p : MennickePair I) :
    liftSL hn hκ (mennickeSymbol I p) =
      κ ((Fin.castLEEmb (Nat.le_of_succ_le hn)).extendSLKer (Ideal.Quotient.mk I) p.toSL) := by
  rw [mennickeSymbol_def, ← mkSL_extendSLKer_castLEEmb (Nat.le_of_succ_le hn), liftSL_mkSL]

/-- The homomorphism induced by `κ` on `SK₁(A, I)` is the only one whose composite with the class
map is `κ`. -/
theorem eq_liftSL {φ : specialIdealAlgebraicK1 I.toTwoSided →* C}
    (hφ : ∀ g, φ (mkSL n I g) = κ g) : φ = liftSL hn hκ :=
  MonoidHom.ext fun y ↦ by
    obtain ⟨g, rfl⟩ := mkSL_surjective (hasStableRangeLE_two_of_dimensionLEOne A)
      (Nat.le_of_succ_le hn) y
    rw [hφ, liftSL_mkSL]

variable (I) in
include hn in
/-- **The kernel of the class map in finite rank.** Over a Dedekind domain and for `n ≥ 3`, the
matrices of `SLₙ(A, I)` with trivial class in `SK₁(A, I)` form the commutator subgroup
`⁅Eₙ(A), SLₙ(A, I)⁆`. -/
theorem map_ker_mkSL : (mkSL n I).ker.map (Subgroup.subtype _) =
    ⁅(elementarySubgroup (Fin n) A).comap SpecialLinearGroup.toGL,
      (SpecialLinearGroup.map (n := Fin n) (Ideal.Quotient.mk I)).ker⁆ := by
  set E := (elementarySubgroup (Fin n) A).comap SpecialLinearGroup.toGL
  set K := (SpecialLinearGroup.map (n := Fin n) (Ideal.Quotient.mk I)).ker
  refine le_antisymm ?_
    ((Subgroup.commutator_mono le_top le_rfl).trans (commutator_le_map_ker_mkSL n I))
  -- the quotient map of `K` by `⁅E, K⁆` is invariant under conjugation by `E`
  have hN : (⁅E, K⁆.subgroupOf K).Normal :=
    Subgroup.normal_subgroupOf_of_le_normalizer (Subgroup.normalizer_commutator_ge_right E K)
  rintro _ ⟨g, hg, rfl⟩
  have h := liftSL_mkSL hn (κ := QuotientGroup.mk' (⁅E, K⁆.subgroupOf K)) (fun e he g ↦ by
    rw [← div_eq_one, ← map_div, QuotientGroup.mk'_apply, QuotientGroup.eq_one_iff,
      Subgroup.mem_subgroupOf]
    simpa [div_eq_mul_inv, commutatorElement_def] using
      Subgroup.commutator_mem_commutator (Subgroup.mem_comap.2 he : e ∈ E) g.property) g
  rwa [MonoidHom.mem_ker.1 hg, map_one, eq_comm, QuotientGroup.mk'_apply,
    QuotientGroup.eq_one_iff, Subgroup.mem_subgroupOf] at h

include hn in
/-- Over a Dedekind domain and for `n ≥ 3`, a matrix of `SLₙ(A, I)` has trivial class in
`SK₁(A, I)` exactly when it lies in `⁅Eₙ(A), SLₙ(A, I)⁆`. -/
theorem mkSL_eq_one_iff_mem_commutator
    {g : (SpecialLinearGroup.map (n := Fin n) (Ideal.Quotient.mk I)).ker} :
    mkSL n I g = 1 ↔ (g : SpecialLinearGroup (Fin n) A) ∈
      ⁅(elementarySubgroup (Fin n) A).comap SpecialLinearGroup.toGL,
        (SpecialLinearGroup.map (n := Fin n) (Ideal.Quotient.mk I)).ker⁆ := by
  rw [← map_ker_mkSL I hn, ← Subgroup.coe_subtype, Subgroup.mem_map_iff_mem
    (Subgroup.subtype_injective _), MonoidHom.mem_ker]

variable (I) in
include hn in
/-- Over a Dedekind domain and for `n ≥ 3`, the subgroups `⁅SLₙ(A), SLₙ(A, I)⁆` and
`⁅Eₙ(A), SLₙ(A, I)⁆` are equal. -/
theorem commutator_top_ker_map_quotientMk :
    ⁅(⊤ : Subgroup (SpecialLinearGroup (Fin n) A)),
      (SpecialLinearGroup.map (n := Fin n) (Ideal.Quotient.mk I)).ker⁆ =
    ⁅(elementarySubgroup (Fin n) A).comap SpecialLinearGroup.toGL,
      (SpecialLinearGroup.map (n := Fin n) (Ideal.Quotient.mk I)).ker⁆ :=
  le_antisymm ((commutator_le_map_ker_mkSL n I).trans (map_ker_mkSL I hn).le)
    (Subgroup.commutator_mono le_top le_rfl)

include hn in
/-- **Injective stability.** Over a Dedekind domain and for `3 ≤ n ≤ m`, a matrix of `SLₙ(A, I)`
lies in `⁅Eₙ(A), SLₙ(A, I)⁆` exactly when its extension by the identity lies in
`⁅Eₘ(A), SLₘ(A, I)⁆`. -/
theorem extendSLKer_mem_commutator_iff {m : ℕ} (hnm : n ≤ m)
    (g : (SpecialLinearGroup.map (n := Fin n) (Ideal.Quotient.mk I)).ker) :
    ((Fin.castLEEmb hnm).extendSLKer (Ideal.Quotient.mk I) g : SpecialLinearGroup (Fin m) A) ∈
        ⁅(elementarySubgroup (Fin m) A).comap SpecialLinearGroup.toGL,
          (SpecialLinearGroup.map (n := Fin m) (Ideal.Quotient.mk I)).ker⁆ ↔
      (g : SpecialLinearGroup (Fin n) A) ∈
        ⁅(elementarySubgroup (Fin n) A).comap SpecialLinearGroup.toGL,
          (SpecialLinearGroup.map (n := Fin n) (Ideal.Quotient.mk I)).ker⁆ := by
  rw [← mkSL_eq_one_iff_mem_commutator (hn.trans hnm), mkSL_extendSLKer_castLEEmb,
    mkSL_eq_one_iff_mem_commutator hn]

variable (I) in
/-- **`SK₁(A, I)` in finite rank.** Over a Dedekind domain and for `n ≥ 3`, the class map induces an
isomorphism `SLₙ(A, I) ⧸ ⁅SLₙ(A), SLₙ(A, I)⁆ ≃* SK₁(A, I)`. -/
def commutatorQuotientEquiv :
    (SpecialLinearGroup.map (n := Fin n) (Ideal.Quotient.mk I)).ker ⧸
        ⁅(⊤ : Subgroup (SpecialLinearGroup (Fin n) A)),
          (SpecialLinearGroup.map (n := Fin n) (Ideal.Quotient.mk I)).ker⁆.subgroupOf
            (SpecialLinearGroup.map (n := Fin n) (Ideal.Quotient.mk I)).ker ≃*
      specialIdealAlgebraicK1 I.toTwoSided :=
  QuotientGroup.liftEquiv _
    (mkSL_surjective (hasStableRangeLE_two_of_dimensionLEOne A) (Nat.le_of_succ_le hn)) (by
      rw [commutator_top_ker_map_quotientMk I hn, ← map_ker_mkSL I hn, Subgroup.subgroupOf,
        Subgroup.comap_map_eq_self_of_injective (Subgroup.subtype_injective _)])

/-- The isomorphism `SLₙ(A, I) ⧸ ⁅SLₙ(A), SLₙ(A, I)⁆ ≃* SK₁(A, I)` sends the coset of `g` to the
class of `g`. -/
@[simp]
theorem commutatorQuotientEquiv_mk
    (g : (SpecialLinearGroup.map (n := Fin n) (Ideal.Quotient.mk I)).ker) :
    commutatorQuotientEquiv I hn (QuotientGroup.mk g) = mkSL n I g :=
  QuotientGroup.liftEquiv_mk ..

/-- The inverse isomorphism `SK₁(A, I) ≃* SLₙ(A, I) ⧸ ⁅SLₙ(A), SLₙ(A, I)⁆` sends the class of `g`
to the coset of `g`. -/
@[simp]
theorem commutatorQuotientEquiv_symm_mkSL
    (g : (SpecialLinearGroup.map (n := Fin n) (Ideal.Quotient.mk I)).ker) :
    (commutatorQuotientEquiv I hn).symm (mkSL n I g) = QuotientGroup.mk g := by
  rw [MulEquiv.symm_apply_eq, commutatorQuotientEquiv_mk]

end FiniteRank

end TauCeti.specialIdealAlgebraicK1
