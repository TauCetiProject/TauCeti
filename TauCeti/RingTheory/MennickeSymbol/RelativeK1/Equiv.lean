/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.LinearAlgebra.Matrix.GeneralLinearGroup.StandardForm.ExtensionConditions
public import TauCeti.RingTheory.MennickeSymbol.RelativeK1.Basic
import TauCeti.LinearAlgebra.Matrix.GeneralLinearGroup.StandardForm.RelativeK1
import TauCeti.LinearAlgebra.Matrix.GeneralLinearGroup.StandardForm.SpecialLinear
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

* `Ideal.IsMennickeSymbol.extensionConditions_kubotaGL`: Kubota's homomorphism satisfies the
  conditions of Bass, Milnor and Serre.
* `TauCeti.specialIdealAlgebraicK1.ofMennickeGroup_injective`: `C_I →* SK₁(A, I)` is injective.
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

open Ideal (MennickePair MennickeGroup IsMennickeSymbol)
open Matrix (GeneralLinearGroup SpecialLinearGroup)
open scoped MatrixGroups commutatorElement

/-- **Kubota's homomorphism satisfies the conditions of Bass, Milnor and Serre**, over a Dedekind
domain: it takes the same value at matrices in oriented relation, is invariant under conjugation by
elementary and diagonal matrices, and is inverted by transposition. -/
theorem Ideal.IsMennickeSymbol.extensionConditions_kubotaGL {A : Type*} [CommRing A]
    [IsDedekindDomain A] {I : Ideal A} {C : Type*} [Group C] {s : MennickePair I → C}
    (hs : IsMennickeSymbol s) : I.ExtensionConditions hs.kubotaGL where
  eq_of_orientedRel _ _ := hs.kubotaGL_eq_of_orientedRel
  conj_elementary _ := hs.kubotaGL_conj_of_mem_elementarySubgroup
  conj_diagonal := hs.kubotaGL_conj_diagonal
  transpose_eq_one x hx := by rw [hs.kubotaGL_unop_transposeMulEquivKerMap, hx, inv_one]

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
    (hs.extensionConditions_kubotaGL.liftK1).comp (Subgroup.subtype _)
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
  refine le_antisymm ?_ (Subgroup.commutator_le.2 fun e _ g hg ↦ ?_)
  · -- the quotient map of `K` by `⁅E, K⁆` is invariant under conjugation by `E`
    have hN : (⁅E, K⁆.subgroupOf K).Normal :=
      Subgroup.normal_subgroupOf_of_le_normalizer (Subgroup.normalizer_commutator_ge_right E K)
    rintro _ ⟨g, hg, rfl⟩
    have h := liftSL_mkSL hn (κ := QuotientGroup.mk' (⁅E, K⁆.subgroupOf K)) (fun e he g ↦ by
      rw [← div_eq_one, ← map_div, QuotientGroup.mk'_apply, QuotientGroup.eq_one_iff,
        Subgroup.mem_subgroupOf]
      simpa [div_eq_mul_inv, commutatorElement_def] using
        Subgroup.commutator_mem_commutator (show e ∈ E from he) g.property) g
    rw [MonoidHom.mem_ker.1 hg, map_one, eq_comm, QuotientGroup.mk'_apply,
      QuotientGroup.eq_one_iff] at h
    exact h
  · refine ⟨MulAut.conjNormal e ⟨g, hg⟩ * ⟨g, hg⟩⁻¹, ?_, by simp [commutatorElement_def]⟩
    rw [SetLike.mem_coe, MonoidHom.mem_ker, map_mul, mkSL_conjNormal, map_inv, mul_inv_cancel]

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
      (SpecialLinearGroup.map (n := Fin n) (Ideal.Quotient.mk I)).ker⁆ := by
  refine le_antisymm (Subgroup.commutator_le.2 fun x _ g hg ↦ ?_)
    (Subgroup.commutator_mono le_top le_rfl)
  rw [← map_ker_mkSL I hn]
  refine ⟨MulAut.conjNormal x ⟨g, hg⟩ * ⟨g, hg⟩⁻¹, ?_, by simp [commutatorElement_def]⟩
  rw [SetLike.mem_coe, MonoidHom.mem_ker, map_mul, mkSL_conjNormal, map_inv, mul_inv_cancel]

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
  (QuotientGroup.quotientMulEquivOfEq (by
    rw [commutator_top_ker_map_quotientMk I hn, ← map_ker_mkSL I hn, Subgroup.subgroupOf,
      Subgroup.comap_map_eq_self_of_injective (Subgroup.subtype_injective _)])).trans
    (QuotientGroup.quotientKerEquivOfSurjective (mkSL n I)
      (mkSL_surjective (hasStableRangeLE_two_of_dimensionLEOne A) (Nat.le_of_succ_le hn)))

/-- The isomorphism `SLₙ(A, I) ⧸ ⁅SLₙ(A), SLₙ(A, I)⁆ ≃* SK₁(A, I)` sends the coset of `g` to the
class of `g`. -/
@[simp]
theorem commutatorQuotientEquiv_mk
    (g : (SpecialLinearGroup.map (n := Fin n) (Ideal.Quotient.mk I)).ker) :
    commutatorQuotientEquiv I hn (QuotientGroup.mk g) = mkSL n I g :=
  (rfl)

end FiniteRank

end TauCeti.specialIdealAlgebraicK1
