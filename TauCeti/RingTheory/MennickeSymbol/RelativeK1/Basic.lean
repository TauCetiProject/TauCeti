/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.LinearAlgebra.Matrix.GeneralLinearGroup.Stable.Ideal.ClassMap
public import TauCeti.RingTheory.MennickeSymbol.Kubota
public import TauCeti.RingTheory.TwoSidedIdeal.Operations
import TauCeti.RingTheory.MennickeSymbol.SpecialLinear
import TauCeti.RingTheory.StableRange.Commutative

/-!
# Mennicke symbols in the relative group `SK₁(A, I)`

Let `I` be an ideal of a commutative ring `A`. A Mennicke pair `(a, b) ∈ W(A, I)` is the first row
of a matrix `g ∈ SL₂(A, I)`, and the class of `g` in `SK₁(A, I)` depends only on `(a, b)`. This
gives the **first-row symbol**

  `W(A, I) → SK₁(A, I)`, `(a, b) ↦ [b/a]`,

which is a Mennicke symbol by the theorem of Bass, Milnor and Serre
(`Ideal.isMennickeSymbol_mennickeSymbolOfSL`), applied to the class map of `SL₃(A, I)`. It therefore
extends to a homomorphism `C_I →* SK₁(A, I)` from the universal Mennicke group, natural in the pair
`(A, I)`.

If `A` has Bass stable range at most two, surjective stability makes `SL₂(A, I) →* SK₁(A, I)`
surjective, so **every element of `SK₁(A, I)` is a single symbol `[b/a]`** and `C_I →* SK₁(A, I)`
is surjective. This applies to Dedekind domains, and to any commutative ring in which every nonzero
prime ideal is maximal.

## Main definitions

* `TauCeti.specialIdealAlgebraicK1.mennickeSymbol`: the first-row symbol `W(A, I) → SK₁(A, I)`.
* `TauCeti.specialIdealAlgebraicK1.ofMennickeGroup`: the induced homomorphism `C_I →* SK₁(A, I)`.

## Main results

* `TauCeti.specialIdealAlgebraicK1.mennickeSymbol_ofSL`: the class of `g ∈ SL₂(A, I)` is the symbol
  of its first row.
* `TauCeti.specialIdealAlgebraicK1.isMennickeSymbol_mennickeSymbol`: the first-row symbol is a
  Mennicke symbol.
* `TauCeti.specialIdealAlgebraicK1.mkSL_two_eq_inv_of_transpose`: transposition inverts the class
  of a matrix of `SL₂(A, I)`.
* `TauCeti.specialIdealAlgebraicK1.map_mennickeSymbol`: the first-row symbol is natural in the pair
  `(A, I)`.
* `TauCeti.idealAlgebraicK1.mkGL_two_eq_ofUnits_mul_mennickeSymbol`: the class in `K₁(A, I)` of
  `g ∈ GL₂(A, I)` is `[(det g)]` times the symbol of its first row.
* `TauCeti.specialIdealAlgebraicK1.mennickeSymbol_surjective`,
  `TauCeti.specialIdealAlgebraicK1.ofMennickeGroup_surjective`: in stable range two every element
  of `SK₁(A, I)` is a symbol, and `C_I →* SK₁(A, I)` is surjective.
* `TauCeti.specialIdealAlgebraicK1.mennickeSymbol_surjective_of_dimensionLEOne`: the case of a
  ring in which every nonzero prime ideal is maximal, such as a Dedekind domain.
* `TauCeti.specialAlgebraicK1_eq_bot_of_subsingleton_mennickeGroup_top`: in stable range two,
  `SK₁(A) = 1` if the universal Mennicke group of the unit ideal is trivial.

## References

* H. Bass, J. Milnor and J.-P. Serre, *Solution of the congruence subgroup problem for `SLₙ`
  (`n ≥ 3`) and `Sp₂ₙ` (`n ≥ 2`)*, Publ. Math. IHÉS 33 (1967), 59–137, §5, Theorem 5.4,
  pp. 101–103.
* C. A. Weibel, *The K-book: An Introduction to Algebraic K-Theory*, Graduate Studies in
  Mathematics 145 (2013), Chapter III, Exercises 1.10 and 2.5.
-/

public section

noncomputable section

open Ideal (MennickePair MennickeGroup IsMennickeSymbol)
open Matrix (GeneralLinearGroup SpecialLinearGroup)
open scoped MatrixGroups

namespace TauCeti

open StableGeneralLinearGroup

variable {A B : Type*} [CommRing A] [CommRing B]

namespace specialIdealAlgebraicK1

/-! ### The first-row symbol -/

variable (I : Ideal A)

/-- **The first-row symbol** `W(A, I) → SK₁(A, I)`: the value `[b/a]` at a Mennicke pair `(a, b)` is
the class of a matrix of `SL₂(A, I)` with first row `(a, b)`, here the Bézout completion
`Ideal.MennickePair.toSL`. Any other completion has the same class
(`TauCeti.specialIdealAlgebraicK1.mennickeSymbol_ofSL`). -/
def mennickeSymbol (p : MennickePair I) : specialIdealAlgebraicK1 I.toTwoSided :=
  mkSL 2 I p.toSL

variable {I}

/-- The symbol of a pair is the class of its Bézout completion. -/
theorem mennickeSymbol_def (p : MennickePair I) : mennickeSymbol I p = mkSL 2 I p.toSL :=
  (rfl)

/-- The first-row symbol into `SK₁(A, I)` is the first-row symbol of the class map of
`SL₃(A, I)`. -/
private theorem mennickeSymbol_eq_mennickeSymbolOfSL :
    mennickeSymbol I =
      I.mennickeSymbolOfSL (Fin.castLEEmb (show 2 ≤ 3 by decide)) (mkSL 3 I) :=
  funext fun p ↦ by
    rw [mennickeSymbol_def, Ideal.mennickeSymbolOfSL_def, mkSL_extendSLKer_castLEEmb]

/-- **Independence of the completion**: the class in `SK₁(A, I)` of a matrix of `SL₂(A, I)` is the
symbol of its first row. -/
@[simp]
theorem mennickeSymbol_ofSL
    (g : (SpecialLinearGroup.map (n := Fin 2) (Ideal.Quotient.mk I)).ker) :
    mennickeSymbol I (.ofSL g) = mkSL 2 I g := by
  rw [mennickeSymbol_eq_mennickeSymbolOfSL,
    Ideal.mennickeSymbolOfSL_ofSL (by simp) fun x _ g ↦ mkSL_conjNormal x g,
    mkSL_extendSLKer_castLEEmb]

/-- **The first-row symbol into `SK₁(A, I)` is a Mennicke symbol.** -/
theorem isMennickeSymbol_mennickeSymbol : IsMennickeSymbol (mennickeSymbol I) := by
  rw [mennickeSymbol_eq_mennickeSymbolOfSL]
  exact Ideal.isMennickeSymbol_mennickeSymbolOfSL (by simp) fun x _ g ↦ mkSL_conjNormal x g

/-- **Naturality of the first-row symbol** in the pair `(A, I)`. -/
@[simp]
theorem map_mennickeSymbol {J : Ideal B} (f : A →+* B) (h : I.toTwoSided ≤ J.toTwoSided.comap f)
    (p : MennickePair I) :
    map f h (mennickeSymbol I p) =
      mennickeSymbol J (p.map f (Ideal.toTwoSided_le_comap_toTwoSided_iff.1 h)) := by
  have hmem : SpecialLinearGroup.map f (p.toSL : SpecialLinearGroup (Fin 2) A) ∈
      (SpecialLinearGroup.map (n := Fin 2) (Ideal.Quotient.mk J)).ker :=
    SpecialLinearGroup.mem_ker_map_quotientMk_iff.2 fun i j ↦ by
      simpa [Matrix.one_apply, apply_ite f] using
        Ideal.toTwoSided_le_comap_toTwoSided_iff.1 h
          (SpecialLinearGroup.mem_ker_map_quotientMk_iff.1 p.toSL.property i j)
  have hrow : MennickePair.ofSL ⟨_, hmem⟩ =
      p.map f (Ideal.toTwoSided_le_comap_toTwoSided_iff.1 h) := by
    refine Eq.trans ?_ (congrArg (MennickePair.map f _) p.ofSL_toSL)
    ext <;> simp [-MennickePair.ofSL_toSL]
  rw [← hrow, mennickeSymbol_ofSL, mennickeSymbol_def]
  exact map_mkSL_of_coe_eq_map f h rfl

/-- **Transposition inverts the class** of a matrix of `SL₂(A, I)` in `SK₁(A, I)`. -/
theorem mkSL_two_eq_inv_of_transpose
    {g h : (SpecialLinearGroup.map (n := Fin 2) (Ideal.Quotient.mk I)).ker}
    (hgh : ((h : SpecialLinearGroup (Fin 2) A) : Matrix (Fin 2) (Fin 2) A) =
      ((g : SpecialLinearGroup (Fin 2) A) : Matrix (Fin 2) (Fin 2) A).transpose) :
    mkSL 2 I h = (mkSL 2 I g)⁻¹ := by
  rw [← mennickeSymbol_ofSL, ← mennickeSymbol_ofSL, ← MennickePair.ofGL_kerMapToGL,
    ← MennickePair.ofGL_kerMapToGL]
  exact isMennickeSymbol_mennickeSymbol.map_ofGL_eq_inv_of_transpose (by simpa using hgh)

/-- Over a Dedekind domain, Kubota's homomorphism of the first-row symbol into `SK₁(A, I)` is the
class map of `SL₂(A, I)`. -/
@[simp]
theorem kubotaSL_mennickeSymbol [IsDedekindDomain A] :
    (isMennickeSymbol_mennickeSymbol (I := I)).kubotaSL = mkSL 2 I :=
  MonoidHom.ext fun g ↦ by rw [IsMennickeSymbol.kubotaSL_apply, mennickeSymbol_ofSL]

/-! ### The homomorphism from the universal Mennicke group -/

variable (I) in
/-- **The homomorphism `C_I →* SK₁(A, I)`** from the universal Mennicke group, sending the generator
`[b/a]` to the class of a matrix of `SL₂(A, I)` with first row `(a, b)`. -/
def ofMennickeGroup : MennickeGroup I →* specialIdealAlgebraicK1 I.toTwoSided :=
  MennickeGroup.lift ⟨mennickeSymbol I, isMennickeSymbol_mennickeSymbol⟩

/-- The homomorphism `C_I →* SK₁(A, I)` sends the generator `[b/a]` to the symbol `[b/a]`. -/
@[simp]
theorem ofMennickeGroup_of (p : MennickePair I) :
    ofMennickeGroup I (.of p) = mennickeSymbol I p :=
  MennickeGroup.lift_of _ p

/-- The homomorphism `C_I →* SK₁(A, I)` is natural in the pair `(A, I)`. -/
theorem map_comp_ofMennickeGroup {J : Ideal B} (f : A →+* B)
    (h : I.toTwoSided ≤ J.toTwoSided.comap f) :
    (map f h).comp (ofMennickeGroup I) = (ofMennickeGroup J).comp
      (MennickeGroup.map f (Ideal.toTwoSided_le_comap_toTwoSided_iff.1 h)) :=
  MennickeGroup.hom_ext fun p ↦ by simp

/-- The homomorphism `C_I →* SK₁(A, I)` is natural in the pair `(A, I)`, on elements. -/
@[simp]
theorem map_ofMennickeGroup {J : Ideal B} (f : A →+* B) (h : I.toTwoSided ≤ J.toTwoSided.comap f)
    (x : MennickeGroup I) :
    map f h (ofMennickeGroup I x) = ofMennickeGroup J
      (MennickeGroup.map f (Ideal.toTwoSided_le_comap_toTwoSided_iff.1 h) x) :=
  DFunLike.congr_fun (map_comp_ofMennickeGroup f h) x

/-- The homomorphisms `C_J →* SK₁(A, J)` and `C_I →* SK₁(A, I)` are compatible with the transition
maps of an inclusion `J ≤ I`. -/
theorem map_id_comp_ofMennickeGroup {J : Ideal A} (hJI : J ≤ I) :
    (map (RingHom.id A) (Ideal.toTwoSided_le_comap_toTwoSided_iff.2
      (hJI.trans (Ideal.comap_id I).ge))).comp (ofMennickeGroup J) =
      (ofMennickeGroup I).comp (MennickeGroup.ofLE hJI) :=
  MennickeGroup.hom_ext fun p ↦ by
    simp only [MonoidHom.comp_apply, ofMennickeGroup_of, map_mennickeSymbol, MennickeGroup.ofLE_of]
    exact congrArg _ (by ext <;> simp)

/-! ### Generation by symbols in stable range two -/

/-- **`SK₁(A, I)` consists of symbols.** Over a commutative ring of Bass stable range at most two,
every element of `SK₁(A, I)` is the symbol `[b/a]` of a Mennicke pair `(a, b)`. -/
theorem mennickeSymbol_surjective (hA : HasStableRangeLE A 2) :
    Function.Surjective (mennickeSymbol I) := fun x ↦
  have ⟨g, hg⟩ := mkSL_surjective hA le_rfl x
  ⟨.ofSL g, by rw [mennickeSymbol_ofSL, hg]⟩

/-- Over a commutative ring of Bass stable range at most two, the homomorphism
`C_I →* SK₁(A, I)` from the universal Mennicke group is surjective. -/
theorem ofMennickeGroup_surjective (hA : HasStableRangeLE A 2) :
    Function.Surjective (ofMennickeGroup I) := fun x ↦
  have ⟨p, hp⟩ := mennickeSymbol_surjective hA x
  ⟨.of p, by rw [ofMennickeGroup_of, hp]⟩

/-- **Generation of `SK₁(A, I)` by symbols over a Dedekind domain.** If every nonzero prime ideal of
`A` is maximal, every element of `SK₁(A, I)` is the symbol `[b/a]` of a Mennicke pair `(a, b)`. -/
theorem mennickeSymbol_surjective_of_dimensionLEOne [Ring.DimensionLEOne A] :
    Function.Surjective (mennickeSymbol I) :=
  mennickeSymbol_surjective (hasStableRangeLE_two_of_dimensionLEOne A)

/-- **`SK₁(A)` vanishes when the universal Mennicke group of the unit ideal is trivial**, for a
commutative ring `A` of Bass stable range at most two: the homomorphism `K₁(A, A) →* K₁(A)` is
surjective, and `C_A` surjects onto `SK₁(A, A)`. -/
theorem _root_.TauCeti.specialAlgebraicK1_eq_bot_of_subsingleton_mennickeGroup_top
    (hA : HasStableRangeLE A 2) [Subsingleton (MennickeGroup (⊤ : Ideal A))] :
    specialAlgebraicK1 A = ⊥ := by
  refine (Subgroup.eq_bot_iff_forall _).2 fun x hx ↦ ?_
  obtain ⟨n, g, rfl⟩ := AlgebraicK1.exists_mk x
  have : Subsingleton (A ⧸ (⊤ : Ideal A)) := Ideal.Quotient.subsingleton_iff.mpr rfl
  let g' : (GeneralLinearGroup.map (n := Fin n) (Ideal.Quotient.mk (⊤ : Ideal A))).ker :=
    ⟨g, MonoidHom.mem_ker.mpr (Units.ext (Matrix.ext fun _ _ ↦ Subsingleton.elim _ _))⟩
  have hg : idealAlgebraicK1.toAlgebraicK1 _ (idealAlgebraicK1.mkGL n ⊤ g') =
      AlgebraicK1.mk A n g := idealAlgebraicK1.toAlgebraicK1_mkGL g'
  have hmem : idealAlgebraicK1.mkGL n ⊤ g' ∈
      specialIdealAlgebraicK1 (⊤ : Ideal A).toTwoSided := by
    rw [← comap_toAlgebraicK1_specialAlgebraicK1, Subgroup.mem_comap, hg]
    exact hx
  have := (ofMennickeGroup_surjective (I := ⊤) hA).subsingleton
  rw [← hg, show idealAlgebraicK1.mkGL n ⊤ g' = 1 from
    congrArg Subtype.val (Subsingleton.elim ⟨_, hmem⟩ 1), map_one]

end specialIdealAlgebraicK1

/-! ### Classes of two by two matrices -/

namespace idealAlgebraicK1

variable {I : Ideal A}

/-- The class in `K₁(A, I)` of a matrix of `GL₂(A, I)` with first row `(1, 0)` is the class of a
unit. -/
private theorem mkGL_mem_range_ofUnits_of_mem_stabilizerGL
    {k : (GeneralLinearGroup.map (n := Fin 2) (Ideal.Quotient.mk I)).ker}
    (hk : k ∈ MennickePair.stabilizerGL I) :
    ∃ u, ofUnits I.toTwoSided u = mkGL 2 I k := by
  obtain ⟨t, ht, u, hu, hku⟩ := MennickePair.mem_stabilizerGL_iff.1 hk
  have hu' : u ∈ I.toTwoSided.asIdeal.principalUnitGroup := by simpa using hu
  -- `k = (1 ⊞ u) e₁₀(u⁻¹ t)`.
  have hk' : (k : GL (Fin 2) A) = blockSumGL A (1, GeneralLinearGroup.scalar (Fin 1) u) *
      transvectionUnit (one_ne_zero : (1 : Fin 2) ≠ 0) (↑u⁻¹ * t) := by
    -- the two indices split along `Fin 1 ⊕ Fin 1 ≃ Fin 2`, by computation
    have h₀ : (finSumFinEquiv (m := 1) (n := 1)).symm 0 = .inl 0 := rfl
    have h₁ : (finSumFinEquiv (m := 1) (n := 1)).symm 1 = .inr 0 := rfl
    refine Units.ext ?_
    rw [hku, Units.val_mul, coe_blockSumGL]
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp [Matrix.mul_apply, Fin.sum_univ_two, h₀, h₁, Matrix.transvection, Matrix.single_apply]
  refine ⟨⟨u, hu'⟩, ?_⟩
  have h₁ : of A 1 1 ∈ congruenceSubgroup I.toTwoSided := by simp
  have hone : mk I.toTwoSided ⟨_, h₁⟩ = 1 := mk_eq_one_iff.2 (by simp)
  rw [ofUnits_apply, ← one_mul (mk _ _), ← hone, ← mk_blockSumGL h₁, mkGL_apply, mk_eq_mk_iff]
  dsimp only
  rw [hk', map_mul, inv_mul_cancel_left]
  exact of_transvectionUnit_mem_relativeElementarySubgroup _
    (I.toTwoSided.mul_mem_left _ _ (Ideal.mem_toTwoSided.2 ht))

/-- The class in `K₁(A, I)` of a matrix `g ∈ GL₂(A, I)` is the class of the unit `det g` times the
symbol of the first row of `g`. -/
theorem mkGL_two_eq_ofUnits_mul_mennickeSymbol
    (g : (GeneralLinearGroup.map (n := Fin 2) (Ideal.Quotient.mk I)).ker) :
    mkGL 2 I g = ofUnits I.toTwoSided (det I.toTwoSided (mkGL 2 I g)) *
      (specialIdealAlgebraicK1.mennickeSymbol I (.ofGL g) : idealAlgebraicK1 I.toTwoSided) := by
  obtain ⟨h, hh⟩ := MennickePair.ofSL_surjective (.ofGL g)
  obtain ⟨u, hu⟩ := mkGL_mem_range_ofUnits_of_mem_stabilizerGL <|
    MennickePair.ofGL_eq_ofGL_iff.1 ((MennickePair.ofGL_kerMapToGL h).trans hh)
  have hg : mkGL 2 I g = ofUnits I.toTwoSided u *
      (specialIdealAlgebraicK1.mkSL 2 I h : idealAlgebraicK1 I.toTwoSided) := by
    rw [hu, specialIdealAlgebraicK1.coe_mkSL, ← map_mul, inv_mul_cancel_right]
  have hdet : det I.toTwoSided (mkGL 2 I g) = u := by
    rw [hg, map_mul, det_ofUnits,
      mem_specialIdealAlgebraicK1_iff.1 (specialIdealAlgebraicK1.mkSL 2 I h).property, mul_one]
  rw [hdet, ← hh, specialIdealAlgebraicK1.mennickeSymbol_ofSL, hg]

end idealAlgebraicK1

end TauCeti
