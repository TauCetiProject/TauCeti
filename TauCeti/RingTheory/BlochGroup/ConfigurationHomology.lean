/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.LinearAlgebra.TensorProduct.Tower
public import TauCeti.RepresentationTheory.Homological.GroupHomology.ConfigurationComplex.Basic
public import TauCeti.RingTheory.BlochGroup.CrossRatio
import Mathlib.LinearAlgebra.TensorProduct.Lift
import TauCeti.Algebra.Homology.ModuleCat.HomologyOfDEqZero
import TauCeti.LinearAlgebra.Projectivization.Basic
import TauCeti.LinearAlgebra.Projectivization.Cardinality
import TauCeti.LinearAlgebra.Projectivization.MultipleTransitivity

/-!
# The pre-Bloch group as the homology of configurations of points of the projective line

Let `F` be a field. The group `GL₂(F)` acts on the projective line `ℙ F (Fin 2 → F)`, hence on the
complex `C_*` of ordered configurations of its points (`TauCeti.configurationComplex`). This file
computes the homology of the complex `(C_*)_{GL₂(F)}` of coinvariants in degrees up to three
(Weibel, K-book, Lemma VI.5.6): with coefficients in `ℤ` it is `ℤ`, `0`, `0` and the pre-Bloch group
`P(F)`. The isomorphism in degree three sends the class of a quadruple of points to the symbol of
its cross-ratio, so the class of `(0, ∞, 1, x)` to `[x]`.

Degrees up to two only use that `GL₂(F)` acts `3`-transitively. In degree three the differential out
of the coinvariants vanishes, again by `3`-transitivity, so the homology is presented by the orbits
of quadruples, modulo the alternating sums of the faces of the quintuples. The cross-ratio
identifies these orbits with `F ∖ {0, 1}`, and the alternating sums with the five-term relations.

There is no hypothesis on the cardinality of `F`. Over a commutative ring `k` of coefficients, the
homology in degree three is `k ⊗[ℤ] P(F)`.

This is how homology classes of `GL₂(F)` give elements of the pre-Bloch group: the homology of a
group acting on an infinite set maps to the homology of the coinvariants of the complex of
configurations.

## Main definitions

* `TauCeti.configurationCrossRatio k F`: the linear map from the coinvariants of the quadruples to
  `k ⊗[ℤ] P(F)` sending the class of a quadruple to the symbol of its cross-ratio.
* `TauCeti.configurationComplex.coinvariantsHomologyThreeEquivTensorPreBloch k F`: the isomorphism
  from the homology of the coinvariants in degree three to `k ⊗[ℤ] P(F)`.
* `TauCeti.configurationComplex.coinvariantsHomologyThreeEquivPreBloch F`: its integral form, with
  values in `P(F)`.

## Main results

* `TauCeti.configurationComplex.coinvariants_projectivization_exactAt`: the coinvariants are exact
  in degrees one and two. In degree zero, the homology is computed by
  `TauCeti.configurationComplex.coinvariantsHomologyZeroEquiv`.
* `coinvariantsHomologyThreeEquivPreBloch_moduleCatKerHomologyClass` and
  `coinvariantsHomologyThreeEquivPreBloch_symm_preBlochSymbol`, in the namespace
  `TauCeti.configurationComplex`: the isomorphism on the class of a cycle, and its inverse on a
  symbol.

## References

* C. Weibel, *The K-book: an introduction to algebraic K-theory*, Graduate Studies in
  Mathematics **145**, AMS, 2013, Chapter VI, Lemma 5.6.
-/

public section

noncomputable section

open Function MulAction Projectivization TauCeti.configurationComplex
open scoped LinearAlgebra.Projectivization TensorProduct

namespace TauCeti

universe u v

variable (k : Type u) [CommRing k] (F : Type v) [Field F]

/-! ### Degrees one and two -/

/-- The coinvariants under `GL₂(F)` of the complex of ordered configurations of points of the
projective line are exact in degrees one and two. -/
theorem configurationComplex.coinvariants_projectivization_exactAt {n : ℕ} (hn : n ≠ 0)
    (hn3 : n < 3) : (coinvariants k (GL (Fin 2) F) (ℙ F (Fin 2 → F))).ExactAt n := by
  have h : 3 ≤ ENat.card (ℙ F (Fin 2 → F)) := three_le_enatCard (by simp)
  have : IsMultiplyPretransitive (GL (Fin 2) F) (ℙ F (Fin 2 → F)) (n + 1) :=
    isMultiplyPretransitive_of_le' (n := 3) hn3 h
  refine coinvariants_exactAt k _ _ hn fun hodd hcard ↦ ?_
  rw [hcard] at h
  have : 3 ≤ n + 1 := by exact_mod_cast h
  obtain ⟨m, rfl⟩ := hodd
  omega

/-! ### Degree three -/

/-- The linear map from the coinvariants of the ordered quadruples of points of the projective line
to `k ⊗[ℤ] P(F)`, sending the class of a quadruple to the pre-Bloch symbol of its cross-ratio. -/
def configurationCrossRatio :
    (coinvariants k (GL (Fin 2) F) (ℙ F (Fin 2 → F))).X 3 →ₗ[k] k ⊗[ℤ] preBloch F :=
  coinvariantsDesc (GL (Fin 2) F)
    (fun s ↦ 1 ⊗ₜ preBlochSymbol ((s 0).crossRatio (s 1) (s 2) (s 3)))
    fun g s ↦ by
      simp only [smul_apply]
      rw [crossRatio_smul g (s.injective.ne (by decide)) (s.injective.ne (by decide))]

variable {F}

/-- The map `configurationCrossRatio` sends the class of a quadruple to the symbol of its
cross-ratio. -/
@[simp]
theorem configurationCrossRatio_coinvariantsWord (s : Fin 4 ↪ ℙ F (Fin 2 → F)) :
    configurationCrossRatio k F (coinvariantsWord k (GL (Fin 2) F) s) =
      1 ⊗ₜ preBlochSymbol ((s 0).crossRatio (s 1) (s 2) (s 3)) := by
  rw [configurationCrossRatio, coinvariantsDesc_coinvariantsWord]

/-- A linear map on the coinvariants of the quadruples, given on their classes by a function `g` of
the cross-ratio, takes the boundary of a quintuple to the alternating sum of the values of `g` at
the cross-ratios of its five faces. -/
private theorem map_d_coinvariantsWord {M : Type*} [AddCommGroup M] [Module k M]
    (φ : (coinvariants k (GL (Fin 2) F) (ℙ F (Fin 2 → F))).X 3 →ₗ[k] M) {g : F → M}
    (hφ : ∀ t : Fin 4 ↪ ℙ F (Fin 2 → F),
      φ (coinvariantsWord k _ t) = g ((t 0).crossRatio (t 1) (t 2) (t 3)))
    (s : Fin 5 ↪ ℙ F (Fin 2 → F)) :
    φ (((coinvariants k (GL (Fin 2) F) (ℙ F (Fin 2 → F))).d 4 3).hom (coinvariantsWord k _ s)) =
      g ((s 1).crossRatio (s 2) (s 3) (s 4)) - g ((s 0).crossRatio (s 2) (s 3) (s 4)) +
          g ((s 0).crossRatio (s 1) (s 3) (s 4)) - g ((s 0).crossRatio (s 1) (s 2) (s 4)) +
        g ((s 0).crossRatio (s 1) (s 2) (s 3)) := by
  rw [coinvariants_d_coinvariantsWord, map_sum]
  refine (Fin.sum_univ_five _).trans ?_
  simp only [map_zsmul, hφ, configurationFace_apply]
  simp [Fin.succAbove, sub_eq_add_neg]

variable (F)

/-- The symbols of the cross-ratios vanish on boundaries, by the projective five-term relation. -/
theorem configurationCrossRatio_comp_d :
    configurationCrossRatio k F ∘ₗ
      ((coinvariants k (GL (Fin 2) F) (ℙ F (Fin 2 → F))).d 4 3).hom = 0 := by
  ext s
  have h := congrArg (TensorProduct.mk ℤ k (preBloch F) 1)
    (preBlochSymbol_crossRatio_fiveTerm s.injective)
  simp only [map_add, map_sub, map_zero, TensorProduct.mk_apply] at h
  rw [LinearMap.comp_apply, LinearMap.zero_apply, ← h]
  exact map_d_coinvariantsWord k _ (g := fun x ↦ 1 ⊗ₜ preBlochSymbol x)
    (configurationCrossRatio_coinvariantsWord k) s

open scoped Classical in
/-- The homology class of the quadruple `(0, ∞, 1, x)`, modulo boundaries, and `0` when `x` is `0`
or `1`. -/
private def symbolClass (x : F) : (coinvariants k (GL (Fin 2) F) (ℙ F (Fin 2 → F))).X 3 ⧸
    LinearMap.range ((coinvariants k (GL (Fin 2) F) (ℙ F (Fin 2 → F))).d 4 3).hom :=
  if h : x ∈ ({0, 1}ᶜ : Set F) then
    Submodule.Quotient.mk (coinvariantsWord k _ (zeroInftyOneEmbedding ⟨x, h⟩)) else 0

variable {F}

private theorem symbolClass_of_notMem_exceptionalUnits {x : F} (hx : x ∉ exceptionalUnits F) :
    symbolClass k F x = 0 := by
  rw [symbolClass, dite_eq_right (by rwa [exceptionalUnits_eq_compl] at hx)]

/-- A quadruple has the same class as `(0, ∞, 1, x)`, where `x` is its cross-ratio. -/
private theorem symbolClass_crossRatio (s : Fin 4 ↪ ℙ F (Fin 2 → F)) :
    symbolClass k F ((s 0).crossRatio (s 1) (s 2) (s 3)) =
      Submodule.Quotient.mk (coinvariantsWord k (GL (Fin 2) F) s) := by
  obtain ⟨g, hg⟩ := (crossRatio_eq_crossRatio_iff
    (zeroInftyOneEmbedding ⟨_, crossRatio_mem_compl s⟩) s).1 (by simp)
  rw [symbolClass, dite_eq_left (crossRatio_mem_compl s), ← coinvariantsWord_smul k g, hg]

private theorem symbolClass_fiveTerm {x y : F} (h : IsFiveTermAdmissible x y) :
    symbolClass k F x - symbolClass k F y + symbolClass k F (y * Ring.inverse x) -
        symbolClass k F ((1 - Ring.inverse x) * Ring.inverse (1 - Ring.inverse y)) +
      symbolClass k F ((1 - x) * Ring.inverse (1 - y)) = 0 := by
  obtain ⟨hx0, -, hy0, -, hxy⟩ := isFiveTermAdmissible_iff_ne.1 h
  have hlift := lift_preBlochRawSymbol (g := symbolClass k F) fun x hx ↦
    symbolClass_of_notMem_exceptionalUnits k fun h ↦ hx (mem_exceptionalUnits.1 h).1
  -- both sides are the image of the five-term element, which is the sum over the faces of
  -- `(0, ∞, 1, x, y)`
  have key := congrArg (FreeAddCommGroup.lift fun u : Fˣ ↦ symbolClass k F u)
    (preBlochFiveTerm_eq_crossRatio hx0 hy0 hxy)
  rw [preBlochFiveTerm_def] at key
  simp only [map_add, map_sub, hlift] at key
  have hd := map_d_coinvariantsWord k (Submodule.mkQ (LinearMap.range _))
    (fun t ↦ (symbolClass_crossRatio k t).symm) h.zeroInftyOneEmbedding
  rw [Submodule.mkQ_apply, (Submodule.Quotient.mk_eq_zero _).2 (LinearMap.mem_range_self _ _)] at hd
  rw [key, hd]
  simp

variable (F)

/-- The inverse of `configurationCrossRatio` modulo boundaries, sending the symbol `[x]` to the
class of `(0, ∞, 1, x)`. -/
private def preBlochToQuotient : k ⊗[ℤ] preBloch F →ₗ[k]
    (coinvariants k (GL (Fin 2) F) (ℙ F (Fin 2 → F))).X 3 ⧸
      LinearMap.range ((coinvariants k (GL (Fin 2) F) (ℙ F (Fin 2 → F))).d 4 3).hom :=
  (preBloch.lift (symbolClass k F) (fun _ ↦ symbolClass_of_notMem_exceptionalUnits k)
    fun _ _ ↦ symbolClass_fiveTerm k).toIntLinearMap.liftBaseChange k

variable {F} in
private theorem preBlochToQuotient_tmul_preBlochSymbol (r : k) (x : F) :
    preBlochToQuotient k F (r ⊗ₜ preBlochSymbol x) = r • symbolClass k F x := by
  rw [preBlochToQuotient, LinearMap.liftBaseChange_tmul, AddMonoidHom.coe_toIntLinearMap,
    preBloch.lift_preBlochSymbol]

/-- The homology in degree three, as a quotient of the coinvariants of the quadruples, is
`k ⊗[ℤ] P(F)`. -/
private def quotientEquivTensorPreBloch :
    ((coinvariants k (GL (Fin 2) F) (ℙ F (Fin 2 → F))).X 3 ⧸
      LinearMap.range ((coinvariants k (GL (Fin 2) F) (ℙ F (Fin 2 → F))).d 4 3).hom) ≃ₗ[k]
        k ⊗[ℤ] preBloch F :=
  LinearEquiv.ofLinearMap
    (Submodule.liftQ _ (configurationCrossRatio k F)
      (LinearMap.range_le_ker_iff.2 (configurationCrossRatio_comp_d k F)))
    (preBlochToQuotient k F)
    (by
      -- it suffices to compare the two maps at `1 ⊗ₜ [x]`, for `x` other than `0` and `1`
      refine TensorProduct.AlgebraTensorModule.curry_injective (LinearMap.ext_ring ?_)
      refine LinearMap.toAddMonoidHom_injective (preBloch.hom_ext fun x hx ↦ ?_)
      rw [exceptionalUnits_eq_compl] at hx
      simp [preBlochToQuotient_tmul_preBlochSymbol, symbolClass, hx])
    (Submodule.linearMap_qext _ (coinvariants_X_hom_ext fun s ↦ by
      simp [preBlochToQuotient_tmul_preBlochSymbol, symbolClass_crossRatio]))

namespace configurationComplex

/-- **The homology of the configurations of the projective line in degree three** (Weibel, K-book,
Lemma VI.5.6), with coefficients in a commutative ring `k`: the homology in degree three of the
coinvariants under `GL₂(F)` of the complex of ordered configurations is `k ⊗[ℤ] P(F)`, by the
isomorphism sending the class of a quadruple of points to the symbol of its cross-ratio. -/
def coinvariantsHomologyThreeEquivTensorPreBloch :
    (coinvariants k (GL (Fin 2) F) (ℙ F (Fin 2 → F))).homology 3 ≃ₗ[k] k ⊗[ℤ] preBloch F :=
  (coinvariants k (GL (Fin 2) F) (ℙ F (Fin 2 → F))).homologyLinearEquivQuotOfOutgoingDEqZero
      (i := 4) (k := 2) (by simp) (by simp) (coinvariants_d_eq_zero k _ _ (by decide) 2) ≪≫ₗ
    quotientEquivTensorPreBloch k F

/-- The isomorphism `configurationComplex.coinvariantsHomologyThreeEquivTensorPreBloch` sends the
homology class of a cycle `z` to `configurationCrossRatio k F z`. -/
@[simp]
theorem coinvariantsHomologyThreeEquivTensorPreBloch_moduleCatKerHomologyClass {m : ℕ}
    (hm : (ComplexShape.down ℕ).next 3 = m)
    (z : LinearMap.ker ((coinvariants k (GL (Fin 2) F) (ℙ F (Fin 2 → F))).d 3 m).hom) :
    coinvariantsHomologyThreeEquivTensorPreBloch k F
        ((coinvariants k (GL (Fin 2) F) (ℙ F (Fin 2 → F))).moduleCatKerHomologyClass hm z) =
      configurationCrossRatio k F z := by
  obtain rfl : 2 = m := by simpa using hm
  rw [coinvariantsHomologyThreeEquivTensorPreBloch, LinearEquiv.trans_apply,
    HomologicalComplex.homologyLinearEquivQuotOfOutgoingDEqZero_moduleCatKerHomologyClass,
    quotientEquivTensorPreBloch, LinearEquiv.coe_ofLinearMap, Submodule.liftQ_apply]

/-- The inverse of `configurationComplex.coinvariantsHomologyThreeEquivTensorPreBloch` sends
`r ⊗ₜ [x]` to `r` times the homology class of the quadruple `(0, ∞, 1, x)`. -/
@[simp]
theorem coinvariantsHomologyThreeEquivTensorPreBloch_symm_tmul_preBlochSymbol
    (r : k) (x : ({0, 1}ᶜ : Set F)) :
    (coinvariantsHomologyThreeEquivTensorPreBloch k F).symm (r ⊗ₜ preBlochSymbol (x : F)) =
      r • (coinvariants k (GL (Fin 2) F) (ℙ F (Fin 2 → F))).moduleCatKerHomologyClass
        (ChainComplex.next_nat_succ 2)
        ⟨coinvariantsWord k (GL (Fin 2) F) (zeroInftyOneEmbedding x),
          coinvariantsWord_mem_ker_d k (n := 3) (by decide) _ 2⟩ := by
  rw [LinearEquiv.symm_apply_eq, map_smul,
    coinvariantsHomologyThreeEquivTensorPreBloch_moduleCatKerHomologyClass]
  simp [TensorProduct.smul_tmul']

/-- **The pre-Bloch group is the third homology of the configurations of the projective line**
(Weibel, K-book, Lemma VI.5.6). For every field `F`, the integral homology in degree three of the
coinvariants under `GL₂(F)` of the complex of ordered configurations of points of the projective
line is `P(F)`, by the isomorphism sending the class of a quadruple of points to the symbol of its
cross-ratio. -/
def coinvariantsHomologyThreeEquivPreBloch :
    (coinvariants ℤ (GL (Fin 2) F) (ℙ F (Fin 2 → F))).homology 3 ≃ₗ[ℤ] preBloch F :=
  coinvariantsHomologyThreeEquivTensorPreBloch ℤ F ≪≫ₗ TensorProduct.lid ℤ (preBloch F)

/-- The isomorphism `configurationComplex.coinvariantsHomologyThreeEquivPreBloch` sends the homology
class of a cycle `z` to the image of `configurationCrossRatio ℤ F z` in `P(F)`. -/
@[simp]
theorem coinvariantsHomologyThreeEquivPreBloch_moduleCatKerHomologyClass {m : ℕ}
    (hm : (ComplexShape.down ℕ).next 3 = m)
    (z : LinearMap.ker ((coinvariants ℤ (GL (Fin 2) F) (ℙ F (Fin 2 → F))).d 3 m).hom) :
    coinvariantsHomologyThreeEquivPreBloch F
        ((coinvariants ℤ (GL (Fin 2) F) (ℙ F (Fin 2 → F))).moduleCatKerHomologyClass hm z) =
      TensorProduct.lid ℤ (preBloch F) (configurationCrossRatio ℤ F z) := by
  rw [coinvariantsHomologyThreeEquivPreBloch, LinearEquiv.trans_apply,
    coinvariantsHomologyThreeEquivTensorPreBloch_moduleCatKerHomologyClass]

/-- The inverse of `configurationComplex.coinvariantsHomologyThreeEquivPreBloch` sends the symbol
`[x]` to the homology class of the quadruple `(0, ∞, 1, x)`. -/
@[simp]
theorem coinvariantsHomologyThreeEquivPreBloch_symm_preBlochSymbol (x : ({0, 1}ᶜ : Set F)) :
    (coinvariantsHomologyThreeEquivPreBloch F).symm (preBlochSymbol (x : F)) =
      (coinvariants ℤ (GL (Fin 2) F) (ℙ F (Fin 2 → F))).moduleCatKerHomologyClass
        (ChainComplex.next_nat_succ 2)
        ⟨coinvariantsWord ℤ (GL (Fin 2) F) (zeroInftyOneEmbedding x),
          coinvariantsWord_mem_ker_d ℤ (n := 3) (by decide) _ 2⟩ := by
  rw [LinearEquiv.symm_apply_eq]
  simp

end configurationComplex

end TauCeti
