/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Module.SpanRank
public import Mathlib.RingTheory.KrullDimension.Basic
public import TauCeti.RingTheory.ReesAlgebra.FiberCone

import Mathlib.RingTheory.Jacobson.Artinian
import Mathlib.RingTheory.KrullDimension.Polynomial
import TauCeti.Algebra.Module.SpanRank
import TauCeti.RingTheory.KrullDimension.FiniteType
import TauCeti.RingTheory.KrullDimension.Integral
import TauCeti.RingTheory.LocalRing.Module
import TauCeti.RingTheory.NoetherNormalization

/-!
# Analytic spread and minimal reductions

The *analytic spread* `ℓ(I)` of an ideal `I` of a local ring `(R, 𝔪, k)` is the Krull dimension of
its fibre cone `⨁ Iⁿ / 𝔪 Iⁿ`. For a finitely generated ideal `I` it governs the number of
generators `μ(J)` of the reductions `J` of `I`:

* every finitely generated reduction `J` of `I` has `ℓ(I) ≤ μ(J)`, and a reduction attaining this
  bound contains no smaller reduction;
* every reduction of `I` contains a minimal one, whatever the residue field is;
* if `k` is infinite, every reduction of `I` contains one with exactly `ℓ(I)` generators, so the
  minimal reductions of `I` are precisely the reductions with `ℓ(I)` generators. This is the
  theorem of Northcott and Rees.

The last statement fails over every finite residue field (Huneke–Swanson, Example 8.3.2, for the
field with two elements); see `TauCeti.RationalLines.minimal_isReductionOf_maximalIdeal`.

The first and the last statement rest on one criterion: elements `xᵢ` of `I` generate a reduction
of `I` exactly when the fibre cone is finite over the polynomial ring `k[Xᵢ]` acting through the
degree-one classes of the `xᵢ` (`Ideal.isReductionOf_span_range_iff_finite_aeval`).
The lower bound compares the dimension of the fibre cone with that of `k[Xᵢ]`. For the existence
statement, linear Noether normalization over the infinite field `k` replaces the classes of
generators of `J` by `ℓ(I)` linear combinations of them, and these lift to elements of `J`.
A minimal reduction inside `J` is one with the fewest generators among the finitely generated
reductions contained in `J`, since a finitely generated reduction that contains a smaller reduction
also contains one with fewer generators.

Minimality of a reduction is expressed by `Minimal`, for the order on ideals.

## Main definitions

* `Ideal.analyticSpread I`: the Krull dimension of the fibre cone of `I`, in `WithBot ℕ∞`.

## Main results

* `Ideal.IsReductionOf.analyticSpread_le_spanFinrank`: `ℓ(I) ≤ μ(J)`.
* `Ideal.IsReductionOf.analyticSpread_lt_natCard`: a homogeneous relation between generators of a
  reduction makes `ℓ(I)` smaller than their number.
* `Ideal.analyticSpread_eq_zero_iff`: `ℓ(I) = 0` if and only if `I` is nilpotent.
* `Ideal.IsReductionOf.minimal_of_spanFinrank_le_analyticSpread`: a reduction with at most `ℓ(I)`
  generators is minimal.
* `Ideal.IsReductionOf.exists_le_minimal`: every reduction of a finitely generated ideal contains a
  finitely generated minimal one, over any residue field.
* `Ideal.IsReductionOf.exists_le_spanFinrank_eq_analyticSpread`: over an infinite residue field,
  every reduction contains one with `ℓ(I)` generators.
* `Ideal.minimal_isReductionOf_iff`: over an infinite residue field, the minimal reductions are the
  finitely generated reductions with `ℓ(I)` generators.

## References

* I. Swanson and C. Huneke, *Integral Closure of Ideals, Rings, and Modules*, London Math. Soc.
  Lecture Note Ser. 336, Cambridge Univ. Press, 2006: Definition 5.1.5, Corollary 8.2.5
  and Proposition 8.3.7.
* D. G. Northcott and D. Rees, *Reductions of ideals in local rings*, Proc. Cambridge Philos. Soc.
  50 (1954), 145–158.

## Related formalizations

PaperLib, in [google-deepmind/formal-papers](https://github.com/google-deepmind/formal-papers)
(Apache-2.0) at commit `91adefe6461210c45db016e24d90cbff62062886`, defines `Ideal.analyticSpread` in
the same way in `PaperLib/RingTheory/ReesAlgebra/AssociatedGraded.lean`, and proves in
`PaperLib/RingTheory/Filtration/MinimalReduction.lean` that every reduction over a Noetherian local
ring contains a minimal one (`Ideal.exists_isMinimalReduction_le_of_isReductionOn`), over any
residue field. No code is taken from it; the proofs here follow Huneke–Swanson.
-/

public section

open IsLocalRing
open scoped Polynomial

namespace Ideal

variable {R : Type*} [CommRing R] [IsLocalRing R] {I J : Ideal R}

/-- The analytic spread of an ideal of a local ring: the Krull dimension of its fibre cone. -/
noncomputable def analyticSpread (I : Ideal R) : WithBot ℕ∞ :=
  ringKrullDim I.FiberCone

/-- Unfolding `Ideal.analyticSpread`. -/
theorem analyticSpread_def (I : Ideal R) : I.analyticSpread = ringKrullDim I.FiberCone :=
  (rfl)

/-- The analytic spread is nonnegative, since the fibre cone is never the zero ring. -/
@[simp]
theorem analyticSpread_nonneg (I : Ideal R) : 0 ≤ I.analyticSpread :=
  ringKrullDim_nonneg_of_nontrivial

/-- If `n` elements generate a reduction of a finitely generated ideal `I` of a local ring, then
`I` has analytic spread at most `n`. -/
theorem IsReductionOf.analyticSpread_le_natCard (hI : I.FG) {ι : Type*} [Finite ι] {x : ι → R}
    (h : (span (Set.range x)).IsReductionOf I) : I.analyticSpread ≤ Nat.card ι := by
  have hx i : x i ∈ I := h.le (subset_span ⟨i, rfl⟩)
  have hfin := (isReductionOf_span_range_iff_finite_aeval hI fun i ↦ ⟨x i, hx i⟩).mp h
  let _ : Algebra (MvPolynomial ι (IsLocalRing.ResidueField R)) I.FiberCone :=
    (MvPolynomial.aeval fun i ↦ I.fiberConeDegreeOne ⟨x i, hx i⟩).toRingHom.toAlgebra
  have : Algebra.IsIntegral (MvPolynomial ι (IsLocalRing.ResidueField R)) I.FiberCone :=
    ⟨RingHom.Finite.to_isIntegral hfin⟩
  refine (TauCeti.ringKrullDim_le_of_isIntegral
    (R := MvPolynomial ι (IsLocalRing.ResidueField R)) (S := I.FiberCone)).trans_eq ?_
  rw [MvPolynomial.ringKrullDim_of_isNoetherianRing_of_finite, ringKrullDim_eq_zero_of_field,
    zero_add]

/-- If elements `x i` generating a reduction of `I` satisfy a homogeneous relation modulo `𝔪 I ^ ν`,
that is `F(x) ∈ 𝔪 I ^ ν` for a form `F` of degree `ν` with a unit among its coefficients, then `I`
has analytic spread smaller than the number of the `x i`. -/
theorem IsReductionOf.analyticSpread_lt_natCard (hI : I.FG) {ι : Type*} [Finite ι]
    {x : ι → R} (h : (span (Set.range x)).IsReductionOf I) {F : MvPolynomial ι R} {ν : ℕ}
    (hF : F.IsHomogeneous ν) (hF₀ : F.map (residue R) ≠ 0)
    (hFx : F.eval x ∈ maximalIdeal R * I ^ ν) : I.analyticSpread < Nat.card ι := by
  have hx i : x i ∈ I := h.le (subset_span ⟨i, rfl⟩)
  have hfin := (isReductionOf_span_range_iff_finite_aeval hI fun i ↦ ⟨x i, hx i⟩).mp h
  have := TauCeti.finiteRingKrullDim_of_finiteType (IsLocalRing.ResidueField R)
    (MvPolynomial ι (IsLocalRing.ResidueField R))
  -- Otherwise the finite map from the polynomial ring to the fibre cone would be injective.
  by_contra! hle
  refine hF₀ (RingHom.injective_of_isIntegral_of_ringKrullDim_le _
    (RingHom.Finite.to_isIntegral hfin) ?_ ?_)
  · rwa [MvPolynomial.ringKrullDim_of_isNoetherianRing_of_finite, ringKrullDim_eq_zero_of_field,
      zero_add, ← analyticSpread_def]
  · exact ((aeval_fiberConeDegreeOne_map_residue_eq_zero_iff (fun i ↦ ⟨x i, hx i⟩) hF).mpr
      hFx).trans (map_zero _).symm

/-- A finitely generated reduction of a finitely generated ideal `I` of a local ring needs at least
as many generators as the analytic spread of `I` (Huneke–Swanson, Corollary 8.2.5). -/
theorem IsReductionOf.analyticSpread_le_spanFinrank (h : J.IsReductionOf I) (hI : I.FG)
    (hJ : J.FG) : I.analyticSpread ≤ (J.spanFinrank : WithBot ℕ∞) := by
  obtain ⟨s, hs, rfl⟩ := Submodule.FG.exists_span_finset_card_eq_spanFinrank hJ
  simpa [← hs] using
    IsReductionOf.analyticSpread_le_natCard hI (x := fun i : s ↦ (i : R)) (by simpa using h)

/-- Let `K` be a reduction of a finitely generated ideal `I` of a local ring, properly contained in
a finitely generated ideal `J ≤ I`. Then `K` contains a finitely generated reduction of `I` that
needs fewer generators than `J`. -/
theorem IsReductionOf.exists_fg_le_spanFinrank_lt {K : Ideal R} (hK : K.IsReductionOf I)
    (hI : I.FG) (hJ : J.FG) (hJI : J ≤ I) (hKJ : K < J) :
    ∃ Q ≤ K, Q.FG ∧ Q.IsReductionOf I ∧ Q.spanFinrank < J.spanFinrank := by
  -- Modulo `𝔪 J`, the ideal `K` is generated by fewer elements than `J`.
  obtain ⟨Q, hQK, hQ, hKQ, hlt⟩ :=
    Submodule.FG.exists_fg_le_sup_maximalIdeal_smul_and_spanFinrank_lt hJ hKJ
  exact ⟨Q, hQK, hQ, hK.of_le_sup_mul hI (ringJacobson_eq_maximalIdeal R).ge
    (hQK.trans hK.le) (hKQ.trans (sup_le_sup_left (mul_mono_right hJI) Q)), hlt⟩

/-- A finitely generated reduction of `I` with at most `ℓ(I)` generators, where `ℓ(I)` is the
analytic spread, contains no smaller reduction of `I`. The residue field may be finite. -/
theorem IsReductionOf.minimal_of_spanFinrank_le_analyticSpread (h : J.IsReductionOf I)
    (hI : I.FG) (hJ : J.FG) (hJI : (J.spanFinrank : WithBot ℕ∞) ≤ I.analyticSpread) :
    Minimal (·.IsReductionOf I) J := by
  refine ⟨h, fun K hK hKJ ↦ ?_⟩
  by_contra hJK
  -- A reduction with fewer generators than `J` contradicts the lower bound.
  obtain ⟨Q, -, hQ, hQI, hlt⟩ :=
    hK.exists_fg_le_spanFinrank_lt hI hJ h.le (hKJ.lt_of_not_ge hJK)
  have := hJI.trans (hQI.analyticSpread_le_spanFinrank hI hQ)
  exact hlt.not_ge (by exact_mod_cast this)

/-- Every reduction of a finitely generated ideal of a local ring contains a minimal one, and this
minimal reduction is finitely generated. The residue field may be finite. -/
theorem IsReductionOf.exists_le_minimal (h : J.IsReductionOf I) (hI : I.FG) :
    ∃ K ≤ J, K.FG ∧ Minimal (·.IsReductionOf I) K := by
  -- Take a finitely generated reduction inside `J` with the fewest generators.
  obtain ⟨K, ⟨hKJ, hK, hKI⟩, hmin⟩ := exists_minimalFor_of_wellFoundedLT
    (fun K : Ideal R ↦ K ≤ J ∧ K.FG ∧ K.IsReductionOf I) Submodule.spanFinrank
    (h.exists_fg_le hI)
  refine ⟨K, hKJ, hK, hKI, fun K' hK' hK'K ↦ ?_⟩
  by_contra hKK'
  obtain ⟨Q, hQK', hQ, hQI, hlt⟩ :=
    hK'.exists_fg_le_spanFinrank_lt hI hK hKI.le (hK'K.lt_of_not_ge hKK')
  exact hlt.not_ge (hmin ⟨hQK'.trans (hK'K.trans hKJ), hQ, hQI⟩ hlt.le)

section Infinite

variable [Infinite (IsLocalRing.ResidueField R)]

/-- **Northcott–Rees.** Over a local ring with infinite residue field, every reduction of a finitely
generated ideal `I` contains a reduction of `I` which is minimally generated by `ℓ(I)` elements,
where `ℓ(I)` is the analytic spread (Huneke–Swanson, Proposition 8.3.7). -/
theorem IsReductionOf.exists_le_spanFinrank_eq_analyticSpread (h : J.IsReductionOf I)
    (hI : I.FG) :
    ∃ K ≤ J, K.FG ∧ K.IsReductionOf I ∧ (K.spanFinrank : WithBot ℕ∞) = I.analyticSpread := by
  obtain ⟨J', hJ'J, ⟨s, rfl⟩, hs⟩ := h.exists_fg_le hI
  let g : s → I := fun i ↦ ⟨i, hs.le (subset_span i.property)⟩
  have hg : (span (Set.range fun i ↦ (g i : R))).IsReductionOf I := by simpa [g] using hs
  -- Normalize the subalgebra generated by the classes of the generators `g i`, and lift the
  -- coefficients of the normalizing linear combinations to `R`.
  obtain ⟨d, -, C, -, hfin, hdim⟩ := TauCeti.exists_linear_normalization_of_finite _
    ((isReductionOf_span_range_iff_finite_aeval hI g).mp hg)
  choose c hc using fun i j ↦ residue_surjective (C i j)
  let a : Fin d → I := fun i ↦ ∑ j, c i j • g j
  have ha i : I.fiberConeDegreeOne (a i) = ∑ j, C i j • I.fiberConeDegreeOne (g j) := by
    simp only [a, map_sum, map_smul, ← hc]
    exact Finset.sum_congr rfl fun j _ ↦
      (algebraMap_smul (R := R) (IsLocalRing.ResidueField R) (c i j)
        (I.fiberConeDegreeOne (g j))).symm
  have hK : (span (Set.range fun i ↦ (a i : R))).IsReductionOf I :=
    (isReductionOf_span_range_iff_finite_aeval hI a).mpr (by simpa only [ha] using hfin)
  have hfg : (span (Set.range fun i ↦ (a i : R))).FG :=
    Submodule.fg_span (Set.finite_range _)
  refine ⟨_, (span_le.mpr ?_).trans hJ'J, hfg, hK,
    le_antisymm ?_ (hK.analyticSpread_le_spanFinrank hI hfg)⟩
  · rintro _ ⟨i, rfl⟩
    exact Submodule.mem_submoduleOf.mp <|
      _root_.sum_mem fun j _ ↦ Submodule.smul_mem _ _ (subset_span j.property)
  · rw [analyticSpread_def, hdim]
    exact_mod_cast
      (Submodule.FG.spanFinrank_le_iff_exists_fin_generating_family hfg d).mpr ⟨_, rfl⟩

/-- **Northcott–Rees.** Over a local ring with infinite residue field, the minimal reductions of a
finitely generated ideal `I` are precisely the finitely generated reductions whose minimal number of
generators is the analytic spread of `I` (Huneke–Swanson, Proposition 8.3.7). -/
theorem minimal_isReductionOf_iff (hI : I.FG) :
    Minimal (·.IsReductionOf I) J ↔
      J.IsReductionOf I ∧ J.FG ∧ (J.spanFinrank : WithBot ℕ∞) = I.analyticSpread := by
  refine ⟨fun h ↦ ⟨h.prop, ?_⟩, fun ⟨h, hJ, hJI⟩ ↦
    h.minimal_of_spanFinrank_le_analyticSpread hI hJ hJI.le⟩
  obtain ⟨K, hKJ, hK, hKI, hdim⟩ := h.prop.exists_le_spanFinrank_eq_analyticSpread hI
  obtain rfl := h.eq_of_le hKI hKJ
  exact ⟨hK, hdim⟩

end Infinite

/-- The zero ideal has analytic spread zero: its fibre cone is the residue field. -/
@[simp]
theorem analyticSpread_bot : (⊥ : Ideal R).analyticSpread = 0 := by
  refine le_antisymm ?_ (analyticSpread_nonneg _)
  simpa using (isReductionOf_refl (⊥ : Ideal R)).analyticSpread_le_spanFinrank
    Submodule.fg_bot Submodule.fg_bot

/-- An algebra over a field `k` which is finite over a polynomial ring in finitely many variables
and has Krull dimension zero is finite over `k`. -/
private theorem finite_algebraMap_of_finite_of_ringKrullDim_eq_zero {k A ι : Type*} [Field k]
    [CommRing A] [Algebra k A] [Finite ι] {φ : MvPolynomial ι k →ₐ[k] A} (hφ : φ.Finite)
    (hA : ringKrullDim A = 0) : (algebraMap k A).Finite := by
  have : Algebra.FiniteType k A := by
    rw [← RingHom.finiteType_algebraMap, ← φ.comp_algebraMap]
    exact (RingHom.Finite.finiteType hφ).comp (RingHom.finiteType_algebraMap.mpr inferInstance)
  exact RingHom.finite_algebraMap.mpr ((Module.finite_iff_krullDimLE_zero k A).mpr
    (Ring.krullDimLE_iff.mpr hA.le))

/-- A finitely generated ideal of a local ring has analytic spread zero if and only if it is
nilpotent. -/
theorem analyticSpread_eq_zero_iff (hI : I.FG) : I.analyticSpread = 0 ↔ IsNilpotent I := by
  constructor
  · intro h
    obtain ⟨n, x, hx⟩ := Submodule.fg_iff_exists_fin_generating_family.mp hI
    have hxI i : x i ∈ I := by
      rw [← hx]
      exact Submodule.subset_span ⟨i, rfl⟩
    have hred : (span (Set.range x)).IsReductionOf I := by
      rw [← hx]
    have hfin := (isReductionOf_span_range_iff_finite_aeval hI fun i ↦ ⟨x i, hxI i⟩).mp hred
    have halg := finite_algebraMap_of_finite_of_ringKrullDim_eq_zero hfin
      ((analyticSpread_def I).symm.trans h)
    -- The fibre cone is finite over the residue field, so the empty family generates a reduction.
    have hbot := (isReductionOf_span_range_iff_finite_aeval hI (Empty.elim : Empty → I)).mpr <|
      RingHom.Finite.of_comp_finite (f := MvPolynomial.C) <| by
        rwa [← MvPolynomial.algebraMap_eq, AlgHom.toRingHom_eq_coe, AlgHom.comp_algebraMap]
    obtain ⟨-, m, hm⟩ := isReductionOf_def.mp hbot
    exact ⟨m + 1, by simpa [Set.range_eq_empty] using hm⟩
  · rintro ⟨n, hn⟩
    have hbot : (span (Set.range (Empty.elim : Empty → R))).IsReductionOf I :=
      isReductionOf_def.mpr ⟨by simp [Set.range_eq_empty], n, by simp [pow_succ, hn]⟩
    refine le_antisymm ?_ (analyticSpread_nonneg _)
    simpa using hbot.analyticSpread_le_natCard hI

/-- The unit ideal has analytic spread one: its fibre cone is the polynomial ring in one variable
over the residue field. -/
@[simp]
theorem analyticSpread_top : (⊤ : Ideal R).analyticSpread = 1 := by
  refine le_antisymm ?_ ?_
  · simpa using IsReductionOf.analyticSpread_le_natCard (I := ⊤) ⟨{1}, by simp⟩
      (x := fun _ : Unit ↦ (1 : R)) (by simp)
  · -- Reducing coefficients maps the fibre cone of `R` onto `k[t]`.
    let φ : reesAlgebra (⊤ : Ideal R) →+* (IsLocalRing.ResidueField R)[X] :=
      (Polynomial.mapRingHom (residue R)).comp (reesAlgebra (⊤ : Ideal R)).val.toRingHom
    have hφ : ∀ f ∈ (maximalIdeal R).map (algebraMap R (reesAlgebra (⊤ : Ideal R))), φ f = 0 := by
      intro f hf
      ext n
      simpa [φ, top_pow] using reesAlgebra.mem_map_algebraMap_iff.mp hf n
    have hsurj : Function.Surjective (Quotient.lift _ φ hφ) := by
      refine Quotient.lift_surjective_of_surjective _ hφ fun p ↦ ?_
      obtain ⟨q, rfl⟩ := Polynomial.map_surjective _ residue_surjective p
      exact ⟨⟨q, by simp [mem_reesAlgebra_iff, top_pow]⟩, by simp [φ]⟩
    simpa [ringKrullDim_eq_zero_of_field, analyticSpread_def] using
      ringKrullDim_le_of_surjective (R := (⊤ : Ideal R).FiberCone)
        (S := (IsLocalRing.ResidueField R)[X]) (Quotient.lift _ φ hφ) hsurj

end Ideal
