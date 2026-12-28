/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.AlgebraicGroup.DiagonalizableGroup.RealPart.Point
public import TauCeti.Algebra.AlgebraicGroup.DiagonalizableGroup.Weight.RealCoweight
public import TauCeti.Algebra.AlgebraicGroup.Representation.JordanDecomposition.Basic
public import TauCeti.RepresentationTheory.WeilDeligne.GroupValued.Weight.Filtration
public import TauCeti.RepresentationTheory.WeilDeligne.WeightArray
import TauCeti.Algebra.AlgebraicGroup.Cocharacter.Weight.Bounds
import TauCeti.Algebra.AlgebraicGroup.Representation.WeightCocharacter.Global
import TauCeti.Algebra.AlgebraicGroup.Representation.WeightCocharacter.RealPart

/-!
# Weight arrays in all representations, and the comparison of two places

Let `G` be a linearly reductive affine group over an algebraically closed field `E` of
characteristic zero, for example the `L`-group of a reductive group over an algebraic closure of
`ℚ_ℓ`. Consider

* a point `γ` of `G` that is pure on the graded pieces of a finite increasing filtration `F` of a
  faithful representation `V`: it has weight `i`, relative to a number `q'`, on
  `F i ⧸ F (i - 1)`;
* a Weil–Deligne parameter `(φ, N)` with values in `G`, for `q ≥ 2`, for which the same filtration
  `F` has pure graded pieces (`TauCeti.WeilDeligneParameter.HasPureGradedPieces`): it is stable and
  `F i ⧸ F (i - 1)` is pure of weight `i` in the sense of the monodromy filtration.

This is the situation of a lisse sheaf with a weight filtration on a curve over a finite field. Then
`γ` is a Frobenius element at a place where the sheaf is unramified, and `(φ, N)` is its parameter
at a missing place.

For an arbitrary finite-dimensional representation `M` of `G`, let `Fil i` be the sum of the parts
of `M` of weights at most `i` for `γ`. This is the filtration of `M` of the weight cocharacter of
`γ` (`TauCeti.HopfAlgebra.IsMixedPoint.weightCocharacter`), so `Fil` also has pure graded pieces for
`(φ, N)`, by `TauCeti.GroupWeilDeligneParameter.hasPureGradedPieces_weightFiltration`. Hence for a
geometric Frobenius lift `Φ` the weight array of `φ(Φ)` on `M`, which counts the weights `k` of
`φ(Φ)` on the graded piece of degree `i`, is symmetric: the entries at `(i, i + j)` and `(i, i - j)`
agree. Its row sums are the multiplicities of the weights of `γ` on `M`, and its column sums are
those of `φ(Φ)`. The comparison of the two gives the following for every `M`: **the weights of `γ`
and of `φ(Φ)` have the same multiplicities on `M`, or the greatest weight at which the
multiplicities differ is less frequent for `γ`**.

This excludes the opposite inequality, for every `M`
(`TauCeti.GroupWeilDeligneParameter.count_weightMultiset_le`). Ciubotaru and Harris use it to
exclude the *extraneous* points on a list of candidates for the real part of the Satake parameter at
a place: such a candidate is excluded by one representation `M` with the opposite inequality.
`TauCeti.GroupWeilDeligneParameter.realWeightMultiplicity_eq_or_exists_lt` is the comparison in
terms of real parts.

## Main results

* `TauCeti.GroupWeilDeligneParameter.finrank_eq_count_or_exists_finrank_lt_count`: the comparison
  for the filtration of any cocharacter, over any field of characteristic zero.
* `TauCeti.GroupWeilDeligneParameter.hasPureGradedPieces_biSup_weightPart`: the filtration of every
  representation by the weights of `γ` has pure graded pieces for `(φ, N)`.
* `TauCeti.GroupWeilDeligneParameter.weightArray_algebraicComp_r_add_eq_sub`: the weight array in
  every representation is symmetric.
* `TauCeti.GroupWeilDeligneParameter.mapDomain_fst_weightArray_algebraicComp_r_apply`,
  `TauCeti.GroupWeilDeligneParameter.mapDomain_snd_weightArray_algebraicComp_r_apply`,
  `TauCeti.GroupWeilDeligneParameter.degree_weightArray_algebraicComp_r`: its row sums are the
  multiplicities of the weights of `γ`, its column sums those of the weights of `φ(Φ)`, and its
  total is `dim M`.
* `TauCeti.GroupWeilDeligneParameter.count_weightMultiset_eq_or_exists_lt`: the comparison of the
  weights of `γ` and of `φ(Φ)` in every representation.
* `TauCeti.GroupWeilDeligneParameter.realWeightMultiplicity_eq_or_exists_lt`: the comparison of the
  real parts.

## References

* D. Ciubotaru, M. Harris, *On the generalized Ramanujan and Arthur conjectures over function
  fields*, arXiv:2311.15300, §2.4, §10.1 and §10.2, (10.4)–(10.6), Theorem 10.3 and Remark 10.7.
* P. Deligne, *La conjecture de Weil. II*, Publ. Math. IHÉS 52 (1980), §1.8.
-/

public section

open BialgHom Module TauCeti.Cocharacter TauCeti.DiagonalizableGroup TauCeti.HopfAlgebra WithConv

namespace TauCeti

universe u

namespace GroupWeilDeligneParameter

variable {E H V : Type u} {W : Type*} [Field E] [Algebra ℚ E] [Group W] [TopologicalSpace W]
  [SeparatelyContinuousMul W] [CommRing H] [_root_.HopfAlgebra E H] [AddCommGroup V] [Module E V]
  [Comodule E H V] [FiniteDimensional E V] {deg : W →* Multiplicative ℤ} {q : ℕ}
  {D : GroupWeilDeligneParameter E W H deg q}

/-! ### The filtration of a cocharacter -/

section Cocharacter

variable {l : H →ₐc[E] LaurentPolynomial E}

/-- **Comparison of weights along a cocharacter filtration.** Let `G` be linearly reductive, let
`q ≥ 2`, and let the filtration `i ↦ F⁻ⁱ V` of a cocharacter `l` on a faithful representation `V`
have pure graded pieces for a parameter `(φ, N)`. Let `Φ` be a geometric Frobenius lift and `M` a
finite-dimensional representation. Then either for every `i` the dimension of the weight space `M₋ᵢ`
of `l` is the multiplicity of the weight `i` of `φ(Φ)` on `M`, or the dimension is smaller than the
multiplicity at some `i₀`, and the two agree at every index above `i₀`. -/
theorem finrank_eq_count_or_exists_finrank_lt_count
    (hH : Coalgebra.IsLinearlyReductive.{u, u, u} E H) (hq : 1 < q)
    (hV : Comodule.IsFaithful (k := E) (H := H) (V := V))
    (h : (D.algebraicComp V).HasPureGradedPieces fun i ↦ l.weightFiltration V (-i))
    {Φ : W} (hΦ : deg Φ = Multiplicative.ofAdd (-1))
    (M : Type*) [AddCommGroup M] [Module E M] [Comodule E H M] [FiniteDimensional E M] :
    (∀ i, finrank E (l.cocharacterWeightSpace M (-i)) =
      (weightMultiset q ((D.algebraicComp M).r Φ)).count i) ∨
    ∃ i₀, finrank E (l.cocharacterWeightSpace M (-i₀)) <
        (weightMultiset q ((D.algebraicComp M).r Φ)).count i₀ ∧
      ∀ i, i₀ < i → finrank E (l.cocharacterWeightSpace M (-i)) =
        (weightMultiset q ((D.algebraicComp M).r Φ)).count i := by
  have hφ := φ_mem_parabolic_of_hasPureGradedPieces hV h
  have hN := N_mem_lieSubalgebra_of_hasPureGradedPieces hV h
  have hM := hasPureGradedPieces_weightFiltration hH hq hV h M
  have hmono : Monotone fun i ↦ l.weightFiltration M (-i) := fun _ _ hij ↦
    l.weightFiltration_antitone M (neg_le_neg hij)
  obtain ⟨a, ha⟩ := (l.eventually_weightFiltration_eq_bot M).exists
  obtain ⟨b, hb⟩ := (l.eventually_weightFiltration_eq_top M).exists
  simp only [← fun i ↦ (gradedPieceWeightFiltrationIso M hφ hN i).toLinearEquiv.finrank_eq]
  exact (WeilDeligneParameter.forall_gradedPiece_N_eq_zero_or_exists_finrank_lt hmono
    hM.isPure_gradedPiece hΦ).imp_left
      (WeilDeligneParameter.forall_gradedPiece_N_eq_zero_iff_forall_finrank_eq hmono
        (a := -a) (b := -b) (by simpa only [neg_neg] using ha)
        (by simpa only [neg_neg] using hb) hM.isPure_gradedPiece hΦ).1

end Cocharacter

/-! ### The filtration by the weights of a point -/

section Margins

variable {q' : ℝ} {γ : WithConv (H →ₐ[E] E)} (hγ : IsMixedPoint q' γ) {M : Type*} [AddCommGroup M]
  [Module E M] [Comodule E H M] [FiniteDimensional E M] {w : W}
  (hFil : Monotone fun i : ℤ ↦ ⨆ n ≤ i, weightPart q' n (Comodule.basePointsRepresentation M γ))
  (hr : ∀ i : ℤ, ⨆ n ≤ i, weightPart q' n (Comodule.basePointsRepresentation M γ) ≤
    (⨆ n ≤ i, weightPart q' n (Comodule.basePointsRepresentation M γ)).comap
      ((D.algebraicComp M).r w))
include hγ

/-- **The row sums of the weight array in a representation.** On a finite-dimensional representation
`M`, filtered by the weights of a mixed point `γ`, the sum of the row `i` of the weight array of
`φ(w)` is the multiplicity of the weight `i` of `γ`. In the results below `γ` is mixed as soon as
the faithful representation is nonzero
(`TauCeti.IsGradedPure.isMixedPoint_of_isFaithful_of_nontrivial`). -/
theorem mapDomain_fst_weightArray_algebraicComp_r_apply (i : ℤ) :
    (weightArray q hFil hr).mapDomain Prod.fst i =
      (weightMultiset q' (Comodule.basePointsRepresentation M γ)).count i := by
  rw [mapDomain_fst_weightArray_apply,
    (hγ.isMixed_basePointsRepresentation M).finrank_gradedPiece_biSup_weightPart]

/-- **The column sums of the weight array in a representation.** On a finite-dimensional
representation `M`, filtered by the weights of a mixed point `γ`, the sum of the column `k` of the
weight array of `φ(w)` is the multiplicity of the weight `k` of `φ(w)`. -/
theorem mapDomain_snd_weightArray_algebraicComp_r_apply (k : ℤ) :
    (weightArray q hFil hr).mapDomain Prod.snd k =
      (weightMultiset q (Comodule.basePointsRepresentation M (D.φ w))).count k := by
  obtain ⟨a, ha⟩ := (eventually_biSup_weightPart_eq_bot (q := q')
    (φ := Comodule.basePointsRepresentation M γ)).exists
  obtain ⟨b, hb⟩ :=
    (hγ.isMixed_basePointsRepresentation M).eventually_biSup_weightPart_eq_top.exists
  rw [mapDomain_snd_weightArray_apply hFil hr ha hb, algebraicComp_r]

/-- The entries of the weight array on a finite-dimensional representation `M`, filtered by the
weights of a mixed point, add up to the dimension of `M`. -/
theorem degree_weightArray_algebraicComp_r : (weightArray q hFil hr).degree = finrank E M := by
  obtain ⟨a, ha⟩ := (eventually_biSup_weightPart_eq_bot (q := q')
    (φ := Comodule.basePointsRepresentation M γ)).exists
  obtain ⟨b, hb⟩ :=
    (hγ.isMixed_basePointsRepresentation M).eventually_biSup_weightPart_eq_top.exists
  exact degree_weightArray hFil hr ha hb

end Margins

section Point

variable [IsAlgClosed E] {q' : ℝ} {F : ℤ → Submodule E V} {a₀ b₀ : ℤ} {γ : WithConv (H →ₐ[E] E)}
  (hH : Coalgebra.IsLinearlyReductive.{u, u, u} E H) (hq : 1 < q)
  (hV : Comodule.IsFaithful (k := E) (H := H) (V := V)) (hF : Monotone F) (ha₀ : F a₀ = ⊥)
  (hb₀ : F b₀ = ⊤) (hγ : IsGradedPure q' 0 F (Comodule.basePointsRepresentation V γ))
  (h : (D.algebraicComp V).HasPureGradedPieces F)

include hF ha₀ hb₀ hγ h in
/-- The filtration `F` is the filtration of the inverse of the weight cocharacter of `γ`, which
therefore has pure graded pieces. -/
private theorem hasPureGradedPieces_weightFiltration_weightCocharacter (hmix : IsMixedPoint q' γ) :
    (D.algebraicComp V).HasPureGradedPieces fun i ↦
      hmix.weightCocharacter.oppositeCocharacter.weightFiltration V (-i) := by
  simpa only [hmix.weightFiltration_oppositeCocharacter_weightCocharacter_of_isGradedPure
    hF ha₀ hb₀ hγ, neg_neg, sub_zero] using h

include hH hq hV hF ha₀ hb₀ hγ h

/-- **The weight filtration of every representation has pure graded pieces.** Suppose that a
filtration `F` of a faithful representation is the weight filtration of a point `γ` and has pure
graded pieces for a parameter. Then on every finite-dimensional representation, the filtration by
the weights of `γ` has pure graded pieces for the parameter. -/
theorem hasPureGradedPieces_biSup_weightPart (M : Type u) [AddCommGroup M] [Module E M]
    [Comodule E H M] [FiniteDimensional E M] :
    (D.algebraicComp M).HasPureGradedPieces fun i ↦
      ⨆ n ≤ i, weightPart q' n (Comodule.basePointsRepresentation M γ) := by
  by_cases hq' : 1 < q'
  swap
  · -- There are no Weil `q'`-numbers, so all steps of the filtration are zero.
    have hbot (n : ℤ) : weightPart q' n (Comodule.basePointsRepresentation M γ) = ⊥ :=
      weightPart_eq_bot_iff.2 fun α _ hα ↦ hq' hα.one_lt
    simp only [hbot, iSup_bot]
    exact (WeilDeligneParameter.hasPureGradedPieces_iff (by simp) (by simp)).2 fun i ↦
      WeilDeligneParameter.isPure_of_subsingleton _
  have hmix := hγ.isMixedPoint_of_isFaithful_of_monotone hV hq' hF ha₀ hb₀
  have key := hasPureGradedPieces_weightFiltration hH hq hV
    (hasPureGradedPieces_weightFiltration_weightCocharacter hF ha₀ hb₀ hγ h hmix) M
  simpa only [hmix.weightFiltration_oppositeCocharacter_weightCocharacter, neg_neg] using key

/-- **The weight array in every representation is symmetric.** On a finite-dimensional
representation `M`, filtered by the weights of `γ`, a geometric Frobenius lift has the weights
`i + j` and `i - j` with the same multiplicity on the graded piece of degree `i`. -/
theorem weightArray_algebraicComp_r_add_eq_sub {Φ : W} (hΦ : deg Φ = Multiplicative.ofAdd (-1))
    (M : Type u) [AddCommGroup M] [Module E M] [Comodule E H M] [FiniteDimensional E M]
    (hFil : Monotone fun i : ℤ ↦ ⨆ n ≤ i, weightPart q' n (Comodule.basePointsRepresentation M γ))
    (hr : ∀ i : ℤ, ⨆ n ≤ i, weightPart q' n (Comodule.basePointsRepresentation M γ) ≤
      (⨆ n ≤ i, weightPart q' n (Comodule.basePointsRepresentation M γ)).comap
        ((D.algebraicComp M).r Φ)) (i j : ℤ) :
    weightArray q hFil hr (i, i + j) = weightArray q hFil hr (i, i - j) :=
  WeilDeligneParameter.weightArray_r_add_eq_sub hFil
    (hasPureGradedPieces_biSup_weightPart hH hq hV hF ha₀ hb₀ hγ h M).isPure_gradedPiece hΦ i j

/-- **Comparison of the weights at two places, in every representation.** Either the weights of `γ`
and of a geometric Frobenius lift `φ(Φ)` have the same multiplicities on the representation `M`, or
there is a weight `i₀` that is less frequent for `γ` than for `φ(Φ)`, while every weight above `i₀`
has the same multiplicity for both. -/
theorem count_weightMultiset_eq_or_exists_lt {Φ : W} (hΦ : deg Φ = Multiplicative.ofAdd (-1))
    (M : Type u) [AddCommGroup M] [Module E M] [Comodule E H M] [FiniteDimensional E M] :
    (∀ i, (weightMultiset q' (Comodule.basePointsRepresentation M γ)).count i =
      (weightMultiset q (Comodule.basePointsRepresentation M (D.φ Φ))).count i) ∨
    ∃ i₀, (weightMultiset q' (Comodule.basePointsRepresentation M γ)).count i₀ <
        (weightMultiset q (Comodule.basePointsRepresentation M (D.φ Φ))).count i₀ ∧
      ∀ i, i₀ < i → (weightMultiset q' (Comodule.basePointsRepresentation M γ)).count i =
        (weightMultiset q (Comodule.basePointsRepresentation M (D.φ Φ))).count i := by
  rcases subsingleton_or_nontrivial V with hV₀ | hV₀
  · -- The group has only one point, and all weights of the identity are zero.
    have := hV.subsingleton_points E
    exact .inl fun i ↦ by
      rw [Subsingleton.elim γ 1, Subsingleton.elim (D.φ Φ) 1, map_one, weightMultiset_one,
        weightMultiset_one]
  have hmix := hγ.isMixedPoint_of_isFaithful_of_nontrivial hV hF ha₀ hb₀
  have key := finrank_eq_count_or_exists_finrank_lt_count hH hq hV
    (hasPureGradedPieces_weightFiltration_weightCocharacter hF ha₀ hb₀ hγ h hmix) hΦ M
  have hcount (i : ℤ) :
      finrank E (hmix.weightCocharacter.oppositeCocharacter.cocharacterWeightSpace M (-i)) =
        (weightMultiset q' (Comodule.basePointsRepresentation M γ)).count i := by
    rw [cocharacterWeightSpace_oppositeCocharacter, neg_neg, hmix.count_weightMultiset_eq_finrank]
  simpa only [hcount, algebraicComp_r] using key

/-- **The opposite inequality is excluded.** If every weight above `i₀` has the same multiplicity
for `γ` and for a geometric Frobenius lift `φ(Φ)` on some representation, then `i₀` is not more
frequent for `γ` than for `φ(Φ)`. -/
theorem count_weightMultiset_le {Φ : W} (hΦ : deg Φ = Multiplicative.ofAdd (-1))
    (M : Type u) [AddCommGroup M] [Module E M] [Comodule E H M] [FiniteDimensional E M] {i₀ : ℤ}
    (hi₀ : ∀ i, i₀ < i → (weightMultiset q' (Comodule.basePointsRepresentation M γ)).count i =
      (weightMultiset q (Comodule.basePointsRepresentation M (D.φ Φ))).count i) :
    (weightMultiset q' (Comodule.basePointsRepresentation M γ)).count i₀ ≤
      (weightMultiset q (Comodule.basePointsRepresentation M (D.φ Φ))).count i₀ := by
  obtain heq | ⟨j, hlt, hj⟩ :=
    count_weightMultiset_eq_or_exists_lt hH hq hV hF ha₀ hb₀ hγ h hΦ M
  · exact (heq i₀).le
  · obtain hij | rfl | hij := lt_trichotomy i₀ j
    · exact absurd (hi₀ j hij) hlt.ne
    · exact hlt.le
    · exact (hj i₀ hij).le

/-- **Comparison of the real parts at two places.** Let `ν` and `ν'` be real parts, along a closed
diagonalizable subgroup such as a maximal torus, of conjugates of the semisimple parts of a
geometric Frobenius lift `φ(Φ)` and of `γ`. For every finite-dimensional representation `M`, either
`ν` and `ν'` have the same weight multiplicities on `M`, or the multiplicity for `ν'` is smaller at
some `i₀`, and the two agree at every index above `i₀`. The embeddings `ι` and `ι'` of `E` in `ℂ`
used for the real parts may differ. -/
theorem realWeightMultiplicity_eq_or_exists_lt {X : Type*} [CommGroup X]
    {π : H →ₐc[E] MonoidAlgebra E X} (hπ : Function.Surjective π) {ι ι' : E →+* ℂ}
    {ν ν' : Additive X →+ ℝ} {x x' : WithConv (H →ₐ[E] E)} {Φ : W}
    (hΦ : deg Φ = Multiplicative.ofAdd (-1))
    (hν : HasRealPart ι q π (x * Point.semisimplePart E H E (D.φ Φ) * x⁻¹) ν)
    (hν' : HasRealPart ι' q' π (x' * Point.semisimplePart E H E γ * x'⁻¹) ν')
    (M : Type u) [AddCommGroup M] [Module E M] [Comodule E H M] [FiniteDimensional E M] :
    (∀ i, realWeightMultiplicity M π ν' i = realWeightMultiplicity M π ν i) ∨
    ∃ i₀, realWeightMultiplicity M π ν' i₀ < realWeightMultiplicity M π ν i₀ ∧
      ∀ i, i₀ < i → realWeightMultiplicity M π ν' i = realWeightMultiplicity M π ν i := by
  rcases subsingleton_or_nontrivial V with hV₀ | hV₀
  · -- The group has only one point, so both real parts are zero.
    have := hV.subsingleton_points E
    have h0 {r : ℝ} {ι : E →+* ℂ} {s : WithConv (H →ₐ[E] E)} {μ : Additive X →+ ℝ}
        (hμ : HasRealPart ι r π s μ) : μ = 0 :=
      hμ.unique (mapDomain_injective_of_surjective _ hπ)
        (hasRealPart_zero_of_pow_eq_one ι r _ one_ne_zero (Subsingleton.elim _ _))
    exact .inl fun i ↦ by rw [h0 hν, h0 hν']
  have hmix := hγ.isMixedPoint_of_isFaithful_of_nontrivial hV hF ha₀ hb₀
  have hmixΦ : IsMixedPoint (q : ℝ) (D.φ Φ) :=
    (isMixedPoint_iff_isMixed_endOfPoint_of_isFaithful hV (by exact_mod_cast hq)).2 <|
      (Comodule.isMixed_basePointsRepresentation_iff _).1 <| by
        simpa using h.isMixed hF ha₀ hb₀ hΦ
  simpa only [hν.realWeightMultiplicity_eq_count_of_conj_semisimplePart hπ hmixΦ,
    hν'.realWeightMultiplicity_eq_count_of_conj_semisimplePart hπ hmix] using
    count_weightMultiset_eq_or_exists_lt hH hq hV hF ha₀ hb₀ hγ h hΦ M

end Point

end GroupWeilDeligneParameter

end TauCeti
