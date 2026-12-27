/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.Lie.Sl2.TripleOrZero.WeightFiltration
public import TauCeti.RepresentationTheory.Spin.HalfSpin.Weight
public import TauCeti.RepresentationTheory.Spin.Polarization.TypeD.CartanWeights
import TauCeti.Algebra.BigOperators.Group.Finset.Piecewise

/-!
# Weight filtrations on the even half-spin module of type `D`

Let `so(2r)` be the split orthogonal Lie algebra `LieAlgebra.Orthogonal.typeD ι K`, `r = |ι|`,
acting on the even half-spin module `S⁺ = ⋀ᵉᵛᵉⁿ W` of a polarization. The diagonal element
`h = diag(d, -d)` with integer coordinates `d : ι → ℤ` acts on the exterior basis vector `e_s`,
`|s|` even, by `½ (∑_(i ∈ s) dᵢ - ∑_(i ∉ s) dᵢ)`. When `∑ᵢ dᵢ = 2m` this is the integer
`∑_(i ∈ s) dᵢ - m`, so the weight filtration of `h` on `S⁺`
(`TauCeti.weightFiltration`) is spanned by the exterior basis vectors of weight at most `i`, and its
dimensions count the even sets `s` with `∑_(i ∈ s) dᵢ - m ≤ i`.

This is how the half-spin module separates the two classes of `sl₂`-triples attached to a very
even partition of `2r`. Their neutral elements are, up to conjugacy, `h_I = diag(a, -a)` with
coordinates `a₁ ≥ ⋯ ≥ a_r > 0` and `h_II`, obtained by changing the sign of the smallest
coordinate. Put `A = ½ ∑ᵢ aᵢ`. For even `r` the top step of the filtration of `h_I` on `S⁺` is
reached exactly at `A`, the weight of `e_univ`, while for `h_II` it is reached exactly at
`A - a_r`: an even set cannot match the sign pattern of `h_II`, which has an odd number of positive
signs, so it loses at least the smallest coordinate. Hence the two filtrations have different
dimensions in degree `A - a_r`, while on the standard module `K^(ι ⊕ ι)` their dimensions agree
in every degree, the two elements having the same eigenvalues with multiplicity there. For the
partition `(4, 4)` of `8`, `a = (3, 3, 1, 1)`, and the two top degrees are `4` and `3`.

## Main results

* `TauCeti.SpinPolarizationData.typeDSpinPlusLieRep_apply_cartan_spinPlusBasis`: the diagonal
  Cartan acts on the exterior basis of `S⁺` through the sign-vector weights, and
  `TauCeti.typeDWeightEquiv_spinWeight_typeDDiagonalEquiv_intCast` computes
  these weights at an integral diagonal element.
* `TauCeti.SpinPolarizationData.finrank_weightFiltration_typeDSpinPlusLieRep` and
  `TauCeti.SpinPolarizationData.weightFiltration_typeDSpinPlusLieRep_eq_top_iff`: the dimensions
  of the filtration of an integral diagonal element on `S⁺`, and when it is everything.
* `TauCeti.SpinPolarizationData.weightFiltration_typeDSpinPlusLieRep_eq_top_iff_of_nonneg` and
  `TauCeti.SpinPolarizationData.weightFiltration_typeDSpinPlusLieRep_update_neg_eq_top_iff`: the
  top degrees `A` and `A - a_j` of `h_I` and `h_II`.
* `TauCeti.SpinPolarizationData.finrank_weightFiltration_typeDSpinPlusLieRep_lt_update_neg`:
  **half-spin separation**, the filtrations of `h_I` and `h_II` on `S⁺` differ in degree
  `A - a_j`.

## References

* D. Ciubotaru and M. Harris, *On the generalized Ramanujan and Arthur conjectures over function
  fields*, arXiv:2311.15300, Appendix, proof of Lemma 10.9.
* W. Fulton and J. Harris, *Representation Theory: A First Course* (1991), §20.1–§20.2.
-/

public section

open LieModule Module

attribute [local instance 100] LieRing.ofAssociativeRing

namespace TauCeti

/-- **The sign-vector weights of an integral diagonal element.** If `∑ᵢ dᵢ = 2m`, the weight
`½ (∑_(i ∈ s) dᵢ - ∑_(i ∉ s) dᵢ)` of `e_s` under `diag(d, -d)` is the integer
`∑_(i ∈ s) dᵢ - m`. -/
theorem typeDWeightEquiv_spinWeight_typeDDiagonalEquiv_intCast {K ι : Type*} [CommRing K]
    [Invertible (2 : K)] [Fintype ι] [DecidableEq ι] (d : ι → ℤ) {m : ℤ}
    (hm : ∑ i, d i = 2 * m) (s : Finset ι) :
    typeDWeightEquiv (spinWeight K s) (typeDDiagonalEquiv fun i ↦ (d i : K)) =
      ((∑ i ∈ s, d i - m : ℤ) : K) := by
  have hentry (i : ι) : ((typeDDiagonalEquiv fun i ↦ (d i : K) : typeDDiagonalCartan K ι) :
      Matrix (ι ⊕ ι) (ι ⊕ ι) K) (.inl i) (.inl i) = d i := by
    rw [← typeDDiagonalEquiv_symm_apply, LinearEquiv.symm_apply_apply]
  have hterm (i : ι) : spinWeight K s i * (d i : K) =
      (if i ∈ s then (d i : K) else 0) - ⅟2 * d i := by
    by_cases hi : i ∈ s
    · rw [spinWeight_of_mem hi, ite_eq_left hi]
      linear_combination (d i : K) * invOf_two_add_invOf_two (R := K)
    · rw [spinWeight_of_notMem hi, ite_eq_right hi]
      ring
  have hsum : (∑ i, (d i : K)) = 2 * m := by
    simpa using congrArg (Int.cast : ℤ → K) hm
  simp only [typeDWeightEquiv_apply, hentry, hterm, Finset.sum_sub_distrib, Finset.sum_ite_mem,
    Finset.univ_inter, ← Finset.mul_sum, hsum]
  push_cast
  rw [← mul_assoc, invOf_mul_self, one_mul]

namespace SpinPolarizationData

variable {K : Type*} [Field K] {V : Type*} [AddCommGroup V] [Module K V]
  {Q : QuadraticForm K V} (P : SpinPolarizationData Q)
  {ι : Type*} [Fintype ι] [LinearOrder ι] (b : Basis ι K P.W) [Invertible (2 : K)]
  (hline : P.line = ⊥)

/-- **The diagonal Cartan on the exterior basis of `S⁺`.** An element `A` of the diagonal Cartan
acts on the exterior basis vector `e_s` of the even half-spin module by its sign-vector weight. -/
theorem typeDSpinPlusLieRep_apply_cartan_spinPlusBasis (A : typeDDiagonalCartan K ι)
    (s : {s : Finset ι // Even s.card}) :
    P.typeDSpinPlusLieRep b hline (A : LieAlgebra.Orthogonal.typeD ι K) (spinPlusBasis P b s) =
      typeDWeightEquiv (spinWeight K (s : Finset ι)) A • spinPlusBasis P b s := by
  apply Subtype.ext
  rw [coe_typeDSpinPlusLieRep_apply, coe_spinPlusBasis_apply, Submodule.coe_smul,
    coe_spinPlusBasis_apply, typeDSpinLieRep_apply_cartan_exteriorBasis]

/-- An integral diagonal element acts on the exterior basis of `S⁺` by the integer weights
`∑_(i ∈ s) dᵢ - m`. -/
private theorem toEnd_typeDSpinPlusLieRep_spinPlusBasis (d : ι → ℤ) {m : ℤ}
    (hm : ∑ i, d i = 2 * m) (s : {s : Finset ι // Even s.card}) :
    toEnd K (End K (spinPlus Q P)) (spinPlus Q P)
        (P.typeDSpinPlusLieRep b hline (typeDDiagonalEquiv fun i ↦ (d i : K)))
        (spinPlusBasis P b s) =
      ((∑ i ∈ (s : Finset ι), d i - m : ℤ) : K) • spinPlusBasis P b s := by
  rw [toEnd_module_end, LieHom.id_apply, typeDSpinPlusLieRep_apply_cartan_spinPlusBasis,
    typeDWeightEquiv_spinWeight_typeDDiagonalEquiv_intCast d hm]

variable [CharZero K]

/-- **The filtration of an integral diagonal element on `S⁺`.** If `∑ᵢ dᵢ = 2m`, the `k`-th step
of the weight filtration of `diag(d, -d)` on the even half-spin module has dimension the number of
sets `s` of an even number of coordinates with `∑_(i ∈ s) dᵢ - m ≤ k`. -/
theorem finrank_weightFiltration_typeDSpinPlusLieRep (d : ι → ℤ) {m : ℤ}
    (hm : ∑ i, d i = 2 * m) (k : ℤ) :
    finrank K (weightFiltration K
        (P.typeDSpinPlusLieRep b hline (typeDDiagonalEquiv fun i ↦ (d i : K)))
        (spinPlus Q P) k) =
      Nat.card {s : Finset ι // Even s.card ∧ ∑ i ∈ s, d i - m ≤ k} := by
  rw [(spinPlusBasis P b).finrank_weightFiltration_eq_natCard
    (P.toEnd_typeDSpinPlusLieRep_spinPlusBasis b hline d hm)]
  exact Nat.card_congr (Equiv.subtypeSubtypeEquivSubtypeInter (fun s : Finset ι ↦ Even s.card)
    fun s ↦ ∑ i ∈ s, d i - m ≤ k)

/-- **When the filtration of an integral diagonal element on `S⁺` is everything.** If
`∑ᵢ dᵢ = 2m`, the `k`-th step of the weight filtration of `diag(d, -d)` on the even half-spin
module is the whole module exactly when `∑_(i ∈ s) dᵢ - m ≤ k` for every set `s` of an even number
of coordinates. -/
theorem weightFiltration_typeDSpinPlusLieRep_eq_top_iff (d : ι → ℤ) {m : ℤ}
    (hm : ∑ i, d i = 2 * m) (k : ℤ) :
    weightFiltration K (P.typeDSpinPlusLieRep b hline (typeDDiagonalEquiv fun i ↦ (d i : K)))
        (spinPlus Q P) k = ⊤ ↔
      ∀ s : Finset ι, Even s.card → ∑ i ∈ s, d i - m ≤ k := by
  rw [(spinPlusBasis P b).weightFiltration_eq_top_iff
    (P.toEnd_typeDSpinPlusLieRep_spinPlusBasis b hline d hm)]
  exact ⟨fun H s hs ↦ H ⟨s, hs⟩, fun H s ↦ H s s.property⟩

/-- **The top degree of a nonnegative diagonal element on `S⁺`.** In even rank, if the coordinates
`aᵢ` are nonnegative with `∑ᵢ aᵢ = 2A`, the weight filtration of `diag(a, -a)` on the even
half-spin module is everything exactly from degree `A` on: the largest weight is that of
`e_univ`. -/
theorem weightFiltration_typeDSpinPlusLieRep_eq_top_iff_of_nonneg {a : ι → ℤ} (ha : ∀ i, 0 ≤ a i)
    (hι : Even (Fintype.card ι)) {A : ℤ} (hA : ∑ i, a i = 2 * A) (k : ℤ) :
    weightFiltration K (P.typeDSpinPlusLieRep b hline (typeDDiagonalEquiv fun i ↦ (a i : K)))
        (spinPlus Q P) k = ⊤ ↔ A ≤ k := by
  rw [P.weightFiltration_typeDSpinPlusLieRep_eq_top_iff b hline a hA]
  refine ⟨fun H ↦ ?_, fun hk s _ ↦ ?_⟩
  · have := H Finset.univ (by rwa [Finset.card_univ])
    omega
  · have := Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ s) fun i _ _ ↦ ha i
    omega

omit [Fintype ι] in
/-- Changing the sign of the coordinate `a_j` lowers a partial sum by `2 a_j` when `j` is summed
over, and leaves it unchanged otherwise. -/
private theorem sum_update_neg (a : ι → ℤ) (j : ι) (s : Finset ι) :
    ∑ i ∈ s, Function.update a j (-a j) i = ∑ i ∈ s, a i - if j ∈ s then 2 * a j else 0 := by
  split_ifs with hjs
  · linarith [Finset.sum_update_add_apply_of_mem hjs a (-a j)]
  · rw [Finset.sum_update_of_notMem hjs, sub_zero]

/-- In even rank, after changing the sign of a smallest nonnegative coordinate `a_j`, a partial sum
over an even set is at most `∑ᵢ aᵢ - 2 a_j`: an even set containing `j` pays `2 a_j` for it, and an
even set avoiding `j` misses another coordinate as well, since `univ.erase j` is odd. -/
private theorem sum_update_neg_le {a : ι → ℤ} (ha : ∀ i, 0 ≤ a i)
    (hι : Even (Fintype.card ι)) {j : ι} (hj : ∀ i, a j ≤ a i) {s : Finset ι}
    (hs : Even s.card) :
    ∑ i ∈ s, Function.update a j (-a j) i ≤ ∑ i, a i - 2 * a j := by
  have hle (t : Finset ι) (hst : s ⊆ t) := Finset.sum_le_sum_of_subset_of_nonneg hst
    fun i _ _ ↦ ha i
  rw [sum_update_neg]
  split_ifs with hjs
  · linarith [hle _ (Finset.subset_univ s)]
  obtain ⟨i, hi, his⟩ : ∃ i ∈ Finset.univ.erase j, i ∉ s := by
    by_contra! H
    have heq : s = Finset.univ.erase j := le_antisymm
      (fun x hx ↦ Finset.mem_erase.2 ⟨by rintro rfl; exact hjs hx, Finset.mem_univ x⟩) H
    rw [heq, Finset.card_erase_of_mem (Finset.mem_univ j), Finset.card_univ] at hs
    have hpos : 0 < Fintype.card ι := Fintype.card_pos_iff.2 ⟨j⟩
    rcases hι with ⟨c, hc⟩
    rcases hs with ⟨c', hc'⟩
    omega
  have hsub : s ⊆ (Finset.univ.erase j).erase i := fun x hx ↦
    Finset.mem_erase.2 ⟨by rintro rfl; exact his hx,
      Finset.mem_erase.2 ⟨by rintro rfl; exact hjs hx, Finset.mem_univ x⟩⟩
  linarith [hle _ hsub, Finset.add_sum_erase _ a hi, Finset.add_sum_erase _ a (Finset.mem_univ j),
    hj i]

/-- **The top degree after changing the sign of a smallest coordinate.** In even rank, let the
coordinates `aᵢ` be nonnegative with `∑ᵢ aᵢ = 2A`, and let `a_j` be a smallest one. Changing its
sign, the weight filtration of the resulting diagonal element on the even half-spin module is
everything exactly from degree `A - a_j` on: the largest weight is that of `e_univ`. -/
theorem weightFiltration_typeDSpinPlusLieRep_update_neg_eq_top_iff {a : ι → ℤ}
    (ha : ∀ i, 0 ≤ a i) (hι : Even (Fintype.card ι)) {A : ℤ} (hA : ∑ i, a i = 2 * A) {j : ι}
    (hj : ∀ i, a j ≤ a i) (k : ℤ) :
    weightFiltration K (P.typeDSpinPlusLieRep b hline
        (typeDDiagonalEquiv fun i ↦ (Function.update a j (-a j) i : K))) (spinPlus Q P) k = ⊤ ↔
      A - a j ≤ k := by
  have huniv := sum_update_neg a j Finset.univ
  simp only [Finset.mem_univ, ↓reduceIte, hA] at huniv
  rw [P.weightFiltration_typeDSpinPlusLieRep_eq_top_iff b hline _ (m := A - a j) (by linarith)]
  refine ⟨fun H ↦ ?_, fun hk s hs ↦ ?_⟩
  · linarith [H Finset.univ (by rwa [Finset.card_univ])]
  · linarith [sum_update_neg_le ha hι hj hs]

/-- **Half-spin separation.** In even rank, let the coordinates `aᵢ` satisfy `∑ᵢ aᵢ = 2A`, and
let `a_j > 0` be a smallest one, so that all of them are positive. Then the weight filtrations on
the even half-spin module of `diag(a, -a)` and of the element obtained by changing the sign of
`a_j` have different dimensions in degree `A - a_j`. This is how `S⁺` separates the two classes
of `sl₂`-triples attached to a very even partition, whose filtrations on the standard module have
the same dimensions in every degree. -/
theorem finrank_weightFiltration_typeDSpinPlusLieRep_lt_update_neg {a : ι → ℤ}
    (hι : Even (Fintype.card ι)) {A : ℤ} (hA : ∑ i, a i = 2 * A) {j : ι}
    (hj : ∀ i, a j ≤ a i) (hj₀ : 0 < a j) :
    finrank K (weightFiltration K
        (P.typeDSpinPlusLieRep b hline (typeDDiagonalEquiv fun i ↦ (a i : K)))
        (spinPlus Q P) (A - a j)) <
      finrank K (weightFiltration K (P.typeDSpinPlusLieRep b hline
        (typeDDiagonalEquiv fun i ↦ (Function.update a j (-a j) i : K))) (spinPlus Q P)
          (A - a j)) := by
  have : Module.Finite K (spinPlus Q P) := Module.Finite.of_basis (spinPlusBasis P b)
  have ha (i : ι) : 0 ≤ a i := (hj₀.trans_le (hj i)).le
  rw [(P.weightFiltration_typeDSpinPlusLieRep_update_neg_eq_top_iff b hline ha hι hA hj _).2
    le_rfl, finrank_top]
  refine Submodule.finrank_lt fun htop ↦ ?_
  have := (P.weightFiltration_typeDSpinPlusLieRep_eq_top_iff_of_nonneg b hline ha hι hA _).1 htop
  omega

end SpinPolarizationData

end TauCeti
