/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RepresentationTheory.StratifiedAlgebras.AdaptedOrder.Essential
public import TauCeti.RepresentationTheory.StratifiedAlgebras.Prestandard.Reciprocity
import Mathlib.Algebra.BigOperators.Field
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.LinearCombination
import TauCeti.Algebra.Category.ModuleCat.Filtration.Multiplicity
import TauCeti.LinearAlgebra.Matrix.Triangular.IntegralCongruence
import TauCeti.RepresentationTheory.StratifiedAlgebras.Prestandard.Adapted
import TauCeti.RepresentationTheory.StratifiedAlgebras.ProperCostandard.ArtinAlgebra
import TauCeti.RepresentationTheory.StratifiedAlgebras.ProperCostandard.Maximal

/-!
# Standard stratifications with symmetric Hom lengths

Let `A` be an Artin algebra over `R` with labelled projective covers `P i` of its simples `L i`.
Suppose that `Hom(P i, P j)` and `Hom(P j, P i)` have the same length over `R` for all labels. We
show that the standards are then the same for every partial order making `A` standardly
stratified, so that all these orders have the same essential order.

Write `Δ j` and `∇ j` for the standards and proper costandards of one such order, and `d i` for
the length of `End(L i)`. Weighted reciprocity and additivity along standard flags give
`[P i : L k] / d i = ∑ j, [∇ j : L i] * (1 / d j) * [Δ j : L k]`. The left side is symmetric in `i`
and `k` by hypothesis, and does not refer to the order. Both matrices on the right are triangular,
and that of the proper costandards has unit diagonal. Symmetry therefore gives
`[Δ j : L k] = [Δ j : L j] * [∇ j : L k]`, and the left side becomes `Nᵀ * diagonal w * N` for the
integral unitriangular matrix `N` of the proper costandards and positive weights `w`. Such an `N`
is unique, even if the order varies. Hence the composition factors of each standard are
independent of the order, and so is the standard, as a quotient of its projective.

## Main results

* `IsStandardlyStratified.jordanHolderMultiplicity_standardQuotient_eq_mul`: the composition
  factors of a standard are those of the proper costandard, repeated by the multiplicity of the
  head.
* `nonempty_iso_standardQuotient_of_length_hom_eq`, `essentialOrder_eq_of_length_hom_eq`: two
  standardly stratified orders have the same labelled standards and the same essential order.

## References

The uniqueness of the essential order is due to Coulembier for quasihereditary algebras with an
involutive duality fixing the simples, and to Mazorchuk and Persson Westin for standardly
stratified algebras with any duality fixing the simples. Their proofs are inductive. The argument
here uses only the symmetry of Hom lengths and the uniqueness of an integral matrix factorization.

* K. Coulembier, [The classification of blocks in BGG category 𝒪](https://arxiv.org/abs/1903.02717),
  Math. Z. 295 (2020), 821–837, §1.2.7 and Theorem 2.1.1.
* V. Mazorchuk and E. Persson Westin, [Essential orders on stratified algebras with duality and
  S-subcategories in 𝒪](https://arxiv.org/abs/2011.11492), J. Pure Appl. Algebra 226 (2022),
  107083, Lemmas 3 and 4 and Theorem 2.
-/

public section

open CategoryTheory Matrix
open scoped ModuleCat.Algebra

namespace TauCeti.StratifiedAlgebras

universe u v w

variable {A : Type u} [Ring A] {I : Type w} {D : LabelledCovers.{u, v} A I}
  {E : I → ModuleCat.{v} A} {ι : ∀ i, D.L i ⟶ E i} [∀ i, Injective (E i)]

section Symmetric

variable (R : Type*) [CommRing R] [IsArtinianRing R] [Algebra R A] [Module.Finite R A]
  (hι : ∀ i, IsEssentialMono (ι i))

/-- Endomorphism lengths of the simples are finite and positive. -/
private theorem weight_pos (i : I) :
    (0 : ℚ) < (Module.length R (Module.End A (D.L i))).toNat :=
  Nat.cast_pos.mpr (length_end_toNat_pos_of_isSimpleModule R)

section Factorization

variable [PartialOrder I]
  [∀ j, IsNoetherian A (standardQuotient D.P j)] [∀ j, IsArtinian A (standardQuotient D.P j)]
  [∀ j, IsNoetherian A (properCostandard ι j)] [∀ j, IsArtinian A (properCostandard ι j)]
  [∀ i, IsNoetherian A (D.P i)] [∀ i, IsArtinian A (D.P i)]

variable (D ι) in
/-- Composition multiplicities of the proper costandards, which label the rows. -/
private noncomputable def costandardMatrix : Matrix I I ℤ :=
  .of fun j k ↦ (jordanHolderMultiplicity A (properCostandard ι j) (D.L k) : ℤ)

variable (D) in
/-- Composition multiplicities of the standards, which label the rows, divided by the
endomorphism lengths of their heads. -/
private noncomputable def standardMatrix : Matrix I I ℚ :=
  .of fun j k ↦ (jordanHolderMultiplicity A (standardQuotient D.P j) (D.L k) : ℚ) /
    (Module.length R (Module.End A (D.L j))).toNat

variable (D) in
/-- Composition multiplicities of the projectives, which label the rows, divided by the
endomorphism lengths of their heads. This matrix does not refer to the order. -/
private noncomputable def weightedCartanMatrix : Matrix I I ℚ :=
  .of fun i k ↦ (jordanHolderMultiplicity A (D.P i) (D.L k) : ℚ) /
    (Module.length R (Module.End A (D.L i))).toNat

include hι in
/-- Reciprocity and additivity along standard flags factor the weighted Cartan matrix. -/
private theorem costandardMatrix_transpose_mul [Fintype I] (h : IsStandardlyStratified D) :
    ((costandardMatrix D ι).map (Int.cast : ℤ → ℚ))ᵀ * standardMatrix D R =
      weightedCartanMatrix D R := by
  ext i k
  have hi := weight_pos (D := D) R i
  rw [weightedCartanMatrix, of_apply,
    (h.hasFiniteFlag_standardQuotient_P i).jordanHolderMultiplicity_eq_sum (D.L k),
    Finsupp.sum_fintype _ _ (by simp), Matrix.mul_apply, Nat.cast_sum, Finset.sum_div]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  have hj := weight_pos (D := D) R j
  have hr : ((h.hasFiniteFlag_standardQuotient_P i).multiplicities j : ℚ) *
      (Module.length R (Module.End A (D.L j))).toNat =
      jordanHolderMultiplicity A (properCostandard ι j) (D.L i) *
        (Module.length R (Module.End A (D.L i))).toNat := by
    have := congrArg ENat.toNat (h.weighted_reciprocity R hι i j)
    simp only [ENat.toNat_mul, ENat.toNat_natCast] at this
    exact_mod_cast this
  simp only [transpose_apply, map_apply, costandardMatrix, standardMatrix, of_apply, Nat.cast_mul,
    Int.cast_natCast]
  field_simp
  linear_combination (-(jordanHolderMultiplicity A (standardQuotient D.P j) (D.L k) : ℚ)) * hr

omit [PartialOrder I] [∀ j, IsNoetherian A (standardQuotient D.P j)]
  [∀ j, IsArtinian A (standardQuotient D.P j)] in
/-- Equal Hom lengths in the two directions make the weighted Cartan matrix symmetric. -/
private theorem isSymm_weightedCartanMatrix
    (hs : ∀ i j, Module.length R (D.P i ⟶ D.P j) = Module.length R (D.P j ⟶ D.P i)) :
    (weightedCartanMatrix D R).IsSymm := by
  have hom (i j : I) : (Module.length R (D.P i ⟶ D.P j)).toNat =
      jordanHolderMultiplicity A (D.P j) (D.L i) *
        (Module.length R (Module.End A (D.L i))).toNat := by
    rw [(ModuleCat.homLinearEquiv (S := R) (M := D.P i) (N := D.P j)).length_eq,
      (D.cover i).length_linearMap_eq_jordanHolderMultiplicity_mul_length_end]
    simp
  ext i k
  have hi := weight_pos (D := D) R i
  have hk := weight_pos (D := D) R k
  have hq : (jordanHolderMultiplicity A (D.P k) (D.L i) : ℚ) *
      (Module.length R (Module.End A (D.L i))).toNat =
      jordanHolderMultiplicity A (D.P i) (D.L k) *
        (Module.length R (Module.End A (D.L k))).toNat := by
    exact_mod_cast (hom i k).symm.trans ((congrArg ENat.toNat (hs i k)).trans (hom k i))
  simp only [transpose_apply, weightedCartanMatrix, of_apply]
  rw [div_eq_div_iff hk.ne' hi.ne', hq]

include hι in
/-- Under symmetry each row of the standard matrix is a multiple of the row of proper
costandard multiplicities. -/
private theorem standardMatrix_eq [Fintype I] [DecidableEq I] (h : IsStandardlyStratified D)
    (hs : ∀ i j, Module.length R (D.P i ⟶ D.P j) = Module.length R (D.P j ⟶ D.P i)) :
    standardMatrix D R =
      diagonal (standardMatrix D R).diag * (costandardMatrix D ι).map (Int.cast : ℤ → ℚ) := by
  refine eq_diagonal_mul_of_isSymm_transpose_mul (fun i j hij ↦ ?_) (fun i ↦ ?_)
    (fun i j hij ↦ ?_) ?_
  · simp [costandardMatrix,
      jordanHolderMultiplicity_properCostandard_of_not_lt D.simple D.distinct hι
      (fun h ↦ hij h.le), show j ≠ i from fun h ↦ hij h.le]
  · simp [costandardMatrix,
      jordanHolderMultiplicity_properCostandard_of_not_lt D.simple D.distinct hι
        (lt_irrefl i)]
  · have : jordanHolderMultiplicity A (standardQuotient D.P i) (D.L j) = 0 := by
      by_contra hne
      exact hij (le_of_jordanHolderMultiplicity_standardQuotient_ne_zero D i hne)
    simp [standardMatrix, this]
  · rw [costandardMatrix_transpose_mul R hι h]
    exact isSymm_weightedCartanMatrix R hs

end Factorization

include hι in
/-- If Hom lengths between the covering projectives are symmetric, then the standard at `j` has
the composition factors of the proper costandard at `j`, all repeated by the multiplicity of the
head `L j` in the standard. -/
theorem IsStandardlyStratified.jordanHolderMultiplicity_standardQuotient_eq_mul [PartialOrder I]
    (h : IsStandardlyStratified D)
    (hs : ∀ i j, Module.length R (D.P i ⟶ D.P j) = Module.length R (D.P j ⟶ D.P i)) (j : I)
    [IsNoetherian A (standardQuotient D.P j)] [IsArtinian A (standardQuotient D.P j)]
    [IsNoetherian A (properCostandard ι j)] [IsArtinian A (properCostandard ι j)] (k : I) :
    jordanHolderMultiplicity A (standardQuotient D.P j) (D.L k) =
      jordanHolderMultiplicity A (standardQuotient D.P j) (D.L j) *
        jordanHolderMultiplicity A (properCostandard ι j) (D.L k) := by
  classical
  have := IsArtinianRing.of_finite R A
  let := D.finite
  let := Fintype.ofFinite I
  have hf (l : I) := isFiniteLength_iff_isNoetherian_isArtinian.mp
    (isFiniteLength_properCostandard R ι l ((ModuleCat.isEssentialMono_iff _).mp (hι l)).2)
  have := fun l ↦ (hf l).1
  have := fun l ↦ (hf l).2
  have hj := weight_pos (D := D) R j
  have e := congrFun₂ (standardMatrix_eq R hι h hs) j k
  simp only [standardMatrix, costandardMatrix, diagonal_mul, diag_apply, of_apply, map_apply,
    Int.cast_natCast] at e
  field_simp at e
  exact_mod_cast e

include hι in
/-- A standardly stratified order with symmetric Hom lengths factors the weighted Cartan matrix
as `Nᵀ * diagonal w * N` for an integral unitriangular matrix `N`, whose support contains that of
the standards. -/
private theorem exists_factorization [PartialOrder I] [Fintype I] [DecidableEq I]
    [∀ i, IsNoetherian A (D.P i)] [∀ i, IsArtinian A (D.P i)] (h : IsStandardlyStratified D)
    (hs : ∀ i j, Module.length R (D.P i ⟶ D.P j) = Module.length R (D.P j ⟶ D.P i)) :
    ∃ (N : Matrix I I ℤ) (w : I → ℚ), (∀ i j, ¬ j ≤ i → N i j = 0) ∧ (∀ i, N i i = 1) ∧
      (∀ i, 0 < w i) ∧
      (N.map (Int.cast : ℤ → ℚ))ᵀ * diagonal w * N.map Int.cast = weightedCartanMatrix D R ∧
      ∀ (s : I → I → Prop), (∀ j k, N j k ≠ 0 → s k j) →
        ∀ j, D.supportedOn {k | s k j} (standardQuotient D.P j) := by
  have := IsArtinianRing.of_finite R A
  have hf (j : I) := isFiniteLength_iff_isNoetherian_isArtinian.mp
    (isFiniteLength_properCostandard R ι j ((ModuleCat.isEssentialMono_iff _).mp (hι j)).2)
  have := fun j ↦ (hf j).1
  have := fun j ↦ (hf j).2
  refine ⟨costandardMatrix D ι, (standardMatrix D R).diag, fun i j hij ↦ ?_, fun i ↦ ?_,
    fun i ↦ ?_, ?_, fun s hN j ↦ ?_⟩
  · simp [costandardMatrix,
      jordanHolderMultiplicity_properCostandard_of_not_lt D.simple D.distinct hι
      (fun h ↦ hij h.le), show j ≠ i from fun h ↦ hij h.le]
  · simp [costandardMatrix,
      jordanHolderMultiplicity_properCostandard_of_not_lt D.simple D.distinct hι
        (lt_irrefl i)]
  · refine div_pos (Nat.cast_pos.mpr ?_) (weight_pos R i)
    rw [jordanHolderMultiplicity_standardQuotient D i le_rfl]
    exact Nat.succ_pos _
  · rw [Matrix.mul_assoc, ← standardMatrix_eq R hι h hs, costandardMatrix_transpose_mul R hι h]
  · refine (D.supportedOn_iff_jordanHolderMultiplicity _ _).mpr fun k hk ↦ hN j k ?_
    rw [h.jordanHolderMultiplicity_standardQuotient_eq_mul R hι hs] at hk
    simpa [costandardMatrix] using right_ne_zero_of_mul hk

include hι in
/-- The comparison of standards, for chosen injective envelopes of the simples. -/
private theorem nonempty_iso_standardQuotient_of_envelopes (r s : PartialOrder I)
    (hr : letI := r; IsStandardlyStratified D) (hs : letI := s; IsStandardlyStratified D)
    (h : ∀ i j, Module.length R (D.P i ⟶ D.P j) = Module.length R (D.P j ⟶ D.P i)) (i : I) :
    Nonempty ((letI := r; standardQuotient D.P i) ≅ (letI := s; standardQuotient D.P i)) := by
  classical
  have := IsArtinianRing.of_finite R A
  let := D.finite
  let := Fintype.ofFinite I
  obtain ⟨N, w, hN, hN₁, hw, e, hNs⟩ := letI := r; exists_factorization R hι hr h
  obtain ⟨N', w', hN', hN'₁, -, e', hNs'⟩ := letI := s; exists_factorization R hι hs h
  have hdet : IsUnit N'.det := by
    have := letI := s; det_eq_prod_diag_of_apply_eq_zero_of_not_le hN'
    simp [this, hN'₁]
  obtain ⟨rfl, -⟩ := letI := r
    eq_of_transpose_mul_diagonal_mul_eq hN hN₁ hdet hN'₁ hw (e.trans e'.symm)
  refine (letI := r; nonempty_iso_standardQuotient_iff_standardKernel_eq D.P s.le i).mpr
    (le_antisymm ?_ ?_)
  · exact (letI := s; standardKernel_le_standardKernel_iff D r.le i).mpr
      (hNs' r.le (fun j k hjk ↦ by_contra fun hkj ↦ hjk (hN j k hkj)) i)
  · exact (letI := r; standardKernel_le_standardKernel_iff D s.le i).mpr
      (hNs s.le (fun j k hjk ↦ by_contra fun hkj ↦ hjk (hN' j k hkj)) i)

/-- **Symmetric Hom lengths determine the standards.** If `Hom(P i, P j)` and `Hom(P j, P i)`
have the same length for all labels, then any two partial orders making an Artin algebra
standardly stratified have isomorphic standards at each label. -/
theorem nonempty_iso_standardQuotient_of_length_hom_eq [Small.{v} A] (r s : PartialOrder I)
    (hr : letI := r; IsStandardlyStratified D) (hs : letI := s; IsStandardlyStratified D)
    (h : ∀ i j, Module.length R (D.P i ⟶ D.P j) = Module.length R (D.P j ⟶ D.P i)) (i : I) :
    Nonempty ((letI := r; standardQuotient D.P i) ≅ (letI := s; standardQuotient D.P i)) := by
  choose E ι hE hι using fun i ↦ ModuleCat.exists_injective_and_isEssentialMono (D.L i)
  exact nonempty_iso_standardQuotient_of_envelopes R hι r s hr hs h i

/-- If `Hom(P i, P j)` and `Hom(P j, P i)` have the same length for all labels, then any two
partial orders making an Artin algebra standardly stratified have the same essential order. -/
theorem essentialOrder_eq_of_length_hom_eq (r s : PartialOrder I)
    (hr : letI := r; IsStandardlyStratified D) (hs : letI := s; IsStandardlyStratified D)
    (h : ∀ i j, Module.length R (D.P i ⟶ D.P j) = Module.length R (D.P j ⟶ D.P i)) :
    essentialOrder (r := r) hι = essentialOrder (r := s) hι :=
  (IsAdapted.essentialOrder_eq_iff_nonempty_iso_standardQuotient (r := r) hι
    (IsPrestandardlyStratified.isAdapted (r := r.toPreorder) hr) s
    (IsPrestandardlyStratified.isAdapted (r := s.toPreorder) hs)).mpr
    (nonempty_iso_standardQuotient_of_envelopes R hι r s hr hs h)

end Symmetric

end TauCeti.StratifiedAlgebras
