/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RingTheory.WordSeries.Basic
public import Mathlib.Data.Matrix.Mul
import Mathlib.Data.Matrix.Block
import Mathlib.LinearAlgebra.Matrix.Notation

/-!
# Linear representations and recognizable word series

A linear representation with a finite type `σ` of states consists of a monoid homomorphism `μ`
from words to `σ × σ` matrices, a row vector `λ` and a column vector `γ`. Its series has the
coefficient `λ μ(w) γ` at every word `w`, the empty word included. Such representations are also
called weighted automata, and the series they define are the recognizable series.

The coefficients lie in an arbitrary semiring and the alphabet is arbitrary.

## Main definitions

* `TauCeti.WordSeries.LinearRepresentation`: linear representations, with their series
  `TauCeti.WordSeries.LinearRepresentation.toSeries` and the series
  `TauCeti.WordSeries.LinearRepresentation.stateSeries` obtained by starting in a given state.
* `TauCeti.WordSeries.IsRecognizable`: the series of some linear representation.

## Main results

* `TauCeti.WordSeries.isRecognizable_of_forall_coeff_of_mul`: a left linear combination of a
  finite family of series is recognizable as soon as, for every letter, deleting this letter from
  the front of the words turns each member into a left linear combination of the family.
* `TauCeti.WordSeries.isRecognizable_congr`: recognizability only depends on the coefficients of
  the nonempty words.
* `TauCeti.WordSeries.isRecognizable_iff_forall_ne_one`: a series is recognizable exactly when some
  linear representation gives its coefficients at the nonempty words.
* `TauCeti.WordSeries.isRecognizable_of_forall_one_lt_length`: a series without terms of degree at
  least two, possibly with infinitely many letters, is recognizable.
* `TauCeti.WordSeries.IsRecognizable.add`, `TauCeti.WordSeries.IsRecognizable.smul`,
  `TauCeti.WordSeries.IsRecognizable.mul`: closure under sums, scalar multiples and products.

## References

* R. P. Stanley, *Enumerative Combinatorics*, Vol. 2, Definition 6.5.3 and the proof of
  Theorem 6.5.7. The definition there only asks for the coefficients at the nonempty words; by
  `TauCeti.WordSeries.isRecognizable_iff_forall_ne_one` it gives the same series.
* J. Berstel, C. Reutenauer, *Noncommutative Rational Series with Applications*, Chapter 1, for
  the description of recognizable series by finitely generated submodules stable under deleting a
  first letter, of which `TauCeti.WordSeries.isRecognizable_of_forall_coeff_of_mul` is one half.
* The statements about constants, letters, sums, scalar multiples and products follow
  `EnumerativeCombinatorics/NoncommutativeSeries/Recognizable.lean` of
  AxiomMath/EnumerativeCombinatorics (Apache-2.0, by Colin Defant), commit
  `21382f1a5df31de0b713e59fd2bd0f8318cd6bfa`: the declarations
  `EnumerativeCombinatorics.NCPowerSeries.isRecognizable_add_algebraMap_iff`,
  `EnumerativeCombinatorics.NCPowerSeries.isRecognizable_of_fintype`,
  `EnumerativeCombinatorics.NCPowerSeries.isRecognizable_zero`,
  `EnumerativeCombinatorics.NCPowerSeries.isRecognizable_ofLetter`,
  `EnumerativeCombinatorics.NCPowerSeries.IsRecognizable.smul_add_smul` and
  `EnumerativeCombinatorics.NCPowerSeries.IsRecognizable.mul`. The block matrices for sums and
  products are adapted from there. `TauCeti.WordSeries.isRecognizable_of_forall_one_lt_length`
  generalizes `EnumerativeCombinatorics.NCPowerSeries.isRecognizable_sum_letters` of
  `EnumerativeCombinatorics/NoncommutativeSeries/InfiniteAlphabet.lean` in the same commit.
-/

public section

noncomputable section

open Matrix

namespace TauCeti.WordSeries

/-- A linear representation of the words over `ι` with coefficients in `R` and states `σ`: a
square matrix for each word, multiplicative in the word, with an initial row vector and a final
column vector. -/
@[ext]
structure LinearRepresentation (ι R σ : Type*) [Semiring R] [Fintype σ] [DecidableEq σ] where
  /-- The matrix of a word. -/
  μ : FreeMonoid ι →* Matrix σ σ R
  /-- The initial row vector. -/
  row : σ → R
  /-- The final column vector. -/
  col : σ → R

variable {ι R σ : Type*} [Semiring R]

namespace LinearRepresentation

variable [Fintype σ] [DecidableEq σ] (L : LinearRepresentation ι R σ)

/-- The series of a linear representation `(μ, λ, γ)`, with coefficient `λ μ(w) γ` at `w`. -/
def toSeries : WordSeries ι R :=
  WordSeries.mk fun w => L.row ⬝ᵥ (L.μ w *ᵥ L.col)

@[simp] theorem coeff_toSeries (w : FreeMonoid ι) :
    coeff w L.toSeries = L.row ⬝ᵥ (L.μ w *ᵥ L.col) := coeff_mk ..

@[simp] theorem constantCoeff_toSeries : constantCoeff L.toSeries = L.row ⬝ᵥ L.col := by
  simp [constantCoeff_apply]

/-- The series of the state `s` of a linear representation `(μ, λ, γ)`, with coefficient the
entry `s` of the column vector `μ(w) γ` at `w`. -/
def stateSeries (s : σ) : WordSeries ι R :=
  WordSeries.mk fun w => (L.μ w *ᵥ L.col) s

@[simp] theorem coeff_stateSeries (s : σ) (w : FreeMonoid ι) :
    coeff w (L.stateSeries s) = (L.μ w *ᵥ L.col) s := coeff_mk ..

@[simp] theorem constantCoeff_stateSeries (s : σ) :
    constantCoeff (L.stateSeries s) = L.col s := by
  simp [constantCoeff_apply]

/-- The series of a representation is the combination of its state series with the entries of the
initial vector as left coefficients. -/
theorem coeff_toSeries_eq_sum (w : FreeMonoid ι) :
    coeff w L.toSeries = ∑ s, L.row s * coeff w (L.stateSeries s) := by
  simp [dotProduct]

/-- Deleting a prefix `u` of the words turns a state series into a left linear combination of the
state series. -/
theorem coeff_mul_stateSeries (u w : FreeMonoid ι) (s : σ) :
    coeff (u * w) (L.stateSeries s) = ∑ t, L.μ u s t * coeff w (L.stateSeries t) := by
  rw [coeff_stateSeries, map_mul, ← mulVec_mulVec]
  simp [mulVec_apply_eq_sum]

/-- Deleting a prefix `u` of the words turns the series of a representation into a left linear
combination of the state series. -/
theorem coeff_mul_toSeries (u w : FreeMonoid ι) :
    coeff (u * w) L.toSeries = ∑ t, (L.row ᵥ* L.μ u) t * coeff w (L.stateSeries t) := by
  rw [coeff_toSeries, map_mul, ← mulVec_mulVec, dotProduct_mulVec]
  simp [dotProduct]

/-- The state series are the only family of series whose constant coefficients are the entries of
the final vector and which satisfies the recurrence
`TauCeti.WordSeries.LinearRepresentation.coeff_mul_stateSeries` for one-letter prefixes. -/
theorem stateSeries_unique {F : σ → WordSeries ι R} (h₁ : ∀ s, constantCoeff (F s) = L.col s)
    (h : ∀ i w s, coeff (.of i * w) (F s) = ∑ t, L.μ (.of i) s t * coeff w (F t)) :
    L.stateSeries = F := by
  ext s w
  induction w using FreeMonoid.inductionOn' generalizing s with
  | one => simp only [← constantCoeff_apply, constantCoeff_stateSeries, h₁]
  | of_mul i w ih => simp only [coeff_mul_stateSeries, h, ih]

end LinearRepresentation

/-- A word series is recognizable when it is the series of a linear representation with finitely
many states. The states are taken in `Type`; by `LinearRepresentation.isRecognizable_toSeries`
this is no restriction. -/
def IsRecognizable (f : WordSeries ι R) : Prop :=
  ∃ (σ : Type) (_ : Fintype σ) (_ : DecidableEq σ) (L : LinearRepresentation ι R σ),
    L.toSeries = f

variable {f g : WordSeries ι R}

theorem isRecognizable_def : IsRecognizable f ↔
    ∃ (σ : Type) (_ : Fintype σ) (_ : DecidableEq σ) (L : LinearRepresentation ι R σ),
      L.toSeries = f := Iff.rfl

/-- Let `F` be a finite family of series such that, for every letter `i`, deleting `i` from the
front of the words turns each member into the left linear combination of `F` given by the
corresponding row of the matrix `M i`. Then every left linear combination of `F` is
recognizable. -/
theorem isRecognizable_of_forall_coeff_of_mul [Fintype σ] (F : σ → WordSeries ι R)
    (M : ι → Matrix σ σ R)
    (hF : ∀ i w s, coeff (.of i * w) (F s) = ∑ t, M i s t * coeff w (F t)) (a : σ → R)
    (hf : ∀ w, coeff w f = ∑ s, a s * coeff w (F s)) : IsRecognizable f := by
  let e := Fintype.equivFin σ
  let L : LinearRepresentation ι R (Fin (Fintype.card σ)) :=
    { μ := FreeMonoid.lift fun i => (M i).submatrix e.symm e.symm
      row := a ∘ e.symm
      col := fun s => constantCoeff (F (e.symm s)) }
  have hL : L.stateSeries = F ∘ e.symm := L.stateSeries_unique (fun _ => rfl) fun i w s => by
    simp [L, hF, ← e.symm.sum_comp]
  refine ⟨_, _, _, L, ?_⟩
  ext w
  rw [L.coeff_toSeries_eq_sum, hL, hf, ← e.symm.sum_comp]
  simp [L]

/-- The series of a linear representation is recognizable, whatever the universe of its states. -/
@[simp] theorem LinearRepresentation.isRecognizable_toSeries [Fintype σ] [DecidableEq σ]
    (L : LinearRepresentation ι R σ) : IsRecognizable L.toSeries :=
  isRecognizable_of_forall_coeff_of_mul L.stateSeries _ (fun i => L.coeff_mul_stateSeries (.of i))
    L.row L.coeff_toSeries_eq_sum

/-- The series of each state of a linear representation is recognizable. -/
@[simp] theorem LinearRepresentation.isRecognizable_stateSeries [Fintype σ] [DecidableEq σ]
    (L : LinearRepresentation ι R σ) (s : σ) : IsRecognizable (L.stateSeries s) :=
  isRecognizable_of_forall_coeff_of_mul L.stateSeries _ (fun i => L.coeff_mul_stateSeries (.of i))
    (Pi.single s 1) (by simp [Pi.single_apply])

/-- Recognizability only depends on the coefficients of the nonempty words. -/
theorem isRecognizable_congr (h : ∀ w ≠ 1, coeff w f = coeff w g) :
    IsRecognizable f ↔ IsRecognizable g := by
  suffices H : ∀ {f g : WordSeries ι R}, (∀ w ≠ 1, coeff w f = coeff w g) →
      IsRecognizable f → IsRecognizable g from ⟨H h, H fun w hw => (h w hw).symm⟩
  rintro _ g h ⟨σ, _, _, L, rfl⟩
  -- The states are those of `L` and one more, whose series is `g`.
  refine isRecognizable_of_forall_coeff_of_mul (Sum.elim L.stateSeries fun _ : Unit => g)
    (fun i => fromBlocks (L.μ (.of i)) 0 (replicateRow Unit (L.row ᵥ* L.μ (.of i))) 0)
    (fun i w s => ?_) (Sum.elim 0 1) (by simp)
  cases s with
  | inl s => simpa using L.coeff_mul_stateSeries (.of i) w s
  | inr s => simpa [h (.of i * w)] using L.coeff_mul_toSeries (.of i) w

/-- A series is recognizable if and only if some linear representation gives its coefficients at
the nonempty words. -/
theorem isRecognizable_iff_forall_ne_one : IsRecognizable f ↔
    ∃ (σ : Type) (_ : Fintype σ) (_ : DecidableEq σ) (L : LinearRepresentation ι R σ),
      ∀ w ≠ 1, coeff w L.toSeries = coeff w f :=
  ⟨fun ⟨σ, _, _, L, h⟩ => ⟨σ, _, _, L, fun _ _ => by rw [h]⟩,
    fun ⟨_, _, _, L, h⟩ => (isRecognizable_congr h).1 L.isRecognizable_toSeries⟩

/-- Adding a constant does not change whether a series is recognizable. -/
@[simp] theorem isRecognizable_add_C_iff (r : R) :
    IsRecognizable (f + C r) ↔ IsRecognizable f :=
  isRecognizable_congr fun w hw => by simp [hw]

/-- A series whose coefficients vanish at all words of length at least two is recognizable. The
alphabet may be infinite, and infinitely many letters may have a nonzero coefficient. -/
theorem isRecognizable_of_forall_one_lt_length (hf : ∀ w, 1 < w.toList.length → coeff w f = 0) :
    IsRecognizable f := by
  refine isRecognizable_of_forall_coeff_of_mul ![f, 1]
    (fun i => !![0, coeff (.of i) f; 0, 0]) (fun i w s => ?_) ![1, 0] (by simp)
  fin_cases s
  · rcases eq_or_ne w 1 with rfl | hw
    · simp
    · have h : coeff (.of i * w) f = 0 := hf _ <| by
        simpa [List.length_pos_iff, FreeMonoid.ext_iff] using hw
      simp [h, hw]
  · simp

/-- The zero series is recognizable. -/
@[simp] theorem isRecognizable_zero : IsRecognizable (0 : WordSeries ι R) :=
  isRecognizable_of_forall_one_lt_length (by simp)

/-- Constant series are recognizable. -/
@[simp] theorem isRecognizable_C (r : R) : IsRecognizable (C r : WordSeries ι R) := by
  simpa using isRecognizable_add_C_iff (f := (0 : WordSeries ι R)) r

@[simp] theorem isRecognizable_one : IsRecognizable (1 : WordSeries ι R) := by
  simpa using isRecognizable_C (ι := ι) (1 : R)

/-- The series of a letter is recognizable. -/
@[simp] theorem isRecognizable_X (i : ι) : IsRecognizable (X i : WordSeries ι R) :=
  isRecognizable_of_forall_one_lt_length fun w hw => by
    have h : w ≠ .of i := by rintro rfl; simp at hw
    simp [h]

namespace IsRecognizable

/-- Sums of recognizable series are recognizable. -/
theorem add (hf : IsRecognizable f) (hg : IsRecognizable g) : IsRecognizable (f + g) := by
  obtain ⟨σ, _, _, L, rfl⟩ := hf
  obtain ⟨τ, _, _, L', rfl⟩ := hg
  refine isRecognizable_of_forall_coeff_of_mul (Sum.elim L.stateSeries L'.stateSeries)
    (fun i => fromBlocks (L.μ (.of i)) 0 0 (L'.μ (.of i))) (fun i w s => ?_)
    (Sum.elim L.row L'.row) (by simp [L.coeff_toSeries_eq_sum, L'.coeff_toSeries_eq_sum])
  cases s with
  | inl s => simpa using L.coeff_mul_stateSeries (.of i) w s
  | inr t => simpa using L'.coeff_mul_stateSeries (.of i) w t

/-- Finite sums of recognizable series are recognizable. -/
theorem sum {κ : Type*} {s : Finset κ} {F : κ → WordSeries ι R}
    (hF : ∀ k ∈ s, IsRecognizable (F k)) : IsRecognizable (∑ k ∈ s, F k) :=
  Finset.sum_induction _ _ (fun _ _ => add) isRecognizable_zero hF

/-- Products of recognizable series are recognizable. -/
theorem mul (hf : IsRecognizable f) (hg : IsRecognizable g) : IsRecognizable (f * g) := by
  obtain ⟨σ, _, _, L, rfl⟩ := hf
  obtain ⟨τ, _, _, L', rfl⟩ := hg
  -- The states are the products `L.stateSeries s * g` and the state series of `g`.
  refine isRecognizable_of_forall_coeff_of_mul
    (Sum.elim (fun s => L.stateSeries s * L'.toSeries) L'.stateSeries)
    (fun i => fromBlocks (L.μ (.of i)) (vecMulVec L.col (L'.row ᵥ* L'.μ (.of i))) 0 (L'.μ (.of i)))
    (fun i w s => ?_) (Sum.elim L.row 0) (fun w => ?_)
  · cases s with
    | inl s =>
      have h := coeff_mul_eq_sum_of_coeff_eq_sum
        (f := WordSeries.mk fun u => coeff (.of i * u) (L.stateSeries s))
        (fun u => (coeff_mk ..).trans (L.coeff_mul_stateSeries (.of i) u s)) L'.toSeries w
      simp only [coeff_mul _ (WordSeries.mk _), coeff_mk] at h
      rw [Sum.elim_inl, coeff_mul, FreeMonoid.sum_mulAntidiagonal_of_mul, h,
        L'.coeff_mul_toSeries, add_comm]
      simp [Finset.mul_sum, mul_assoc, vecMulVec_apply]
    | inr t => simpa using L'.coeff_mul_stateSeries (.of i) w t
  · simpa using coeff_mul_eq_sum_of_coeff_eq_sum L.coeff_toSeries_eq_sum L'.toSeries w

/-- Powers of recognizable series are recognizable. -/
theorem pow (hf : IsRecognizable f) (n : ℕ) : IsRecognizable (f ^ n) := by
  induction n with
  | zero => simp
  | succ n ih => exact pow_succ f n ▸ ih.mul hf

/-- Scalar multiples of recognizable series are recognizable. -/
theorem smul {S : Type*} [Semiring S] [Module S R] [IsScalarTower S R R] (hf : IsRecognizable f)
    (r : S) : IsRecognizable (r • f) := by
  have h : r • f = C (r • 1) * f := by ext; simp
  exact h ▸ (isRecognizable_C _).mul hf

/-- Negatives of recognizable series are recognizable. -/
theorem neg {R : Type*} [Ring R] {f : WordSeries ι R} (hf : IsRecognizable f) :
    IsRecognizable (-f) :=
  neg_one_smul R f ▸ hf.smul (-1 : R)

/-- Differences of recognizable series are recognizable. -/
theorem sub {R : Type*} [Ring R] {f g : WordSeries ι R} (hf : IsRecognizable f)
    (hg : IsRecognizable g) : IsRecognizable (f - g) :=
  sub_eq_add_neg f g ▸ hf.add hg.neg

end IsRecognizable

/-- Series supported on one word are recognizable. -/
@[simp] theorem isRecognizable_monomial (w : FreeMonoid ι) (r : R) :
    IsRecognizable (monomial w r) := by
  have h : monomial w r = C r * (w.toList.map X).prod := by ext; simp [list_prod_X]
  exact h ▸ (isRecognizable_C r).mul
    (List.prod_induction _ (fun _ _ => .mul) isRecognizable_one (by simp))

end TauCeti.WordSeries
