/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RingTheory.WordSeries.LeftQuotient
public import Mathlib.RingTheory.Finiteness.Basic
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

* `TauCeti.WordSeries.isRecognizable_iff_exists_fg`: a series is recognizable exactly when it lies
  in a finitely generated left module of series which is stable under left quotients by letters.
* `TauCeti.WordSeries.isRecognizable_of_forall_coeff_of_mul`: a left linear combination of a
  finite family of series is recognizable as soon as, for every letter, deleting this letter from
  the front of the words turns each member into a left linear combination of the family.
* `TauCeti.WordSeries.isRecognizable_congr`: recognizability only depends on the coefficients of
  the nonempty words.
* `TauCeti.WordSeries.isRecognizable_iff_forall_ne_one`: a series is recognizable exactly when some
  linear representation gives its coefficients at the nonempty words.
* `TauCeti.WordSeries.isRecognizable_of_forall_one_lt_length`: a series without terms of degree at
  least two, possibly with infinitely many letters, is recognizable.
* `TauCeti.WordSeries.isRecognizable_mk_sum_map`: the series whose coefficients are the sums of the
  weights of the letters of the words is recognizable.
* `TauCeti.WordSeries.IsRecognizable.add`, `TauCeti.WordSeries.IsRecognizable.smul`,
  `TauCeti.WordSeries.IsRecognizable.mul`: closure under sums, scalar multiples and products.
* `TauCeti.WordSeries.IsRecognizable.inverse`: closure under inverses, over a ring.

## References

* R. P. Stanley, *Enumerative Combinatorics*, Vol. 2, Definition 6.5.3 and the proof of
  Theorem 6.5.7. The definition there only asks for the coefficients at the nonempty words; by
  `TauCeti.WordSeries.isRecognizable_iff_forall_ne_one` it gives the same series.
* J. Berstel, C. Reutenauer, *Noncommutative Rational Series with Applications*, Chapter 1, for
  the description of recognizable series by finitely generated submodules stable under deleting a
  first letter, `TauCeti.WordSeries.isRecognizable_iff_exists_fg`.
* The statements about constants, letters, sums, scalar multiples, products and inverses follow
  `EnumerativeCombinatorics/NoncommutativeSeries/Recognizable.lean` of
  AxiomMath/EnumerativeCombinatorics (Apache-2.0, by Colin Defant), commit
  `21382f1a5df31de0b713e59fd2bd0f8318cd6bfa`: the declarations
  `EnumerativeCombinatorics.NCPowerSeries.isRecognizable_add_algebraMap_iff`,
  `EnumerativeCombinatorics.NCPowerSeries.isRecognizable_of_fintype`,
  `EnumerativeCombinatorics.NCPowerSeries.isRecognizable_zero`,
  `EnumerativeCombinatorics.NCPowerSeries.isRecognizable_ofLetter`,
  `EnumerativeCombinatorics.NCPowerSeries.IsRecognizable.smul_add_smul`,
  `EnumerativeCombinatorics.NCPowerSeries.IsRecognizable.mul` and
  `EnumerativeCombinatorics.NCPowerSeries.IsRecognizable.inverse`. The block matrices for sums are
  adapted from there. `TauCeti.WordSeries.isRecognizable_of_forall_one_lt_length` generalizes
  `EnumerativeCombinatorics.NCPowerSeries.isRecognizable_sum_letters` of
  `EnumerativeCombinatorics/NoncommutativeSeries/InfiniteAlphabet.lean` in the same commit.
-/

public section

noncomputable section

open Matrix
open scoped Ring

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

/-- Let `F` be a finite family of series whose left span contains the left quotient by each letter
of each member. Then every series in this span has a linear representation whose states are the
indices of the family. -/
theorem LinearRepresentation.exists_toSeries_eq [Fintype σ] [DecidableEq σ]
    {F : σ → WordSeries ι R}
    (hF : ∀ i s, leftQuotient (.of i) (F s) ∈ Submodule.span R (Set.range F))
    (hf : f ∈ Submodule.span R (Set.range F)) :
    ∃ L : LinearRepresentation ι R σ, L.toSeries = f := by
  simp only [mem_span_range_iff_exists_coeff, coeff_leftQuotient] at hF hf
  choose M hM using hF
  obtain ⟨a, ha⟩ := hf
  let L : LinearRepresentation ι R σ :=
    { μ := FreeMonoid.lift fun i => .of (M i)
      row := a
      col := fun s => constantCoeff (F s) }
  have hL : L.stateSeries = F := L.stateSeries_unique (fun _ => rfl) fun i w s => by
    simp [L, hM]
  refine ⟨L, ?_⟩
  ext w
  rw [L.coeff_toSeries_eq_sum, hL, ha]

/-- A series is recognizable if and only if it lies in a finitely generated left module of series
which is stable under the left quotients by letters. -/
theorem isRecognizable_iff_exists_fg : IsRecognizable f ↔
    ∃ V : Submodule R (WordSeries ι R),
      V.FG ∧ (∀ i, V ≤ V.comap (leftQuotient (.of i))) ∧ f ∈ V := by
  constructor
  · rintro ⟨σ, _, _, L, rfl⟩
    exact ⟨Submodule.span R (Set.range L.stateSeries), Submodule.fg_span (Set.finite_range _),
      fun i => span_range_le_comap_leftQuotient (L.coeff_mul_stateSeries (.of i)),
      mem_span_range_iff_exists_coeff.2 ⟨_, L.coeff_toSeries_eq_sum⟩⟩
  · rintro ⟨V, hV, hi, hf⟩
    obtain ⟨n, F, rfl⟩ := Submodule.fg_iff_exists_fin_generating_family.1 hV
    exact ⟨_, _, _, LinearRepresentation.exists_toSeries_eq
      (fun i s => hi i (Submodule.subset_span ⟨s, rfl⟩)) hf⟩

/-- Let `F` be a finite family of series such that, for every letter `i`, deleting `i` from the
front of the words turns each member into the left linear combination of `F` given by the
corresponding row of the matrix `M i`. Then every left linear combination of `F` is
recognizable. -/
theorem isRecognizable_of_forall_coeff_of_mul [Fintype σ] (F : σ → WordSeries ι R)
    (M : ι → Matrix σ σ R)
    (hF : ∀ i w s, coeff (.of i * w) (F s) = ∑ t, M i s t * coeff w (F t)) (a : σ → R)
    (hf : ∀ w, coeff w f = ∑ s, a s * coeff w (F s)) : IsRecognizable f :=
  isRecognizable_iff_exists_fg.2 ⟨Submodule.span R (Set.range F),
    Submodule.fg_span (Set.finite_range F), fun i => span_range_le_comap_leftQuotient (hF i),
    mem_span_range_iff_exists_coeff.2 ⟨a, hf⟩⟩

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

/-- If every letter `i` is given a weight `φ i`, the series whose coefficient at a word is the sum
of the weights of its letters is recognizable. -/
@[simp] theorem isRecognizable_mk_sum_map (φ : ι → R) :
    IsRecognizable (mk fun w => (w.toList.map φ).sum) :=
  isRecognizable_of_forall_coeff_of_mul ![mk fun w => (w.toList.map φ).sum, mk 1]
    (fun i => !![1, φ i; 0, 1]) (fun i w s => by fin_cases s <;> simp [add_comm]) ![1, 0] (by simp)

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
  obtain ⟨V, hV, hVi, hfV⟩ := isRecognizable_iff_exists_fg.1 hf
  obtain ⟨W, hW, hWi, hgW⟩ := isRecognizable_iff_exists_fg.1 hg
  exact isRecognizable_iff_exists_fg.2 ⟨V.map (LinearMap.mulRight R g) ⊔ W, (hV.map _).sup hW,
    fun i => map_mulRight_sup_le_comap_leftQuotient (hVi i) (Submodule.mem_sup_right (hWi i hgW))
      ((hWi i).trans (Submodule.comap_mono le_sup_right)),
    Submodule.mem_sup_left (Submodule.mem_map_of_mem hfV)⟩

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

/-- The inverse of a recognizable series is recognizable. For a series which is not a unit this is
the statement that `0` is recognizable. -/
theorem inverse {R : Type*} [Ring R] {f : WordSeries ι R} (hf : IsRecognizable f) :
    IsRecognizable f⁻¹ʳ := by
  obtain ⟨V, hV, hi, hfV⟩ := isRecognizable_iff_exists_fg.1 hf
  have h (i : ι) :
      leftQuotient (.of i) f⁻¹ʳ ∈ V.map (LinearMap.mulRight R f⁻¹ʳ) ⊔ R ∙ f⁻¹ʳ := by
    rw [leftQuotient_of_inverse]
    exact neg_mem (Submodule.smul_mem _ _
      (Submodule.mem_sup_left (Submodule.mem_map_of_mem (hi i hfV))))
  exact isRecognizable_iff_exists_fg.2 ⟨V.map (LinearMap.mulRight R f⁻¹ʳ) ⊔ R ∙ f⁻¹ʳ,
    (hV.map _).sup (Submodule.fg_span_singleton _),
    fun i => map_mulRight_sup_le_comap_leftQuotient (hi i) (h i)
      ((Submodule.span_singleton_le_iff_mem _ _).2 (h i)),
    Submodule.mem_sup_right (Submodule.mem_span_singleton_self _)⟩

end IsRecognizable

/-- Series supported on one word are recognizable. -/
@[simp] theorem isRecognizable_monomial (w : FreeMonoid ι) (r : R) :
    IsRecognizable (monomial w r) := by
  have h : monomial w r = C r * (w.toList.map X).prod := by ext; simp [list_prod_X]
  exact h ▸ (isRecognizable_C r).mul
    (List.prod_induction _ (fun _ _ => .mul) isRecognizable_one (by simp))

end TauCeti.WordSeries
