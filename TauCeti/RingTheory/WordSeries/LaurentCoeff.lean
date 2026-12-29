/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.RingTheory.HahnSeries.Summable
public import TauCeti.Algebra.FreeMonoid.ToFreeGroup
public import TauCeti.RingTheory.WordSeries.Polynomial
import TauCeti.Data.Finsupp.Fiber
import TauCeti.RingTheory.HahnSeries.Summable

/-!
# Laurent coefficients of word series

Let `f` be a series in the noncommuting letters `x_a = inl a` and `y_a = inr a`, for `a` in a
type `A`. Setting `y_a = x_a⁻¹` turns each word into an element of the free group on `A`, its value
under `FreeMonoid.toFreeGroup`. The coefficient of `u : FreeGroup A` in the specialization
`f(X, X⁻¹)` should be the sum of the coefficients of the words that reduce to `u`. There are
infinitely many of them when `A` is nonempty, so this sum need not make sense.

The coefficients of `f` lie in a commutative semiring `S` mapped to the Hahn series `R⟦Γ⟧`, such as
the rational functions `K(t)` inside the Laurent series `K((t))`. The relation
`TauCeti.WordSeries.HasLaurentCoeff f u z` says that the coefficients of the words that reduce
to `u` form a summable family of Hahn series, and that its formal sum is `z`.

## Main definitions

* `TauCeti.WordSeries.HasLaurentCoeff f u z`: the coefficient of `u` in `f(X, X⁻¹)` is defined and
  equal to `z`.

## Main results

* `TauCeti.WordSeries.HasLaurentCoeff.unique`: a series has at most one coefficient at `u`.
* `TauCeti.WordSeries.HasLaurentCoeff.add`, `TauCeti.WordSeries.HasLaurentCoeff.smul`: the
  coefficient at `u` is linear in the series.
* `TauCeti.WordSeries.hasLaurentCoeff_ofFreeAlgebra`: every coefficient of a polynomial is defined.
  It is the coefficient of the image of the polynomial in the group algebra of the free group.
  `TauCeti.WordSeries.finsum_coeff_ofFreeAlgebra` is the corresponding finite sum.
* `TauCeti.WordSeries.hasLaurentCoeff_monomial_one_mul_iff`,
  `TauCeti.WordSeries.HasLaurentCoeff.monomial_mul`: multiplying a series on the left by a
  word `v` turns its coefficient at `u` into the coefficient at the value of `v` times `u`.

## References

* R. P. Stanley, *Enumerative Combinatorics, Volume 2*, Cambridge University Press, 1999,
  Section 6.7, pp. 209-210.
* C. Defant, https://github.com/AxiomMath/EnumerativeCombinatorics, commit
  21382f1a5df31de0b713e59fd2bd0f8318cd6bfa (Apache-2.0). In the namespace
  `EnumerativeCombinatorics`, the definition is adapted from `IsLaurentSpecializable` in
  `EnumerativeCombinatorics/Definitions.lean`, for one element `u` and with the sum as an argument.
  The statements on polynomials and on multiplication by a word are adapted from
  `isLaurentSpecializable_of_mem_polynomials` and `exists_summableFamily_wordsOver_one_ofWord_mul`
  in `EnumerativeCombinatorics/NoncommutativeSeries/Diagonal.lean`. The finite sum
  `TauCeti.WordSeries.finsum_coeff_ofFreeAlgebra` is a step in the proof of
  `exists_summableFamily_wordsOver_ringInverse_one_sub_X_smul` in
  `EnumerativeCombinatorics/NoncommutativeSeries/LaurentPolynomialPowers.lean`.
-/

public section

open FreeAlgebra (basisFreeMonoid)
open FreeMonoid (toFreeGroup)
open HahnSeries

namespace TauCeti.WordSeries

variable {Γ R S A : Type*} [AddCommMonoid Γ] [PartialOrder Γ] [IsOrderedCancelAddMonoid Γ]

section Semiring

variable [Semiring R] [CommSemiring S] [Algebra S R⟦Γ⟧]
variable {f g : WordSeries (A ⊕ A) S} {u : FreeGroup A} {z z' : R⟦Γ⟧}

/-- `HasLaurentCoeff f u z` says that the coefficient of `u` in `f(X, X⁻¹)` is defined and equal to
`z`: the coefficients of the words that reduce to `u`, read in `R⟦Γ⟧`, form a summable family with
formal sum `z`. -/
def HasLaurentCoeff (f : WordSeries (A ⊕ A) S) (u : FreeGroup A) (z : R⟦Γ⟧) : Prop :=
  ∃ s : SummableFamily Γ R {w : FreeMonoid (A ⊕ A) // toFreeGroup w = u},
    (∀ w, s w = algebraMap S R⟦Γ⟧ (coeff w.val f)) ∧ s.hsum = z

/-- The defining property of `HasLaurentCoeff`, in terms of a summable family. -/
theorem hasLaurentCoeff_iff :
    HasLaurentCoeff f u z ↔
      ∃ s : SummableFamily Γ R {w : FreeMonoid (A ⊕ A) // toFreeGroup w = u},
        (∀ w, s w = algebraMap S R⟦Γ⟧ (coeff w.val f)) ∧ s.hsum = z :=
  .rfl

namespace HasLaurentCoeff

/-- A word series has at most one coefficient at a given element of the free group. -/
theorem unique (h : HasLaurentCoeff f u z) (h' : HasLaurentCoeff f u z') : z = z' := by
  obtain ⟨s, hs, rfl⟩ := h
  obtain ⟨t, ht, rfl⟩ := h'
  rw [SummableFamily.ext fun w => (hs w).trans (ht w).symm]

/-- The coefficient at `u` is additive. -/
theorem add (h : HasLaurentCoeff f u z) (h' : HasLaurentCoeff g u z') :
    HasLaurentCoeff (f + g) u (z + z') := by
  obtain ⟨s, hs, rfl⟩ := h
  obtain ⟨t, ht, rfl⟩ := h'
  exact ⟨s + t, fun w => by simp [hs, ht], SummableFamily.hsum_add⟩

/-- The coefficient at `u` commutes with multiplication by a scalar. -/
theorem smul (r : S) (h : HasLaurentCoeff f u z) : HasLaurentCoeff (r • f) u (r • z) := by
  obtain ⟨s, hs, rfl⟩ := h
  exact ⟨algebraMap S R⟦Γ⟧ r • s, fun w => by simp [hs, of_symm_smul_of_eq_mul],
    by rw [SummableFamily.hsum_smul, Algebra.smul_def]⟩

end HasLaurentCoeff

/-- Every coefficient of the zero series is zero. -/
@[simp] theorem hasLaurentCoeff_zero (u : FreeGroup A) :
    HasLaurentCoeff (0 : WordSeries (A ⊕ A) S) u (0 : R⟦Γ⟧) :=
  ⟨0, by simp, SummableFamily.hsum_zero⟩

/-- The monomial of a word `w` with coefficient `r` has the coefficient `r` at the value of `w`, and
`0` at every other element of the free group. -/
theorem hasLaurentCoeff_monomial (w : FreeMonoid (A ⊕ A)) (r : S) (u : FreeGroup A)
    [Decidable (toFreeGroup w = u)] :
    HasLaurentCoeff (monomial w r) u
      (if toFreeGroup w = u then algebraMap S R⟦Γ⟧ r else 0) := by
  classical
  split_ifs with h
  · refine ⟨.single ⟨w, h⟩ (algebraMap S R⟦Γ⟧ r), fun v => ?_, SummableFamily.hsum_single _ _⟩
    simp [Pi.single_apply, Subtype.ext_iff, apply_ite (algebraMap S R⟦Γ⟧)]
  · refine ⟨0, fun v => ?_, SummableFamily.hsum_zero⟩
    have hv : v.val ≠ w := fun hv => h (hv ▸ v.property)
    simp [hv]

/-- The coefficient at `u` of the product of a word `v` and a series is the coefficient of the
series at `g⁻¹ u`, where `g` is the value of `v`. One is defined exactly when the other is. -/
@[simp] theorem hasLaurentCoeff_monomial_one_mul_iff (v : FreeMonoid (A ⊕ A)) :
    HasLaurentCoeff (monomial v 1 * f) u z ↔ HasLaurentCoeff f ((toFreeGroup v)⁻¹ * u) z := by
  -- Left multiplication by `v` embeds the words that reduce to `v⁻¹ u` in those that reduce to `u`.
  let e : {w // toFreeGroup w = (toFreeGroup v)⁻¹ * u} ↪ {w // toFreeGroup w = u} :=
    (mulLeftEmbedding v).subtypeMap fun w hw => by simp [hw]
  have he (w) : coeff (e w).val (monomial v 1 * f) = coeff w.val f := by
    simp [e, Function.Embedding.subtypeMap]
  have he' (w) (hw : w ∉ Set.range e) : coeff w.val (monomial v 1 * f) = 0 := by
    refine coeff_monomial_mul_of_not_dvd (fun ⟨w', hw'⟩ => hw ?_) 1 f
    have h := w.property
    rw [hw', map_mul, ← eq_inv_mul_iff_mul_eq] at h
    exact ⟨⟨w', h⟩, Subtype.ext hw'.symm⟩
  constructor
  · rintro ⟨s, hs, rfl⟩
    refine ⟨s.comapDomain e, fun w => by rw [SummableFamily.comapDomain_apply, hs, he],
      s.hsum_comapDomain e fun w hw => by rw [hs, he' w hw, map_zero]⟩
  · rintro ⟨s, hs, rfl⟩
    refine ⟨s.embDomain e, fun w => ?_, s.hsum_embDomain e⟩
    by_cases hw : w ∈ Set.range e
    · obtain ⟨w, rfl⟩ := hw
      rw [SummableFamily.embDomain_image, hs, he]
    · rw [SummableFamily.embDomain_of_notMem_range _ _ hw, he' w hw, map_zero]

/-- Multiplying a series on the left by the monomial of a word `v` with coefficient `r` turns the
coefficient `z` at `u` into the coefficient `r • z` at the value of `v` times `u`. -/
theorem HasLaurentCoeff.monomial_mul (h : HasLaurentCoeff f u z) (v : FreeMonoid (A ⊕ A)) (r : S) :
    HasLaurentCoeff (monomial v r * f) (toFreeGroup v * u) (r • z) := by
  have hr : r • (monomial v 1 : WordSeries (A ⊕ A) S) = monomial v r := by
    ext w
    simp
  rw [← hr, smul_mul_assoc]
  exact .smul r (by simpa using h)

/-- The coefficients of a polynomial at the words that reduce to `u` add up to the coefficient at
`u` of its image in the group algebra of the free group. -/
theorem finsum_coeff_ofFreeAlgebra (p : FreeAlgebra S (A ⊕ A)) (u : FreeGroup A) :
    ∑ᶠ w : {w // toFreeGroup w = u}, coeff w.val (ofFreeAlgebra S (A ⊕ A) p) =
      (MonoidAlgebra.mapDomainAlgHom S S toFreeGroup
        (FreeAlgebra.equivMonoidAlgebraFreeMonoid p)).coeff u := by
  rw [finsum_subtype_eq_finsum_cond (f := fun w => coeff w _) (toFreeGroup · = u)]
  simp [Finsupp.mapDomain_apply_eq_finsum, basisFreeMonoid]

/-- The coefficients of a polynomial in the letters `x_a` and `y_a` are always defined. They are
those of its image in the group algebra of the free group, where each word is sent to its value. -/
theorem hasLaurentCoeff_ofFreeAlgebra (p : FreeAlgebra S (A ⊕ A)) (u : FreeGroup A) :
    HasLaurentCoeff (ofFreeAlgebra S (A ⊕ A) p) u (algebraMap S R⟦Γ⟧
      ((MonoidAlgebra.mapDomainAlgHom S S toFreeGroup
        (FreeAlgebra.equivMonoidAlgebraFreeMonoid p)).coeff u)) := by
  classical
  induction (basisFreeMonoid S (A ⊕ A)).mem_span p using Submodule.span_induction with
  | mem p hp =>
    obtain ⟨w, rfl⟩ := hp
    rw [ofFreeAlgebra_basisFreeMonoid]
    simpa [basisFreeMonoid, Finsupp.single_apply, apply_ite (algebraMap S R⟦Γ⟧),
      eq_comm (a := u), -basisFreeMonoid_apply] using
      hasLaurentCoeff_monomial (R := R) (Γ := Γ) w (1 : S) u
  | zero => simp
  | add p q _ _ hp hq =>
    simpa only [map_add, MonoidAlgebra.coeff_add, add_apply] using hp.add hq
  | smul r p _ hp =>
    simpa only [map_smul, MonoidAlgebra.coeff_smul, smul_apply, smul_eq_mul, map_mul,
      ← Algebra.smul_def] using hp.smul r

/-- Every coefficient of a polynomial is defined. -/
theorem exists_hasLaurentCoeff_ofFreeAlgebra (p : FreeAlgebra S (A ⊕ A)) (u : FreeGroup A) :
    ∃ z : R⟦Γ⟧, HasLaurentCoeff (ofFreeAlgebra S (A ⊕ A) p) u z :=
  ⟨_, hasLaurentCoeff_ofFreeAlgebra p u⟩

end Semiring

section Ring

variable [Ring R] [CommRing S] [Algebra S R⟦Γ⟧]
variable {f g : WordSeries (A ⊕ A) S} {u : FreeGroup A} {z z' : R⟦Γ⟧}

namespace HasLaurentCoeff

/-- The coefficient at `u` commutes with negation. -/
theorem neg (h : HasLaurentCoeff f u z) : HasLaurentCoeff (-f) u (-z) := by
  simpa using h.smul (-1)

/-- The coefficient at `u` commutes with subtraction. -/
theorem sub (h : HasLaurentCoeff f u z) (h' : HasLaurentCoeff g u z') :
    HasLaurentCoeff (f - g) u (z - z') := by
  simpa only [sub_eq_add_neg] using h.add h'.neg

end HasLaurentCoeff

end Ring

end TauCeti.WordSeries
