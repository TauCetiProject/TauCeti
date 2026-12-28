/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RingTheory.WordSeries.Basic

/-!
# Left quotients of word series

The left quotient `u⁻¹ f` of a series `f` in noncommuting letters by a word `u` has the coefficient
of `f` at `u v` as its coefficient at `v`. It is the analogue for series of Mathlib's
`Language.leftQuotient`. The left quotients of `f` are the rows of the Hankel matrix
`(u, v) ↦ ⟨f, u v⟩` of `f`, and finiteness properties of them characterize recognizable series.

Left quotients are linear for the left action of the coefficients. The left quotient by a letter is
a twisted derivation, which gives formulas for products and inverses.

## Main definitions

* `TauCeti.WordSeries.leftQuotient`: the left quotient by a word, as a linear map.

## Main results

* `TauCeti.WordSeries.leftQuotient_mul`: left quotients by `u v` are iterated left quotients.
* `TauCeti.WordSeries.leftQuotient_of_mul`, `TauCeti.WordSeries.leftQuotient_of_inverse`: the left
  quotients by a letter of a product and of an inverse.
* `TauCeti.WordSeries.span_range_leftQuotient_le`: the span of the left quotients of `f` is
  contained in every submodule which contains `f` and is stable under left quotients by letters. By
  `TauCeti.WordSeries.mem_span_range_leftQuotient` and
  `TauCeti.WordSeries.span_range_leftQuotient_le_comap` it is itself such a submodule.

## References

* J. Berstel, C. Reutenauer, *Noncommutative Rational Series with Applications*, Cambridge
  University Press, 2011, Chapters 1 and 2.
-/

public section

noncomputable section

namespace TauCeti.WordSeries

open scoped Ring

variable {ι R : Type*}

section Semiring

variable [Semiring R]

/-- The left quotient `u⁻¹ f` of a series `f` by a word `u`, with coefficient `⟨f, u v⟩` at `v`. -/
def leftQuotient (u : FreeMonoid ι) : WordSeries ι R →ₗ[R] WordSeries ι R where
  toFun f := mk fun v => coeff (u * v) f
  map_add' f g := by ext; simp
  map_smul' r f := by ext; simp

@[simp] theorem coeff_leftQuotient (u v : FreeMonoid ι) (f : WordSeries ι R) :
    coeff v (leftQuotient u f) = coeff (u * v) f := coeff_mk ..

@[simp] theorem constantCoeff_leftQuotient (u : FreeMonoid ι) (f : WordSeries ι R) :
    constantCoeff (leftQuotient u f) = coeff u f := by
  simp [constantCoeff_apply]

@[simp] theorem leftQuotient_one (f : WordSeries ι R) : leftQuotient 1 f = f := by
  ext; simp

/-- The left quotient by `u v` is the left quotient by `v` of the left quotient by `u`. -/
theorem leftQuotient_mul (u v : FreeMonoid ι) (f : WordSeries ι R) :
    leftQuotient (u * v) f = leftQuotient v (leftQuotient u f) := by
  ext; simp [mul_assoc]

@[simp] theorem leftQuotient_monomial_mul (u : FreeMonoid ι) (r : R) (f : WordSeries ι R) :
    leftQuotient u (monomial u r * f) = r • f := by
  ext; simp

@[simp] theorem leftQuotient_monomial (u v : FreeMonoid ι) (r : R) :
    leftQuotient u (monomial (u * v) r) = monomial v r := by
  simpa using leftQuotient_monomial_mul u 1 (monomial v r)

@[simp] theorem leftQuotient_of_C (i : ι) (r : R) :
    leftQuotient (.of i) (C r : WordSeries ι R) = 0 := by
  ext; simp

@[simp] theorem leftQuotient_of_one (i : ι) :
    leftQuotient (.of i) (1 : WordSeries ι R) = 0 := by
  ext; simp

open Classical in
@[simp] theorem leftQuotient_of_X (i j : ι) :
    leftQuotient (.of i) (X j : WordSeries ι R) = if i = j then 1 else 0 := by
  ext w
  by_cases h : i = j <;> simp [h, FreeMonoid.ext_iff]

/-- The product rule: `x⁻¹ (f g) = (x⁻¹ f) g + ⟨f, 1⟩ x⁻¹ g` for a letter `x`. -/
theorem leftQuotient_of_mul (i : ι) (f g : WordSeries ι R) :
    leftQuotient (.of i) (f * g) =
      leftQuotient (.of i) f * g + constantCoeff f • leftQuotient (.of i) g := by
  ext w
  simp [coeff_mul, FreeMonoid.sum_mulAntidiagonal_of_mul, constantCoeff_apply, add_comm]

section Span

variable {f : WordSeries ι R}

/-- If the coefficients at `u w` of each member of a finite family are a left linear combination of
the coefficients at `w` of the family, then the left span of the family is stable under the left
quotient by `u`. -/
theorem span_range_le_comap_leftQuotient {κ : Type*} [Fintype κ] {F : κ → WordSeries ι R}
    {u : FreeMonoid ι} {M : κ → κ → R}
    (hF : ∀ w k, coeff (u * w) (F k) = ∑ l, M k l * coeff w (F l)) :
    Submodule.span R (Set.range F) ≤
      (Submodule.span R (Set.range F)).comap (leftQuotient u) :=
  Submodule.span_le.2 <| Set.range_subset_iff.2 fun k =>
    mem_span_range_iff_exists_coeff.2
      ⟨M k, fun w => (coeff_leftQuotient ..).trans (hF w k)⟩

/-- The span of the left quotients of `f` contains `f`. -/
theorem mem_span_range_leftQuotient (f : WordSeries ι R) :
    f ∈ Submodule.span R (Set.range fun u => leftQuotient u f) :=
  Submodule.subset_span ⟨1, leftQuotient_one f⟩

/-- The span of the left quotients of `f` is stable under left quotients. -/
theorem span_range_leftQuotient_le_comap (f : WordSeries ι R) (u : FreeMonoid ι) :
    Submodule.span R (Set.range fun v => leftQuotient v f) ≤
      (Submodule.span R (Set.range fun v => leftQuotient v f)).comap (leftQuotient u) :=
  Submodule.span_le.2 <| Set.range_subset_iff.2 fun v =>
    Submodule.subset_span ⟨v * u, leftQuotient_mul v u f⟩

/-- A submodule which contains `f` and is stable under left quotients by letters contains the span
of the left quotients of `f`. -/
theorem span_range_leftQuotient_le {V : Submodule R (WordSeries ι R)}
    (hV : ∀ i, V ≤ V.comap (leftQuotient (.of i))) (hf : f ∈ V) :
    Submodule.span R (Set.range fun u => leftQuotient u f) ≤ V := by
  refine Submodule.span_le.2 (Set.range_subset_iff.2 fun u => ?_)
  induction u using FreeMonoid.inductionOn' generalizing f with
  | one => simpa using hf
  | of_mul i u ih => simpa only [leftQuotient_mul] using ih (hV i hf)

/-- If `V` is stable under the left quotient by a letter, then so is `V g + W`, provided that it
contains the left quotients by this letter of `g` and of the members of `W`. -/
theorem map_mulRight_sup_le_comap_leftQuotient {V W : Submodule R (WordSeries ι R)}
    {g : WordSeries ι R} {i : ι} (hV : V ≤ V.comap (leftQuotient (.of i)))
    (hg : leftQuotient (.of i) g ∈ V.map (LinearMap.mulRight R g) ⊔ W)
    (hW : W ≤ (V.map (LinearMap.mulRight R g) ⊔ W).comap (leftQuotient (.of i))) :
    V.map (LinearMap.mulRight R g) ⊔ W ≤
      (V.map (LinearMap.mulRight R g) ⊔ W).comap (leftQuotient (.of i)) := by
  refine sup_le (Submodule.map_le_iff_le_comap.2 fun h hh => ?_) hW
  rw [Submodule.mem_comap, Submodule.mem_comap, LinearMap.mulRight_apply, leftQuotient_of_mul]
  exact add_mem (Submodule.mem_sup_left (Submodule.mem_map_of_mem (hV hh)))
    (Submodule.smul_mem _ (constantCoeff h) hg)

end Span

end Semiring

/-- The left quotient of an inverse by a letter `x` is `x⁻¹ (f⁻¹) = -⟨f, 1⟩⁻¹ (x⁻¹ f) f⁻¹`. If `f`
is not a unit, both sides are `0`. -/
theorem leftQuotient_of_inverse [Ring R] (i : ι) (f : WordSeries ι R) :
    leftQuotient (.of i) f⁻¹ʳ =
      -((constantCoeff f)⁻¹ʳ • (leftQuotient (.of i) f * f⁻¹ʳ)) := by
  by_cases hf : IsUnit f
  · have h := leftQuotient_of_mul i f f⁻¹ʳ
    rw [Ring.mul_inverse_cancel f hf, leftQuotient_of_one] at h
    rw [← smul_neg, ← eq_neg_of_add_eq_zero_right h.symm, smul_smul,
      Ring.inverse_mul_cancel _ (hf.map constantCoeff), one_smul]
  · simp [Ring.inverse_non_unit f hf]

end TauCeti.WordSeries
