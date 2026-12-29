/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RingTheory.WordSeries.Basic
public import Mathlib.Algebra.GradedMonoid
public import Mathlib.RingTheory.Ideal.Maps

/-!
# The degree filtration of word series

The `n`-th filtration ideal consists of series whose coefficients vanish on words of length
less than `n`. Multiplication adds filtration degrees, and the filtration is separated.
In particular, the `n`-th power of a series with zero constant coefficient vanishes in all
degrees below `n`. This is the finiteness property needed for formal substitution into such
series.

Products are continuous for this filtration: if the factors of two products agree below some
degree, so do the products, and each further factor without a constant term improves the degree by
one.

## References

* `TauCeti.WordSeries.coeff_mul_congr`, `TauCeti.WordSeries.list_prod_map_mem_filtration_length`
  and `TauCeti.WordSeries.coeff_list_prod_map_congr` generalize the lemmas
  `coeff_mul_eq_of_forall_length_lt`, `coeff_mul_eq_of_forall_length_lt_of_constantCoeff` and
  `coeff_lift_eq_of_forall_length_lt` of
  `EnumerativeCombinatorics/NoncommutativeSeries/ProperSystem.lean` in
  https://github.com/AxiomMath/EnumerativeCombinatorics, commit
  21382f1a5df31de0b713e59fd2bd0f8318cd6bfa, by Colin Defant (Apache-2.0).
-/

public section

noncomputable section

namespace TauCeti.WordSeries

variable {ι R : Type*} [Semiring R]

/-- Let `f` and `f'` agree below degree `m`, and `g` and `g'` below degree `n`. If `f` vanishes
below degree `a`, and `g` and `g'` vanish below degree `b`, then `f * g` and `f' * g'` agree below
the minimum of the degrees `m + b` and `a + n`. -/
theorem coeff_mul_congr {f f' g g' : WordSeries ι R} {a b m n : ℕ}
    (hf : ∀ w, w.toList.length < a → coeff w f = 0)
    (hg : ∀ w, w.toList.length < b → coeff w g = 0)
    (hg' : ∀ w, w.toList.length < b → coeff w g' = 0)
    (hff' : ∀ w, w.toList.length < m → coeff w f = coeff w f')
    (hgg' : ∀ w, w.toList.length < n → coeff w g = coeff w g')
    {w : FreeMonoid ι} (hm : w.toList.length < m + b) (hn : w.toList.length < a + n) :
    coeff w (f * g) = coeff w (f' * g') := by
  rw [coeff_mul, coeff_mul]
  refine Finset.sum_congr rfl fun p hp => ?_
  have hp := congrArg (fun v : FreeMonoid ι => v.toList.length)
    (Finset.mem_mulAntidiagonal.mp hp)
  simp only [FreeMonoid.toList_mul, List.length_append] at hp
  by_cases h₁ : p.1.toList.length < m
  · by_cases h₂ : p.2.toList.length < n
    · rw [hff' _ h₁, hgg' _ h₂]
    · rw [← hff' _ h₁, hf _ (by omega), zero_mul, zero_mul]
  · rw [hg _ (by omega), hg' _ (by omega), mul_zero, mul_zero]

/-- If the factors vanish below degrees `m` and `n`, their product vanishes below `m + n`. -/
theorem coeff_mul_eq_zero_of_length_lt {f g : WordSeries ι R} {m n : ℕ}
    (hf : ∀ w, w.toList.length < m → coeff w f = 0)
    (hg : ∀ w, w.toList.length < n → coeff w g = 0)
    {w : FreeMonoid ι} (hw : w.toList.length < m + n) : coeff w (f * g) = 0 := by
  simpa using coeff_mul_congr (f' := 0) (g' := 0) hf hg (by simp) (by simpa using hf)
    (by simpa using hg) hw hw

/-- The ideal of series vanishing on all words of length less than `n`. -/
def filtration (n : ℕ) : Ideal (WordSeries ι R) where
  carrier := {f | ∀ w, w.toList.length < n → coeff w f = 0}
  zero_mem' := by simp
  add_mem' hf hg w hw := by simp [hf w hw, hg w hw]
  smul_mem' a f hf w hw := by
    exact coeff_mul_eq_zero_of_length_lt (m := 0) (n := n) (by simp) hf (by simpa using hw)

@[simp] theorem mem_filtration (f : WordSeries ι R) (n : ℕ) :
    f ∈ filtration n ↔ ∀ w, w.toList.length < n → coeff w f = 0 := Iff.rfl

/-- Multiplication adds filtration degrees. -/
theorem mul_mem_filtration {f g : WordSeries ι R} {m n : ℕ}
    (hf : f ∈ filtration m) (hg : g ∈ filtration n) : f * g ∈ filtration (m + n) :=
  fun _ hw => coeff_mul_eq_zero_of_length_lt hf hg hw

/-- The degree filtration is decreasing. -/
theorem filtration_antitone : Antitone (filtration (ι := ι) (R := R)) := by
  intro m n h f hf w hw
  exact hf w (hw.trans_le h)

@[simp] theorem filtration_zero : filtration (ι := ι) (R := R) 0 = ⊤ := by
  ext f
  simp

/-- The degree filtration is multiplicative. -/
instance : SetLike.GradedMonoid (filtration (ι := ι) (R := R)) where
  one_mem := by simp
  mul_mem _ _ _ _ := mul_mem_filtration

/-- The filtration ideals are two-sided. -/
instance (n : ℕ) : (filtration (ι := ι) (R := R) n).IsTwoSided where
  mul_mem_of_left _ hf := mul_mem_filtration (n := 0) hf (by simp)

/-- The first filtration ideal is the augmentation ideal, the kernel of the constant
coefficient homomorphism. -/
theorem filtration_one : filtration (ι := ι) (R := R) 1 = RingHom.ker constantCoeff := by
  ext f
  simp only [mem_filtration, RingHom.mem_ker, constantCoeff_apply]
  constructor
  · intro hf
    exact hf 1 (by simp)
  · intro hf w hw
    have hw : w = 1 := by
      apply FreeMonoid.ext
      simpa using (List.length_eq_zero_iff.mp (by omega : w.toList.length = 0))
    simpa [hw] using hf

/-- The first filtration ideal consists of the series without constant term. -/
theorem mem_filtration_one {f : WordSeries ι R} : f ∈ filtration 1 ↔ constantCoeff f = 0 := by
  rw [filtration_one, RingHom.mem_ker]

/-- A series lying in every filtration ideal is zero. -/
theorem eq_zero_of_mem_filtration {f : WordSeries ι R} (hf : ∀ n, f ∈ filtration n) : f = 0 := by
  ext w
  simpa using hf (w.toList.length + 1) w (Nat.lt_succ_self _)

/-- The degree filtration is separated. -/
@[simp] theorem iInf_filtration : (⨅ n, filtration (ι := ι) (R := R) n) = ⊥ := by
  apply le_antisymm _ bot_le
  intro f hf
  exact (Submodule.mem_bot _).2 (eq_zero_of_mem_filtration (by simpa using hf))

/-- Powers multiply filtration degrees. -/
theorem pow_mem_filtration {f : WordSeries ι R} {m : ℕ} (hf : f ∈ filtration m) (n : ℕ) :
    f ^ n ∈ filtration (n * m) :=
  SetLike.pow_mem_graded n hf

/-- The `n`-th power of a series with zero constant coefficient has no terms below degree `n`.
This gives coefficientwise local finiteness for substitution by zero-constant series. -/
theorem coeff_pow_eq_zero_of_length_lt {f : WordSeries ι R} (hf : constantCoeff f = 0)
    {w : FreeMonoid ι} {n : ℕ} (hw : w.toList.length < n) : coeff w (f ^ n) = 0 := by
  have hn := pow_mem_filtration (mem_filtration_one.mpr hf) n
  exact hn w (by simpa using hw)

/-- If the series `F a` have zero constant coefficients, a product of `n` of them has no terms below
degree `n`. -/
theorem list_prod_map_mem_filtration_length {α : Type*} {F : α → WordSeries ι R} {l : List α}
    (hF : ∀ a ∈ l, constantCoeff (F a) = 0) : (l.map F).prod ∈ filtration l.length := by
  simpa using SetLike.list_prod_map_mem_graded (A := filtration) l (fun _ => 1) F
    fun a ha => mem_filtration_one.mpr (hF a ha)

/-- Let the series `F a` and `F' a` have zero constant coefficients and agree below degree `m`.
Then a product of `n` of the series `F a` and the corresponding product of the series `F' a` agree
below degree `m + n - 1`. -/
theorem coeff_list_prod_map_congr {α : Type*} {F F' : α → WordSeries ι R} {l : List α} {m : ℕ}
    (hF : ∀ a ∈ l, constantCoeff (F a) = 0) (hF' : ∀ a ∈ l, constantCoeff (F' a) = 0)
    (h : ∀ a ∈ l, ∀ w, w.toList.length < m → coeff w (F a) = coeff w (F' a))
    {w : FreeMonoid ι} (hw : w.toList.length + 1 < m + l.length) :
    coeff w (l.map F).prod = coeff w (l.map F').prod := by
  induction l generalizing w with
  | nil => simp
  | cons a l ih =>
    rw [List.forall_mem_cons] at hF hF' h
    rw [List.length_cons] at hw
    simp only [List.map_cons, List.prod_cons]
    exact coeff_mul_congr ((mem_filtration _ _).mp (mem_filtration_one.mpr hF.1))
      ((mem_filtration _ _).mp (list_prod_map_mem_filtration_length hF.2))
      ((mem_filtration _ _).mp (list_prod_map_mem_filtration_length hF'.2)) h.1
      (fun v (hv : _ < m + l.length - 1) => ih hF.2 hF'.2 h.2 (by omega))
      (by omega) (by omega)

end TauCeti.WordSeries
