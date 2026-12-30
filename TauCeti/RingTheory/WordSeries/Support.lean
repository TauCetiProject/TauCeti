/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RingTheory.WordSeries.Basic
public import TauCeti.Computability.Language

/-!
# Supports and characteristic series

The support of a series in noncommuting letters `ι` is the set of words with nonzero coefficient, a
language over the alphabet `ι`. In the other direction, the characteristic series of a language has
coefficient `1` at the words of the language and `0` elsewhere. These two maps let one describe
languages by series: a language is studied through the series that have it as support.

Words are elements of `FreeMonoid ι` as indices of coefficients, and lists as elements of
Mathlib's `Language ι`; they are identified by `FreeMonoid.toList` and `FreeMonoid.ofList`.

## Main definitions

* `TauCeti.WordSeries.support`: the support of a word series.
* `TauCeti.WordSeries.ofLanguage`: the characteristic series of a language.

## Main results

* `TauCeti.WordSeries.support_add_le`, `TauCeti.WordSeries.support_mul_le`: the support of a sum or
  product is contained in the union or concatenation of the supports.
* `TauCeti.WordSeries.support_add`, `TauCeti.WordSeries.support_mul`: these inclusions are
  equalities when coefficients cannot cancel.
* `TauCeti.WordSeries.support_ofLanguage`: if `1 ≠ 0` in the coefficients, a language is the support
  of its characteristic series.
* `TauCeti.WordSeries.ofLanguage_support_eq_self_iff`: a series is the characteristic series of its
  support if and only if its coefficients are `0` or `1`.
* `TauCeti.WordSeries.ofLanguage_mul`: the characteristic series of a concatenation of languages is
  the product of the characteristic series, if the factorizations of its words are unique.

## References

* R. P. Stanley, *Enumerative Combinatorics, Volume 2*, Cambridge University Press, 1999,
  Definition 6.6.4(b) and p. 206.
* The definitions and some basic lemmas are adapted from the Axiom formalization of Stanley's book,
  https://github.com/AxiomMath/EnumerativeCombinatorics, commit
  21382f1a5df31de0b713e59fd2bd0f8318cd6bfa, by Colin Defant (Apache-2.0):
  `NCPowerSeries.support` and `NCPowerSeries.ofLanguage` in
  `EnumerativeCombinatorics/Definitions.lean`, and `NCPowerSeries.coeff_ofLanguage` and
  `NCPowerSeries.ofLanguage_mul_ofLanguage` in
  `EnumerativeCombinatorics/NoncommutativeSeries/FreeGroupIdentitySeries.lean`.
-/

public section

noncomputable section

namespace TauCeti.WordSeries

variable {ι R : Type*}

section Support

/-- The support of a word series: the language of the words with nonzero coefficient. -/
def support [Zero R] (f : WordSeries ι R) : Language ι :=
  {l : List ι | coeff (FreeMonoid.ofList l) f ≠ 0}

@[simp] theorem mem_support [Zero R] {f : WordSeries ι R} {l : List ι} :
    l ∈ support f ↔ coeff (FreeMonoid.ofList l) f ≠ 0 := Iff.rfl

/-- The support is finite, as a set of lists, exactly when there are finitely many nonzero
coefficients. -/
theorem finite_support_iff [Zero R] {f : WordSeries ι R} :
    Set.Finite {l | l ∈ support f} ↔ (Function.support fun w => coeff w f).Finite :=
  -- the inverse of `FreeMonoid.toListEquiv` is `FreeMonoid.ofList` by definition
  (FreeMonoid.toListEquiv.symm.subtypeEquiv fun _ => mem_support).set_finite_iff

@[simp] theorem support_zero [Zero R] : support (0 : WordSeries ι R) = 0 := by
  ext l
  simp

@[simp] theorem support_eq_zero_iff [Zero R] {f : WordSeries ι R} : support f = 0 ↔ f = 0 := by
  refine ⟨fun h => ?_, fun h => by simp [h]⟩
  ext w
  simpa using (h ▸ Language.notMem_zero w.toList : w.toList ∉ support f)

/-- The support of a nonzero multiple of a word consists of that word. -/
@[simp] theorem support_monomial [Zero R] (w : FreeMonoid ι) {r : R} (hr : r ≠ 0) :
    support (monomial w r) = {w.toList} := by
  classical
  ext l
  simp [hr, FreeMonoid.ext_iff]

/-- The support of a nonzero constant series consists of the empty word. -/
@[simp] theorem support_C [Semiring R] {r : R} (hr : r ≠ 0) :
    support (C r : WordSeries ι R) = 1 := by
  rw [← monomial_one_eq_C, support_monomial _ hr, FreeMonoid.toList_one, Language.singleton_nil]

@[simp] theorem support_one [Semiring R] [Nontrivial R] : support (1 : WordSeries ι R) = 1 := by
  rw [← map_one C, support_C one_ne_zero]

/-- The support of a letter consists of the word of that letter. -/
@[simp] theorem support_X [Semiring R] [Nontrivial R] (i : ι) :
    support (X i : WordSeries ι R) = {[i]} := by
  rw [X_def, support_monomial _ one_ne_zero, FreeMonoid.toList_of]

/-- If `1 ≠ 0` in the coefficients, the support of the sum of all words is the language of all
words. -/
@[simp] theorem support_mk_one [Zero R] [One R] [NeZero (1 : R)] :
    support (mk 1 : WordSeries ι R) = ⊤ := by
  ext l
  simp

/-- The support of a sum is contained in the union of the supports. -/
theorem support_add_le [AddCommMonoid R] (f g : WordSeries ι R) :
    support (f + g) ≤ support f + support g := by
  refine Language.le_def.mpr fun l hl => ?_
  contrapose hl
  simp_all [Language.mem_add]

/-- If a sum of coefficients only vanishes when both summands do, the support of a sum is the union
of the supports. -/
@[simp] theorem support_add [AddCommMonoid R] [Subsingleton (AddUnits R)] (f g : WordSeries ι R) :
    support (f + g) = support f + support g := by
  ext l
  simp [Language.mem_add, imp_iff_not_or]

@[simp] theorem support_neg [AddCommGroup R] (f : WordSeries ι R) : support (-f) = support f := by
  ext l
  simp

/-- The support of a scalar multiple is contained in the support. -/
theorem support_smul_le {S : Type*} [Semiring S] [AddCommMonoid R] [Module S R] (r : S)
    (f : WordSeries ι R) : support (r • f) ≤ support f := by
  refine Language.le_def.mpr fun l hl => ?_
  contrapose hl
  simp_all

/-- Without torsion, the support of a nonzero scalar multiple is the support. -/
@[simp] theorem support_smul_eq {S : Type*} [Semiring S] [IsDomain S] [AddCommMonoid R] [Module S R]
    [Module.IsTorsionFree S R] {r : S} (hr : r ≠ 0) (f : WordSeries ι R) :
    support (r • f) = support f := by
  ext l
  simp [hr]

/-- The support of a product is contained in the concatenation of the supports. -/
theorem support_mul_le [Semiring R] (f g : WordSeries ι R) :
    support (f * g) ≤ support f * support g := by
  refine Language.le_def.mpr fun l hl => ?_
  rw [mem_support, coeff_mul] at hl
  obtain ⟨p, hp, hne⟩ := Finset.exists_ne_zero_of_sum_ne_zero hl
  refine Language.mem_mul.mpr ⟨p.1.toList, ?_, p.2.toList, ?_, ?_⟩
  · simpa using left_ne_zero_of_mul hne
  · simpa using right_ne_zero_of_mul hne
  · simp [← FreeMonoid.toList_mul, Finset.mem_mulAntidiagonal.mp hp]

/-- If a sum of coefficients only vanishes when both summands do, and a product only when one of the
factors does, the support of a product is the concatenation of the supports. -/
@[simp] theorem support_mul [Semiring R] [Subsingleton (AddUnits R)] [NoZeroDivisors R]
    (f g : WordSeries ι R) : support (f * g) = support f * support g := by
  refine le_antisymm (support_mul_le f g) (Language.le_def.mpr fun l hl => ?_)
  obtain ⟨u, hu, v, hv, rfl⟩ := Language.mem_mul.mp hl
  rw [mem_support, coeff_mul, Ne, Finset.sum_eq_zero_iff]
  exact fun h => mul_ne_zero (mem_support.mp hu) (mem_support.mp hv)
    (h (.ofList u, .ofList v) (by simp))

/-- The support of a product of a list is contained in the concatenation of the supports. -/
theorem support_list_prod_le [Semiring R] (l : List (WordSeries ι R)) :
    support l.prod ≤ (l.map support).prod := by
  classical
  induction l with
  | nil => exact Language.le_def.mpr fun l hl => by simp_all [FreeMonoid.ext_iff]
  | cons f l ih =>
    rw [List.prod_cons, List.map_cons, List.prod_cons]
    exact (support_mul_le f l.prod).trans (by gcongr)

/-- If `1 ≠ 0` in the coefficients, a sum of coefficients only vanishes when both summands do, and
a product only when one of the factors does, the support of a product of a list is the concatenation
of the supports. -/
@[simp] theorem support_list_prod [Semiring R] [Nontrivial R] [Subsingleton (AddUnits R)]
    [NoZeroDivisors R] (l : List (WordSeries ι R)) : support l.prod = (l.map support).prod := by
  induction l <;> simp_all

end Support

section OfLanguage

variable [Zero R] [One R]

open Classical in
variable (R) in
/-- The characteristic series of a language: the sum of its words. -/
def ofLanguage (L : Language ι) : WordSeries ι R :=
  mk fun w => if w.toList ∈ L then 1 else 0

open Classical in
@[simp] theorem coeff_ofLanguage (L : Language ι) (w : FreeMonoid ι) :
    coeff w (ofLanguage R L) = if w.toList ∈ L then 1 else 0 := coeff_mk ..

/-- The characteristic series of the language of all words has every coefficient `1`. -/
@[simp] theorem ofLanguage_top : ofLanguage R (⊤ : Language ι) = mk 1 := by
  ext w
  simp

/-- The characteristic series of the empty language is `0`. -/
@[simp] theorem ofLanguage_zero : ofLanguage R (0 : Language ι) = 0 := by
  ext w
  simp

/-- The characteristic series of a single word is that word. -/
@[simp] theorem ofLanguage_singleton (l : List ι) :
    ofLanguage R ({l} : Language ι) = monomial (FreeMonoid.ofList l) 1 := by
  classical
  ext w
  simp [FreeMonoid.ext_iff]

/-- If `1 ≠ 0` in the coefficients, a language is the support of its characteristic series. -/
@[simp] theorem support_ofLanguage [NeZero (1 : R)] (L : Language ι) :
    support (ofLanguage R L) = L := by
  ext l
  simp

/-- If `1 ≠ 0` in the coefficients, a language is determined by its characteristic series. -/
theorem ofLanguage_injective [NeZero (1 : R)] :
    Function.Injective (ofLanguage R : Language ι → WordSeries ι R) :=
  Function.LeftInverse.injective support_ofLanguage

/-- A series is the characteristic series of its support if and only if each of its coefficients is
`0` or `1`. -/
@[simp] theorem ofLanguage_support_eq_self_iff {f : WordSeries ι R} :
    ofLanguage R (support f) = f ↔ ∀ w, coeff w f = 0 ∨ coeff w f = 1 := by
  rw [WordSeries.ext_iff]
  refine forall_congr' fun w => ?_
  by_cases h : coeff w f = 0 <;> simp [h, eq_comm]

end OfLanguage

/-- The characteristic series of the language containing only the empty word is `1`. -/
@[simp] theorem ofLanguage_one [Semiring R] : ofLanguage R (1 : Language ι) = 1 := by
  rw [← Language.singleton_nil, ofLanguage_singleton, FreeMonoid.ofList_nil, monomial_one_eq_C,
    map_one]

/-- If each word of `L * M` is the concatenation of a word of `L` and a word of `M` in only one way,
the characteristic series of `L * M` is the product of those of `L` and `M`. -/
theorem ofLanguage_mul [Semiring R] {L M : Language ι}
    (h : ∀ u ∈ L, ∀ u' ∈ L, ∀ v ∈ M, ∀ v' ∈ M, u ++ v = u' ++ v' → u = u') :
    ofLanguage R (L * M) = ofLanguage R L * ofLanguage R M := by
  classical
  ext w
  simp only [coeff_mul, coeff_ofLanguage, ite_zero_mul_ite_zero, one_mul]
  split_ifs with hw
  · obtain ⟨u, hu, v, hv, huv⟩ := Language.mem_mul.mp hw
    rw [Finset.sum_eq_single_of_mem (.ofList u, .ofList v)
      (Finset.mem_mulAntidiagonal.mpr (FreeMonoid.ext huv)), ite_eq_left ⟨hu, hv⟩]
    refine fun p hp hne => ite_eq_right fun ⟨hu', hv'⟩ => hne ?_
    have hp : p.1.toList ++ p.2.toList = u ++ v := by
      rw [huv, ← Finset.mem_mulAntidiagonal.mp hp, FreeMonoid.toList_mul]
    obtain rfl := h _ hu' _ hu _ hv' _ hv hp
    exact Prod.ext rfl (FreeMonoid.ext (List.append_cancel_left hp))
  · refine (Finset.sum_eq_zero fun p hp => ite_eq_right fun ⟨hu, hv⟩ => hw ?_).symm
    rw [← Finset.mem_mulAntidiagonal.mp hp, FreeMonoid.toList_mul]
    exact Language.append_mem_mul hu hv

/-- A ring homomorphism between the coefficients sends the characteristic series of a language to
its characteristic series. -/
@[simp] theorem map_ofLanguage {S : Type*} [Semiring R] [Semiring S] (φ : R →+* S)
    (L : Language ι) : map φ (ofLanguage R L) = ofLanguage S L := by
  classical
  ext
  simp [apply_ite φ]

end TauCeti.WordSeries
