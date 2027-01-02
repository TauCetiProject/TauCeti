/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Category.ModuleCat.Abelian
public import Mathlib.Algebra.Category.ModuleCat.Projective
public import Mathlib.Algebra.Ring.BooleanRing
public import Mathlib.LinearAlgebra.Finsupp.LinearCombination
public import Mathlib.RingTheory.Ideal.Span
public import TauCeti.Algebra.Ring.BooleanRing
public import TauCeti.CategoryTheory.Abelian.Projective.Resolution

import Mathlib.Algebra.Homology.ShortComplex.ModuleCat
import Mathlib.RingTheory.Finiteness.Nakayama
import TauCeti.Algebra.BigOperators.Finset.OffDiagonal
import TauCeti.Algebra.BigOperators.Group.Finset.Basic
import TauCeti.Algebra.Module.Projective.Complement
import TauCeti.LinearAlgebra.Finsupp.LinearCombination
import TauCeti.LinearAlgebra.LinearMap.Range
import TauCeti.LinearAlgebra.Span.Basic

/-!
# Pierce's projective resolution of an ideal of a Boolean ring

Let `R` be a Boolean ring and `e : ι → R` a family of elements generating the ideal `J`. Pierce
writes down an explicit projective resolution

```text
⋯ ⟶ P₃ ⟶ P₂ ⟶ P₁ ⟶ J ⟶ 0
```

of `J`. Write `[s]` for the basis vector of a finite set `s ⊆ ι` in the free module
`Finset ι →₀ R`, `N(s) = ∏_{i ∈ s} e i`, and `x_s = N(s) [s]`. The module `Pₙ` is spanned by the
`x_s` for the `n`-element sets `s`, so it is the direct sum of the cyclic projective modules
`R N(s)`. The differential and the augmentation are

```text
d(x_s) = ∑_{i ∈ s} e i x_{s \ {i}},      ε(x_{i}) = e i.
```

As `a + a = 0` for every `a : R`, no signs are needed. Pierce indexes the generators by an ordinal
and the `n`-element sets by increasing `n`-tuples; here they are finite subsets of `ι`.

Pierce uses this resolution to show that the free Boolean ring on `ℵₙ` generators has global
dimension `n + 1`: if the ideal of the generators had projective dimension less than `n`, then the
image of `d` in `Pₙ₋₁` would be projective, and the explicit form of the resolution leads to a
contradiction.

Here all the `Pₙ` are submodules of the free module `Finset ι →₀ R` on the finite subsets of `ι`,
with one differential `TauCeti.PierceResolution.differential` for all degrees. The differential,
the wedge operators, the modules `Pₙ`, the restricted differentials `Pₙ₊₁ → Pₙ` and the
augmentation are defined over any commutative semiring, and `d ∘ d = 0` holds whenever `2 = 0`,
as does the homotopy formula below with `e j e j` in place of `e j`.
The span `P₀` of `x_∅` is a copy of `R`, and the degree zero component of `d` on `P₁` is the
augmentation.
Exactness comes from the operators `TauCeti.PierceResolution.wedge j`, which send `[s]` to
`e j [s ∪ {j}]` when `j ∉ s` and to `0` otherwise. They satisfy
`d ∘ wedge j + wedge j ∘ d = e j`, so `a z` is a boundary for every cycle `z` and every `a ∈ J`.
Every element of `Pₙ` with `n ≥ 1` is fixed by some element of `J`, so it is a boundary if it is
a cycle.

## Main definitions

* `TauCeti.PierceResolution.differential e`: the differential on `Finset ι →₀ R`.
* `TauCeti.PierceResolution.term e n`: Pierce's module `Pₙ`.
* `TauCeti.PierceResolution.augmentation e`: the augmentation `P₁ → J`.
* `TauCeti.pierceResolution e`: Pierce's resolution of the ideal spanned by `e`, as a projective
  resolution in `ModuleCat R`.

## Main results

* `TauCeti.PierceResolution.differential_comp_differential`: `d ∘ d = 0` when `2 = 0`.
* `TauCeti.PierceResolution.mem_term_iff`: `Pₙ` consists of the finitely supported functions on
  the `n`-element subsets `s` of `ι` with values in `R N(s)`, as in Pierce's definition.
* `TauCeti.PierceResolution.projective_term`: each `Pₙ` is projective.
* `TauCeti.PierceResolution.exists_differential_eq`: exactness of `d` at `Pₙ` for `n ≥ 1`.
* `TauCeti.PierceResolution.augmentation_surjective` and
  `TauCeti.PierceResolution.exists_differential_eq_of_augmentation_eq_zero`: the augmentation is
  surjective, with kernel the image of `P₂`.

## References

* R. S. Pierce, *The global dimension of Boolean rings*, J. Algebra 7 (1967), 91–99, §4,
  Lemma 4.1, pp. 94–96.
-/

public section

noncomputable section

open CategoryTheory Finsupp

universe u w

namespace TauCeti.PierceResolution
/-! ### The differential and the wedge operators

These operators make sense on the free module over any commutative semiring. -/

section FreeModule

variable {R : Type u} [CommSemiring R] {ι : Type w} [DecidableEq ι]

variable (e : ι → R) in
/-- **Pierce's differential** on the free module on the finite subsets of `ι`: the basis vector
`[t]` of a finite set `t` goes to `∑_{i ∈ t} e i [t \ {i}]`. -/
def differential : (Finset ι →₀ R) →ₗ[R] Finset ι →₀ R :=
  linearCombination R fun t ↦ ∑ i ∈ t, single (t.erase i) (e i)

variable {e : ι → R}

/-- The differential on a multiple of a basis vector. -/
@[simp]
theorem differential_single (t : Finset ι) (r : R) :
    differential e (single t r) = ∑ i ∈ t, single (t.erase i) (r * e i) := by
  simp [differential, Finset.smul_sum]

/-- The differential of `single t r` has coefficient `r * e i` at each face `t \ {i}` of `t`. -/
theorem differential_single_apply_erase {t : Finset ι} {r : R} {i : ι} (hi : i ∈ t) :
    differential e (single t r) (t.erase i) = r * e i := by
  rw [differential_single, _root_.sum_apply, Finset.sum_eq_single i, single_eq_same]
  · intro j hj hji
    exact single_eq_of_ne (Ne.symm ((Finset.erase_inj t hj).not.mpr hji))
  · exact fun h ↦ absurd hi h

variable (e) in
/-- The wedge operator of `j : ι`: the basis vector `[s]` goes to `e j [s ∪ {j}]` if `j ∉ s`,
and to `0` if `j ∈ s`. -/
def wedge (j : ι) : (Finset ι →₀ R) →ₗ[R] Finset ι →₀ R :=
  linearCombination R fun s ↦ if j ∈ s then 0 else single (insert j s) (e j)

/-- The wedge operator on a multiple of a basis vector. -/
@[simp]
theorem wedge_single (j : ι) (s : Finset ι) (r : R) :
    wedge e j (single s r) = if j ∈ s then 0 else single (insert j s) (r * e j) := by
  split_ifs with h <;> simp [wedge, h]

variable (e) in
/-- `d ∘ d = 0` when `2 = 0` in `R`. -/
theorem differential_comp_differential (h₂ : (2 : R) = 0) :
    differential e ∘ₗ differential e = 0 := by
  refine lhom_ext fun t r ↦ ?_
  -- The two ways of removing two elements `i ≠ j` from `t` give the same term, and these cancel.
  simp only [LinearMap.comp_apply, differential_single, map_sum, LinearMap.zero_apply]
  refine Finset.sum_sum_erase_eq_zero t fun i _ j _ _ ↦ ?_
  rw [Finset.erase_right_comm, mul_right_comm, ← two_smul R, h₂, zero_smul]

/-- `d (d x) = 0` when `2 = 0` in `R`. -/
@[simp]
theorem differential_differential (h₂ : (2 : R) = 0) (x : Finset ι →₀ R) :
    differential e (differential e x) = 0 :=
  LinearMap.congr_fun (differential_comp_differential e h₂) x

variable (e) in
/-- **The homotopy formula** `d ∘ wedge j + wedge j ∘ d = e j e j` when `2 = 0` in `R`. -/
theorem differential_comp_wedge_add_wedge_comp_differential_eq_mul_self_smul (h₂ : (2 : R) = 0)
    (j : ι) :
    differential e ∘ₗ wedge e j + wedge e j ∘ₗ differential e = (e j * e j) • LinearMap.id := by
  refine lhom_ext fun s r ↦ ?_
  simp only [LinearMap.add_apply, LinearMap.comp_apply, LinearMap.smul_apply, LinearMap.id_apply,
    wedge_single, differential_single, map_sum, smul_single, smul_eq_mul]
  by_cases hj : j ∈ s
  · -- Only the term removing `j` survives in `wedge j (d [s])`.
    simp only [hj, ↓reduceIte, map_zero, zero_add]
    rw [Finset.sum_eq_single j]
    · simp only [Finset.notMem_erase, ↓reduceIte]
      rw [Finset.insert_erase hj, mul_assoc, mul_comm]
    · intro i _ hij
      simp [Finset.mem_erase, Ne.symm hij, hj]
    · exact fun h ↦ absurd hj h
  · -- The term of `d (wedge j [s])` removing `j` is `e j e j r [s]`.
    simp only [hj, ↓reduceIte, differential_single]
    rw [Finset.sum_insert hj, Finset.erase_insert hj, add_assoc, ← Finset.sum_add_distrib,
      Finset.sum_eq_zero, add_zero, mul_assoc, mul_comm]
    -- The terms removing some `i ≠ j` cancel those of `wedge j (d [s])`.
    intro i hi
    have hij : j ≠ i := fun h ↦ hj (h ▸ hi)
    simp only [Finset.mem_erase, hj, and_false, ↓reduceIte, Finset.erase_insert_of_ne hij]
    rw [show r * e j * e i = r * e i * e j by ring, ← two_smul R, h₂, zero_smul]

/-- The homotopy formula `d (wedge j x) + wedge j (d x) = e j e j • x` when `2 = 0` in `R`. -/
theorem differential_wedge_add_wedge_differential_eq_mul_self_smul (h₂ : (2 : R) = 0) (j : ι)
    (x : Finset ι →₀ R) :
    differential e (wedge e j x) + wedge e j (differential e x) = (e j * e j) • x := by
  simpa using LinearMap.congr_fun
    (differential_comp_wedge_add_wedge_comp_differential_eq_mul_self_smul e h₂ j) x

variable (e) in
/-- Every coefficient of a boundary lies in the ideal spanned by `e`. -/
theorem differential_apply_mem_span (x : Finset ι →₀ R) (s : Finset ι) :
    differential e x s ∈ Ideal.span (Set.range e) := by
  rw [← FunLike.evalLinearMap_apply (R := R), differential, apply_linearCombination]
  -- Only the coefficients of the images of the basis vectors need checking.
  refine Submodule.linearCombination_mem _ (fun t ↦ ?_) x
  simp only [Function.comp_apply, FunLike.evalLinearMap_apply, _root_.sum_apply]
  refine sum_mem fun i _ ↦ ?_
  rw [single_apply]
  split_ifs
  · exact Ideal.subset_span ⟨i, rfl⟩
  · exact zero_mem _

end FreeModule

/-! ### The terms of the resolution -/

section Term

variable {R : Type u} [CommSemiring R] {ι : Type w} (e : ι → R)

/-- **Pierce's module `Pₙ`**: the span of the vectors `x_s = single s (∏ i ∈ s, e i)` for the
`n`-element subsets `s` of `ι`. -/
def term (n : ℕ) : Submodule R (Finset ι →₀ R) :=
  Submodule.span R ((fun s ↦ single s (∏ i ∈ s, e i)) '' {s | s.card = n})

/-- `Pₙ` is the span of the vectors `x_s` for the `n`-element subsets `s` of `ι`. -/
theorem term_def (n : ℕ) :
    term e n = Submodule.span R ((fun s ↦ single s (∏ i ∈ s, e i)) '' {s | s.card = n}) :=
  (rfl)

variable {e}

/-- The generator `x_s` of `Pₙ`. -/
theorem single_prod_mem_term {n : ℕ} {s : Finset ι} (hs : s.card = n) :
    single s (∏ i ∈ s, e i) ∈ term e n :=
  Submodule.subset_span ⟨s, hs, rfl⟩

/-- The generator `x_{i} = e i [{i}]` of `P₁`. -/
theorem single_singleton_mem_term_one (i : ι) : single {i} (e i) ∈ term e 1 := by
  simpa using single_prod_mem_term (e := e) (Finset.card_singleton i)

/-- An element of `Pₙ` is supported on the `n`-element sets. -/
theorem apply_eq_zero_of_mem_term {n : ℕ} {x : Finset ι →₀ R} (hx : x ∈ term e n) {s : Finset ι}
    (hs : s.card ≠ n) : x s = 0 := by
  refine LinearMap.mem_ker.mp
    ((Submodule.span_le (p := LinearMap.ker (FunLike.evalLinearMap R (Finset ι →₀ R) s))).mpr ?_ hx)
  rintro _ ⟨t, ht, rfl⟩
  -- The generator `x_t` has `t.card = n`, so `s ≠ t`.
  have hst : s ≠ t := by rintro rfl; exact hs ht
  simp [FunLike.evalLinearMap_apply, single_eq_of_ne hst]

/-- An element `x` of `P₀` is supported on the empty set: `x = single ∅ (x ∅)`. -/
theorem eq_single_empty_of_mem_term_zero {x : Finset ι →₀ R} (hx : x ∈ term e 0) :
    x = single ∅ (x ∅) := by
  ext s
  by_cases hs : s = ∅
  · simp [hs]
  · rw [apply_eq_zero_of_mem_term hx (by simpa using hs), single_eq_of_ne hs]

variable [DecidableEq ι]

/-- The wedge operator of `j ∉ s` on a generator: `wedge j x_s = x_{s ∪ {j}}`. -/
theorem wedge_single_prod_of_notMem {j : ι} {s : Finset ι} (hj : j ∉ s) :
    wedge e j (single s (∏ i ∈ s, e i)) = single (insert j s) (∏ i ∈ insert j s, e i) := by
  simp only [wedge_single, hj, ↓reduceIte]
  rw [mul_comm, Finset.prod_insert hj]

/-- The wedge operators map `Pₙ` to `Pₙ₊₁`. -/
theorem wedge_mem_term {n : ℕ} (j : ι) {x : Finset ι →₀ R} (hx : x ∈ term e n) :
    wedge e j x ∈ term e (n + 1) := by
  refine (Submodule.span_le (p := (term e (n + 1)).comap (wedge e j))).mpr ?_ hx
  rintro _ ⟨s, hs, rfl⟩
  simp only [SetLike.mem_coe, Submodule.mem_comap]
  by_cases hj : j ∈ s
  · simp [hj]
  · rw [wedge_single_prod_of_notMem hj]
    refine single_prod_mem_term ?_
    simp_all [Finset.card_insert_of_notMem hj]

/-- The differential on a generator: `d(x_s) = ∑_{i ∈ s} e i e i x_{s \ {i}}`. -/
theorem differential_single_prod_eq_sum_mul_self_smul (s : Finset ι) :
    differential e (single s (∏ i ∈ s, e i)) =
      ∑ i ∈ s, (e i * e i) • single (s.erase i) (∏ k ∈ s.erase i, e k) := by
  rw [differential_single]
  refine Finset.sum_congr rfl fun i hi ↦ ?_
  -- `N(s) e i = e i e i N(s \ {i})`.
  rw [smul_single, smul_eq_mul, ← Finset.mul_prod_erase s e hi]
  congr 1
  ring

/-- The differential maps `Pₙ₊₁` to `Pₙ`. -/
theorem differential_mem_term {n : ℕ} {x : Finset ι →₀ R} (hx : x ∈ term e (n + 1)) :
    differential e x ∈ term e n := by
  refine (Submodule.span_le (p := (term e n).comap (differential e))).mpr ?_ hx
  rintro _ ⟨s, hs, rfl⟩
  simp only [SetLike.mem_coe, Submodule.mem_comap, differential_single_prod_eq_sum_mul_self_smul]
  refine sum_mem fun i hi ↦ Submodule.smul_mem _ _ (single_prod_mem_term ?_)
  simp_all [Finset.card_erase_of_mem hi]

variable (e) in
/-- Pierce's differential `Pₙ₊₁ → Pₙ`, the restriction of
`TauCeti.PierceResolution.differential`. -/
def termDifferential (n : ℕ) : term e (n + 1) →ₗ[R] term e n :=
  (differential e).restrict fun _ ↦ differential_mem_term

/-- `TauCeti.PierceResolution.termDifferential` is computed by the differential. -/
@[simp]
theorem coe_termDifferential_apply (n : ℕ) (x : term e (n + 1)) :
    (termDifferential e n x : Finset ι →₀ R) = differential e x :=
  (rfl)

variable (e) in
/-- `d ∘ d = 0` on Pierce's modules when `2 = 0` in `R`. -/
theorem termDifferential_comp_termDifferential (h₂ : (2 : R) = 0) (n : ℕ) :
    termDifferential e n ∘ₗ termDifferential e (n + 1) = 0 :=
  LinearMap.ext fun x ↦ Subtype.ext (differential_differential h₂ x.val)

/-! ### The augmentation -/

variable (e) in
/-- **The augmentation** `P₁ → J` onto the ideal `J` spanned by `e`: the coefficient of the empty
set in the boundary, so that `x_{i} ↦ e i e i`, which is `e i` over a Boolean ring. -/
def augmentation : term e 1 →ₗ[R] Ideal.span (Set.range e) :=
  (FunLike.evalLinearMap R (Finset ι →₀ R) ∅ ∘ₗ differential e ∘ₗ (term e 1).subtype).codRestrict _
    fun x ↦ differential_apply_mem_span e x.val ∅

/-- The augmentation is computed by the coefficient of the empty set in the boundary. -/
@[simp]
theorem coe_augmentation_apply (x : term e 1) :
    (augmentation e x : R) = differential e x ∅ :=
  (rfl)

variable (e) in
/-- The augmentation kills the boundaries when `2 = 0` in `R`. -/
theorem augmentation_comp_termDifferential (h₂ : (2 : R) = 0) :
    augmentation e ∘ₗ termDifferential e 1 = 0 :=
  LinearMap.ext fun x ↦ Subtype.ext (by simp [h₂])

end Term

/-! ### Pierce's modules over a Boolean ring -/

variable {R : Type u} [BooleanRing R] {ι : Type w} {e : ι → R}

/-- The diagonal idempotent of the free module with range `Pₙ`: it multiplies the coefficient of
an `n`-element set `s` by `N(s)`, and the other coefficients by `0`. -/
private def termProj (n : ℕ) : (Finset ι →₀ R) →ₗ[R] Finset ι →₀ R :=
  linearCombination R fun s ↦ single s (if s.card = n then ∏ i ∈ s, e i else 0)

private theorem termProj_apply (n : ℕ) (x : Finset ι →₀ R) (s : Finset ι) :
    termProj (e := e) n x s = x s * if s.card = n then ∏ i ∈ s, e i else 0 :=
  linearCombination_single_apply_eq_mul _ x s

private theorem isIdempotentElem_termProj (n : ℕ) : IsIdempotentElem (termProj (e := e) n) :=
  LinearMap.ext fun x ↦ Finsupp.ext fun s ↦ by
    simp only [mul_apply_eq_comp, termProj_apply, mul_assoc]
    split_ifs <;> simp [BooleanRing.mul_self]

private theorem range_termProj (n : ℕ) : LinearMap.range (termProj (e := e) n) = term e n := by
  rw [termProj, range_linearCombination, term_def, Set.image_eq_range,
    Submodule.span_range_eq_span_range_comp_of_eq_zero ((↑) : {s : Finset ι | s.card = n} → _)]
  · congr 2
    funext ⟨s, (hs : s.card = n)⟩
    simp [hs]
  · rintro s hs
    simp [show s.card ≠ n from fun h ↦ hs ⟨⟨s, h⟩, rfl⟩]

/-- **Pierce's description of `Pₙ`**: it consists of the finitely supported functions on the
`n`-element subsets `s` of `ι` whose value at `s` lies in `R N(s)`. -/
theorem mem_term_iff {n : ℕ} {x : Finset ι →₀ R} :
    x ∈ term e n ↔ (∀ s : Finset ι, s.card ≠ n → x s = 0) ∧
      ∀ s : Finset ι, (∏ i ∈ s, e i) * x s = x s := by
  rw [← range_termProj, LinearMap.IsIdempotentElem.mem_range_iff (isIdempotentElem_termProj n),
    Finsupp.ext_iff]
  simp only [termProj_apply]
  refine ⟨fun h ↦ ?_, fun ⟨h₁, h₂⟩ s ↦ ?_⟩
  · have h₁ : ∀ s : Finset ι, s.card ≠ n → x s = 0 := fun s hs ↦ by
      simpa [hs, eq_comm] using h s
    refine ⟨h₁, fun s ↦ ?_⟩
    by_cases hs : s.card = n
    · simpa [hs, mul_comm] using h s
    · simp [h₁ s hs]
  · by_cases hs : s.card = n
    · simp only [hs, ↓reduceIte, mul_comm, h₂ s]
    · simp only [hs, ↓reduceIte, mul_zero, h₁ s hs]

/-- The coefficient of an element of `Pₙ` at `s` is a multiple of `N(s)`. -/
theorem prod_mul_apply_of_mem_term {n : ℕ} {x : Finset ι →₀ R} (hx : x ∈ term e n)
    (s : Finset ι) : (∏ i ∈ s, e i) * x s = x s :=
  (mem_term_iff.mp hx).2 s

/-- **Pierce's module `Pₙ` is projective.** -/
instance projective_term (n : ℕ) : Module.Projective R (term e n) := by
  -- `Pₙ` is the range of an idempotent endomorphism of the free module, so a direct summand.
  rw [← range_termProj]
  exact LinearMap.IsIdempotentElem.projective_range (isIdempotentElem_termProj n)

/-- Every element of `Pₙ₊₁` is fixed by some element of the ideal spanned by `e`. -/
theorem exists_smul_eq_self_of_mem_term {n : ℕ} {x : Finset ι →₀ R} (hx : x ∈ term e (n + 1)) :
    ∃ a ∈ Ideal.span (Set.range e), a • x = x := by
  classical
  -- `x` lies in the span `N` of finitely many generators `x_s`, and `N ≤ J • N` since
  -- `x_s = e i • x_s` for `i ∈ s`, so Nakayama's lemma gives an element of `J` fixing `N`.
  obtain ⟨T, hT, hxT⟩ := Submodule.mem_span_finite_of_mem_span hx
  have hle : Submodule.span R (T : Set (Finset ι →₀ R)) ≤
      Ideal.span (Set.range e) • Submodule.span R (T : Set (Finset ι →₀ R)) := by
    refine Submodule.span_le.mpr fun y hy ↦ ?_
    obtain ⟨s, hs, rfl⟩ := hT hy
    obtain ⟨i, hi⟩ : s.Nonempty := Finset.card_pos.mp (by simp_all)
    have hfix : e i • single s (∏ i ∈ s, e i) = single s (∏ i ∈ s, e i) := by
      rw [smul_single, smul_eq_mul, ← Finset.mul_prod_erase s e hi, ← mul_assoc,
        BooleanRing.mul_self]
    dsimp only at hy ⊢
    rw [← hfix]
    exact Submodule.smul_mem_smul (Ideal.subset_span ⟨i, rfl⟩) (Submodule.subset_span hy)
  obtain ⟨a, ha, haN⟩ :=
    Submodule.exists_mem_and_smul_eq_self_of_fg_of_le_smul _ _ ⟨T, rfl⟩ hle
  exact ⟨a, ha, haN x hxT⟩

/-! ### The homotopy formula and exactness -/

variable [DecidableEq ι]

variable (e) in
/-- **The homotopy formula** `d ∘ wedge j + wedge j ∘ d = e j`. -/
theorem differential_comp_wedge_add_wedge_comp_differential (j : ι) :
    differential e ∘ₗ wedge e j + wedge e j ∘ₗ differential e = e j • LinearMap.id := by
  rw [differential_comp_wedge_add_wedge_comp_differential_eq_mul_self_smul e
    BooleanRing.two_eq_zero, BooleanRing.mul_self]

/-- The homotopy formula `d (wedge j x) + wedge j (d x) = e j • x`. -/
theorem differential_wedge_add_wedge_differential (j : ι) (x : Finset ι →₀ R) :
    differential e (wedge e j x) + wedge e j (differential e x) = e j • x := by
  rw [differential_wedge_add_wedge_differential_eq_mul_self_smul BooleanRing.two_eq_zero,
    BooleanRing.mul_self]

/-- The differential on a generator: `d(x_s) = ∑_{i ∈ s} e i x_{s \ {i}}`. -/
theorem differential_single_prod (s : Finset ι) :
    differential e (single s (∏ i ∈ s, e i)) =
      ∑ i ∈ s, e i • single (s.erase i) (∏ k ∈ s.erase i, e k) := by
  simp only [differential_single_prod_eq_sum_mul_self_smul, BooleanRing.mul_self]

/-- The boundary `y_s = d(x_s)` has coefficient `N(s)` at each face `s \ {i}` of `s`. -/
theorem differential_single_prod_apply_erase {s : Finset ι} {i : ι} (hi : i ∈ s) :
    differential e (single s (∏ k ∈ s, e k)) (s.erase i) = ∏ k ∈ s, e k := by
  rw [differential_single_apply_erase hi, Finset.prod_mul_of_mem e hi (BooleanRing.mul_self _)]

/-- The boundary `y_s = d(x_s)` is killed by `1 - e j` for every `j ∈ s`. -/
theorem one_sub_smul_differential_single_prod {s : Finset ι} {j : ι} (hj : j ∈ s) :
    (1 - e j) • differential e (single s (∏ k ∈ s, e k)) = 0 := by
  rw [← map_smul, smul_single, smul_eq_mul, mul_comm]
  simp [mul_sub, Finset.prod_mul_of_mem e hj (BooleanRing.mul_self _)]

/-- Multiplying the boundary `y_s = d(x_s)` by `a` is multiplying it by `a N(s)`. -/
theorem mul_prod_smul_differential_single_prod (a : R) (s : Finset ι) :
    (a * ∏ k ∈ s, e k) • differential e (single s (∏ k ∈ s, e k)) =
      a • differential e (single s (∏ k ∈ s, e k)) := by
  rw [mul_smul, ← map_smul, smul_single, smul_eq_mul, BooleanRing.mul_self]

/-- **Exactness of Pierce's resolution in positive degrees.** A cycle in `Pₙ₊₁` is the boundary
of an element of `Pₙ₊₂`. -/
theorem exists_differential_eq {n : ℕ} {x : Finset ι →₀ R} (hx : x ∈ term e (n + 1))
    (hdx : differential e x = 0) : ∃ y ∈ term e (n + 2), differential e y = x := by
  -- The elements `a` with `a • x` a boundary form an ideal, which contains each `e j`.
  let I : Ideal R := (Submodule.map (differential e) (term e (n + 2))).comap
    (LinearMap.toSpanSingleton R _ x)
  have hI : Ideal.span (Set.range e) ≤ I := by
    refine Ideal.span_le.mpr ?_
    rintro _ ⟨j, rfl⟩
    refine ⟨wedge e j x, wedge_mem_term j hx, ?_⟩
    simpa [hdx] using differential_wedge_add_wedge_differential (e := e) j x
  obtain ⟨a, ha, hax⟩ := exists_smul_eq_self_of_mem_term hx
  obtain ⟨y, hy, hyx⟩ := hI ha
  exact ⟨y, hy, by simpa [hax] using hyx⟩

/-- The augmentation sends `x_{i}` to `e i`. -/
theorem augmentation_single_singleton (i : ι) :
    (augmentation e ⟨single {i} (e i), single_singleton_mem_term_one i⟩ : R) = e i := by
  simp [BooleanRing.mul_self]

/-- The augmentation is surjective. -/
theorem augmentation_surjective : Function.Surjective (augmentation e) :=
  LinearMap.surjective_of_span_range_eq_top _ (s := fun i ↦ ⟨e i, Ideal.subset_span ⟨i, rfl⟩⟩)
    ((Submodule.span_range_subtype_eq_top_iff _ _).2 rfl)
    fun i ↦ ⟨_, Subtype.ext (augmentation_single_singleton i)⟩

/-- **Exactness of Pierce's resolution at `P₁`.** An element of `P₁` in the kernel of the
augmentation is the boundary of an element of `P₂`. -/
theorem exists_differential_eq_of_augmentation_eq_zero {x : Finset ι →₀ R} (hx : x ∈ term e 1)
    (hεx : augmentation e ⟨x, hx⟩ = 0) : ∃ y ∈ term e 2, differential e y = x := by
  refine exists_differential_eq hx ?_
  rw [eq_single_empty_of_mem_term_zero (differential_mem_term hx)]
  simpa using congrArg Subtype.val hεx

end TauCeti.PierceResolution

/-! ### The projective resolution -/

namespace TauCeti

open PierceResolution

variable {R : Type u} [BooleanRing R] {ι : Type u} [DecidableEq ι] (e : ι → R)

namespace PierceResolution

/-- The chain complex `⋯ ⟶ P₃ ⟶ P₂ ⟶ P₁` of Pierce's resolution, with `Pₙ₊₁` in degree `n`. -/
-- The body is exposed so that the term in degree `n` is `Pₙ₊₁` itself.
@[expose]
def complex : ChainComplex (ModuleCat.{u} R) ℕ :=
  ChainComplex.of (fun n ↦ ModuleCat.of R (term e (n + 1)))
    (fun n ↦ ModuleCat.ofHom (termDifferential e (n + 1)))
    fun n ↦ ModuleCat.hom_ext
      (termDifferential_comp_termDifferential e BooleanRing.two_eq_zero (n + 1))

/-- The term of `TauCeti.PierceResolution.complex` in degree `n` is `Pₙ₊₁`. -/
@[simp]
theorem complex_X (n : ℕ) : (complex e).X n = ModuleCat.of R (term e (n + 1)) :=
  (rfl)

/-- The differentials of `TauCeti.PierceResolution.complex` are restrictions of
`TauCeti.PierceResolution.differential`. -/
@[simp]
theorem complex_d (n : ℕ) :
    (complex e).d (n + 1) n = ModuleCat.ofHom (termDifferential e (n + 1)) := by
  simp [complex]

/-- The augmentation kills the boundaries. -/
theorem complex_d_one_zero_comp_augmentation :
    (complex e).d 1 0 ≫ ModuleCat.ofHom (augmentation e) = 0 := by
  rw [complex_d]
  exact ModuleCat.hom_ext (augmentation_comp_termDifferential e BooleanRing.two_eq_zero)

/-- The augmentation is an epimorphism. -/
theorem epi_augmentation :
    Epi (ModuleCat.ofHom (augmentation e) :
      (complex e).X 0 ⟶ ModuleCat.of R (Ideal.span (Set.range e))) :=
  (ModuleCat.epi_iff_surjective _).mpr augmentation_surjective

/-- `TauCeti.PierceResolution.complex` is exact at its augmentation. -/
theorem exact_complex_d_one_zero_augmentation :
    (ShortComplex.mk _ _ (complex_d_one_zero_comp_augmentation e)).Exact := by
  rw [ShortComplex.moduleCat_exact_iff]
  rintro ⟨x, hx⟩ hεx
  -- `hεx` says that the augmentation vanishes at `x`.
  replace hεx : augmentation e ⟨x, hx⟩ = 0 := hεx
  obtain ⟨y, hy, rfl⟩ := exists_differential_eq_of_augmentation_eq_zero hx hεx
  refine ⟨⟨y, hy⟩, Subtype.ext ?_⟩
  simp only [complex_d]
  exact coe_termDifferential_apply 1 ⟨y, hy⟩

/-- `TauCeti.PierceResolution.complex` is exact in positive degrees. -/
theorem complex_exactAt_succ (n : ℕ) : (complex e).ExactAt (n + 1) :=
  ChainComplex.of_exactAt_succ _ _
    (fun n ↦ ModuleCat.hom_ext
      (termDifferential_comp_termDifferential e BooleanRing.two_eq_zero (n + 1))) n <| by
    rw [ShortComplex.moduleCat_exact_iff]
    rintro ⟨x, hx⟩ hdx
    dsimp only at hdx ⊢
    rw [ModuleCat.ofHom_apply, Subtype.ext_iff, coe_termDifferential_apply,
      ZeroMemClass.coe_zero] at hdx
    obtain ⟨y, hy, rfl⟩ := exists_differential_eq hx hdx
    refine ⟨⟨y, hy⟩, Subtype.ext ?_⟩
    rw [ModuleCat.ofHom_apply, coe_termDifferential_apply]

end PierceResolution

/-- **Pierce's projective resolution** of the ideal `J` of a Boolean ring `R` spanned by a family
`e : ι → R`: the complex `⋯ ⟶ P₂ ⟶ P₁` of the modules `TauCeti.PierceResolution.term e (n + 1)`
with differential `x_s ↦ ∑_{i ∈ s} e i x_{s \ {i}}`, augmented by `x_{i} ↦ e i`. -/
-- The body is exposed so that the complex of the resolution is `TauCeti.PierceResolution.complex`.
@[expose]
def pierceResolution : ProjectiveResolution (ModuleCat.of R (Ideal.span (Set.range e))) :=
  @ChainComplex.toProjectiveResolution _ _ _ _ (complex e) (ModuleCat.ofHom (augmentation e))
    (complex_d_one_zero_comp_augmentation e)
    (fun n ↦ ModuleCat.projective_of_categoryTheory_projective (ModuleCat.of R (term e (n + 1))))
    (epi_augmentation e) (exact_complex_d_one_zero_augmentation e) (complex_exactAt_succ e)

/-- The complex of Pierce's resolution is `TauCeti.PierceResolution.complex`, with the module
`Pₙ₊₁` in degree `n`. -/
@[simp]
theorem pierceResolution_complex : (pierceResolution e).complex = complex e :=
  (rfl)

/-- The augmentation of Pierce's resolution is `TauCeti.PierceResolution.augmentation`. -/
@[simp]
theorem pierceResolution_π_f_zero :
    (pierceResolution e).π.f 0 = ModuleCat.ofHom (augmentation e) :=
  ChainComplex.toSingle₀Equiv_symm_apply_f_zero _ _

end TauCeti
