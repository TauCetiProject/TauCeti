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
public import TauCeti.CategoryTheory.Abelian.Projective.Resolution

import Mathlib.Algebra.BigOperators.Group.Finset.Sigma
import Mathlib.Algebra.Homology.ShortComplex.ModuleCat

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

As `R` has characteristic two, no signs are needed. Pierce indexes the generators by an ordinal
and the `n`-element sets by increasing `n`-tuples; here they are finite subsets of `ι`.

Pierce uses this resolution to show that the free Boolean ring on `ℵₙ` generators has global
dimension `n + 1`: if the ideal of the generators had projective dimension less than `n`, then the
image of `d` in `Pₙ₋₁` would be projective, and the explicit form of the resolution leads to a
contradiction.

Here all the `Pₙ` are submodules of the free module `Finset ι →₀ R` on the finite subsets of `ι`,
with one differential `TauCeti.PierceResolution.differential` for all degrees. The span `P₀` of
`x_∅` is a copy of `R`, and the degree zero component of `d` on `P₁` is the augmentation.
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

* `TauCeti.PierceResolution.differential_comp_differential`: `d ∘ d = 0`.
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

variable {R : Type u} [BooleanRing R] {ι : Type w} (e : ι → R)

/-! ### The terms of the resolution -/

/-- **Pierce's module `Pₙ`**: the span of the vectors `x_s = single s (∏ i ∈ s, e i)` for the
`n`-element subsets `s` of `ι`. -/
def term (n : ℕ) : Submodule R (Finset ι →₀ R) :=
  Submodule.span R ((fun s ↦ single s (∏ i ∈ s, e i)) '' {s | s.card = n})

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
  induction hx using Submodule.span_induction with
  | mem y hy =>
    obtain ⟨t, ht, rfl⟩ := hy
    exact single_eq_of_ne (by rintro rfl; exact hs ht)
  | zero => rfl
  | add y z _ _ hy hz => simp [hy, hz]
  | smul r y _ hy => simp [hy]

/-- The coefficient of an element of `Pₙ` at `s` is a multiple of `N(s)`. -/
theorem prod_mul_apply_of_mem_term {n : ℕ} {x : Finset ι →₀ R} (hx : x ∈ term e n)
    (s : Finset ι) : (∏ i ∈ s, e i) * x s = x s := by
  induction hx using Submodule.span_induction with
  | mem y hy =>
    obtain ⟨t, -, rfl⟩ := hy
    by_cases h : t = s
    · subst h; simp [BooleanRing.mul_self]
    · simp [single_eq_of_ne' h]
  | zero => simp
  | add y z _ _ hy hz => simp [mul_add, hy, hz]
  | smul r y _ hy => simp [mul_left_comm _ r, hy]

/-- **Pierce's description of `Pₙ`**: it consists of the finitely supported functions on the
`n`-element subsets `s` of `ι` whose value at `s` lies in `R N(s)`. -/
theorem mem_term_iff {n : ℕ} {x : Finset ι →₀ R} :
    x ∈ term e n ↔ (∀ s : Finset ι, s.card ≠ n → x s = 0) ∧
      ∀ s : Finset ι, (∏ i ∈ s, e i) * x s = x s := by
  refine ⟨fun hx ↦ ⟨fun _ ↦ apply_eq_zero_of_mem_term hx, prod_mul_apply_of_mem_term hx⟩,
    fun ⟨h₁, h₂⟩ ↦ ?_⟩
  rw [← x.sum_single]
  refine sum_mem fun s hs ↦ ?_
  have hsn : s.card = n := by_contra fun h ↦ (mem_support_iff.mp hs) (h₁ s h)
  rw [← h₂ s, mul_comm, ← smul_eq_mul, ← smul_single]
  exact Submodule.smul_mem _ _ (single_prod_mem_term hsn)

/-- `P₀` is the copy of `R` on the empty set. -/
theorem eq_single_empty_of_mem_term_zero {x : Finset ι →₀ R} (hx : x ∈ term e 0) :
    x = single ∅ (x ∅) := by
  ext s
  by_cases hs : s = ∅
  · simp [hs]
  · rw [apply_eq_zero_of_mem_term hx (by simpa using hs), single_eq_of_ne hs]

/-- Every element of `Pₙ₊₁` is fixed by some element of the ideal spanned by `e`. -/
theorem exists_smul_eq_self_of_mem_term {n : ℕ} {x : Finset ι →₀ R} (hx : x ∈ term e (n + 1)) :
    ∃ a ∈ Ideal.span (Set.range e), a • x = x := by
  classical
  induction hx using Submodule.span_induction with
  | mem y hy =>
    obtain ⟨s, hs, rfl⟩ := hy
    obtain ⟨i, hi⟩ : s.Nonempty := Finset.card_pos.mp (by simp_all)
    refine ⟨e i, Ideal.subset_span ⟨i, rfl⟩, ?_⟩
    simp only [smul_single, smul_eq_mul]
    rw [← Finset.mul_prod_erase s e hi, ← mul_assoc, BooleanRing.mul_self]
  | zero => exact ⟨0, zero_mem _, smul_zero _⟩
  | add y z _ _ hy hz =>
    -- If `a` fixes `y` and `b` fixes `z`, then `a + b - a b` fixes `y + z`.
    obtain ⟨a, ha, hay⟩ := hy
    obtain ⟨b, hb, hbz⟩ := hz
    refine ⟨a + b - a * b, sub_mem (add_mem ha hb) (Ideal.mul_mem_right _ _ ha), ?_⟩
    have hy : (a + b - a * b) • y = y := by
      rw [sub_smul, add_smul, mul_comm a b, mul_smul, hay, add_sub_cancel_right]
    have hz : (a + b - a * b) • z = z := by
      rw [sub_smul, add_smul, mul_smul, hbz, add_sub_cancel_left]
    rw [smul_add, hy, hz]
  | smul r y _ hy =>
    obtain ⟨a, ha, hay⟩ := hy
    exact ⟨a, ha, by rw [smul_comm, hay]⟩

/-- An idempotent projection of the free module onto `Pₙ`. -/
private def termProj (n : ℕ) : (Finset ι →₀ R) →ₗ[R] Finset ι →₀ R :=
  linearCombination R fun s ↦ if s.card = n then single s (∏ i ∈ s, e i) else 0

private theorem termProj_mem (n : ℕ) (x : Finset ι →₀ R) : termProj (e := e) n x ∈ term e n := by
  have : LinearMap.range (termProj (e := e) n) ≤ term e n := by
    rw [termProj, range_linearCombination, Submodule.span_le]
    rintro _ ⟨s, rfl⟩
    dsimp only
    split_ifs with hs
    · exact single_prod_mem_term hs
    · exact zero_mem _
  exact this ⟨x, rfl⟩

private theorem termProj_eq_self (n : ℕ) {x : Finset ι →₀ R} (hx : x ∈ term e n) :
    termProj (e := e) n x = x := by
  induction hx using Submodule.span_induction with
  | mem y hy =>
    obtain ⟨s, hs, rfl⟩ := hy
    simp_all [termProj, BooleanRing.mul_self]
  | zero => exact map_zero _
  | add y z _ _ hy hz => rw [map_add, hy, hz]
  | smul r y _ hy => rw [map_smul, hy]

/-- **Pierce's module `Pₙ` is projective**: it is a direct summand of the free module on the finite
subsets of `ι`. -/
instance projective_term (n : ℕ) : Module.Projective R (term e n) :=
  .of_split (term e n).subtype ((termProj n).codRestrict _ (termProj_mem n))
    (LinearMap.ext fun x ↦ Subtype.ext (termProj_eq_self n x.property))

/-! ### The differential and the wedge operators -/

variable [DecidableEq ι]

variable (e) in
/-- **Pierce's differential** on the free module on the finite subsets of `ι`: the basis vector
`[t]` of a finite set `t` goes to `∑_{i ∈ t} e i [t \ {i}]`. -/
def differential : (Finset ι →₀ R) →ₗ[R] Finset ι →₀ R :=
  linearCombination R fun t ↦ ∑ i ∈ t, single (t.erase i) (e i)

/-- The differential on a multiple of a basis vector. -/
@[simp]
theorem differential_single (t : Finset ι) (r : R) :
    differential e (single t r) = ∑ i ∈ t, single (t.erase i) (r * e i) := by
  simp [differential, Finset.smul_sum]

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
/-- `d ∘ d = 0`: the two ways of removing two elements `i ≠ j` from a set cancel, since `R` has
characteristic two. -/
theorem differential_comp_differential : differential e ∘ₗ differential e = 0 := by
  refine lhom_ext fun t r ↦ ?_
  simp only [LinearMap.comp_apply, differential_single, map_sum, LinearMap.zero_apply]
  rw [Finset.sum_sigma']
  -- Swapping the two removed elements is a fixed-point free involution on the terms of the sum.
  refine Finset.sum_involution (fun x _ ↦ ⟨x.2, x.1⟩) (fun x _ ↦ ?_) (fun x hx _ h ↦ ?_)
    (fun x hx ↦ ?_) (fun _ _ ↦ rfl)
  · rw [Finset.erase_right_comm, mul_right_comm, ← two_smul R, ← one_add_one_eq_two,
      BooleanRing.add_self, zero_smul]
  · simp only [Finset.mem_sigma, Finset.mem_erase] at hx
    exact hx.2.1 (congrArg Sigma.fst h)
  · simp only [Finset.mem_sigma, Finset.mem_erase] at hx ⊢
    exact ⟨hx.2.2, Ne.symm hx.2.1, hx.1⟩

/-- `d (d x) = 0`. -/
@[simp]
theorem differential_differential (x : Finset ι →₀ R) :
    differential e (differential e x) = 0 :=
  LinearMap.congr_fun (differential_comp_differential e) x

variable (e) in
/-- **The homotopy formula** `d ∘ wedge j + wedge j ∘ d = e j`. -/
theorem differential_comp_wedge_add_wedge_comp_differential (j : ι) :
    differential e ∘ₗ wedge e j + wedge e j ∘ₗ differential e = e j • LinearMap.id := by
  refine lhom_ext fun s r ↦ ?_
  simp only [LinearMap.add_apply, LinearMap.comp_apply, LinearMap.smul_apply, LinearMap.id_apply,
    wedge_single, differential_single, map_sum, smul_single, smul_eq_mul]
  by_cases hj : j ∈ s
  · -- Only the term removing `j` survives in `wedge j (d [s])`.
    simp only [hj, ↓reduceIte, map_zero, zero_add]
    rw [Finset.sum_eq_single j]
    · simp only [Finset.notMem_erase, ↓reduceIte]
      rw [Finset.insert_erase hj, mul_assoc, BooleanRing.mul_self, mul_comm]
    · intro i _ hij
      simp [Finset.mem_erase, Ne.symm hij, hj]
    · exact fun h ↦ absurd hj h
  · -- The terms of `d (wedge j [s])` removing some `i ≠ j` cancel those of `wedge j (d [s])`.
    simp only [hj, ↓reduceIte, differential_single]
    rw [Finset.sum_insert hj, Finset.erase_insert hj, mul_assoc, BooleanRing.mul_self, mul_comm,
      add_assoc, ← Finset.sum_add_distrib]
    convert add_zero (single s (e j * r)) using 2
    refine Finset.sum_eq_zero fun i hi ↦ ?_
    have hij : j ≠ i := fun h ↦ hj (h ▸ hi)
    simp only [Finset.mem_erase, hj, and_false, ↓reduceIte, Finset.erase_insert_of_ne hij]
    rw [show e j * r * e i = r * e i * e j by ring, ← two_smul R, ← one_add_one_eq_two,
      BooleanRing.add_self, zero_smul]

/-- The homotopy formula `d (wedge j x) + wedge j (d x) = e j • x`. -/
theorem differential_wedge_add_wedge_differential (j : ι) (x : Finset ι →₀ R) :
    differential e (wedge e j x) + wedge e j (differential e x) = e j • x := by
  simpa using LinearMap.congr_fun (differential_comp_wedge_add_wedge_comp_differential e j) x

variable (e) in
/-- Every coefficient of a boundary lies in the ideal spanned by `e`. -/
theorem differential_apply_mem_span (x : Finset ι →₀ R) (s : Finset ι) :
    differential e x s ∈ Ideal.span (Set.range e) := by
  induction x using Finsupp.induction_linear with
  | zero => simp
  | add x y hx hy => simpa using add_mem hx hy
  | single t r =>
    simp only [differential_single, _root_.sum_apply]
    refine sum_mem fun i _ ↦ ?_
    rw [single_apply]
    split_ifs
    · exact Ideal.mul_mem_left _ _ (Ideal.subset_span ⟨i, rfl⟩)
    · exact zero_mem _

/-- The differential maps `Pₙ₊₁` to `Pₙ`. -/
theorem differential_mem_term {n : ℕ} {x : Finset ι →₀ R} (hx : x ∈ term e (n + 1)) :
    differential e x ∈ term e n := by
  refine (Submodule.span_le (p := (term e n).comap (differential e))).mpr ?_ hx
  rintro _ ⟨s, hs, rfl⟩
  simp only [SetLike.mem_coe, Submodule.mem_comap, differential_single]
  refine sum_mem fun i hi ↦ ?_
  -- `N(s) e i = e i N(s \ {i})`, so each term is a multiple of a generator of `Pₙ`.
  rw [← Finset.mul_prod_erase s e hi, mul_comm, ← mul_assoc, BooleanRing.mul_self, ← smul_eq_mul,
    ← smul_single]
  refine Submodule.smul_mem _ _ (single_prod_mem_term ?_)
  simp_all [Finset.card_erase_of_mem hi]

/-- The wedge operators map `Pₙ` to `Pₙ₊₁`. -/
theorem wedge_mem_term {n : ℕ} (j : ι) {x : Finset ι →₀ R} (hx : x ∈ term e n) :
    wedge e j x ∈ term e (n + 1) := by
  refine (Submodule.span_le (p := (term e (n + 1)).comap (wedge e j))).mpr ?_ hx
  rintro _ ⟨s, hs, rfl⟩
  simp only [SetLike.mem_coe, Submodule.mem_comap, wedge_single]
  split_ifs with hj
  · exact zero_mem _
  · rw [mul_comm, ← Finset.prod_insert hj]
    refine single_prod_mem_term ?_
    simp_all [Finset.card_insert_of_notMem hj]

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
/-- `d ∘ d = 0` on Pierce's modules. -/
theorem termDifferential_comp_termDifferential (n : ℕ) :
    termDifferential e n ∘ₗ termDifferential e (n + 1) = 0 :=
  LinearMap.ext fun x ↦ Subtype.ext (differential_differential x.val)

/-! ### The augmentation -/

variable (e) in
/-- **The augmentation** `P₁ → J` onto the ideal `J` spanned by `e`: the coefficient of the empty
set in the boundary, so that `x_{i} ↦ e i`. -/
def augmentation : term e 1 →ₗ[R] Ideal.span (Set.range e) :=
  (FunLike.evalLinearMap R (Finset ι →₀ R) ∅ ∘ₗ differential e ∘ₗ (term e 1).subtype).codRestrict _
    fun x ↦ differential_apply_mem_span e x.val ∅

/-- The augmentation is computed by the coefficient of the empty set in the boundary. -/
@[simp]
theorem coe_augmentation_apply (x : term e 1) :
    (augmentation e x : R) = differential e x ∅ :=
  (rfl)

variable (e) in
/-- The augmentation kills the boundaries. -/
theorem augmentation_comp_termDifferential : augmentation e ∘ₗ termDifferential e 1 = 0 :=
  LinearMap.ext fun x ↦ Subtype.ext (by simp)

/-- The augmentation sends `x_{i}` to `e i`. -/
theorem augmentation_single_singleton (i : ι) :
    (augmentation e ⟨single {i} (e i), single_singleton_mem_term_one i⟩ : R) = e i := by
  simp [BooleanRing.mul_self]

/-- The augmentation is surjective. -/
theorem augmentation_surjective : Function.Surjective (augmentation e) := by
  rintro ⟨a, ha⟩
  induction ha using Submodule.span_induction with
  | mem a ha =>
    obtain ⟨i, rfl⟩ := ha
    exact ⟨_, Subtype.ext (augmentation_single_singleton i)⟩
  | zero => exact ⟨0, map_zero _⟩
  | add a b ha hb hxa hxb =>
    obtain ⟨x, hx⟩ := hxa
    obtain ⟨y, hy⟩ := hxb
    exact ⟨x + y, by rw [map_add, hx, hy]; rfl⟩
  | smul r a ha hxa =>
    obtain ⟨x, hx⟩ := hxa
    exact ⟨r • x, by rw [map_smul, hx]; rfl⟩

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
    fun n ↦ ModuleCat.hom_ext (termDifferential_comp_termDifferential e (n + 1))

/-- The differentials of `TauCeti.PierceResolution.complex` are restrictions of
`TauCeti.PierceResolution.differential`. -/
theorem complex_d (n : ℕ) :
    (complex e).d (n + 1) n = ModuleCat.ofHom (termDifferential e (n + 1)) := by
  simp [complex]

/-- The augmentation kills the boundaries. -/
theorem complex_d_one_zero_comp_augmentation :
    (complex e).d 1 0 ≫ ModuleCat.ofHom (augmentation e) = 0 := by
  rw [complex_d]
  exact ModuleCat.hom_ext (augmentation_comp_termDifferential e)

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
  obtain ⟨y, hy, rfl⟩ := exists_differential_eq_of_augmentation_eq_zero hx hεx
  exact ⟨⟨y, hy⟩, rfl⟩

/-- `TauCeti.PierceResolution.complex` is exact in positive degrees. -/
theorem complex_exactAt_succ (n : ℕ) : (complex e).ExactAt (n + 1) :=
  ChainComplex.of_exactAt_succ _ _
    (fun n ↦ ModuleCat.hom_ext (termDifferential_comp_termDifferential e (n + 1))) n <| by
    rw [ShortComplex.moduleCat_exact_iff]
    rintro ⟨x, hx⟩ hdx
    obtain ⟨y, hy, rfl⟩ := exists_differential_eq hx (congrArg Subtype.val hdx)
    exact ⟨⟨y, hy⟩, rfl⟩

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
theorem pierceResolution_π_f_zero :
    (pierceResolution e).π.f 0 = ModuleCat.ofHom (augmentation e) :=
  ChainComplex.toSingle₀Equiv_symm_apply_f_zero _ _

end TauCeti
