/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.RingTheory.GradedAlgebra.Basic
public import Mathlib.Algebra.GradedMulAction
public import Mathlib.Algebra.Module.BigOperators
public import Mathlib.Data.ZMod.Defs
import TauCeti.Algebra.Module.GradedModule.Coarsen

/-!
# Basic results on graded algebras

For a ring graded by an ordered monoid and concentrated in nonnegative degrees (for instance a
nonnegatively `ℤ`-graded algebra), the degree-zero component of a product is the product of the
degree-zero components, as for gradings by a canonically ordered monoid
(`GradedRing.projZeroRingHom`). If adding a positive degree strictly increases degrees, an
idempotent with no degree-zero component vanishes: a minimal degree of it is not a degree of its
square.

In any graded ring, multiplication by a homogeneous element `a` of degree `i` sends the
component of `b` of degree `k` to the component of `a * b` of degree `i + k`. Suppose the grading
monoid is left cancellative, so that the degree shift `k ↦ i + k` is injective, and `a` is not a
left zero divisor: `a * y = 0` forces `y = 0` (for instance, `a` is left regular). Then a
component of `b` vanishes whenever the matching component of `a * b` does. In particular, if
`a * b` is homogeneous of degree `i + j`, then `b` is homogeneous of degree `j`. For instance,
dividing a homogeneous polynomial by a linear form that divides it produces a homogeneous
polynomial of one degree less. Pairing against a functional that vanishes off a single degree `d`
sees, against an element of degree `l`, only the component of degree `i` with `i + l = d`.

## Main results

* `TauCeti.GradedAlgebra.mul_le_grade_add`: the product of two homogeneous components is
  contained in the component indexed by the sum of their degrees.
* `TauCeti.GradedAlgebra.coe_decompose_mul_zero_of_nonneg`: in nonnegative degrees, the degree-zero
  component is multiplicative.
* `TauCeti.GradedAlgebra.eq_zero_of_isIdempotentElem_of_decompose_zero`: in nonnegative degrees,
  an idempotent with zero degree-zero component is zero.
* `TauCeti.GradedAlgebra.mem_of_mul_mem_add_of_mem_nonZeroDivisorsLeft`: for a grading by a
  left-cancellative monoid, so that `k ↦ i + k` is injective, if `a ∈ 𝒜 i` is not a left zero
  divisor and `a * b ∈ 𝒜 (i + j)`, then `b ∈ 𝒜 j`.
* `TauCeti.GradedAlgebra.exists_mem_eq_mul_of_dvd`: for a grading by a left-cancellative monoid,
  if `a ∈ 𝒜 i` divides `x ∈ 𝒜 (i + j)`, then `x = a * b` for some `b ∈ 𝒜 j`.
* `TauCeti.GradedAlgebra.mem_of_mul_mul_eq_self`: if `a` has degree `i`, `a * b` and `b * a` have
  degree `0` and `b * a * b = b`, then `b` is homogeneous of every degree `j` with `i + j = 0`;
  `TauCeti.GradedAlgebra.mem_of_mul_eq_algebraMap` is the case of an inverse up to a scalar.
* `TauCeti.GradedAlgebra.mem_iff_forall_mul_mem_of_sum_mul_eq`: if `e = ∑ₐ gₐ tₐ` with `gₐ` of
  degree `sₐ` and `tₐ` of degree `-sₐ`, then `x = x * e` has degree `p` if and only if every
  `x * gₐ` has degree `p + sₐ`. This detects degrees through a decomposition `Ae ≅ ⊕ₐ Af`
  given by homogeneous elements.
* `TauCeti.GradedAlgebra.mem_iff_forall_smul_mem_of_sum_mul_eq`: the same criterion for a graded
  module, `x = e • x` having degree `p` if and only if every `tₐ • x` has degree `-sₐ + p`. This
  detects degrees through the decomposition `eM ≅ ⊕ₐ fM` of the piece cut out by `e`.
* `TauCeti.GradedAlgebra.proj_mem`: the degree-`i` projection lands in the degree-`i` component.
* `TauCeti.GradedAlgebra.proj_of_mem_same` and `TauCeti.GradedAlgebra.proj_of_mem_ne`: the
  degree-`j` projection fixes elements of degree `j` and kills elements of any other degree.
* `TauCeti.GradedAlgebra.proj_zero_mul`: in a `ZMod 2`-graded algebra, the even part of `x * y` is
  `x₀ * y₀ + x₁ * y₁`; `TauCeti.GradedAlgebra.proj_mul_proj_add_of_mul_eq_one` is the case
  `x * y = 1`.
* `TauCeti.GradedAlgebra.apply_coe_decompose_mul_of_forall_ne`: for a functional vanishing off
  one degree `d`, pairing with an element of degree `l` only sees the component of degree `i`,
  where `i + l = d`.
* `TauCeti.GradedAlgebra.isScalarTower_gradeZero`: the scalars act on a graded algebra through its
  degree-zero part.
* `TauCeti.GradedAlgebra.gradeSubmodule`: each homogeneous piece as a submodule over the
  degree-zero semiring.
* `SetLike.GradeZero.isIdempotentElem_coe`: an element of the degree-zero part is idempotent there
  exactly when it is idempotent in the ambient ring.
-/

public section

namespace TauCeti.GradedAlgebra

open DirectSum

section Mul

variable {R A ι : Type*} [Add ι] [Semiring R] [Semiring A] [Module R A] [IsScalarTower R A A]
  (𝒜 : ι → Submodule R A) [SetLike.GradedMul 𝒜]

/-- The product of two homogeneous components lies in the component of the sum of the degrees. -/
theorem mul_le_grade_add (i j : ι) : 𝒜 i * 𝒜 j ≤ 𝒜 (i + j) :=
  Submodule.mul_le.mpr fun _ ha _ hb ↦ SetLike.mul_mem_graded ha hb

end Mul

/-- The images of a multiplicative family of submodules under an algebra homomorphism again form
a multiplicative family. -/
theorem gradedMonoid_map {ι R A B : Type*} [AddMonoid ι] [CommSemiring R] [Semiring A]
    [Semiring B] [Algebra R A] [Algebra R B] (𝒜 : ι → Submodule R A) [SetLike.GradedMonoid 𝒜]
    (f : A →ₐ[R] B) : SetLike.GradedMonoid fun i ↦ (𝒜 i).map f.toLinearMap where
  one_mem := Submodule.mem_map.mpr ⟨1, SetLike.one_mem_graded 𝒜, map_one f⟩
  mul_mem _ _ _ _ ha hb := by
    obtain ⟨a, ha', rfl⟩ := Submodule.mem_map.mp ha
    obtain ⟨b, hb', rfl⟩ := Submodule.mem_map.mp hb
    exact Submodule.mem_map.mpr ⟨a * b, SetLike.mul_mem_graded ha' hb', map_mul f a b⟩

/-- The preimages of a multiplicative family of submodules under an algebra homomorphism again form
a multiplicative family. -/
theorem gradedMonoid_comap {ι R A B : Type*} [AddMonoid ι] [CommSemiring R] [Semiring A]
    [Semiring B] [Algebra R A] [Algebra R B] (ℬ : ι → Submodule R B) [SetLike.GradedMonoid ℬ]
    (f : A →ₐ[R] B) : SetLike.GradedMonoid fun i ↦ (ℬ i).comap f.toLinearMap where
  one_mem := by
    rw [Submodule.mem_comap, AlgHom.toLinearMap_apply, map_one]
    exact SetLike.one_mem_graded ℬ
  mul_mem _ _ _ _ ha hb := by
    rw [Submodule.mem_comap, AlgHom.toLinearMap_apply] at ha hb ⊢
    rw [map_mul]
    exact SetLike.mul_mem_graded ha hb

section Nonneg

variable {ι A σ : Type*} [DecidableEq ι] [AddMonoid ι] [PartialOrder ι] [Semiring A]
  [SetLike σ A] [AddSubmonoidClass σ A] {𝒜 : ι → σ} [GradedRing 𝒜]

/-- **The degree-zero component is multiplicative in nonnegative degrees.** If every component of
degree `p` with `¬0 ≤ p` vanishes, the degree-zero component of a product is the product of the
degree-zero components. This extends `GradedRing.projZeroRingHom`, where the grading monoid is
canonically ordered, to gradings by ordered monoids such as `ℤ` or `ℤ × ℤ`. -/
theorem coe_decompose_mul_zero_of_nonneg [AddLeftMono ι] (hneg : ∀ p, ¬0 ≤ p → ∀ a ∈ 𝒜 p, a = 0)
    (x y : A) : (decompose 𝒜 (x * y) 0 : A) = decompose 𝒜 x 0 * decompose 𝒜 y 0 := by
  induction x using DirectSum.Decomposition.inductionOn 𝒜 with
  | zero => simp
  | add x x' hx hx' => simp only [add_mul, decompose_add, DirectSum.add_apply,
    AddMemClass.coe_add, hx, hx']
  | @homogeneous i x =>
    obtain ⟨c, hc⟩ := x
    induction y using DirectSum.Decomposition.inductionOn 𝒜 with
    | zero => simp
    | add y y' hy hy' =>
      simp only [mul_add, decompose_add, DirectSum.add_apply, AddMemClass.coe_add, hy, hy']
    | @homogeneous j y =>
      obtain ⟨c', hc'⟩ := y
      dsimp only
      by_cases hi : 0 ≤ i
      swap
      · simp [hneg i hi c hc]
      by_cases hj : 0 ≤ j
      swap
      · simp [hneg j hj c' hc']
      by_cases h : i + j = 0
      · -- `0 ≤ i ≤ i + j = 0` forces `i = 0`, and then `j = i + j = 0`.
        obtain rfl : i = 0 := le_antisymm (h ▸ le_add_of_nonneg_right hj) hi
        obtain rfl : j = 0 := by rwa [zero_add] at h
        rw [decompose_of_mem_same 𝒜 (by simpa using SetLike.GradedMul.mul_mem hc hc'),
          decompose_of_mem_same 𝒜 hc, decompose_of_mem_same 𝒜 hc']
      · rw [decompose_of_mem_ne 𝒜 (SetLike.GradedMul.mul_mem hc hc') h]
        rcases eq_or_ne i 0 with rfl | h'
        · rw [decompose_of_mem_ne 𝒜 hc' (by simpa using h), mul_zero]
        · rw [decompose_of_mem_ne 𝒜 hc h', zero_mul]

/-- **An idempotent with no degree-zero component vanishes** in nonnegative degrees: if every
component of degree `p` with `¬0 ≤ p` vanishes and adding a positive degree strictly increases
degrees, then an idempotent whose degree-zero component is zero is zero. -/
theorem eq_zero_of_isIdempotentElem_of_decompose_zero [AddLeftStrictMono ι]
    (hneg : ∀ p, ¬0 ≤ p → ∀ a ∈ 𝒜 p, a = 0) {f : A} (hf : IsIdempotentElem f)
    (h0 : (decompose 𝒜 f 0 : A) = 0) : f = 0 := by
  classical
  -- The degrees of `f` are positive. A minimal degree `s` of `f` is not a degree of `f * f = f`:
  -- every degree of `f * f` has the form `a + b` with `a` a degree of `f` and `b > 0`, so `a < s`.
  suffices h : decompose 𝒜 f = 0 by simpa using congrArg (decompose 𝒜).symm h
  rw [← DFinsupp.support_eq_empty, ← Finset.not_nonempty_iff_eq_empty]
  intro hne
  obtain ⟨s, hmin⟩ := (decompose 𝒜 f).support.exists_minimal hne
  refine DFinsupp.mem_support_iff.mp hmin.prop (ZeroMemClass.coe_eq_zero.mp ?_)
  conv_lhs => rw [← hf.eq, decompose_mul, coe_mul_apply]
  refine Finset.sum_eq_zero fun ⟨a, b⟩ hab ↦ absurd hab ?_
  simp only [Finset.mem_filter, Finset.mem_product, DFinsupp.mem_support_iff, not_and]
  rintro ⟨ha, hb⟩ rfl
  have hb0 : 0 ≤ b := by_contra fun h ↦ hb (Subtype.ext (hneg b h _ (decompose 𝒜 f b).property))
  have hb' : b ≠ 0 := by
    rintro rfl
    exact hb (ZeroMemClass.coe_eq_zero.mp h0)
  exact hmin.not_lt (DFinsupp.mem_support_iff.mpr ha) (lt_add_of_pos_right a (hb0.lt_of_ne' hb'))

end Nonneg

section Regular

variable {A ι σ : Type*} [AddLeftCancelMonoid ι] [DecidableEq ι] [Semiring A] [SetLike σ A]
  [AddSubmonoidClass σ A] (𝒜 : ι → σ) [GradedRing 𝒜]

/-- **Cancelling a homogeneous factor that is not a left zero divisor.** Let the grading monoid be
left cancellative, so that the degree shift `k ↦ i + k` is injective. If `a` is homogeneous of
degree `i` and not a left zero divisor, meaning that `a * y = 0` forces `y = 0` (for instance, `a`
is left regular), and `a * b` is homogeneous of degree `i + j`, then `b` is homogeneous of degree
`j`. -/
theorem mem_of_mul_mem_add_of_mem_nonZeroDivisorsLeft {a b : A} {i j : ι} (ha : a ∈ 𝒜 i)
    (hreg : a ∈ nonZeroDivisorsLeft A) (hab : a * b ∈ 𝒜 (i + j)) : b ∈ 𝒜 j := by
  classical
  -- For `k ≠ j`, the degree-`(i + k)` component of `a * b` is `a * b_k`, where `b_k` is the
  -- degree-`k` component of `b`. It vanishes since `i + k ≠ i + j`, so `b_k = 0`.
  have hk (k : ι) (hk : k ≠ j) : (decompose 𝒜 b k : A) = 0 :=
    (mem_nonZeroDivisorsLeft_iff A).mp hreg _ <| by
      rw [← coe_decompose_mul_add_of_left_mem 𝒜 ha,
        decompose_of_mem_ne 𝒜 hab ((add_right_injective i).ne hk.symm)]
  rw [← sum_support_decompose 𝒜 b]
  refine sum_mem fun k _ ↦ ?_
  obtain rfl | hkj := eq_or_ne k j
  · exact SetLike.coe_mem _
  · rw [hk k hkj]
    exact zero_mem _

/-- **A homogeneous divisor has a homogeneous cofactor.** Let the grading monoid be left
cancellative. If `a` is homogeneous of degree `i` and divides an element `x` of degree `i + j`, then
`x = a * b` for some `b` homogeneous of degree `j`. The element `a` may be a zero divisor. -/
theorem exists_mem_eq_mul_of_dvd {a x : A} {i j : ι} (ha : a ∈ 𝒜 i) (hx : x ∈ 𝒜 (i + j))
    (h : a ∣ x) : ∃ b ∈ 𝒜 j, x = a * b := by
  obtain ⟨c, rfl⟩ := h
  exact ⟨decompose 𝒜 c j, SetLike.coe_mem _, by
    rw [← coe_decompose_mul_add_of_left_mem 𝒜 ha, decompose_of_mem_same 𝒜 hx]⟩

end Regular

section Inverse

variable {A σ ι : Type*} [AddLeftCancelMonoid ι] [DecidableEq ι] [Semiring A] [SetLike σ A]
  [AddSubmonoidClass σ A] (𝒜 : ι → σ) [GradedRing 𝒜]

/-- **A generalised inverse of a homogeneous element is homogeneous.** If `a` is homogeneous of
degree `i`, the products `a * b` and `b * a` have degree `0`, and `b * a * b = b`, then `b` is
homogeneous of every degree `j` with `i + j = 0`. -/
theorem mem_of_mul_mul_eq_self {a b : A} {i j : ι} (hij : i + j = 0) (ha : a ∈ 𝒜 i)
    (hab : a * b ∈ 𝒜 0) (hba : b * a ∈ 𝒜 0) (hbab : b * a * b = b) : b ∈ 𝒜 j := by
  classical
  -- A component of `b` away from degree `j` is killed by `a`, hence by `b * a`, which fixes it.
  have hk (k : ι) (hk : k ≠ j) : (decompose 𝒜 b k : A) = 0 := by
    have hz : a * (decompose 𝒜 b k : A) = 0 := by
      rw [← coe_decompose_mul_add_of_left_mem 𝒜 ha]
      exact decompose_of_mem_ne 𝒜 hab fun h ↦ hk (add_left_cancel (h.symm.trans hij.symm))
    have hf := coe_decompose_mul_add_of_left_mem 𝒜 (b := b) (j := k) hba
    rw [zero_add, hbab] at hf
    rw [hf, mul_assoc, hz, mul_zero]
  rw [← sum_support_decompose 𝒜 b]
  refine sum_mem fun k _ ↦ ?_
  obtain rfl | hkj := eq_or_ne k j
  · exact SetLike.coe_mem _
  · rw [hk k hkj]
    exact zero_mem _

/-- **An inverse up to a scalar of a homogeneous element is homogeneous.** If `a` is homogeneous
of degree `i` and `a * b = b * a = algebraMap R A f` for a scalar `f` with `f • b = b`, then `b`
is homogeneous of every degree `j` with `i + j = 0`. -/
theorem mem_of_mul_eq_algebraMap {R : Type*} [CommSemiring R] [Algebra R A]
    (𝒜 : ι → Submodule R A) [GradedAlgebra 𝒜] {a b : A} {f : R} {i j : ι} (hij : i + j = 0)
    (ha : a ∈ 𝒜 i) (hb : f • b = b) (hab : a * b = algebraMap R A f)
    (hba : b * a = algebraMap R A f) : b ∈ 𝒜 j :=
  mem_of_mul_mul_eq_self 𝒜 hij ha (hab ▸ SetLike.algebraMap_mem_graded 𝒜 f)
    (hba ▸ SetLike.algebraMap_mem_graded 𝒜 f) (by rw [hba, ← Algebra.smul_def, hb])

end Inverse

section Splitting

variable {A σ ι κ : Type*} [AddGroup ι] [Semiring A] [SetLike σ A] [AddSubmonoidClass σ A]
  (𝒜 : ι → σ) [SetLike.GradedMul 𝒜] [Fintype κ]

/-- **Degrees are detected by a homogeneous splitting.** Let `e = ∑ₐ gₐ tₐ` with `gₐ`
homogeneous of degree `sₐ` and `tₐ` of degree `-sₐ`. Then an element `x` with `x * e = x` has
degree `p` exactly when every `x * gₐ` has degree `p + sₐ`. -/
theorem mem_iff_forall_mul_mem_of_sum_mul_eq {g t : κ → A} {s : κ → ι} {e x : A}
    (hg : ∀ a, g a ∈ 𝒜 (s a)) (ht : ∀ a, t a ∈ 𝒜 (-s a)) (hgt : ∑ a, g a * t a = e)
    (hx : x * e = x) {p : ι} : x ∈ 𝒜 p ↔ ∀ a, x * g a ∈ 𝒜 (p + s a) := by
  refine ⟨fun h a ↦ SetLike.mul_mem_graded h (hg a), fun h ↦ ?_⟩
  rw [← hx, ← hgt, Finset.mul_sum]
  refine sum_mem fun a _ ↦ ?_
  simpa only [← mul_assoc, add_neg_cancel_right] using SetLike.mul_mem_graded (h a) (ht a)

end Splitting

section SplittingSMul

variable {A M σ τ ι κ : Type*} [AddGroup ι] [Semiring A] [AddCommMonoid M] [Module A M]
  [SetLike σ A] [SetLike τ M] [AddSubmonoidClass τ M] (𝒜 : ι → σ) (ℳ : ι → τ)
  [SetLike.GradedSMul 𝒜 ℳ] [Fintype κ]

/-- **Degrees in a graded module are detected by a homogeneous splitting.** Let `e = ∑ₐ gₐ tₐ`
with `gₐ` homogeneous of degree `sₐ` and `tₐ` of degree `-sₐ`. Then an element `x` of a graded
module with `e • x = x` has degree `p` exactly when every `tₐ • x` has degree `-sₐ + p`. -/
theorem mem_iff_forall_smul_mem_of_sum_mul_eq {g t : κ → A} {s : κ → ι} {e : A} {x : M}
    (hg : ∀ a, g a ∈ 𝒜 (s a)) (ht : ∀ a, t a ∈ 𝒜 (-s a)) (hgt : ∑ a, g a * t a = e)
    (hx : e • x = x) {p : ι} : x ∈ ℳ p ↔ ∀ a, t a • x ∈ ℳ (-s a + p) := by
  refine ⟨fun h a ↦ SetLike.GradedSMul.smul_mem (ht a) h, fun h ↦ ?_⟩
  rw [← hx, ← hgt, Finset.sum_smul]
  refine sum_mem fun a _ ↦ ?_
  simpa only [mul_smul, vadd_eq_add, add_neg_cancel_left] using
    SetLike.GradedSMul.smul_mem (hg a) (h a)

end SplittingSMul

section Proj

variable {R A ι : Type*} [DecidableEq ι] [AddMonoid ι] [CommSemiring R] [Semiring A]
  [Algebra R A] (𝒜 : ι → Submodule R A) [_root_.GradedAlgebra 𝒜]

/-- The degree-`i` projection of a graded algebra lands in the degree-`i` component. -/
theorem proj_mem (i : ι) (a : A) : _root_.GradedAlgebra.proj 𝒜 i a ∈ 𝒜 i := by
  rw [_root_.GradedAlgebra.proj_apply]
  exact (decompose 𝒜 a i).property

variable {𝒜}

/-- The degree-`i` projection fixes elements of degree `i`. -/
theorem proj_of_mem_same {i : ι} {a : A} (ha : a ∈ 𝒜 i) : _root_.GradedAlgebra.proj 𝒜 i a = a := by
  rw [_root_.GradedAlgebra.proj_apply, decompose_of_mem_same 𝒜 ha]

/-- The degree-`j` projection kills elements of degree `i ≠ j`. -/
theorem proj_of_mem_ne {i j : ι} {a : A} (ha : a ∈ 𝒜 i) (hij : i ≠ j) :
    _root_.GradedAlgebra.proj 𝒜 j a = 0 := by
  rw [_root_.GradedAlgebra.proj_apply, decompose_of_mem_ne 𝒜 ha hij]

end Proj

section ZModTwo

variable {R A : Type*} [CommSemiring R] [Semiring A] [Algebra R A] (𝒜 : ZMod 2 → Submodule R A)
  [_root_.GradedAlgebra 𝒜]

/-- In a `ZMod 2`-graded algebra, the even part of a product is the sum of the product of the even
parts and the product of the odd parts. -/
theorem proj_zero_mul (x y : A) :
    _root_.GradedAlgebra.proj 𝒜 0 (x * y) =
      _root_.GradedAlgebra.proj 𝒜 0 x * _root_.GradedAlgebra.proj 𝒜 0 y +
        _root_.GradedAlgebra.proj 𝒜 1 x * _root_.GradedAlgebra.proj 𝒜 1 y := by
  have h {i j : ZMod 2} (hij : i + j = 0) :
      (DirectSum.decompose 𝒜 ((DirectSum.decompose 𝒜 x i : A) * y) 0 : A) =
        DirectSum.decompose 𝒜 x i * DirectSum.decompose 𝒜 y j := by
    rw [← hij, DirectSum.coe_decompose_mul_add_of_left_mem 𝒜 (SetLike.coe_mem _)]
  simp only [_root_.GradedAlgebra.proj_apply]
  conv_lhs => rw [← TauCeti.coe_decompose_zero_add_coe_decompose_one 𝒜 x]
  rw [add_mul, DirectSum.decompose_add, DirectSum.add_apply, Submodule.coe_add,
    h (add_zero 0), h (by decide : (1 : ZMod 2) + 1 = 0)]

variable {𝒜}

/-- In a `ZMod 2`-graded algebra, the even part of the identity `x * y = 1` is
`x₀ * y₀ + x₁ * y₁ = 1`. -/
theorem proj_mul_proj_add_of_mul_eq_one {x y : A} (hxy : x * y = 1) :
    _root_.GradedAlgebra.proj 𝒜 0 x * _root_.GradedAlgebra.proj 𝒜 0 y +
      _root_.GradedAlgebra.proj 𝒜 1 x * _root_.GradedAlgebra.proj 𝒜 1 y = 1 := by
  rw [← proj_zero_mul, hxy, proj_of_mem_same (SetLike.one_mem_graded 𝒜)]

end ZModTwo

section Functional

variable {A ι σ F M : Type*} [AddRightCancelMonoid ι] [DecidableEq ι] [Semiring A] [SetLike σ A]
  [AddSubmonoidClass σ A] (𝒜 : ι → σ) [GradedRing 𝒜] [AddCommMonoid M] [FunLike F A M]
  [AddMonoidHomClass F A M]

/-- **Pairing against a functional concentrated in one degree.** If `φ` vanishes on every
homogeneous component except that of degree `d`, then pairing `x` with an element `c` of degree
`l` only sees the component of `x` of the complementary degree `i`, where `i + l = d`. -/
theorem apply_coe_decompose_mul_of_forall_ne {φ : F} {d : ι} (hφ : ∀ i ≠ d, ∀ a ∈ 𝒜 i, φ a = 0)
    (x : A) {i l : ι} {c : A} (hc : c ∈ 𝒜 l) (hil : i + l = d) :
    φ ((decompose 𝒜 x i : A) * c) = φ (x * c) := by
  classical
  conv_rhs => rw [← sum_support_decompose 𝒜 x]
  rw [Finset.sum_mul, map_sum, Finset.sum_eq_single i]
  · intro i' _ hi'
    exact hφ _ (fun h ↦ hi' (add_right_cancel (h.trans hil.symm))) _
      (SetLike.mul_mem_graded (SetLike.coe_mem _) hc)
  · intro hi
    rw [DFinsupp.notMem_support_iff.mp hi]
    simp

end Functional

section GradeZero

variable {R A ι : Type*} [AddMonoid ι] [CommSemiring R] [CommSemiring A] [Algebra R A]
  (𝒜 : ι → Submodule R A) [SetLike.GradedMonoid 𝒜]

/-- The scalars of an algebra with a graded monoid of submodules act on it through its degree-zero
part. Only the multiplicative structure of the grading is used, not a decomposition. -/
instance isScalarTower_gradeZero : IsScalarTower R (𝒜 0) A :=
  ⟨fun r a b ↦ by
    simp only [Algebra.smul_def (A := A) (R := 𝒜 0), SetLike.GradeZero.algebraMap_apply,
      Submodule.coe_smul, smul_mul_assoc]⟩

end GradeZero

section GradeSubmodule

variable {A ι σ : Type*} [AddMonoid ι] [CommSemiring A] [SetLike σ A]
  [AddSubmonoidClass σ A] (𝒜 : ι → σ) [SetLike.GradedMonoid 𝒜]

/-- The degree-`i` piece as a submodule of the ambient semiring over its degree-zero part.
The scalar action is multiplication in the ambient semiring. -/
def gradeSubmodule (i : ι) : Submodule (𝒜 0) A where
  carrier := 𝒜 i
  zero_mem' := zero_mem _
  add_mem' := add_mem
  smul_mem' a x hx := by
    simpa only [Algebra.smul_def, SetLike.GradeZero.algebraMap_apply, zero_add,
      SetLike.mem_coe] using SetLike.mul_mem_graded a.property hx

/-- Passing to the degree-zero scalar action preserves the underlying homogeneous piece. -/
@[simp]
theorem mem_gradeSubmodule {i : ι} {x : A} :
    x ∈ gradeSubmodule 𝒜 i ↔ x ∈ 𝒜 i :=
  Iff.rfl

/-- The carrier of the degree-zero scalar submodule is the homogeneous piece. -/
@[simp]
theorem coe_gradeSubmodule (i : ι) : (gradeSubmodule 𝒜 i : Set A) = 𝒜 i :=
  (rfl)

/-- The degree-zero scalar action on a piece is multiplication in the ambient semiring. -/
theorem coe_smul_gradeSubmodule {i : ι} (a : 𝒜 0) (x : gradeSubmodule 𝒜 i) :
    ((a • x : gradeSubmodule 𝒜 i) : A) = a * x := by
  rw [Submodule.coe_smul, Algebra.smul_def, SetLike.GradeZero.algebraMap_apply]

end GradeSubmodule

end TauCeti.GradedAlgebra

namespace SetLike.GradeZero

variable {ι R σ : Type*} [Semiring R] [AddMonoid ι] [SetLike σ R] [AddSubmonoidClass σ R]
  {A : ι → σ} [SetLike.GradedMonoid A]

/-- An element of the degree-zero part is idempotent in the ambient semiring exactly when it is
idempotent in the degree-zero part. -/
@[simp, norm_cast]
theorem isIdempotentElem_coe {x : A 0} : IsIdempotentElem (x : R) ↔ IsIdempotentElem x := by
  rw [IsIdempotentElem, IsIdempotentElem, Subtype.ext_iff, coe_mul]

end SetLike.GradeZero
