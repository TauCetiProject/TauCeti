/-
Copyright (c) 2026 Mei contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Codex
-/
module

public import Mathlib.RingTheory.FilteredAlgebra.Basic
public import Mathlib.RingTheory.Ideal.Maps
public import Mathlib.RingTheory.Ideal.Operations
public import Mathlib.RingTheory.Ideal.Quotient.Defs

/-!
# Decreasing filtrations by two-sided ideals

An `AlgFiltration` is a multiplicative decreasing family of two-sided ideals,
starting with the whole semiring. Multiplication may be noncommutative. For rings,
these are the filtrations used to form inverse limits of quotient rings.

The same family carries Mathlib's `IsRingFiltration` on the order dual of the
natural numbers; its strict part at `k` is the ideal at `k + 1`.

The ideals of a filtration form a `SetLike.GradedMonoid`. For any family of ideals with this
property, the preimages under a ring homomorphism have it too (`Ideal.gradedMonoid_comap`). For a
decreasing family of additive subgroups with this property, congruences `a' ≡ a` modulo the next
step can be multiplied (`SetLike.GradedMonoid.mul_sub_mul_mem`); for ideals of a commutative ring,
so can the congruences `a' ≡ cᵐ a`, for `a` of order `m` (`Ideal.mul_sub_pow_mul_mem`).

Adapted from `yuma-mizuno-lean/Mei`, commit
`7f1e4c7714fb020473694755ad8748c8f15d0e7f`,
`Mei/RingTheory/FilteredAlgebra/Basic.lean` (Apache 2.0).
-/

public section

namespace TauCeti

/-- A decreasing multiplicative filtration of an associative semiring by two-sided ideals. -/
@[ext]
structure AlgFiltration (A : Type*) [Semiring A] where
  /-- Terms of filtration order at least `k`. -/
  ideal : ℕ → Ideal A
  /-- Every term is two-sided, so ring quotients inherit multiplication. -/
  isTwoSided : ∀ k, (ideal k).IsTwoSided
  /-- Higher orders give smaller ideals. -/
  antitone : Antitone ideal
  /-- Every element has order at least zero. -/
  ideal_zero : ideal 0 = ⊤
  /-- Multiplication adds filtration orders. -/
  mul_mem : ∀ {a b : ℕ} {x y : A}, x ∈ ideal a → y ∈ ideal b → x * y ∈ ideal (a + b)

namespace AlgFiltration

variable {A : Type*} [Semiring A] (F : AlgFiltration A)

attribute [instance] isTwoSided
attribute [simp] ideal_zero

/-- The ideals of a filtration, regarded as submodules over the scalar ring. -/
@[expose]
def toSubmodule (R : Type*) [Semiring R] [Module R A] [IsScalarTower R A A] : ℕ → Submodule R A :=
  fun k => (F.ideal k).restrictScalars R

@[simp]
theorem toSubmodule_apply (R : Type*) [Semiring R] [Module R A] [IsScalarTower R A A] (k : ℕ) :
    F.toSubmodule R k = (F.ideal k).restrictScalars R := (rfl)

/-- Scalar restriction preserves the decreasing order of the filtration. -/
theorem toSubmodule_antitone (R : Type*) [Semiring R] [Module R A] [IsScalarTower R A A] :
    Antitone (F.toSubmodule R) :=
  fun _ _ h => Submodule.restrictScalars_mono R (F.antitone h)

/-- The zeroth scalar-restricted filtration term is the whole coefficient module. -/
theorem toSubmodule_zero (R : Type*) [Semiring R] [Module R A] [IsScalarTower R A A] :
    F.toSubmodule R 0 = ⊤ := by
  ext
  simp

/-- The terms of a filtration, regarded as submodules over the scalar ring, form a graded monoid:
`1` lies in the term of order zero, and multiplication adds filtration orders. -/
instance (R : Type*) [Semiring R] [Module R A] [IsScalarTower R A A] :
    SetLike.GradedMonoid (F.toSubmodule R) where
  one_mem := by simp
  mul_mem _ _ _ _ ha hb := by
    rw [toSubmodule_apply, Submodule.restrictScalars_mem] at ha hb ⊢
    exact F.mul_mem ha hb

/-- The ideals of a filtration form a graded monoid: `1` lies in the term of order zero, and
multiplication adds filtration orders. -/
instance : SetLike.GradedMonoid F.ideal where
  one_mem := by simp
  mul_mem _ _ _ _ := F.mul_mem

/-- The product of the filtration ideals of orders `m` and `n` lies in the one of order
`m + n`. -/
theorem ideal_mul_le (m n : ℕ) : F.ideal m * F.ideal n ≤ F.ideal (m + n) :=
  Ideal.mul_le.mpr fun _ hx _ hy ↦ F.mul_mem hx hy

/-- Powers of the first filtration ideal lie in the corresponding filtration ideals. -/
theorem ideal_one_pow_le (k : ℕ) : F.ideal 1 ^ k ≤ F.ideal k := by
  induction k with
  | zero => simp only [Submodule.pow_zero, Ideal.one_eq_top, ideal_zero, le_refl]
  | succ k ih =>
    rw [Ideal.IsTwoSided.pow_succ, Ideal.mul_le]
    intro x hx y hy
    simpa only [Nat.add_comm 1 k] using F.mul_mem hx (ih hy)

variable {F} in
/-- For a separated filtration, `⋂ₙ Fⁿ = 0`, every nonzero element has an exact order: it lies
in `Fⁿ` but not in `Fⁿ⁺¹` for some `n`. -/
theorem exists_mem_notMem_succ (hF : ∀ x, (∀ n, x ∈ F.ideal n) → x = 0) {x : A} (hx : x ≠ 0) :
    ∃ n, x ∈ F.ideal n ∧ x ∉ F.ideal (n + 1) := by
  classical
  have h : ∃ k, x ∉ F.ideal k := by
    by_contra! h
    exact hx (hF x h)
  obtain ⟨n, hn⟩ : ∃ n, Nat.find h = n + 1 :=
    Nat.exists_eq_succ_of_ne_zero fun h0 => Nat.find_spec h (h0 ▸ by simp)
  exact ⟨n, by_contra fun hxn => Nat.find_min h (by omega) hxn, hn ▸ Nat.find_spec h⟩

/-- The decreasing family, viewed with increasing order-dual indices. -/
def orderDual : ℕᵒᵈ → Ideal A := fun k => F.ideal k.ofDual

/-- Evaluation of the order-dual family. -/
@[simp]
theorem orderDual_apply (k : ℕᵒᵈ) : F.orderDual k = F.ideal k.ofDual := (rfl)

/-- The ideal filtration is a ring filtration in Mathlib's sense. -/
instance instIsRingFiltration :
    IsRingFiltration F.orderDual (fun k => F.ideal (k.ofDual + 1)) where
  mono _ _ h := F.antitone h
  is_le := by
    intro i j h
    exact F.antitone (Nat.succ_le_of_lt h)
  is_sup B j h := h (OrderDual.toDual (j.ofDual + 1)) (Nat.lt_succ_self _)
  one_mem := by simp
  mul_mem := fun {_ _ _ _} hx hy => F.mul_mem hx hy

section Ring

variable {A : Type*} [Ring A] (F : AlgFiltration A)

/-- In the quotient by the order-`k` ideal, an element of filtration order at least one has
vanishing `k`-th power. -/
theorem mk_pow_eq_zero_of_mem_ideal_one {x : A} (hx : x ∈ F.ideal 1) (k : ℕ) :
    Ideal.Quotient.mk (F.ideal k) x ^ k = 0 := by
  rw [← map_pow, Ideal.Quotient.eq_zero_iff_mem]
  exact F.ideal_one_pow_le k (Ideal.pow_mem_pow hx k)

end Ring

end AlgFiltration
end TauCeti

/-- **Congruences modulo the next step of a filtration multiply**: for a decreasing multiplicative
family `F` of additive subgroups of a ring, `a ∈ F m` and `b ∈ F n`, if `a' ≡ a` modulo `F (m + 1)`
and `b' ≡ b` modulo `F (n + 1)`, then `a' b' ≡ a b` modulo `F (m + n + 1)`. So the multiplication
passes to the quotients `F n / F (n + 1)`. -/
theorem SetLike.GradedMonoid.mul_sub_mul_mem {S A : Type*} [Ring A] [SetLike S A]
    [AddSubgroupClass S A] [Preorder S] [IsMemLE S A] {F : ℕ → S} [SetLike.GradedMonoid F]
    (hF : Antitone F) {m n : ℕ} {a a' b b' : A} (ha : a ∈ F m) (hb : b ∈ F n)
    (ha' : a' - a ∈ F (m + 1)) (hb' : b' - b ∈ F (n + 1)) :
    a' * b' - a * b ∈ F (m + n + 1) := by
  have hbn : b' ∈ F n := by
    simpa using add_mem (mem_of_le_of_mem (hF n.le_succ) hb') hb
  have h₁ := SetLike.mul_mem_graded ha' hbn
  have h₂ := SetLike.mul_mem_graded ha hb'
  rw [add_right_comm] at h₁
  rw [← add_assoc] at h₂
  simpa [sub_mul, mul_sub] using add_mem h₁ h₂

namespace Ideal

variable {A : Type*} [Semiring A]

/-- Powers of a two-sided ideal give a decreasing multiplicative filtration. -/
def algFiltration (I : Ideal A) [I.IsTwoSided] : TauCeti.AlgFiltration A where
  ideal k := I ^ k
  isTwoSided _ := inferInstance
  antitone := fun _ _ h => Ideal.pow_le_pow_right h
  ideal_zero := by simp
  mul_mem {a b} {x y} hx hy := by
    rw [Ideal.IsTwoSided.pow_add]
    exact Ideal.mul_mem_mul hx hy

/-- The terms of the ideal-adic filtration are the powers of its ideal. -/
@[simp]
theorem algFiltration_ideal (I : Ideal A) [I.IsTwoSided] (k : ℕ) :
    I.algFiltration.ideal k = I ^ k := (rfl)

/-- The preimages of a multiplicative family of ideals under a ring homomorphism form a
multiplicative family. -/
theorem gradedMonoid_comap {ι B : Type*} [AddMonoid ι] [Semiring B] (F : ι → Ideal B)
    [SetLike.GradedMonoid F] (f : A →+* B) : SetLike.GradedMonoid fun i => Ideal.comap f (F i) where
  one_mem := by
    rw [mem_comap, map_one]
    exact SetLike.one_mem_graded F
  mul_mem _ _ _ _ ha hb := by
    rw [mem_comap, map_mul]
    exact SetLike.mul_mem_graded (mem_comap.1 ha) (mem_comap.1 hb)

/-- **Congruences `a' ≡ cᵐ a` modulo the next step of a filtration multiply**: for a decreasing
multiplicative family of ideals `F`, `a ∈ F m` and `b ∈ F n`, if `a' ≡ cᵐ a` modulo `F (m + 1)` and
`b' ≡ cⁿ b` modulo `F (n + 1)`, then `a' b' ≡ cᵐ⁺ⁿ a b` modulo `F (m + n + 1)`. -/
theorem mul_sub_pow_mul_mem {A : Type*} [CommRing A] {F : ℕ → Ideal A} [SetLike.GradedMonoid F]
    (hF : Antitone F) {m n : ℕ} {a a' b b' c : A} (ha : a ∈ F m) (hb : b ∈ F n)
    (ha' : a' - c ^ m * a ∈ F (m + 1)) (hb' : b' - c ^ n * b ∈ F (n + 1)) :
    a' * b' - c ^ (m + n) * (a * b) ∈ F (m + n + 1) := by
  rw [pow_add, mul_mul_mul_comm]
  exact SetLike.GradedMonoid.mul_sub_mul_mem hF (mul_mem_left _ _ ha) (mul_mem_left _ _ hb) ha' hb'

end Ideal
