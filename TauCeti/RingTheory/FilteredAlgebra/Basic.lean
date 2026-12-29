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
import TauCeti.Algebra.GradedMonoid

/-!
# Decreasing filtrations by two-sided ideals

An `AlgFiltration` is a multiplicative decreasing family of two-sided ideals,
starting with the whole semiring. Multiplication may be noncommutative. For rings,
these are the filtrations used to form inverse limits of quotient rings.

The same family carries Mathlib's `IsRingFiltration` on the order dual of the
natural numbers; its strict part at `k` is the ideal at `k + 1`.

A filtration can be pulled back along a ring homomorphism (`AlgFiltration.comap`), and pushed
forward along one to a commutative semiring (`AlgFiltration.map`).

The ideals of a filtration form a `SetLike.GradedMonoid`. For any family of ideals with this
property, the preimages under a ring homomorphism have it too (`Ideal.gradedMonoid_comap`), and if
the family is decreasing and the ring commutative, then the congruences `a' ≡ cᵐ a` modulo the next
step, for `a` of order `m`, can be multiplied (`Ideal.mul_sub_pow_mul_mem`). In any decreasing
family of ideals, `a' ≡ c a` modulo the next step implies that `a'` has order `m` too
(`Ideal.mem_of_sub_mul_mem`).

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

/-- The `k`-th power of the filtration ideal of order `m` lies in the one of order `k * m`. -/
theorem ideal_pow_le (m k : ℕ) : F.ideal m ^ k ≤ F.ideal (k * m) := by
  induction k with
  | zero => simp only [Submodule.pow_zero, Ideal.one_eq_top, Nat.zero_mul, ideal_zero, le_refl]
  | succ k ih =>
    rw [Ideal.IsTwoSided.pow_succ, Ideal.mul_le]
    intro x hx y hy
    simpa only [add_one_mul, Nat.add_comm m] using F.mul_mem hx (ih hy)

/-- Powers of the first filtration ideal lie in the corresponding filtration ideals. -/
theorem ideal_one_pow_le (k : ℕ) : F.ideal 1 ^ k ≤ F.ideal k := by
  simpa using F.ideal_pow_le 1 k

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

/-- If `x ^ α ∈ F¹` and `u ∈ Fᵖ⁻¹`, then `(x ^ p + u) ^ α ∈ Fᵖ`, unless `p` or `α` is `1`. For
`α = 1` this fails in general, as `u` lies in `Fᵖ⁻¹` only. -/
theorem add_pow_mem_of_pow_mem {A : Type*} [CommSemiring A] (F : AlgFiltration A)
    {p α : ℕ} (hp : p ≠ 1) (hα : α ≠ 1) {x u : A} (hx : x ^ α ∈ F.ideal 1)
    (hu : u ∈ F.ideal (p - 1)) : (x ^ p + u) ^ α ∈ F.ideal p := by
  have hxpow (k : ℕ) : (x ^ α) ^ k ∈ F.ideal k := by
    simpa using SetLike.pow_mem_graded k hx
  obtain rfl | hp₀ := eq_or_ne p 0
  · simp
  obtain rfl | hα₀ := eq_or_ne α 0
  · simpa using hxpow p
  rw [add_pow]
  refine sum_mem fun i hi ↦ Ideal.mul_mem_right _ _ ?_
  have hi : i ≤ α := Nat.lt_succ_iff.1 (Finset.mem_range.1 hi)
  have hxi : (x ^ p) ^ i ∈ F.ideal (p * i / α) := by
    have h : (x ^ p) ^ i = (x ^ α) ^ (p * i / α) * x ^ (p * i % α) := by
      rw [← pow_mul, ← pow_mul, ← pow_add, Nat.div_add_mod]
    exact h ▸ Ideal.mul_mem_right _ _ (hxpow _)
  refine F.antitone ?_ (F.mul_mem hxi (SetLike.pow_mem_graded (α - i) hu))
  rw [smul_eq_mul]
  -- It remains to see that `p ≤ ⌊p i / α⌋ + j (p - 1)`, where `j = α - i`.
  obtain ⟨j, rfl⟩ := Nat.exists_eq_add_of_le hi
  rw [Nat.add_sub_cancel_left]
  obtain rfl | rfl | hj : j = 0 ∨ j = 1 ∨ 2 ≤ j := by lia
  · simp [Nat.mul_div_cancel p (by lia : 0 < i)]
  · have h2 := Nat.mul_le_mul_right i (by lia : 2 ≤ p)
    have : 1 ≤ p * i / (i + 1) := (Nat.one_le_div_iff i.succ_pos).2 (by lia)
    lia
  · have := Nat.mul_le_mul_right (p - 1) hj
    lia

section Comap

variable {A B C : Type*} [Semiring A] [Semiring B] [Semiring C]

/-- The preimage of a filtration under a ring homomorphism. -/
def comap (F : AlgFiltration B) (f : A →+* B) : AlgFiltration A where
  ideal k := (F.ideal k).comap f
  isTwoSided _ := inferInstance
  antitone _ _ h := Ideal.comap_mono (F.antitone h)
  ideal_zero := by simp
  mul_mem hx hy := by
    rw [Ideal.mem_comap, map_mul]
    exact F.mul_mem hx hy

@[simp]
theorem comap_ideal (F : AlgFiltration B) (f : A →+* B) (k : ℕ) :
    (F.comap f).ideal k = (F.ideal k).comap f := (rfl)

@[simp]
theorem comap_id (F : AlgFiltration A) : F.comap (RingHom.id A) = F := by
  ext; simp

theorem comap_comap (F : AlgFiltration C) (g : B →+* C) (f : A →+* B) :
    (F.comap g).comap f = F.comap (g.comp f) := by
  ext; simp

end Comap

section Map

variable {A B C : Type*} [Semiring A] [CommSemiring B] [CommSemiring C]

/-- The filtration generated by the image of a filtration under a ring homomorphism to a
commutative semiring: its terms are the ideals generated by the images of the terms. -/
def map (F : AlgFiltration A) (f : A →+* B) : AlgFiltration B where
  ideal k := (F.ideal k).map f
  isTwoSided _ := inferInstance
  antitone _ _ h := Ideal.map_mono (F.antitone h)
  ideal_zero := by simp [Ideal.map_top]
  mul_mem hx hy := Ideal.map_mono (F.ideal_mul_le _ _) <| by
    rw [Ideal.map_mul]
    exact Ideal.mul_mem_mul hx hy

@[simp]
theorem map_ideal (F : AlgFiltration A) (f : A →+* B) (k : ℕ) :
    (F.map f).ideal k = (F.ideal k).map f := (rfl)

@[simp]
theorem map_id (F : AlgFiltration B) : F.map (RingHom.id B) = F := by
  ext; simp

theorem map_map (F : AlgFiltration A) (f : A →+* B) (g : B →+* C) :
    (F.map f).map g = F.map (g.comp f) := by
  ext; simp [Ideal.map_map]

end Map

end AlgFiltration
end TauCeti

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

/-- In a decreasing family of ideals `F`, an element congruent modulo `F (n + 1)` to a multiple of
an element of `F n` lies in `F n`. -/
theorem mem_of_sub_mul_mem {A : Type*} [Ring A] {F : ℕ → Ideal A} (hF : Antitone F) {n : ℕ}
    {a a' c : A} (ha : a ∈ F n) (ha' : a' - c * a ∈ F (n + 1)) : a' ∈ F n :=
  (Submodule.sub_mem_iff_left _ (mul_mem_left _ c ha)).1 (hF n.le_succ ha')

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
