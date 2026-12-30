/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Order.Group.Unbundled.Abs
public import Mathlib.Algebra.Order.Ring.Defs
public import Mathlib.Algebra.Ring.MinimalAxioms
public import TauCeti.SecondOrderArithmetic.Numbers.Int.Basic
import Mathlib.Algebra.Order.Ring.Abs
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# The discrete ordered integral domain of coded integers

This file packages the canonical coded integers `L2.IsCodedInt` from
`TauCeti.SecondOrderArithmetic.Numbers.Int.Basic` as an extensional structure `L2.CodedInt N`
(avoiding typeclass diamonds with the raw code order on `N`), constructs its `CommRing` and
`LinearOrder` structures (`CodedInt.commRing`, `CodedInt.linearOrder`), and proves that in any
model of `basicAxioms` and `Σ⁰₀` induction, `CodedInt N` is a discretely ordered integral domain
with Euclidean division (`CodedInt.existsUnique_eq_mul_add`) [S, II.4.1].

We do not instantiate Mathlib's `EuclideanDomain`, whose well-foundedness requirement fails in
nonstandard models.

## References

* [S] S. G. Simpson, *Subsystems of Second Order Arithmetic*, 2nd ed., Perspectives in Logic,
  Cambridge University Press, 2009, §II.4.1.
-/

public section

universe w

namespace TauCeti.SecondOrderArithmetic.L2

open TauCeti.SecondOrder
open scoped TauCeti.SecondOrder

/-- Canonical coded integers in an `L₂`-structure `N`, wrapped as an extensional structure so the
algebraic order does not collide with the raw code order on `N` [S, II.4.1]. -/
@[ext]
structure CodedInt (N : Type w) [L2.Structure N] where
  /-- The underlying canonical code in `N`. -/
  val : N
  /-- Proof that `val` is a canonical coded integer. -/
  isCodedInt : IsCodedInt val

namespace CodedInt

section Basic

variable {N : Type w} [L2.Structure N] {M : SecondOrder.Model N}

/-- Zero in `CodedInt N`. -/
def zero (hB : M ⊨ basicAxioms) : CodedInt N :=
  ⟨pair L2.zero L2.zero, isCodedInt_zero hB⟩

@[simp] theorem zero_val (hB : M ⊨ basicAxioms) :
    (zero hB : CodedInt N).val = pair L2.zero L2.zero :=
  (rfl)

/-- Strict order on `CodedInt N`. -/
def lt (x y : CodedInt N) : Prop :=
  IntLtRel x.val y.val

theorem lt_def (x y : CodedInt N) : lt x y ↔ IntLtRel x.val y.val :=
  (Iff.rfl)

/-- Extract a pair representative of a coded integer. -/
private noncomputable def rep (x : CodedInt N) : N × N :=
  let hx := (isCodedInt_def x.val).mp x.isCodedInt
  (Classical.choose hx, Classical.choose (Classical.choose_spec hx))

private theorem rep_spec (x : CodedInt N) : x.val = pair (rep x).1 (rep x).2 :=
  (Classical.choose_spec (Classical.choose_spec ((isCodedInt_def x.val).mp x.isCodedInt))).1

variable (hB : M ⊨ basicAxioms) (hI : M ⊨ sigma0kInd 0)
include hB hI

/-- Embed `N` into `CodedInt N` as `n ↦ (n, 0)`. -/
def ofNat (n : N) : CodedInt N :=
  ⟨pair n L2.zero, isCodedInt_of_zero_or_zero hB hI (.inr rfl)⟩

@[simp] theorem ofNat_val (n : N) : (ofNat hB hI n).val = pair n L2.zero :=
  (rfl)

/-- One in `CodedInt N`. -/
def one : CodedInt N :=
  ofNat hB hI L2.one

@[simp] theorem one_val : (one hB hI : CodedInt N).val = pair L2.one L2.zero :=
  (rfl)

/-- Construct the canonical coded integer representing `(m, n)`. -/
noncomputable def mkPair (m n : N) : CodedInt N :=
  let h := existsUnique_isCodedInt hB hI m n
  ⟨Classical.choose h, (Classical.choose_spec h).1.1⟩

theorem mkPair_spec (m n : N) :
    ∃ m' n' : N, (mkPair hB hI m n).val = pair m' n' ∧ IntEq m n m' n' :=
  (Classical.choose_spec (existsUnique_isCodedInt hB hI m n)).1.2

theorem mkPair_eq_of_eq_pair {x : CodedInt N} {m n : N} (hx : x.val = pair m n) :
    mkPair hB hI m n = x := by
  apply CodedInt.ext
  have hu := existsUnique_isCodedInt hB hI m n
  exact ((Classical.choose_spec hu).2 x.val ⟨x.isCodedInt, m, n, hx, intEq_refl m n⟩).symm

/-- Two pairs yield the same canonical coded integer iff they are `IntEq`. -/
theorem mkPair_eq_iff {m₁ n₁ m₂ n₂ : N} :
    mkPair hB hI m₁ n₁ = mkPair hB hI m₂ n₂ ↔ IntEq m₁ n₁ m₂ n₂ := by
  constructor
  · intro h
    obtain ⟨a₁, b₁, h₁, heq₁⟩ := mkPair_spec hB hI m₁ n₁
    obtain ⟨a₂, b₂, h₂, heq₂⟩ := mkPair_spec hB hI m₂ n₂
    have hval : pair a₁ b₁ = pair a₂ b₂ := by rw [← h₁, ← h₂, h]
    obtain ⟨rfl, rfl⟩ := (pair_inj hB hI).mp hval
    exact intEq_trans hB hI heq₁ (intEq_symm heq₂)
  · intro heq
    apply CodedInt.ext
    have hu := existsUnique_isCodedInt hB hI m₁ n₁
    have h₂ : IsCodedInt (mkPair hB hI m₂ n₂).val ∧
        ∃ m' n' : N, (mkPair hB hI m₂ n₂).val = pair m' n' ∧ IntEq m₁ n₁ m' n' := by
      refine ⟨(mkPair hB hI m₂ n₂).isCodedInt, ?_⟩
      obtain ⟨m', n', hm', heq'⟩ := mkPair_spec hB hI m₂ n₂
      exact ⟨m', n', hm', intEq_trans hB hI heq heq'⟩
    exact ((Classical.choose_spec hu).2 _ h₂).symm

theorem exists_eq_mkPair (x : CodedInt N) : ∃ m n : N, x = mkPair hB hI m n := by
  obtain ⟨m, n, hx, -⟩ := (isCodedInt_def x.val).mp x.isCodedInt
  exact ⟨m, n, (mkPair_eq_of_eq_pair hB hI hx).symm⟩

@[simp] theorem mkPair_zero_zero : mkPair hB hI L2.zero L2.zero = zero hB :=
  mkPair_eq_of_eq_pair hB hI rfl

@[simp] theorem mkPair_one_zero : mkPair hB hI L2.one L2.zero = one hB hI :=
  mkPair_eq_of_eq_pair hB hI rfl

theorem ofNat_eq_mkPair (n : N) : ofNat hB hI n = mkPair hB hI n L2.zero :=
  (mkPair_eq_of_eq_pair hB hI rfl).symm

private theorem mkPair_rep (x : CodedInt N) : mkPair hB hI (rep x).1 (rep x).2 = x :=
  mkPair_eq_of_eq_pair hB hI (rep_spec x)

/-- Addition on `CodedInt N`. -/
noncomputable def add (x y : CodedInt N) : CodedInt N :=
  mkPair hB hI (L2.add (rep x).1 (rep y).1) (L2.add (rep x).2 (rep y).2)

/-- Negation on `CodedInt N`. -/
noncomputable def neg (x : CodedInt N) : CodedInt N :=
  mkPair hB hI (rep x).2 (rep x).1

/-- Multiplication on `CodedInt N`. -/
noncomputable def mul (x y : CodedInt N) : CodedInt N :=
  mkPair hB hI
    (L2.add (L2.mul (rep x).1 (rep y).1) (L2.mul (rep x).2 (rep y).2))
    (L2.add (L2.mul (rep x).1 (rep y).2) (L2.mul (rep x).2 (rep y).1))

@[simp] theorem add_mkPair (m₁ n₁ m₂ n₂ : N) :
    add hB hI (mkPair hB hI m₁ n₁) (mkPair hB hI m₂ n₂) =
      mkPair hB hI (L2.add m₁ m₂) (L2.add n₁ n₂) := by
  let := commSemiring hB hI
  let := L2.linearOrder hB hI
  let : CompatibleArith N := compatibleArithOfStructure (N := N)
  have h₁ : IntEq m₁ n₁ (rep (mkPair hB hI m₁ n₁)).1 (rep (mkPair hB hI m₁ n₁)).2 :=
    (mkPair_eq_iff hB hI).mp (mkPair_rep hB hI _).symm
  have h₂ : IntEq m₂ n₂ (rep (mkPair hB hI m₂ n₂)).1 (rep (mkPair hB hI m₂ n₂)).2 :=
    (mkPair_eq_iff hB hI).mp (mkPair_rep hB hI _).symm
  apply (mkPair_eq_iff hB hI).mpr
  rw [intEq_def] at h₁ h₂ ⊢; simp only [L2.add_eq] at h₁ h₂ ⊢
  calc
    (rep (mkPair hB hI m₁ n₁)).1 + (rep (mkPair hB hI m₂ n₂)).1 + (n₁ + n₂) =
        ((rep (mkPair hB hI m₁ n₁)).1 + n₁) + ((rep (mkPair hB hI m₂ n₂)).1 + n₂) := by ring
    _ = (m₁ + (rep (mkPair hB hI m₁ n₁)).2) + (m₂ + (rep (mkPair hB hI m₂ n₂)).2) := by
          rw [← h₁, ← h₂]
    _ = m₁ + m₂ + ((rep (mkPair hB hI m₁ n₁)).2 + (rep (mkPair hB hI m₂ n₂)).2) := by ring

@[simp] theorem neg_mkPair (m n : N) :
    neg hB hI (mkPair hB hI m n) = mkPair hB hI n m := by
  let := commSemiring hB hI
  let := L2.linearOrder hB hI
  let : CompatibleArith N := compatibleArithOfStructure (N := N)
  have h : IntEq m n (rep (mkPair hB hI m n)).1 (rep (mkPair hB hI m n)).2 :=
    (mkPair_eq_iff hB hI).mp (mkPair_rep hB hI _).symm
  apply (mkPair_eq_iff hB hI).mpr
  rw [intEq_def] at h ⊢; simp only [L2.add_eq] at h ⊢
  calc
    (rep (mkPair hB hI m n)).2 + m = m + (rep (mkPair hB hI m n)).2 := by ring
    _ = (rep (mkPair hB hI m n)).1 + n := h
    _ = n + (rep (mkPair hB hI m n)).1 := by ring

@[simp] theorem mul_mkPair (m₁ n₁ m₂ n₂ : N) :
    mul hB hI (mkPair hB hI m₁ n₁) (mkPair hB hI m₂ n₂) =
      mkPair hB hI
        (L2.add (L2.mul m₁ m₂) (L2.mul n₁ n₂))
        (L2.add (L2.mul m₁ n₂) (L2.mul n₁ m₂)) := by
  let := commSemiring hB hI
  let := L2.linearOrder hB hI
  let : CompatibleArith N := compatibleArithOfStructure (N := N)
  have hstep : ∀ {a₁ b₁ a₁' b₁' a₂ b₂ : N}, IntEq a₁ b₁ a₁' b₁' →
      IntEq (L2.add (L2.mul a₁ a₂) (L2.mul b₁ b₂)) (L2.add (L2.mul a₁ b₂) (L2.mul b₁ a₂))
        (L2.add (L2.mul a₁' a₂) (L2.mul b₁' b₂)) (L2.add (L2.mul a₁' b₂) (L2.mul b₁' a₂)) := by
    intro a₁ b₁ a₁' b₁' a₂ b₂ h
    rw [intEq_def] at h ⊢; simp only [L2.add_eq, L2.mul_eq] at h ⊢
    calc
      a₁ * a₂ + b₁ * b₂ + (a₁' * b₂ + b₁' * a₂) = (a₁ + b₁') * a₂ + (a₁' + b₁) * b₂ := by ring
      _ = (a₁' + b₁) * a₂ + (a₁ + b₁') * b₂ := by rw [h]
      _ = a₁' * a₂ + b₁' * b₂ + (a₁ * b₂ + b₁ * a₂) := by ring
  have h₁ : IntEq (rep (mkPair hB hI m₁ n₁)).1 (rep (mkPair hB hI m₁ n₁)).2 m₁ n₁ :=
    (mkPair_eq_iff hB hI).mp (mkPair_rep hB hI _)
  have h₂ : IntEq (rep (mkPair hB hI m₂ n₂)).1 (rep (mkPair hB hI m₂ n₂)).2 m₂ n₂ :=
    (mkPair_eq_iff hB hI).mp (mkPair_rep hB hI _)
  have hswap : ∀ (a b c d : N),
      L2.add (L2.mul a c) (L2.mul b d) = L2.add (L2.mul c a) (L2.mul d b) ∧
      L2.add (L2.mul a d) (L2.mul b c) = L2.add (L2.mul c b) (L2.mul d a) := fun a b c d =>
    ⟨by rw [mul_comm hB hI a c, mul_comm hB hI b d],
      by rw [mul_comm hB hI a d, mul_comm hB hI b c, add_comm hB hI]⟩
  apply (mkPair_eq_iff hB hI).mpr
  refine intEq_trans hB hI (hstep h₁) ?_
  have hs₁ := hswap m₁ n₁ (rep (mkPair hB hI m₂ n₂)).1 (rep (mkPair hB hI m₂ n₂)).2
  have hs₂ := hswap m₁ n₁ m₂ n₂
  rw [hs₁.1, hs₁.2, hs₂.1, hs₂.2]
  exact hstep h₂

@[simp] theorem lt_mkPair_iff {m₁ n₁ m₂ n₂ : N} :
    lt (mkPair hB hI m₁ n₁) (mkPair hB hI m₂ n₂) ↔ IntLt m₁ n₁ m₂ n₂ := by
  rw [lt_def, intLtRel_def]
  constructor
  · rintro ⟨-, -, a₁, b₁, a₂, b₂, h₁, h₂, hlt⟩
    have he₁ : IntEq a₁ b₁ m₁ n₁ := (mkPair_eq_iff hB hI).mp (mkPair_eq_of_eq_pair hB hI h₁)
    have he₂ : IntEq a₂ b₂ m₂ n₂ := (mkPair_eq_iff hB hI).mp (mkPair_eq_of_eq_pair hB hI h₂)
    exact (intLt_congr hB hI he₁ he₂).mp hlt
  · intro hlt
    obtain ⟨a₁, b₁, h₁, he₁⟩ := mkPair_spec hB hI m₁ n₁
    obtain ⟨a₂, b₂, h₂, he₂⟩ := mkPair_spec hB hI m₂ n₂
    exact ⟨(mkPair hB hI m₁ n₁).isCodedInt, (mkPair hB hI m₂ n₂).isCodedInt,
      a₁, b₁, a₂, b₂, h₁, h₂, (intLt_congr hB hI he₁ he₂).mp hlt⟩

/-! ### `CommRing`, `LinearOrder`, `IsStrictOrderedRing`, and `IsDomain` -/

theorem add_assoc (x y z : CodedInt N) :
    add hB hI (add hB hI x y) z = add hB hI x (add hB hI y z) := by
  obtain ⟨m₁, n₁, rfl⟩ := exists_eq_mkPair hB hI x
  obtain ⟨m₂, n₂, rfl⟩ := exists_eq_mkPair hB hI y
  obtain ⟨m₃, n₃, rfl⟩ := exists_eq_mkPair hB hI z
  simp only [add_mkPair, L2.add_assoc hB hI]

theorem zero_add (x : CodedInt N) : add hB hI (zero hB) x = x := by
  obtain ⟨m, n, rfl⟩ := exists_eq_mkPair hB hI x
  rw [← mkPair_zero_zero hB hI, add_mkPair, L2.zero_add hB hI, L2.zero_add hB hI]

theorem neg_add_cancel (x : CodedInt N) : add hB hI (neg hB hI x) x = zero hB := by
  obtain ⟨m, n, rfl⟩ := exists_eq_mkPair hB hI x
  rw [neg_mkPair, add_mkPair, ← mkPair_zero_zero hB hI, mkPair_eq_iff hB hI, intEq_def]
  rw [L2.add_zero hB, L2.zero_add hB hI, L2.add_comm hB hI]

theorem mul_assoc (x y z : CodedInt N) :
    mul hB hI (mul hB hI x y) z = mul hB hI x (mul hB hI y z) := by
  obtain ⟨m₁, n₁, rfl⟩ := exists_eq_mkPair hB hI x
  obtain ⟨m₂, n₂, rfl⟩ := exists_eq_mkPair hB hI y
  obtain ⟨m₃, n₃, rfl⟩ := exists_eq_mkPair hB hI z
  let := commSemiring hB hI
  let := L2.linearOrder hB hI
  let : CompatibleArith N := compatibleArithOfStructure (N := N)
  simp only [mul_mkPair, mkPair_eq_iff hB hI, intEq_def, L2.add_eq, L2.mul_eq]
  ring

theorem mul_comm (x y : CodedInt N) : mul hB hI x y = mul hB hI y x := by
  obtain ⟨m₁, n₁, rfl⟩ := exists_eq_mkPair hB hI x
  obtain ⟨m₂, n₂, rfl⟩ := exists_eq_mkPair hB hI y
  let := commSemiring hB hI
  let := L2.linearOrder hB hI
  let : CompatibleArith N := compatibleArithOfStructure (N := N)
  simp only [mul_mkPair, mkPair_eq_iff hB hI, intEq_def, L2.add_eq, L2.mul_eq]
  ring

theorem one_mul (x : CodedInt N) : mul hB hI (one hB hI) x = x := by
  obtain ⟨m, n, rfl⟩ := exists_eq_mkPair hB hI x
  let := commSemiring hB hI
  let := L2.linearOrder hB hI
  let : CompatibleArith N := compatibleArithOfStructure (N := N)
  rw [← mkPair_one_zero hB hI, mul_mkPair, mkPair_eq_iff hB hI, intEq_def]
  simp only [L2.add_eq, L2.mul_eq, L2.one_eq, L2.zero_eq]; ring

theorem left_distrib (x y z : CodedInt N) :
    mul hB hI x (add hB hI y z) = add hB hI (mul hB hI x y) (mul hB hI x z) := by
  obtain ⟨m₁, n₁, rfl⟩ := exists_eq_mkPair hB hI x
  obtain ⟨m₂, n₂, rfl⟩ := exists_eq_mkPair hB hI y
  obtain ⟨m₃, n₃, rfl⟩ := exists_eq_mkPair hB hI z
  let := commSemiring hB hI
  let := L2.linearOrder hB hI
  let : CompatibleArith N := compatibleArithOfStructure (N := N)
  simp only [add_mkPair, mul_mkPair, mkPair_eq_iff hB hI, intEq_def, L2.add_eq, L2.mul_eq]
  ring

/-- The commutative ring structure on `CodedInt N` in any model of `basicAxioms` and `Σ⁰₀`
induction. Marked `@[expose, instance_reducible]` for local installation via `letI`. -/
@[expose, instance_reducible]
noncomputable def commRing : CommRing (CodedInt N) :=
  letI : Zero (CodedInt N) := ⟨zero hB⟩
  letI : One (CodedInt N) := ⟨one hB hI⟩
  letI : Add (CodedInt N) := ⟨add hB hI⟩
  letI : Neg (CodedInt N) := ⟨neg hB hI⟩
  letI : Mul (CodedInt N) := ⟨mul hB hI⟩
  CommRing.ofMinimalAxioms
    (add_assoc hB hI) (zero_add hB hI) (neg_add_cancel hB hI)
    (mul_assoc hB hI) (mul_comm hB hI) (one_mul hB hI) (left_distrib hB hI)

theorem zero_eq : letI := commRing hB hI; (0 : CodedInt N) = zero hB := (rfl)
theorem one_eq : letI := commRing hB hI; (1 : CodedInt N) = one hB hI := (rfl)
theorem add_eq (x y : CodedInt N) : letI := commRing hB hI; x + y = add hB hI x y := (rfl)
theorem neg_eq (x : CodedInt N) : letI := commRing hB hI; -x = neg hB hI x := (rfl)
theorem mul_eq (x y : CodedInt N) : letI := commRing hB hI; x * y = mul hB hI x y := (rfl)

/-- The linear order on `CodedInt N` induced by `IntLtRel`. Marked
`@[expose, instance_reducible]` for local installation via `letI`. -/
@[expose, instance_reducible]
noncomputable def linearOrder : LinearOrder (CodedInt N) :=
  letI : IsStrictTotalOrder (CodedInt N) lt :=
    { irrefl := fun x => by
        obtain ⟨m, n, rfl⟩ := exists_eq_mkPair hB hI x
        rw [lt_mkPair_iff hB hI]; exact intLt_irrefl hB hI m n
      trans := fun x y z hxy hyz => by
        obtain ⟨m₁, n₁, rfl⟩ := exists_eq_mkPair hB hI x
        obtain ⟨m₂, n₂, rfl⟩ := exists_eq_mkPair hB hI y
        obtain ⟨m₃, n₃, rfl⟩ := exists_eq_mkPair hB hI z
        rw [lt_mkPair_iff hB hI] at hxy hyz ⊢
        exact intLt_trans hB hI hxy hyz
      toTrichotomous := Std.trichotomous_of_rel_or_eq_or_rel_swap fun {x y} => by
        obtain ⟨m₁, n₁, rfl⟩ := exists_eq_mkPair hB hI x
        obtain ⟨m₂, n₂, rfl⟩ := exists_eq_mkPair hB hI y
        simp only [lt_mkPair_iff hB hI, mkPair_eq_iff hB hI]
        exact intLt_trichotomy hB hI m₁ n₁ m₂ n₂ }
  letI : DecidableRel (lt (N := N)) := Classical.decRel lt
  linearOrderOfSTO lt

theorem lt_iff (x y : CodedInt N) :
    letI := linearOrder hB hI
    x < y ↔ lt x y :=
  Iff.rfl

theorem le_iff (x y : CodedInt N) :
    letI := linearOrder hB hI
    x ≤ y ↔ lt x y ∨ x = y := by
  let := linearOrder hB hI
  rw [_root_.le_iff_lt_or_eq, lt_iff hB hI]

private theorem add_le_add_left_aux (a b c : CodedInt N) :
    letI := commRing hB hI; letI := linearOrder hB hI; a ≤ b → c + a ≤ c + b := by
  let := commRing hB hI
  let := linearOrder hB hI
  intro hab
  obtain ⟨m₁, n₁, rfl⟩ := exists_eq_mkPair hB hI a
  obtain ⟨m₂, n₂, rfl⟩ := exists_eq_mkPair hB hI b
  obtain ⟨m₃, n₃, rfl⟩ := exists_eq_mkPair hB hI c
  rw [add_eq hB hI, add_eq hB hI, add_mkPair, add_mkPair]
  rw [le_iff hB hI] at hab ⊢
  simp only [lt_mkPair_iff hB hI, mkPair_eq_iff hB hI] at hab ⊢
  let := commSemiring hB hI
  let := L2.linearOrder hB hI
  have := L2.isStrictOrderedRing hB hI
  let : CompatibleArith N := compatibleArithOfStructure (N := N)
  rcases hab with hlt | heq
  · left
    rw [intLt_def] at hlt ⊢; simp only [L2.lt_iff, L2.add_eq] at hlt ⊢
    rw [show m₃ + m₁ + (n₃ + n₂) = (m₁ + n₂) + (m₃ + n₃) by ring,
      show m₃ + m₂ + (n₃ + n₁) = (m₂ + n₁) + (m₃ + n₃) by ring]
    exact _root_.add_lt_add_left hlt _
  · right
    rw [intEq_def] at heq ⊢; simp only [L2.add_eq] at heq ⊢
    calc
      m₃ + m₁ + (n₃ + n₂) = (m₁ + n₂) + (m₃ + n₃) := by ring
      _ = (m₂ + n₁) + (m₃ + n₃) := by rw [heq]
      _ = m₃ + m₂ + (n₃ + n₁) := by ring

private theorem mul_pos_aux (a b : CodedInt N) :
    letI := commRing hB hI; letI := linearOrder hB hI; 0 < a → 0 < b → 0 < a * b := by
  let := commRing hB hI
  let := linearOrder hB hI
  intro ha hb
  obtain ⟨m₁, n₁, rfl⟩ := exists_eq_mkPair hB hI a
  obtain ⟨m₂, n₂, rfl⟩ := exists_eq_mkPair hB hI b
  rw [zero_eq hB hI, ← mkPair_zero_zero hB hI, lt_iff hB hI, lt_mkPair_iff hB hI] at ha hb
  rw [zero_eq hB hI, mul_eq hB hI, mul_mkPair, ← mkPair_zero_zero hB hI,
    lt_iff hB hI, lt_mkPair_iff hB hI]
  let := commSemiring hB hI
  let := L2.linearOrder hB hI
  have := L2.isStrictOrderedRing hB hI
  let : CompatibleArith N := compatibleArithOfStructure (N := N)
  rw [intLt_def] at ha hb ⊢
  simp only [L2.lt_iff, L2.add_eq, L2.mul_eq, L2.zero_eq, _root_.zero_add, _root_.add_zero]
    at ha hb ⊢
  obtain ⟨d₁, hd₁⟩ := (L2.le_iff_exists_add hB hI).mp (le_of_lt ((L2.lt_iff n₁ m₁).mpr ha))
  obtain ⟨d₂, hd₂⟩ := (L2.le_iff_exists_add hB hI).mp (le_of_lt ((L2.lt_iff n₂ m₂).mpr hb))
  simp only [L2.add_eq] at hd₁ hd₂
  have h1 : 0 < d₁ := by
    by_contra h
    have : d₁ = 0 := _root_.le_antisymm (le_of_not_gt h)
      ((L2.le_iff (0 : N) d₁).mp (by rw [← L2.zero_eq]; exact zero_le hB hI d₁))
    rw [this, _root_.add_zero] at hd₁; exact _root_.ne_of_lt ha hd₁.symm
  have h2 : 0 < d₂ := by
    by_contra h
    have : d₂ = 0 := _root_.le_antisymm (le_of_not_gt h)
      ((L2.le_iff (0 : N) d₂).mp (by rw [← L2.zero_eq]; exact zero_le hB hI d₂))
    rw [this, _root_.add_zero] at hd₂; exact _root_.ne_of_lt hb hd₂.symm
  rw [hd₁, hd₂,
    show (n₁ + d₁) * (n₂ + d₂) + n₁ * n₂ =
      (n₁ + d₁) * n₂ + n₁ * (n₂ + d₂) + d₁ * d₂ by ring]
  exact lt_add_of_pos_right _ (mul_pos h1 h2)

/-- `CodedInt N` is a strict ordered ring in any model of `basicAxioms` and `Σ⁰₀` induction. -/
theorem isStrictOrderedRing :
    letI := commRing hB hI
    letI := linearOrder hB hI
    IsStrictOrderedRing (CodedInt N) := by
  let := commRing hB hI
  let := linearOrder hB hI
  have : IsOrderedAddMonoid (CodedInt N) :=
    { add_le_add_left := fun a b hab c => by
        rw [_root_.add_comm a c, _root_.add_comm b c]
        exact add_le_add_left_aux hB hI a b c hab }
  have h01 : (0 : CodedInt N) ≤ 1 := by
    rw [zero_eq hB hI, one_eq hB hI, ← mkPair_zero_zero hB hI, ← mkPair_one_zero hB hI,
      le_iff hB hI, lt_mkPair_iff hB hI]
    left; rw [intLt_def, add_zero hB, add_zero hB]; exact zero_lt_one hB hI
  have : ZeroLEOneClass (CodedInt N) := ⟨h01⟩
  have : Nontrivial (CodedInt N) :=
    ⟨⟨one hB hI, zero hB, fun h => by
      have hv : pair L2.one L2.zero = pair L2.zero L2.zero := congrArg CodedInt.val h
      exact L2.one_ne_zero hB ((pair_inj hB hI).mp hv).1⟩⟩
  exact IsStrictOrderedRing.of_mul_pos (mul_pos_aux hB hI)

/-- `CodedInt N` is an integral domain. -/
theorem isDomain :
    letI := commRing hB hI
    IsDomain (CodedInt N) := by
  let := commRing hB hI
  let := linearOrder hB hI
  have := isStrictOrderedRing hB hI
  infer_instance

/-! ### Graph correspondences -/

theorem intAddRel_iff {x y z : CodedInt N} :
    letI := commRing hB hI
    IntAddRel x.val y.val z.val ↔ x + y = z := by
  let := commRing hB hI
  rw [intAddRel_def, add_eq hB hI]
  obtain ⟨m₁, n₁, rfl⟩ := exists_eq_mkPair hB hI x
  obtain ⟨m₂, n₂, rfl⟩ := exists_eq_mkPair hB hI y
  obtain ⟨m₃, n₃, rfl⟩ := exists_eq_mkPair hB hI z
  rw [add_mkPair, mkPair_eq_iff hB hI]
  let := commSemiring hB hI
  let := L2.linearOrder hB hI
  let : CompatibleArith N := compatibleArithOfStructure (N := N)
  constructor
  · rintro ⟨-, -, -, a₁, b₁, a₂, b₂, a₃, b₃, h₁, h₂, h₃, heq⟩
    have he₁ : IntEq m₁ n₁ a₁ b₁ := (mkPair_eq_iff hB hI).mp (mkPair_eq_of_eq_pair hB hI h₁).symm
    have he₂ : IntEq m₂ n₂ a₂ b₂ := (mkPair_eq_iff hB hI).mp (mkPair_eq_of_eq_pair hB hI h₂).symm
    have he₃ : IntEq a₃ b₃ m₃ n₃ := (mkPair_eq_iff hB hI).mp (mkPair_eq_of_eq_pair hB hI h₃)
    refine intEq_trans hB hI ?_ (intEq_trans hB hI heq he₃)
    rw [intEq_def] at he₁ he₂ ⊢; simp only [L2.add_eq] at he₁ he₂ ⊢
    calc
      m₁ + m₂ + (b₁ + b₂) = (m₁ + b₁) + (m₂ + b₂) := by ring
      _ = (a₁ + n₁) + (a₂ + n₂) := by rw [he₁, he₂]
      _ = a₁ + a₂ + (n₁ + n₂) := by ring
  · intro heq
    obtain ⟨a₁, b₁, h₁, he₁⟩ := mkPair_spec hB hI m₁ n₁
    obtain ⟨a₂, b₂, h₂, he₂⟩ := mkPair_spec hB hI m₂ n₂
    obtain ⟨a₃, b₃, h₃, he₃⟩ := mkPair_spec hB hI m₃ n₃
    refine ⟨(mkPair hB hI m₁ n₁).isCodedInt, (mkPair hB hI m₂ n₂).isCodedInt,
      (mkPair hB hI m₃ n₃).isCodedInt, a₁, b₁, a₂, b₂, a₃, b₃, h₁, h₂, h₃, ?_⟩
    refine intEq_trans hB hI ?_ (intEq_trans hB hI heq he₃)
    rw [intEq_def] at he₁ he₂ ⊢; simp only [L2.add_eq] at he₁ he₂ ⊢
    calc
      a₁ + a₂ + (n₁ + n₂) = (a₁ + n₁) + (a₂ + n₂) := by ring
      _ = (m₁ + b₁) + (m₂ + b₂) := by rw [← he₁, ← he₂]
      _ = m₁ + m₂ + (b₁ + b₂) := by ring

theorem intNegRel_iff {x y : CodedInt N} :
    letI := commRing hB hI
    IntNegRel x.val y.val ↔ -x = y := by
  let := commRing hB hI
  rw [intNegRel_def, neg_eq hB hI]
  obtain ⟨m₁, n₁, rfl⟩ := exists_eq_mkPair hB hI x
  obtain ⟨m₂, n₂, rfl⟩ := exists_eq_mkPair hB hI y
  rw [neg_mkPair, mkPair_eq_iff hB hI]
  constructor
  · rintro ⟨-, -, a₁, b₁, a₂, b₂, h₁, h₂, heq⟩
    have he₁ : IntEq n₁ m₁ b₁ a₁ := by
      have h := (mkPair_eq_iff hB hI).mp (mkPair_eq_of_eq_pair hB hI h₁).symm
      rw [intEq_def] at h ⊢; rw [add_comm hB hI n₁ a₁, add_comm hB hI b₁ m₁]; exact h.symm
    have he₂ : IntEq a₂ b₂ m₂ n₂ := (mkPair_eq_iff hB hI).mp (mkPair_eq_of_eq_pair hB hI h₂)
    exact intEq_trans hB hI he₁ (intEq_trans hB hI heq he₂)
  · intro heq
    obtain ⟨a₁, b₁, h₁, he₁⟩ := mkPair_spec hB hI m₁ n₁
    obtain ⟨a₂, b₂, h₂, he₂⟩ := mkPair_spec hB hI m₂ n₂
    have he₁' : IntEq b₁ a₁ n₁ m₁ := by
      rw [intEq_def] at he₁ ⊢; rw [add_comm hB hI b₁ m₁, add_comm hB hI n₁ a₁]; exact he₁
    exact ⟨(mkPair hB hI m₁ n₁).isCodedInt, (mkPair hB hI m₂ n₂).isCodedInt,
      a₁, b₁, a₂, b₂, h₁, h₂, intEq_trans hB hI he₁' (intEq_trans hB hI heq he₂)⟩

theorem intMulRel_iff {x y z : CodedInt N} :
    letI := commRing hB hI
    IntMulRel x.val y.val z.val ↔ x * y = z := by
  let := commRing hB hI
  rw [intMulRel_def, mul_eq hB hI]
  obtain ⟨m₁, n₁, rfl⟩ := exists_eq_mkPair hB hI x
  obtain ⟨m₂, n₂, rfl⟩ := exists_eq_mkPair hB hI y
  obtain ⟨m₃, n₃, rfl⟩ := exists_eq_mkPair hB hI z
  rw [mul_mkPair, mkPair_eq_iff hB hI]
  constructor
  · rintro ⟨-, -, -, a₁, b₁, a₂, b₂, a₃, b₃, h₁, h₂, h₃, heq⟩
    have hm : mkPair hB hI a₁ b₁ = mkPair hB hI m₁ n₁ := mkPair_eq_of_eq_pair hB hI h₁
    have hm' : mkPair hB hI a₂ b₂ = mkPair hB hI m₂ n₂ := mkPair_eq_of_eq_pair hB hI h₂
    have he₃ : IntEq a₃ b₃ m₃ n₃ := (mkPair_eq_iff hB hI).mp (mkPair_eq_of_eq_pair hB hI h₃)
    have hmul : IntEq (L2.add (L2.mul m₁ m₂) (L2.mul n₁ n₂)) (L2.add (L2.mul m₁ n₂) (L2.mul n₁ m₂))
        (L2.add (L2.mul a₁ a₂) (L2.mul b₁ b₂)) (L2.add (L2.mul a₁ b₂) (L2.mul b₁ a₂)) := by
      rw [← mkPair_eq_iff hB hI, ← mul_mkPair, ← mul_mkPair, hm, hm']
    exact intEq_trans hB hI hmul (intEq_trans hB hI heq he₃)
  · intro heq
    obtain ⟨a₁, b₁, h₁, he₁⟩ := mkPair_spec hB hI m₁ n₁
    obtain ⟨a₂, b₂, h₂, he₂⟩ := mkPair_spec hB hI m₂ n₂
    obtain ⟨a₃, b₃, h₃, he₃⟩ := mkPair_spec hB hI m₃ n₃
    refine ⟨(mkPair hB hI m₁ n₁).isCodedInt, (mkPair hB hI m₂ n₂).isCodedInt,
      (mkPair hB hI m₃ n₃).isCodedInt, a₁, b₁, a₂, b₂, a₃, b₃, h₁, h₂, h₃, ?_⟩
    have hmul : IntEq (L2.add (L2.mul a₁ a₂) (L2.mul b₁ b₂)) (L2.add (L2.mul a₁ b₂) (L2.mul b₁ a₂))
        (L2.add (L2.mul m₁ m₂) (L2.mul n₁ n₂)) (L2.add (L2.mul m₁ n₂) (L2.mul n₁ m₂)) := by
      rw [← mkPair_eq_iff hB hI, ← mul_mkPair, ← mul_mkPair,
        (mkPair_eq_iff hB hI).mpr he₁, (mkPair_eq_iff hB hI).mpr he₂]
    exact intEq_trans hB hI hmul (intEq_trans hB hI heq he₃)

theorem intLtRel_iff {x y : CodedInt N} :
    letI := linearOrder hB hI
    IntLtRel x.val y.val ↔ x < y :=
  Iff.rfl

/-! ### Embedding `N ↪ CodedInt N`, discreteness, and Euclidean division -/

/-- Ring homomorphism embedding `N` into `CodedInt N`. -/
noncomputable def ofNatHom :
    letI := L2.commSemiring hB hI
    letI := commRing hB hI
    N →+* CodedInt N :=
  letI := L2.commSemiring hB hI
  letI := commRing hB hI
  { toFun := ofNat hB hI
    map_one' := by rw [one_eq hB hI]; rfl
    map_mul' := fun x y => by
      simp only [ofNat_eq_mkPair hB hI, mul_eq hB hI, mul_mkPair, mul_zero hB, zero_mul hB hI,
        add_zero hB]
      rfl
    map_zero' := by rw [zero_eq hB hI]; rfl
    map_add' := fun x y => by
      simp only [ofNat_eq_mkPair hB hI, add_eq hB hI, add_mkPair, add_zero hB]
      rfl }

@[simp] theorem ofNatHom_apply (n : N) :
    letI := L2.commSemiring hB hI
    letI := commRing hB hI
    ofNatHom hB hI n = ofNat hB hI n := by
  dsimp [ofNatHom]

theorem ofNat_strictMono :
    letI := L2.linearOrder hB hI
    letI := linearOrder hB hI
    StrictMono (ofNat hB hI) := by
  intro x y hxy
  rw [ofNat_eq_mkPair hB hI, ofNat_eq_mkPair hB hI, lt_iff hB hI, lt_mkPair_iff hB hI, intLt_def,
    add_zero hB, add_zero hB]
  exact hxy

theorem ofNat_injective : Function.Injective (ofNat hB hI) := by
  let := L2.linearOrder hB hI
  let := linearOrder hB hI
  exact (ofNat_strictMono hB hI).injective

/-- Every nonnegative coded integer is in the image of `ofNat`. -/
theorem exists_ofNat_of_nonneg {x : CodedInt N} :
    letI := commRing hB hI
    letI := linearOrder hB hI
    0 ≤ x → ∃ n : N, x = ofNat hB hI n := by
  let := commRing hB hI
  let := linearOrder hB hI
  intro hx
  obtain ⟨m, n, rfl⟩ := exists_eq_mkPair hB hI x
  rw [zero_eq hB hI, ← mkPair_zero_zero hB hI, le_iff hB hI, lt_mkPair_iff hB hI,
    mkPair_eq_iff hB hI, intLt_def, intEq_def, L2.zero_add hB hI, L2.add_zero hB] at hx
  have hnm : L2.le n m := by
    rcases hx with hlt | heq
    · exact le_of_lt hlt
    · exact (le_def n m).mpr (.inr heq)
  obtain ⟨d, hd⟩ := (le_iff_exists_add hB hI).mp hnm
  refine ⟨d, ?_⟩
  rw [ofNat_eq_mkPair hB hI, mkPair_eq_iff hB hI, intEq_def, add_zero hB, add_comm hB hI d n, hd]

/-- Every negative coded integer is `-ofNat n` for some nonzero `n : N`. -/
theorem exists_neg_ofNat_of_lt_zero {x : CodedInt N} :
    letI := commRing hB hI
    letI := linearOrder hB hI
    x < 0 → ∃ n : N, n ≠ L2.zero ∧ x = -ofNat hB hI n := by
  let := commRing hB hI
  let := linearOrder hB hI
  have := isStrictOrderedRing hB hI
  intro hx
  obtain ⟨n, hn⟩ := exists_ofNat_of_nonneg hB hI (neg_nonneg.mpr (_root_.le_of_lt hx))
  refine ⟨n, ?_, by rw [← neg_neg x, hn]⟩
  rintro rfl
  have h0 : ofNat hB hI L2.zero = 0 := by rw [zero_eq hB hI]; rfl
  rw [h0] at hn
  have : x = 0 := neg_eq_zero.mp hn
  exact _root_.lt_irrefl _ (this ▸ hx)

/-- Discreteness of `CodedInt N`: no coded integer lies strictly between `0` and `1`. -/
theorem not_lt_zero_and_lt_one (x : CodedInt N) :
    letI := commRing hB hI
    letI := linearOrder hB hI
    ¬ (0 < x ∧ x < 1) := by
  let := commRing hB hI
  let := linearOrder hB hI
  rintro ⟨h0, h1⟩
  obtain ⟨n, rfl⟩ := exists_ofNat_of_nonneg hB hI (_root_.le_of_lt h0)
  rw [zero_eq hB hI, ← mkPair_zero_zero hB hI, ofNat_eq_mkPair hB hI, lt_iff hB hI,
    lt_mkPair_iff hB hI, intLt_def, add_zero hB, add_zero hB] at h0
  rw [one_eq hB hI, ← mkPair_one_zero hB hI, ofNat_eq_mkPair hB hI, lt_iff hB hI,
    lt_mkPair_iff hB hI, intLt_def, add_zero hB, add_zero hB] at h1
  have hge : L2.le L2.one n := (one_le_iff_ne_zero hB hI).mpr (ne_of_lt hB hI h0).symm
  exact lt_irrefl hB hI n (lt_of_lt_of_le hB hI h1 hge)

/-- Discreteness of `CodedInt N`: `x + 1 ≤ y ↔ x < y`. -/
theorem add_one_le_iff {x y : CodedInt N} :
    letI := commRing hB hI
    letI := linearOrder hB hI
    x + 1 ≤ y ↔ x < y := by
  let := commRing hB hI
  let := linearOrder hB hI
  have := isStrictOrderedRing hB hI
  refine ⟨fun h => _root_.lt_of_lt_of_le (_root_.lt_add_one x) h, fun h => ?_⟩
  by_contra hnot
  have hlt : y - x < 1 := by linarith [lt_of_not_ge hnot]
  exact not_lt_zero_and_lt_one hB hI (y - x) ⟨sub_pos.mpr h, hlt⟩

/-- Helper for Euclidean division by a positive `ofNat d`. -/
private theorem exists_eq_ofNat_mul_add (a : CodedInt N) {d : N} (hd : d ≠ L2.zero) :
    letI := commRing hB hI
    letI := linearOrder hB hI
    ∃ qr : CodedInt N × CodedInt N,
      a = ofNat hB hI d * qr.1 + qr.2 ∧ 0 ≤ qr.2 ∧ qr.2 < ofNat hB hI d := by
  let := commRing hB hI
  let := linearOrder hB hI
  let := commSemiring hB hI
  have := isStrictOrderedRing hB hI
  have hofNat_nn : ∀ r : N, 0 ≤ ofNat hB hI r := fun r => by
    rw [zero_eq hB hI, ← mkPair_zero_zero hB hI, ofNat_eq_mkPair hB hI, le_iff hB hI,
      lt_mkPair_iff hB hI, mkPair_eq_iff hB hI, intLt_def, intEq_def,
      L2.zero_add hB hI, L2.add_zero hB]
    exact (le_def L2.zero r).mp (zero_le hB hI r)
  have hdiv : ∀ u : N, ∃ q₀ r₀ : N,
      L2.lt r₀ d ∧ ofNat hB hI u = ofNat hB hI d * ofNat hB hI q₀ + ofNat hB hI r₀ := fun u => by
    obtain ⟨q₀, r₀, -, hr₀, hu⟩ := L2.exists_eq_mul_add hB hI hd u
    refine ⟨q₀, r₀, hr₀, ?_⟩
    rw [hu, ← ofNatHom_apply hB hI,
      show L2.add (L2.mul d q₀) r₀ = d * q₀ + r₀ from rfl, map_add, map_mul]
    simp only [ofNatHom_apply]
  by_cases ha : 0 ≤ a
  · obtain ⟨u, rfl⟩ := exists_ofNat_of_nonneg hB hI ha
    obtain ⟨q₀, r₀, hr₀, hu⟩ := hdiv u
    exact ⟨(ofNat hB hI q₀, ofNat hB hI r₀), hu, hofNat_nn r₀, ofNat_strictMono hB hI hr₀⟩
  · obtain ⟨u, -, rfl⟩ := exists_neg_ofNat_of_lt_zero hB hI (lt_of_not_ge ha)
    obtain ⟨q₀, r₀, hr₀, hu'⟩ := hdiv u
    by_cases hr0 : r₀ = L2.zero
    · refine ⟨(-ofNat hB hI q₀, 0), ?_, _root_.le_refl _,
        ofNat_strictMono hB hI (zero_lt_of_ne_zero hB hI hd)⟩
      subst hr0
      rw [show ofNat hB hI L2.zero = 0 by rw [zero_eq hB hI]; rfl, _root_.add_zero] at hu'
      rw [hu']; ring
    · obtain ⟨k, -, hd_k⟩ := exists_eq_add_of_lt hB hI hr₀
      have he_eq : d = L2.add r₀ (L2.add k L2.one) := by rw [hd_k, add_add_one hB]
      have he_lt : L2.lt (L2.add k L2.one) d := by
        have h := add_lt_add_right hB hI (zero_lt_of_ne_zero hB hI hr0) (L2.add k L2.one)
        rw [L2.add_zero hB, L2.add_comm hB hI (L2.add k L2.one) r₀] at h
        rwa [he_eq]
      have hsum_d : ofNat hB hI d = ofNat hB hI r₀ + ofNat hB hI (L2.add k L2.one) := by
        rw [he_eq, ← ofNatHom_apply hB hI,
          show L2.add r₀ (L2.add k L2.one) = r₀ + L2.add k L2.one from rfl, map_add]
        simp only [ofNatHom_apply]
      refine ⟨(-(ofNat hB hI q₀ + 1), ofNat hB hI (L2.add k L2.one)), ?_, hofNat_nn _,
        ofNat_strictMono hB hI he_lt⟩
      rw [hu', hsum_d]; ring

/-- Euclidean division in `CodedInt N` with nonnegative remainder strictly smaller than `|b|`
[S, II.4.1]. -/
theorem existsUnique_eq_mul_add (a : CodedInt N) {b : CodedInt N} (hb : b ≠ zero hB) :
    letI := commRing hB hI
    letI := linearOrder hB hI
    ∃! qr : CodedInt N × CodedInt N, a = b * qr.1 + qr.2 ∧ 0 ≤ qr.2 ∧ qr.2 < |b| := by
  let := commRing hB hI
  let := linearOrder hB hI
  have := isStrictOrderedRing hB hI
  have habs_pos : 0 < |b| := abs_pos.mpr (by rwa [zero_eq hB hI])
  obtain ⟨d, hd_eq⟩ := exists_ofNat_of_nonneg hB hI (_root_.le_of_lt habs_pos)
  have hd_ne : d ≠ L2.zero := by
    rintro rfl
    have : |b| = 0 := by rw [hd_eq, zero_eq hB hI]; rfl
    exact _root_.lt_irrefl _ (this ▸ habs_pos)
  have hb_cases : b = ofNat hB hI d ∨ b = -ofNat hB hI d := by
    rw [← hd_eq]; exact eq_or_eq_neg_of_abs_eq rfl
  obtain ⟨⟨q, r⟩, hqr, hr0, hrd⟩ := exists_eq_ofNat_mul_add hB hI a hd_ne
  have hex : ∃ qr : CodedInt N × CodedInt N, a = b * qr.1 + qr.2 ∧ 0 ≤ qr.2 ∧ qr.2 < |b| := by
    rcases hb_cases with hb_eq | hb_eq
    · exact ⟨(q, r), by rw [hb_eq, hqr], hr0, by rw [hd_eq]; exact hrd⟩
    · exact ⟨(-q, r), by rw [hb_eq, hqr]; ring, hr0, by rw [hd_eq]; exact hrd⟩
  obtain ⟨qr, hqr_eq, hqr_nn, hqr_lt⟩ := hex
  refine ⟨qr, ⟨hqr_eq, hqr_nn, hqr_lt⟩, fun qr' ⟨hqr'_eq, hqr'_nn, hqr'_lt⟩ => ?_⟩
  have hdiff : b * (qr'.1 - qr.1) = qr.2 - qr'.2 := by
    calc
      b * (qr'.1 - qr.1) = (b * qr'.1 + qr'.2 - (b * qr.1 + qr.2)) + (qr.2 - qr'.2) := by ring
      _ = (a - a) + (qr.2 - qr'.2) := by rw [← hqr'_eq, ← hqr_eq]
      _ = qr.2 - qr'.2 := by ring
  have habs_diff : |b| * |qr'.1 - qr.1| < |b| * 1 := by
    rw [_root_.mul_one, ← abs_mul, hdiff, abs_lt]
    exact ⟨by linarith, by linarith⟩
  have hq_lt : |qr'.1 - qr.1| < 1 := lt_of_mul_lt_mul_left habs_diff (_root_.le_of_lt habs_pos)
  have hq_zero : qr'.1 - qr.1 = 0 := by
    by_contra hne
    exact not_lt_zero_and_lt_one hB hI |qr'.1 - qr.1| ⟨abs_pos.mpr hne, hq_lt⟩
  have hq_eq : qr'.1 = qr.1 := sub_eq_zero.mp hq_zero
  have hr_eq : qr'.2 = qr.2 := by
    rw [hq_eq] at hqr'_eq
    exact _root_.add_left_cancel (hqr'_eq.symm.trans hqr_eq)
  exact Prod.ext hq_eq hr_eq

end Basic

end CodedInt

end TauCeti.SecondOrderArithmetic.L2
