/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Field.MinimalAxioms
public import Mathlib.Algebra.Order.Ring.Defs
public import TauCeti.SecondOrderArithmetic.Numbers.Int.Ring
public import TauCeti.SecondOrderArithmetic.Numbers.Rat.Basic
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring

/-!
# The ordered field of coded rationals in models of `RCA₀`

This file packages the canonical coded rationals `L2.IsCodedRat` from
`TauCeti.SecondOrderArithmetic.Numbers.Rat.Basic` as an extensional structure `L2.CodedRat N`
(avoiding typeclass diamonds with the raw code order on `N`), constructs its `Field` and
`LinearOrder` structures (`CodedRat.field`, which supplies subtraction and division, and
`CodedRat.linearOrder`, which together with the additive group supplies `|·|`), proves that it is
a strict ordered ring (`CodedRat.isStrictOrderedRing`, establishing compatibility of arithmetic with
the order), and establishes the strictly monotone ring embeddings
`CodedRat.ofIntHom : CodedInt N →+* CodedRat N` and `CodedRat.ofNatHom : N →+* CodedRat N` inside
any model of `basicAxioms` and `Σ⁰₀` induction [S, II.4.2].

The representative API and ordered-field construction (`CodedRat.mkRep_eq_iff`, `CodedRat.field`,
`CodedRat.linearOrder`) adapt `CodedInt.mkPair_eq_iff`, `CodedInt.commRing`, and
`CodedInt.linearOrder` from `TauCeti.SecondOrderArithmetic.Numbers.Int.Ring`.

## References

* [S] S. G. Simpson, *Subsystems of Second Order Arithmetic*, 2nd ed., Perspectives in Logic,
  Cambridge University Press, 2009, §II.4.2.
-/

public section

universe w

namespace TauCeti.SecondOrderArithmetic.L2

open TauCeti.SecondOrder
open scoped TauCeti.SecondOrder

/-- One-sided rational difference bound `q₁ - q₂ ≤ c / m`, expressed without subtraction over
`L2.RatRep` witnesses (intended for `0 < m`; at `m = 0` it holds whenever `q₁` and `q₂` admit
`L2.RatRep` triples). -/
def RatDiffLeDiv {N : Type w} [L2.Structure N] (q₁ q₂ c m : N) : Prop :=
  ∃ a₁ b₁ d₁ a₂ b₂ d₂ : N, RatRep q₁ a₁ b₁ d₁ ∧ RatRep q₂ a₂ b₂ d₂ ∧
    let lhs := add (mul a₁ d₂) (mul b₂ d₁)
    let rhs := add (mul a₂ d₁) (mul b₁ d₂)
    le (mul m lhs) (add (mul m rhs) (mul (mul d₁ d₂) c))

theorem ratDiffLeDiv_def {N : Type w} [L2.Structure N] (q₁ q₂ c m : N) :
    RatDiffLeDiv q₁ q₂ c m ↔
      ∃ a₁ b₁ d₁ a₂ b₂ d₂ : N, RatRep q₁ a₁ b₁ d₁ ∧ RatRep q₂ a₂ b₂ d₂ ∧
        le (mul m (add (mul a₁ d₂) (mul b₂ d₁)))
          (add (mul m (add (mul a₂ d₁) (mul b₁ d₂))) (mul (mul d₁ d₂) c)) :=
  (Iff.rfl)

/-- Canonical coded rationals in an `L₂`-structure `N`, wrapped as an extensional structure so the
ordered-field operations and order do not collide with the raw code order on `N` [S, II.4.2]. -/
@[ext]
structure CodedRat (N : Type w) [L2.Structure N] where
  /-- The underlying canonical code in `N`. -/
  val : N
  /-- Proof that `val` is a canonical coded rational. -/
  isCodedRat : IsCodedRat val

namespace CodedRat

section Basic

variable {N : Type w} [L2.Structure N] {M : SecondOrder.Model N}

/-- Strict order on `CodedRat N`. -/
def lt (x y : CodedRat N) : Prop :=
  ∃ a₁ b₁ d₁ a₂ b₂ d₂ : N,
    RatRep x.val a₁ b₁ d₁ ∧ RatRep y.val a₂ b₂ d₂ ∧ RatLt a₁ b₁ d₁ a₂ b₂ d₂

theorem lt_def (x y : CodedRat N) :
    lt x y ↔ ∃ a₁ b₁ d₁ a₂ b₂ d₂ : N,
      RatRep x.val a₁ b₁ d₁ ∧ RatRep y.val a₂ b₂ d₂ ∧ RatLt a₁ b₁ d₁ a₂ b₂ d₂ :=
  (Iff.rfl)

/-- Extract a triple representative of a canonical coded rational. -/
private noncomputable def rep (x : CodedRat N) : N × N × N :=
  let hx := (isCodedRat_def x.val).mp x.isCodedRat
  let ha := Classical.choose_spec hx
  let hb := Classical.choose_spec ha
  (Classical.choose hx, Classical.choose ha, Classical.choose hb)

private theorem rep_spec (x : CodedRat N) :
    RatRep x.val (rep x).1 (rep x).2.1 (rep x).2.2 :=
  (Classical.choose_spec (Classical.choose_spec (Classical.choose_spec
    ((isCodedRat_def x.val).mp x.isCodedRat)))).1

/-- Every canonical coded rational admits a `L2.RatRep` triple. -/
theorem exists_ratRep (x : CodedRat N) : ∃ a b d : N, RatRep x.val a b d :=
  ⟨(rep x).1, (rep x).2.1, (rep x).2.2, rep_spec x⟩

variable (hB : M ⊨ basicAxioms) (hI : M ⊨ sigma0kInd 0)
include hB hI

/-- Eliminate an existential triple witness for a canonical coded rational in favor of `rep`. -/
private theorem exists_ratRep_iff (x : CodedRat N) (P : N → N → N → Prop) :
    (∃ a b d : N, RatRep x.val a b d ∧ P a b d) ↔ P (rep x).1 (rep x).2.1 (rep x).2.2 := by
  constructor
  · rintro ⟨a, b, d, hx, hP⟩
    obtain ⟨rfl, rfl, rfl⟩ := hx.eq_of_ratRep hB hI (rep_spec x)
    exact hP
  · exact fun hP => ⟨(rep x).1, (rep x).2.1, (rep x).2.2, rep_spec x, hP⟩

/-- Embed `N` into `CodedRat N` as `n ↦ ((n, 0), 1)`. -/
def ofNat (n : N) : CodedRat N :=
  ⟨pair (pair n L2.zero) L2.one, isCodedRat_natRep hB hI n⟩

@[simp] theorem ofNat_val (n : N) : (ofNat hB hI n).val = pair (pair n L2.zero) L2.one :=
  (rfl)

/-- Zero in `CodedRat N`. -/
def zero : CodedRat N :=
  ofNat hB hI L2.zero

@[simp] theorem zero_val : (zero hB hI : CodedRat N).val = pair (pair L2.zero L2.zero) L2.one :=
  (rfl)

/-- One in `CodedRat N`. -/
def one : CodedRat N :=
  ofNat hB hI L2.one

@[simp] theorem one_val : (one hB hI : CodedRat N).val = pair (pair L2.one L2.zero) L2.one :=
  (rfl)

/-- Construct the canonical coded rational representing `(a - b) / d` for `0 < d`. -/
noncomputable def mkRep (a b d : N) (hd : L2.lt L2.zero d) : CodedRat N :=
  let h := existsUnique_isCodedRat_ratEq hB hI (a := a) (b := b) hd
  ⟨Classical.choose h, (Classical.choose_spec h).1.1⟩

theorem mkRep_spec (a b d : N) (hd : L2.lt L2.zero d) :
    ∃ a' b' d' : N, RatRep (mkRep hB hI a b d hd).val a' b' d' ∧ RatEq a' b' d' a b d :=
  (Classical.choose_spec (existsUnique_isCodedRat_ratEq hB hI (a := a) (b := b) hd)).1.2

theorem mkRep_eq_of_ratRep {x : CodedRat N} {a b d : N} (hx : RatRep x.val a b d) :
    mkRep hB hI a b d ((ratRep_def _ _ _ _).mp hx).2 = x :=
  CodedRat.ext <| (existsUnique_isCodedRat_ratEq hB hI (a := a) (b := b)
      ((ratRep_def _ _ _ _).mp hx).2).unique
    ⟨(mkRep hB hI a b d ((ratRep_def _ _ _ _).mp hx).2).isCodedRat,
      mkRep_spec hB hI a b d ((ratRep_def _ _ _ _).mp hx).2⟩
    ⟨x.isCodedRat, a, b, d, hx, ratEq_refl a b d⟩

private theorem ratEq_rep_mkRep (a b d : N) (hd : L2.lt L2.zero d) :
    RatEq (rep (mkRep hB hI a b d hd)).1 (rep (mkRep hB hI a b d hd)).2.1
      (rep (mkRep hB hI a b d hd)).2.2 a b d :=
  (exists_ratRep_iff hB hI _ (fun a' b' d' => RatEq a' b' d' a b d)).mp
    (mkRep_spec hB hI a b d hd)

/-- Two triples with positive denominators yield the same canonical coded rational iff they are
`L2.RatEq`. -/
@[simp] theorem mkRep_eq_iff {a₁ b₁ d₁ a₂ b₂ d₂ : N}
    (hd₁ : L2.lt L2.zero d₁) (hd₂ : L2.lt L2.zero d₂) :
    mkRep hB hI a₁ b₁ d₁ hd₁ = mkRep hB hI a₂ b₂ d₂ hd₂ ↔ RatEq a₁ b₁ d₁ a₂ b₂ d₂ := by
  have h₁ := ratEq_rep_mkRep hB hI a₁ b₁ d₁ hd₁
  have h₂ := ratEq_rep_mkRep hB hI a₂ b₂ d₂ hd₂
  constructor
  · intro h
    rw [h] at h₁
    exact ratEq_trans hB hI (ne_of_lt hB hI ((ratRep_def _ _ _ _).mp (rep_spec _)).2).symm
      (ratEq_symm h₁) h₂
  · intro heq
    refine CodedRat.ext <| (existsUnique_isCodedRat_ratEq hB hI (a := a₁) (b := b₁) hd₁).unique
      ⟨(mkRep hB hI a₁ b₁ d₁ hd₁).isCodedRat, mkRep_spec hB hI a₁ b₁ d₁ hd₁⟩
      ⟨(mkRep hB hI a₂ b₂ d₂ hd₂).isCodedRat,
        (exists_ratRep_iff hB hI _ (fun a' b' d' => RatEq a' b' d' a₁ b₁ d₁)).mpr
          (ratEq_trans hB hI (ne_of_lt hB hI hd₂).symm h₂ (ratEq_symm heq))⟩

theorem exists_eq_mkRep (x : CodedRat N) :
    ∃ a b d : N, ∃ hd : L2.lt L2.zero d, x = mkRep hB hI a b d hd :=
  ⟨(rep x).1, (rep x).2.1, (rep x).2.2, ((ratRep_def _ _ _ _).mp (rep_spec x)).2,
    (mkRep_eq_of_ratRep hB hI (rep_spec x)).symm⟩

@[simp] theorem mkRep_ofNat (n : N) :
    mkRep hB hI n L2.zero L2.one (zero_lt_one hB hI) = ofNat hB hI n :=
  mkRep_eq_of_ratRep hB hI ((ratRep_def _ _ _ _).mpr ⟨ofNat_val hB hI n, zero_lt_one hB hI⟩)

theorem mkRep_zero :
    mkRep hB hI L2.zero L2.zero L2.one (zero_lt_one hB hI) = zero hB hI :=
  mkRep_ofNat hB hI L2.zero

theorem mkRep_one :
    mkRep hB hI L2.one L2.zero L2.one (zero_lt_one hB hI) = one hB hI :=
  mkRep_ofNat hB hI L2.one

private theorem mkRep_rep (x : CodedRat N) :
    mkRep hB hI (rep x).1 (rep x).2.1 (rep x).2.2 ((ratRep_def _ _ _ _).mp (rep_spec x)).2 = x :=
  mkRep_eq_of_ratRep hB hI (rep_spec x)

/-! ### Bridge to `CodedInt N` -/

/-- `L2.RatEq` expressed as cross-multiplied equality in `CodedInt N`. -/
theorem ratEq_iff_codedInt {a₁ b₁ d₁ a₂ b₂ d₂ : N} :
    letI := CodedInt.commRing hB hI
    RatEq a₁ b₁ d₁ a₂ b₂ d₂ ↔
      CodedInt.mkPair hB hI a₁ b₁ * CodedInt.ofNat hB hI d₂ =
        CodedInt.mkPair hB hI a₂ b₂ * CodedInt.ofNat hB hI d₁ := by
  simp only [CodedInt.ofNat_eq_mkPair, CodedInt.mul_eq, CodedInt.mul_mkPair,
    L2.mul_zero hB, L2.zero_add hB hI, L2.add_zero hB, CodedInt.mkPair_eq_iff,
    intEq_def, ratEq_def]

/-- `L2.RatLt` expressed as cross-multiplied strict inequality in `CodedInt N`. -/
theorem ratLt_iff_codedInt {a₁ b₁ d₁ a₂ b₂ d₂ : N} :
    letI := CodedInt.commRing hB hI
    letI := CodedInt.linearOrder hB hI
    RatLt a₁ b₁ d₁ a₂ b₂ d₂ ↔
      CodedInt.mkPair hB hI a₁ b₁ * CodedInt.ofNat hB hI d₂ <
        CodedInt.mkPair hB hI a₂ b₂ * CodedInt.ofNat hB hI d₁ := by
  simp only [CodedInt.ofNat_eq_mkPair, CodedInt.mul_eq, CodedInt.mul_mkPair,
    L2.mul_zero hB, L2.zero_add hB hI, L2.add_zero hB, CodedInt.lt_iff,
    CodedInt.lt_mkPair_iff, intLt_def, ratLt_def]

/-- `L2.RatLe` expressed as cross-multiplied non-strict inequality in `CodedInt N`. -/
theorem ratLe_iff_codedInt {a₁ b₁ d₁ a₂ b₂ d₂ : N} :
    letI := CodedInt.commRing hB hI
    letI := CodedInt.linearOrder hB hI
    RatLe a₁ b₁ d₁ a₂ b₂ d₂ ↔
      CodedInt.mkPair hB hI a₁ b₁ * CodedInt.ofNat hB hI d₂ ≤
        CodedInt.mkPair hB hI a₂ b₂ * CodedInt.ofNat hB hI d₁ := by
  let := CodedInt.commRing hB hI
  let := CodedInt.linearOrder hB hI
  rw [ratLe_iff_ratLt_or_ratEq, _root_.le_iff_lt_or_eq, ratLt_iff_codedInt hB hI,
    ratEq_iff_codedInt hB hI]

private theorem codedInt_add_rep (x₁ y₁ e₁ x₂ y₂ e₂ : N) :
    letI := CodedInt.commRing hB hI
    CodedInt.mkPair hB hI (L2.add (L2.mul x₁ e₂) (L2.mul x₂ e₁))
        (L2.add (L2.mul y₁ e₂) (L2.mul y₂ e₁)) =
      CodedInt.mkPair hB hI x₁ y₁ * CodedInt.ofNat hB hI e₂ +
        CodedInt.mkPair hB hI x₂ y₂ * CodedInt.ofNat hB hI e₁ := by
  simp only [CodedInt.ofNat_eq_mkPair, CodedInt.add_eq, CodedInt.mul_eq, CodedInt.mul_mkPair,
    CodedInt.add_mkPair, L2.mul_zero hB, L2.zero_add hB hI, L2.add_zero hB]

/-! ### Operations -/

/-- Addition on `CodedRat N`. -/
noncomputable def add (x y : CodedRat N) : CodedRat N :=
  mkRep hB hI
    (L2.add (L2.mul (rep x).1 (rep y).2.2) (L2.mul (rep y).1 (rep x).2.2))
    (L2.add (L2.mul (rep x).2.1 (rep y).2.2) (L2.mul (rep y).2.1 (rep x).2.2))
    (L2.mul (rep x).2.2 (rep y).2.2)
    (zero_lt_of_ne_zero hB hI
      (mul_ne_zero hB hI (ne_of_lt hB hI ((ratRep_def _ _ _ _).mp (rep_spec x)).2).symm
        (ne_of_lt hB hI ((ratRep_def _ _ _ _).mp (rep_spec y)).2).symm))

/-- Negation on `CodedRat N`. -/
noncomputable def neg (x : CodedRat N) : CodedRat N :=
  mkRep hB hI (rep x).2.1 (rep x).1 (rep x).2.2 ((ratRep_def _ _ _ _).mp (rep_spec x)).2

/-- Multiplication on `CodedRat N`. -/
noncomputable def mul (x y : CodedRat N) : CodedRat N :=
  mkRep hB hI
    (L2.add (L2.mul (rep x).1 (rep y).1) (L2.mul (rep x).2.1 (rep y).2.1))
    (L2.add (L2.mul (rep x).1 (rep y).2.1) (L2.mul (rep x).2.1 (rep y).1))
    (L2.mul (rep x).2.2 (rep y).2.2)
    (zero_lt_of_ne_zero hB hI
      (mul_ne_zero hB hI (ne_of_lt hB hI ((ratRep_def _ _ _ _).mp (rep_spec x)).2).symm
        (ne_of_lt hB hI ((ratRep_def _ _ _ _).mp (rep_spec y)).2).symm))

/-- Multiplicative inverse on `CodedRat N`, sending `0` to `0`. -/
noncomputable def inv (x : CodedRat N) : CodedRat N :=
  letI := Classical.dec (L2.lt (rep x).2.1 (rep x).1)
  letI := Classical.dec (L2.lt (rep x).1 (rep x).2.1)
  if h₁ : L2.lt (rep x).2.1 (rep x).1 then
    let c := L2.add (Classical.choose (exists_eq_add_of_lt hB hI h₁)) L2.one
    mkRep hB hI (rep x).2.2 L2.zero c (zero_lt_of_ne_zero hB hI (add_one_ne_zero hB _))
  else if h₂ : L2.lt (rep x).1 (rep x).2.1 then
    let c := L2.add (Classical.choose (exists_eq_add_of_lt hB hI h₂)) L2.one
    mkRep hB hI L2.zero (rep x).2.2 c (zero_lt_of_ne_zero hB hI (add_one_ne_zero hB _))
  else
    zero hB hI

@[simp] theorem add_mkRep {a₁ b₁ d₁ a₂ b₂ d₂ : N}
    (hd₁ : L2.lt L2.zero d₁) (hd₂ : L2.lt L2.zero d₂) :
    add hB hI (mkRep hB hI a₁ b₁ d₁ hd₁) (mkRep hB hI a₂ b₂ d₂ hd₂) =
      mkRep hB hI (L2.add (L2.mul a₁ d₂) (L2.mul a₂ d₁))
        (L2.add (L2.mul b₁ d₂) (L2.mul b₂ d₁)) (L2.mul d₁ d₂)
        (zero_lt_of_ne_zero hB hI
          (mul_ne_zero hB hI (ne_of_lt hB hI hd₁).symm (ne_of_lt hB hI hd₂).symm)) := by
  let := CodedInt.commRing hB hI
  let := L2.commSemiring hB hI
  let := L2.linearOrder hB hI
  let : CompatibleArith N := compatibleArithOfStructure (N := N)
  set r₁ := rep (mkRep hB hI a₁ b₁ d₁ hd₁)
  set r₂ := rep (mkRep hB hI a₂ b₂ d₂ hd₂)
  have h₁ : RatEq r₁.1 r₁.2.1 r₁.2.2 a₁ b₁ d₁ := ratEq_rep_mkRep hB hI a₁ b₁ d₁ hd₁
  have h₂ : RatEq r₂.1 r₂.2.1 r₂.2.2 a₂ b₂ d₂ := ratEq_rep_mkRep hB hI a₂ b₂ d₂ hd₂
  rw [add, mkRep_eq_iff hB hI, ratEq_iff_codedInt hB hI]
  rw [ratEq_iff_codedInt hB hI] at h₁ h₂
  simp only [codedInt_add_rep hB hI]
  simp only [L2.mul_eq, CodedInt.ofNat_mul hB hI]
  linear_combination
    (CodedInt.ofNat hB hI r₂.2.2 * CodedInt.ofNat hB hI d₂) * h₁ +
    (CodedInt.ofNat hB hI r₁.2.2 * CodedInt.ofNat hB hI d₁) * h₂

@[simp] theorem neg_mkRep {a b d : N} (hd : L2.lt L2.zero d) :
    neg hB hI (mkRep hB hI a b d hd) = mkRep hB hI b a d hd := by
  let := CodedInt.commRing hB hI
  have h := ratEq_rep_mkRep hB hI a b d hd
  rw [neg, mkRep_eq_iff hB hI, ratEq_iff_codedInt hB hI]
  rw [ratEq_iff_codedInt hB hI] at h
  have hneg := congrArg (fun z : CodedInt N => -z) h
  simp only [← neg_mul] at hneg
  simpa only [CodedInt.neg_eq hB hI, CodedInt.neg_mkPair hB hI] using hneg

@[simp] theorem mul_mkRep {a₁ b₁ d₁ a₂ b₂ d₂ : N}
    (hd₁ : L2.lt L2.zero d₁) (hd₂ : L2.lt L2.zero d₂) :
    mul hB hI (mkRep hB hI a₁ b₁ d₁ hd₁) (mkRep hB hI a₂ b₂ d₂ hd₂) =
      mkRep hB hI (L2.add (L2.mul a₁ a₂) (L2.mul b₁ b₂))
        (L2.add (L2.mul a₁ b₂) (L2.mul b₁ a₂)) (L2.mul d₁ d₂)
        (zero_lt_of_ne_zero hB hI
          (mul_ne_zero hB hI (ne_of_lt hB hI hd₁).symm (ne_of_lt hB hI hd₂).symm)) := by
  let := CodedInt.commRing hB hI
  let := L2.commSemiring hB hI
  let := L2.linearOrder hB hI
  let : CompatibleArith N := compatibleArithOfStructure (N := N)
  set r₁ := rep (mkRep hB hI a₁ b₁ d₁ hd₁)
  set r₂ := rep (mkRep hB hI a₂ b₂ d₂ hd₂)
  have h₁ : RatEq r₁.1 r₁.2.1 r₁.2.2 a₁ b₁ d₁ := ratEq_rep_mkRep hB hI a₁ b₁ d₁ hd₁
  have h₂ : RatEq r₂.1 r₂.2.1 r₂.2.2 a₂ b₂ d₂ := ratEq_rep_mkRep hB hI a₂ b₂ d₂ hd₂
  rw [mul, mkRep_eq_iff hB hI, ratEq_iff_codedInt hB hI]
  rw [ratEq_iff_codedInt hB hI] at h₁ h₂
  simp only [← CodedInt.mul_mkPair hB hI, ← CodedInt.mul_eq hB hI]
  simp only [L2.mul_eq, CodedInt.ofNat_mul hB hI]
  calc (CodedInt.mkPair hB hI r₁.1 r₁.2.1 * CodedInt.mkPair hB hI r₂.1 r₂.2.1) *
          (CodedInt.ofNat hB hI d₁ * CodedInt.ofNat hB hI d₂)
      = (CodedInt.mkPair hB hI r₁.1 r₁.2.1 * CodedInt.ofNat hB hI d₁) *
          (CodedInt.mkPair hB hI r₂.1 r₂.2.1 * CodedInt.ofNat hB hI d₂) := by ring
    _ = (CodedInt.mkPair hB hI a₁ b₁ * CodedInt.ofNat hB hI r₁.2.2) *
          (CodedInt.mkPair hB hI a₂ b₂ * CodedInt.ofNat hB hI r₂.2.2) := by rw [h₁, h₂]
    _ = (CodedInt.mkPair hB hI a₁ b₁ * CodedInt.mkPair hB hI a₂ b₂) *
          (CodedInt.ofNat hB hI r₁.2.2 * CodedInt.ofNat hB hI r₂.2.2) := by ring

@[simp] theorem lt_mkRep_iff {a₁ b₁ d₁ a₂ b₂ d₂ : N}
    (hd₁ : L2.lt L2.zero d₁) (hd₂ : L2.lt L2.zero d₂) :
    lt (mkRep hB hI a₁ b₁ d₁ hd₁) (mkRep hB hI a₂ b₂ d₂ hd₂) ↔
      RatLt a₁ b₁ d₁ a₂ b₂ d₂ := by
  have h₁ := ratEq_rep_mkRep hB hI a₁ b₁ d₁ hd₁
  have h₂ := ratEq_rep_mkRep hB hI a₂ b₂ d₂ hd₂
  rw [lt_def]
  simp only [exists_and_left, exists_ratRep_iff hB hI]
  exact ratLt_congr hB hI ((ratRep_def _ _ _ _).mp (rep_spec _)).2 hd₁
    ((ratRep_def _ _ _ _).mp (rep_spec _)).2 hd₂ h₁ h₂

/-! ### `Field`, `LinearOrder`, and `IsStrictOrderedRing` -/

theorem add_assoc (x y z : CodedRat N) :
    add hB hI (add hB hI x y) z = add hB hI x (add hB hI y z) := by
  obtain ⟨a₁, b₁, d₁, hd₁, rfl⟩ := exists_eq_mkRep hB hI x
  obtain ⟨a₂, b₂, d₂, hd₂, rfl⟩ := exists_eq_mkRep hB hI y
  obtain ⟨a₃, b₃, d₃, hd₃, rfl⟩ := exists_eq_mkRep hB hI z
  let := L2.commSemiring hB hI
  let := L2.linearOrder hB hI
  let : CompatibleArith N := compatibleArithOfStructure (N := N)
  simp only [add_mkRep hB hI, mkRep_eq_iff hB hI, ratEq_iff, L2.add_eq, L2.mul_eq]
  ring

theorem zero_add (x : CodedRat N) : add hB hI (zero hB hI) x = x := by
  obtain ⟨a, b, d, hd, rfl⟩ := exists_eq_mkRep hB hI x
  rw [← mkRep_zero hB hI, add_mkRep hB hI, mkRep_eq_iff hB hI]
  simp only [ratEq_def, L2.zero_mul hB hI, L2.zero_add hB hI, L2.one_mul hB hI, L2.mul_one hB hI]

theorem neg_add_cancel (x : CodedRat N) : add hB hI (neg hB hI x) x = zero hB hI := by
  obtain ⟨a, b, d, hd, rfl⟩ := exists_eq_mkRep hB hI x
  rw [neg_mkRep hB hI, add_mkRep hB hI, ← mkRep_zero hB hI, mkRep_eq_iff hB hI]
  simp only [ratEq_def, L2.zero_mul hB hI, L2.mul_one hB hI, L2.add_zero hB, L2.zero_add hB hI,
    L2.add_comm hB hI]

theorem mul_assoc (x y z : CodedRat N) :
    mul hB hI (mul hB hI x y) z = mul hB hI x (mul hB hI y z) := by
  obtain ⟨a₁, b₁, d₁, hd₁, rfl⟩ := exists_eq_mkRep hB hI x
  obtain ⟨a₂, b₂, d₂, hd₂, rfl⟩ := exists_eq_mkRep hB hI y
  obtain ⟨a₃, b₃, d₃, hd₃, rfl⟩ := exists_eq_mkRep hB hI z
  let := L2.commSemiring hB hI
  let := L2.linearOrder hB hI
  let : CompatibleArith N := compatibleArithOfStructure (N := N)
  simp only [mul_mkRep hB hI, mkRep_eq_iff hB hI, ratEq_iff, L2.add_eq, L2.mul_eq]
  ring

theorem mul_comm (x y : CodedRat N) : mul hB hI x y = mul hB hI y x := by
  obtain ⟨a₁, b₁, d₁, hd₁, rfl⟩ := exists_eq_mkRep hB hI x
  obtain ⟨a₂, b₂, d₂, hd₂, rfl⟩ := exists_eq_mkRep hB hI y
  simp only [mul_mkRep hB hI, mkRep_eq_iff hB hI, ratEq_def]
  rw [L2.mul_comm hB hI a₁ a₂, L2.mul_comm hB hI b₁ b₂, L2.mul_comm hB hI a₁ b₂,
    L2.mul_comm hB hI b₁ a₂, L2.mul_comm hB hI d₁ d₂, L2.add_comm hB hI (L2.mul b₂ a₁)]

theorem one_mul (x : CodedRat N) : mul hB hI (one hB hI) x = x := by
  obtain ⟨a, b, d, hd, rfl⟩ := exists_eq_mkRep hB hI x
  rw [← mkRep_one hB hI, mul_mkRep hB hI, mkRep_eq_iff hB hI]
  simp only [ratEq_def, L2.one_mul hB hI, L2.zero_mul hB hI, L2.add_zero hB]

theorem left_distrib (x y z : CodedRat N) :
    mul hB hI x (add hB hI y z) = add hB hI (mul hB hI x y) (mul hB hI x z) := by
  obtain ⟨a₁, b₁, d₁, hd₁, rfl⟩ := exists_eq_mkRep hB hI x
  obtain ⟨a₂, b₂, d₂, hd₂, rfl⟩ := exists_eq_mkRep hB hI y
  obtain ⟨a₃, b₃, d₃, hd₃, rfl⟩ := exists_eq_mkRep hB hI z
  let := L2.commSemiring hB hI
  let := L2.linearOrder hB hI
  let : CompatibleArith N := compatibleArithOfStructure (N := N)
  simp only [add_mkRep hB hI, mul_mkRep hB hI, mkRep_eq_iff hB hI, ratEq_iff, L2.add_eq, L2.mul_eq]
  ring

private theorem mul_mkRep_recip_of_add_left {a b d c : N}
    (hd : L2.lt L2.zero d) (hc : L2.lt L2.zero c) (h : L2.add b c = a) :
    mul hB hI (mkRep hB hI a b d hd) (mkRep hB hI d L2.zero c hc) = one hB hI := by
  let := L2.commSemiring hB hI
  let := L2.linearOrder hB hI
  let : CompatibleArith N := compatibleArithOfStructure (N := N)
  rw [mul_mkRep hB hI, ← mkRep_one hB hI, mkRep_eq_iff hB hI]
  simp only [ratEq_iff, L2.zero_eq, L2.one_eq, L2.add_eq, L2.mul_eq] at h ⊢
  rw [← h]; ring

private theorem mul_mkRep_recip_of_add_right {a b d c : N}
    (hd : L2.lt L2.zero d) (hc : L2.lt L2.zero c) (h : L2.add a c = b) :
    mul hB hI (mkRep hB hI a b d hd) (mkRep hB hI L2.zero d c hc) = one hB hI := by
  have hpos := mul_mkRep_recip_of_add_left hB hI hd hc h
  simpa only [mul_mkRep hB hI, L2.mul_zero hB, L2.zero_add hB hI, L2.add_zero hB] using hpos

theorem mul_inv_cancel (x : CodedRat N) (hx : x ≠ zero hB hI) :
    mul hB hI x (CodedRat.inv hB hI x) = one hB hI := by
  have hrep := mkRep_rep hB hI x
  have hd : L2.lt L2.zero (rep x).2.2 := ((ratRep_def _ _ _ _).mp (rep_spec x)).2
  unfold CodedRat.inv
  by_cases h₁ : L2.lt (rep x).2.1 (rep x).1
  · rw [dite_eq_left h₁]
    set k := Classical.choose (exists_eq_add_of_lt hB hI h₁)
    have hk : L2.add (rep x).2.1 (L2.add k L2.one) = (rep x).1 := by
      rw [← L2.add_assoc hB hI]
      exact (Classical.choose_spec (exists_eq_add_of_lt hB hI h₁)).2.symm
    have hmul := mul_mkRep_recip_of_add_left hB hI hd
      (zero_lt_of_ne_zero hB hI (add_one_ne_zero hB k)) hk
    rwa [hrep] at hmul
  · rw [dite_eq_right h₁]
    by_cases h₂ : L2.lt (rep x).1 (rep x).2.1
    · rw [dite_eq_left h₂]
      set k := Classical.choose (exists_eq_add_of_lt hB hI h₂)
      have hk : L2.add (rep x).1 (L2.add k L2.one) = (rep x).2.1 := by
        rw [← L2.add_assoc hB hI]
        exact (Classical.choose_spec (exists_eq_add_of_lt hB hI h₂)).2.symm
      have hmul := mul_mkRep_recip_of_add_right hB hI hd
        (zero_lt_of_ne_zero hB hI (add_one_ne_zero hB k)) hk
      rwa [hrep] at hmul
    · exfalso
      have heq_ab : (rep x).1 = (rep x).2.1 := by
        rcases L2.lt_trichotomy hB hI (rep x).1 (rep x).2.1 with h | h | h
        · exact absurd h h₂
        · exact h
        · exact absurd h h₁
      apply hx
      rw [← hrep, ← mkRep_zero hB hI, mkRep_eq_iff hB hI, heq_ab]
      simp only [ratEq_def, L2.mul_one hB hI, L2.zero_mul hB hI, L2.add_zero hB, L2.zero_add hB hI]

theorem inv_zero : CodedRat.inv hB hI (zero hB hI) = zero hB hI := by
  have hr : (rep (zero hB hI)).1 = L2.zero ∧ (rep (zero hB hI)).2.1 = L2.zero ∧
      (rep (zero hB hI)).2.2 = L2.one :=
    (rep_spec (zero hB hI)).eq_of_ratRep hB hI
      ((ratRep_def _ _ _ _).mpr ⟨zero_val hB hI, zero_lt_one hB hI⟩)
  have hnot : ¬ L2.lt (rep (zero hB hI)).2.1 (rep (zero hB hI)).1 := by
    rw [hr.1, hr.2.1]; exact lt_irrefl hB hI _
  have hnot' : ¬ L2.lt (rep (zero hB hI)).1 (rep (zero hB hI)).2.1 := by
    rw [hr.1, hr.2.1]; exact lt_irrefl hB hI _
  unfold CodedRat.inv
  rw [dite_eq_right hnot, dite_eq_right hnot']

theorem zero_ne_one : (zero hB hI : CodedRat N) ≠ one hB hI := by
  intro h
  rw [← mkRep_zero hB hI, ← mkRep_one hB hI, mkRep_eq_iff hB hI] at h
  simp only [ratEq_def, L2.mul_one hB hI, L2.add_zero hB] at h
  exact one_ne_zero hB h.symm

/-- The field structure on `CodedRat N` in any model of `basicAxioms` and `Σ⁰₀` induction.
Marked `@[expose, instance_reducible]` for local installation via `letI`. -/
@[expose, instance_reducible]
noncomputable def field : Field (CodedRat N) :=
  letI : Zero (CodedRat N) := ⟨zero hB hI⟩
  letI : One (CodedRat N) := ⟨one hB hI⟩
  letI : Add (CodedRat N) := ⟨add hB hI⟩
  letI : Neg (CodedRat N) := ⟨neg hB hI⟩
  letI : Mul (CodedRat N) := ⟨mul hB hI⟩
  letI : Inv (CodedRat N) := ⟨CodedRat.inv hB hI⟩
  Field.ofMinimalAxioms (CodedRat N)
    (add_assoc hB hI) (zero_add hB hI) (neg_add_cancel hB hI)
    (mul_assoc hB hI) (mul_comm hB hI) (one_mul hB hI)
    (mul_inv_cancel hB hI) (inv_zero hB hI) (left_distrib hB hI)
    ⟨zero hB hI, one hB hI, zero_ne_one hB hI⟩

theorem zero_eq : letI := field hB hI; (0 : CodedRat N) = zero hB hI := (rfl)
theorem one_eq : letI := field hB hI; (1 : CodedRat N) = one hB hI := (rfl)
theorem add_eq (x y : CodedRat N) : letI := field hB hI; x + y = add hB hI x y := (rfl)
theorem neg_eq (x : CodedRat N) : letI := field hB hI; -x = neg hB hI x := (rfl)
theorem mul_eq (x y : CodedRat N) : letI := field hB hI; x * y = mul hB hI x y := (rfl)
theorem inv_eq (x : CodedRat N) : letI := field hB hI; x⁻¹ = CodedRat.inv hB hI x := (rfl)

/-- Explicit inverse formula for a positive rational representative `((b + c) - b) / d = c / d`. -/
theorem inv_mkRep_of_add_left {a b d c : N}
    (hd : L2.lt L2.zero d) (hc : L2.lt L2.zero c) (h : L2.add b c = a) :
    CodedRat.inv hB hI (mkRep hB hI a b d hd) = mkRep hB hI d L2.zero c hc := by
  let := field hB hI
  exact inv_eq_of_mul_eq_one_right (mul_mkRep_recip_of_add_left hB hI hd hc h)

/-- Explicit inverse formula for a negative rational representative `(a - (a + c)) / d = -c / d`. -/
theorem inv_mkRep_of_add_right {a b d c : N}
    (hd : L2.lt L2.zero d) (hc : L2.lt L2.zero c) (h : L2.add a c = b) :
    CodedRat.inv hB hI (mkRep hB hI a b d hd) = mkRep hB hI L2.zero d c hc := by
  let := field hB hI
  exact inv_eq_of_mul_eq_one_right (mul_mkRep_recip_of_add_right hB hI hd hc h)

/-- Strict order `CodedRat.lt` is transitive in any model of `basicAxioms` and `Σ⁰₀` induction. -/
theorem lt_trans {x y z : CodedRat N} (hxy : lt x y) (hyz : lt y z) : lt x z := by
  obtain ⟨a₁, b₁, d₁, hd₁, rfl⟩ := exists_eq_mkRep hB hI x
  obtain ⟨a₂, b₂, d₂, hd₂, rfl⟩ := exists_eq_mkRep hB hI y
  obtain ⟨a₃, b₃, d₃, hd₃, rfl⟩ := exists_eq_mkRep hB hI z
  rw [lt_mkRep_iff hB hI] at hxy hyz ⊢
  let := CodedInt.commRing hB hI
  let := CodedInt.linearOrder hB hI
  have := CodedInt.isStrictOrderedRing hB hI
  rw [ratLt_iff_codedInt hB hI] at hxy hyz ⊢
  have hp₁ := (CodedInt.ofNat_pos hB hI).mpr hd₁
  have hp₂ := (CodedInt.ofNat_pos hB hI).mpr hd₂
  have hp₃ := (CodedInt.ofNat_pos hB hI).mpr hd₃
  have h1 :
      CodedInt.mkPair hB hI a₁ b₁ * CodedInt.ofNat hB hI d₃ * CodedInt.ofNat hB hI d₂ <
        CodedInt.mkPair hB hI a₂ b₂ * CodedInt.ofNat hB hI d₁ * CodedInt.ofNat hB hI d₃ := by
    calc _ = CodedInt.mkPair hB hI a₁ b₁ * CodedInt.ofNat hB hI d₂ *
            CodedInt.ofNat hB hI d₃ := by ring
      _ < CodedInt.mkPair hB hI a₂ b₂ * CodedInt.ofNat hB hI d₁ *
            CodedInt.ofNat hB hI d₃ := _root_.mul_lt_mul_of_pos_right hxy hp₃
  have h2 :
      CodedInt.mkPair hB hI a₂ b₂ * CodedInt.ofNat hB hI d₁ * CodedInt.ofNat hB hI d₃ <
        CodedInt.mkPair hB hI a₃ b₃ * CodedInt.ofNat hB hI d₁ * CodedInt.ofNat hB hI d₂ := by
    calc _ = CodedInt.mkPair hB hI a₂ b₂ * CodedInt.ofNat hB hI d₃ *
            CodedInt.ofNat hB hI d₁ := by ring
      _ < CodedInt.mkPair hB hI a₃ b₃ * CodedInt.ofNat hB hI d₂ *
            CodedInt.ofNat hB hI d₁ := _root_.mul_lt_mul_of_pos_right hyz hp₁
      _ = _ := by ring
  exact lt_of_mul_lt_mul_right (_root_.lt_trans h1 h2) (_root_.le_of_lt hp₂)

/-- The linear order on `CodedRat N` induced by `L2.RatLt`. Marked
`@[expose, instance_reducible]` for local installation via `letI`. -/
@[expose, instance_reducible]
noncomputable def linearOrder : LinearOrder (CodedRat N) :=
  letI : IsStrictTotalOrder (CodedRat N) lt :=
    { irrefl := fun x => by
        obtain ⟨a, b, d, hd, rfl⟩ := exists_eq_mkRep hB hI x
        rw [lt_mkRep_iff hB hI]; exact ratLt_irrefl hB hI a b d
      trans := fun _ _ _ => lt_trans hB hI
      toTrichotomous := Std.trichotomous_of_rel_or_eq_or_rel_swap fun {x y} => by
        obtain ⟨a₁, b₁, d₁, hd₁, rfl⟩ := exists_eq_mkRep hB hI x
        obtain ⟨a₂, b₂, d₂, hd₂, rfl⟩ := exists_eq_mkRep hB hI y
        simp only [lt_mkRep_iff hB hI, mkRep_eq_iff hB hI]
        exact ratLt_trichotomy hB hI a₁ b₁ d₁ a₂ b₂ d₂ }
  letI : DecidableRel (lt (N := N)) := Classical.decRel lt
  linearOrderOfSTO lt

theorem lt_iff (x y : CodedRat N) :
    letI := linearOrder hB hI
    x < y ↔ lt x y :=
  (Iff.rfl)

theorem le_iff (x y : CodedRat N) :
    letI := linearOrder hB hI
    x ≤ y ↔ lt x y ∨ x = y := by
  let := linearOrder hB hI
  rw [_root_.le_iff_lt_or_eq, lt_iff hB hI]

/-- The installed non-strict order on two canonical representatives agrees with `L2.RatLe`. -/
@[simp] theorem le_mkRep_iff {a₁ b₁ d₁ a₂ b₂ d₂ : N}
    (hd₁ : L2.lt L2.zero d₁) (hd₂ : L2.lt L2.zero d₂) :
    letI := linearOrder hB hI
    mkRep hB hI a₁ b₁ d₁ hd₁ ≤ mkRep hB hI a₂ b₂ d₂ hd₂ ↔ RatLe a₁ b₁ d₁ a₂ b₂ d₂ := by
  rw [le_iff hB hI, lt_mkRep_iff hB hI, mkRep_eq_iff hB hI, ratLe_iff_ratLt_or_ratEq]

/-- A canonical rational representative `(a - b) / d` with `0 < d` is positive iff its signed
numerator `a - b` is positive in `CodedInt N`. -/
theorem zero_lt_mkRep_iff_codedInt {a b d : N} (hd : L2.lt L2.zero d) :
    letI := field hB hI
    letI := linearOrder hB hI
    letI := CodedInt.commRing hB hI
    letI := CodedInt.linearOrder hB hI
    (0 : CodedRat N) < mkRep hB hI a b d hd ↔
      (0 : CodedInt N) < CodedInt.mkPair hB hI a b := by
  let := L2.commSemiring hB hI
  let := L2.linearOrder hB hI
  let : CompatibleArith N := compatibleArithOfStructure (N := N)
  let := CodedInt.commRing hB hI
  let := CodedInt.linearOrder hB hI
  rw [zero_eq hB hI, ← mkRep_zero hB hI, lt_iff hB hI, lt_mkRep_iff hB hI,
    ratLt_iff_codedInt hB hI]
  simp only [CodedInt.mkPair_zero_zero hB hI, ← CodedInt.zero_eq hB hI,
    MulZeroClass.zero_mul, L2.one_eq, CodedInt.ofNat_one hB hI, _root_.mul_one]

private theorem add_le_add_left_aux (x y z : CodedRat N) :
    letI := field hB hI; letI := linearOrder hB hI; x ≤ y → z + x ≤ z + y := by
  let := field hB hI
  let := linearOrder hB hI
  let := CodedInt.commRing hB hI
  let := CodedInt.linearOrder hB hI
  have := CodedInt.isStrictOrderedRing hB hI
  intro hxy
  obtain ⟨a₁, b₁, d₁, hd₁, rfl⟩ := exists_eq_mkRep hB hI x
  obtain ⟨a₂, b₂, d₂, hd₂, rfl⟩ := exists_eq_mkRep hB hI y
  obtain ⟨a₃, b₃, d₃, hd₃, rfl⟩ := exists_eq_mkRep hB hI z
  simp only [add_eq hB hI, add_mkRep hB hI, le_mkRep_iff hB hI, ratLe_iff_codedInt hB hI] at hxy ⊢
  have hpos₃ : (0 : CodedInt N) < CodedInt.ofNat hB hI d₃ := (CodedInt.ofNat_pos hB hI).mpr hd₃
  let := L2.commSemiring hB hI
  let := L2.linearOrder hB hI
  let : CompatibleArith N := compatibleArithOfStructure (N := N)
  simp only [codedInt_add_rep hB hI]
  simp only [L2.mul_eq, CodedInt.ofNat_mul hB hI]
  have hmul := mul_le_mul_of_nonneg_right hxy (mul_nonneg hpos₃.le hpos₃.le)
  calc _ = CodedInt.mkPair hB hI a₃ b₃ * CodedInt.ofNat hB hI d₁ *
          CodedInt.ofNat hB hI d₂ * CodedInt.ofNat hB hI d₃ +
        CodedInt.mkPair hB hI a₁ b₁ * CodedInt.ofNat hB hI d₂ *
          (CodedInt.ofNat hB hI d₃ * CodedInt.ofNat hB hI d₃) := by ring
    _ ≤ CodedInt.mkPair hB hI a₃ b₃ * CodedInt.ofNat hB hI d₁ *
          CodedInt.ofNat hB hI d₂ * CodedInt.ofNat hB hI d₃ +
        CodedInt.mkPair hB hI a₂ b₂ * CodedInt.ofNat hB hI d₁ *
          (CodedInt.ofNat hB hI d₃ * CodedInt.ofNat hB hI d₃) :=
        _root_.add_le_add_right hmul _
    _ = _ := by ring

private theorem mul_pos_aux (x y : CodedRat N) :
    letI := field hB hI; letI := linearOrder hB hI; 0 < x → 0 < y → 0 < x * y := by
  let := field hB hI
  let := linearOrder hB hI
  let := CodedInt.commRing hB hI
  let := CodedInt.linearOrder hB hI
  have := CodedInt.isStrictOrderedRing hB hI
  intro hx hy
  obtain ⟨a₁, b₁, d₁, hd₁, rfl⟩ := exists_eq_mkRep hB hI x
  obtain ⟨a₂, b₂, d₂, hd₂, rfl⟩ := exists_eq_mkRep hB hI y
  rw [zero_lt_mkRep_iff_codedInt hB hI] at hx hy
  rw [mul_eq hB hI, mul_mkRep hB hI, zero_lt_mkRep_iff_codedInt hB hI,
    ← CodedInt.mul_mkPair hB hI, ← CodedInt.mul_eq hB hI]
  exact mul_pos hx hy

/-- `CodedRat N` is a strict ordered ring (hence an ordered field with `field`) in any model of
`basicAxioms` and `Σ⁰₀` induction [S, II.4.2]. -/
theorem isStrictOrderedRing :
    letI := field hB hI
    letI := linearOrder hB hI
    IsStrictOrderedRing (CodedRat N) := by
  let := field hB hI
  let := linearOrder hB hI
  have : IsOrderedAddMonoid (CodedRat N) :=
    { add_le_add_left := fun x y hxy z => by
        rw [_root_.add_comm x z, _root_.add_comm y z]
        exact add_le_add_left_aux hB hI x y z hxy }
  have h01 : (0 : CodedRat N) < 1 := by
    rw [zero_eq hB hI, one_eq hB hI, ← mkRep_zero hB hI, ← mkRep_one hB hI,
      lt_iff hB hI, lt_mkRep_iff hB hI]
    simp only [ratLt_def, L2.zero_mul hB hI, L2.mul_one hB hI, L2.add_zero hB]
    exact zero_lt_one hB hI
  have : ZeroLEOneClass (CodedRat N) := ⟨h01.le⟩
  have : Nontrivial (CodedRat N) := nontrivial_of_lt _ _ h01
  exact IsStrictOrderedRing.of_mul_pos (mul_pos_aux hB hI)

/-! ### Embeddings `CodedInt N ↪ CodedRat N` and `N ↪ CodedRat N` -/

/-- Embed `CodedInt N` into `CodedRat N` as `z ↦ z / 1`. -/
noncomputable def ofInt (z : CodedInt N) : CodedRat N :=
  let h := CodedInt.exists_eq_mkPair hB hI z
  mkRep hB hI (Classical.choose h) (Classical.choose (Classical.choose_spec h))
    L2.one (zero_lt_one hB hI)

@[simp] theorem ofInt_mkPair (m n : N) :
    ofInt hB hI (CodedInt.mkPair hB hI m n) = mkRep hB hI m n L2.one (zero_lt_one hB hI) := by
  unfold ofInt
  have hspec : CodedInt.mkPair hB hI m n = CodedInt.mkPair hB hI _ _ :=
    Classical.choose_spec
      (Classical.choose_spec (CodedInt.exists_eq_mkPair hB hI (CodedInt.mkPair hB hI m n)))
  have heq : IntEq _ _ m n := (CodedInt.mkPair_eq_iff hB hI).mp hspec.symm
  simp only [mkRep_eq_iff hB hI, ratEq_def, L2.mul_one hB hI]
  exact (intEq_def _ _ _ _).mp heq

@[simp] theorem ofInt_ofNat (n : N) :
    ofInt hB hI (CodedInt.ofNat hB hI n) = ofNat hB hI n := by
  rw [CodedInt.ofNat_eq_mkPair hB hI, ofInt_mkPair hB hI, mkRep_ofNat hB hI]

@[simp] theorem ofInt_zero :
    letI := CodedInt.commRing hB hI
    letI := field hB hI
    ofInt hB hI 0 = 0 := by
  rw [CodedInt.zero_eq hB hI, ← CodedInt.mkPair_zero_zero hB hI, ofInt_mkPair hB hI,
    mkRep_zero hB hI, zero_eq hB hI]

@[simp] theorem ofInt_one :
    letI := CodedInt.commRing hB hI
    letI := field hB hI
    ofInt hB hI 1 = 1 := by
  rw [CodedInt.one_eq hB hI, ← CodedInt.mkPair_one_zero hB hI, ofInt_mkPair hB hI,
    mkRep_one hB hI, one_eq hB hI]

@[simp] theorem ofInt_add (x y : CodedInt N) :
    letI := CodedInt.commRing hB hI
    letI := field hB hI
    ofInt hB hI (x + y) = ofInt hB hI x + ofInt hB hI y := by
  obtain ⟨m₁, n₁, rfl⟩ := CodedInt.exists_eq_mkPair hB hI x
  obtain ⟨m₂, n₂, rfl⟩ := CodedInt.exists_eq_mkPair hB hI y
  simp only [CodedInt.add_eq hB hI, CodedInt.add_mkPair hB hI, ofInt_mkPair hB hI,
    add_eq hB hI, add_mkRep hB hI, L2.mul_one hB hI]

@[simp] theorem ofInt_mul (x y : CodedInt N) :
    letI := CodedInt.commRing hB hI
    letI := field hB hI
    ofInt hB hI (x * y) = ofInt hB hI x * ofInt hB hI y := by
  obtain ⟨m₁, n₁, rfl⟩ := CodedInt.exists_eq_mkPair hB hI x
  obtain ⟨m₂, n₂, rfl⟩ := CodedInt.exists_eq_mkPair hB hI y
  simp only [CodedInt.mul_eq hB hI, CodedInt.mul_mkPair hB hI, ofInt_mkPair hB hI,
    mul_eq hB hI, mul_mkRep hB hI, L2.mul_one hB hI]

/-- Ring homomorphism embedding `CodedInt N` into `CodedRat N`. -/
noncomputable def ofIntHom :
    letI := CodedInt.commRing hB hI
    letI := field hB hI
    CodedInt N →+* CodedRat N :=
  letI := CodedInt.commRing hB hI
  letI := field hB hI
  { toFun := ofInt hB hI
    map_one' := ofInt_one hB hI
    map_mul' := ofInt_mul hB hI
    map_zero' := ofInt_zero hB hI
    map_add' := ofInt_add hB hI }

@[simp] theorem ofIntHom_apply (z : CodedInt N) :
    letI := CodedInt.commRing hB hI
    letI := field hB hI
    ofIntHom hB hI z = ofInt hB hI z := by
  dsimp [ofIntHom]

@[simp] theorem ofInt_neg (x : CodedInt N) :
    letI := CodedInt.commRing hB hI
    letI := field hB hI
    ofInt hB hI (-x) = -ofInt hB hI x := by
  let := CodedInt.commRing hB hI
  let := field hB hI
  simpa only [ofIntHom_apply] using (ofIntHom hB hI).map_neg x

/-- The canonical embedding `ofInt : CodedInt N → CodedRat N` is strictly monotone. -/
theorem ofInt_strictMono :
    letI := CodedInt.linearOrder hB hI
    letI := linearOrder hB hI
    StrictMono (ofInt hB hI) := by
  let := CodedInt.linearOrder hB hI
  let := linearOrder hB hI
  intro x y hxy
  obtain ⟨m₁, n₁, rfl⟩ := CodedInt.exists_eq_mkPair hB hI x
  obtain ⟨m₂, n₂, rfl⟩ := CodedInt.exists_eq_mkPair hB hI y
  simp only [ofInt_mkPair hB hI, lt_iff hB hI, lt_mkRep_iff hB hI, ratLt_def,
    L2.mul_one hB hI]
  rw [CodedInt.lt_iff hB hI, CodedInt.lt_mkPair_iff hB hI, intLt_def] at hxy
  exact hxy

/-- The canonical embedding `ofInt : CodedInt N → CodedRat N` is injective. -/
theorem ofInt_injective : Function.Injective (ofInt hB hI) := by
  let := CodedInt.linearOrder hB hI
  let := linearOrder hB hI
  exact (ofInt_strictMono hB hI).injective

/-- Ring homomorphism embedding `N` into `CodedRat N`. -/
noncomputable def ofNatHom :
    letI := L2.commSemiring hB hI
    letI := field hB hI
    N →+* CodedRat N :=
  letI := L2.commSemiring hB hI
  letI := CodedInt.commRing hB hI
  letI := field hB hI
  (ofIntHom hB hI).comp (CodedInt.ofNatHom hB hI)

@[simp] theorem ofNatHom_apply (n : N) :
    letI := L2.commSemiring hB hI
    letI := field hB hI
    ofNatHom hB hI n = ofNat hB hI n := by
  let := L2.commSemiring hB hI
  let := CodedInt.commRing hB hI
  let := field hB hI
  simp [ofNatHom]

@[simp] theorem ofNat_zero :
    letI := L2.commSemiring hB hI
    letI := field hB hI
    ofNat hB hI 0 = 0 := by
  let := L2.commSemiring hB hI
  let := field hB hI
  simpa only [ofNatHom_apply] using (ofNatHom hB hI).map_zero

@[simp] theorem ofNat_one :
    letI := L2.commSemiring hB hI
    letI := field hB hI
    ofNat hB hI 1 = 1 := by
  let := L2.commSemiring hB hI
  let := field hB hI
  simpa only [ofNatHom_apply] using (ofNatHom hB hI).map_one

@[simp] theorem ofNat_add (x y : N) :
    letI := L2.commSemiring hB hI
    letI := field hB hI
    ofNat hB hI (x + y) = ofNat hB hI x + ofNat hB hI y := by
  let := L2.commSemiring hB hI
  let := field hB hI
  simpa only [ofNatHom_apply] using (ofNatHom hB hI).map_add x y

/-- The image of `1 + 1` under `CodedRat.ofNat` is `2` (over `basicAxioms` and `Σ⁰₀`
induction). -/
@[simp] theorem ofNat_two :
    letI := field hB hI
    ofNat hB hI (L2.add L2.one L2.one) = (2 : CodedRat N) := by
  let := field hB hI
  let := L2.commSemiring hB hI
  let := L2.linearOrder hB hI
  let : CompatibleArith N := compatibleArithOfStructure (N := N)
  rw [L2.add_eq, ofNat_add hB hI, L2.one_eq (M := N), ofNat_one hB hI]
  ring

@[simp] theorem ofNat_mul (x y : N) :
    letI := L2.commSemiring hB hI
    letI := field hB hI
    ofNat hB hI (x * y) = ofNat hB hI x * ofNat hB hI y := by
  let := L2.commSemiring hB hI
  let := field hB hI
  simpa only [ofNatHom_apply] using (ofNatHom hB hI).map_mul x y

/-- The canonical embedding `ofNat : N → CodedRat N` is strictly monotone. -/
theorem ofNat_strictMono :
    letI := L2.linearOrder hB hI
    letI := linearOrder hB hI
    StrictMono (ofNat hB hI) := by
  let := L2.linearOrder hB hI
  let := CodedInt.linearOrder hB hI
  let := linearOrder hB hI
  have hcomp : ofNat hB hI = ofInt hB hI ∘ CodedInt.ofNat hB hI :=
    funext fun n => (ofInt_ofNat hB hI n).symm
  rw [hcomp]
  exact (ofInt_strictMono hB hI).comp (CodedInt.ofNat_strictMono hB hI)

/-- The canonical embedding `ofNat : N → CodedRat N` is injective. -/
theorem ofNat_injective : Function.Injective (ofNat hB hI) := by
  let := L2.linearOrder hB hI
  let := linearOrder hB hI
  exact (ofNat_strictMono hB hI).injective

/-- `ofNat n` is positive in `CodedRat N` iff `0 < n` in the model. -/
@[simp] theorem ofNat_pos {n : N} :
    letI := field hB hI
    letI := linearOrder hB hI
    0 < ofNat hB hI n ↔ L2.lt L2.zero n := by
  let := L2.commSemiring hB hI
  let := L2.linearOrder hB hI
  let := field hB hI
  let := linearOrder hB hI
  let : CompatibleArith N := compatibleArithOfStructure (N := N)
  rw [← ofNat_zero hB hI, (ofNat_strictMono hB hI).lt_iff_lt, ← L2.lt_iff, ← L2.zero_eq]

/-- Every canonical rational representative equals `ofInt (a - b) / ofNat d`. -/
theorem mkRep_eq_ofInt_div (a b d : N) (hd : L2.lt L2.zero d) :
    letI := field hB hI
    mkRep hB hI a b d hd = ofInt hB hI (CodedInt.mkPair hB hI a b) / ofNat hB hI d := by
  let := field hB hI
  rw [div_eq_mul_inv, ofInt_mkPair hB hI, ← mkRep_ofNat hB hI d, CodedRat.inv_eq hB hI,
    inv_mkRep_of_add_left hB hI (zero_lt_one hB hI) hd (L2.zero_add hB hI d),
    mul_eq hB hI, mul_mkRep hB hI]
  simp only [L2.mul_one hB hI, L2.one_mul hB hI, L2.mul_zero hB, L2.add_zero hB, L2.zero_add hB hI]

/-- Cross-multiplied characterization of `q₁ - q₂ ≤ ofNat c / ofNat m` for rational
representatives and `0 < m` (over `basicAxioms` and `Σ⁰₀` induction). -/
theorem le_div_ofNat_iff_of_ratRep {q₁ q₂ : CodedRat N} {a₁ b₁ d₁ a₂ b₂ d₂ c m : N}
    (h₁ : RatRep q₁.val a₁ b₁ d₁) (h₂ : RatRep q₂.val a₂ b₂ d₂) (hm : L2.lt L2.zero m) :
    letI := field hB hI
    letI := linearOrder hB hI
    L2.le (L2.mul m (L2.add (L2.mul a₁ d₂) (L2.mul b₂ d₁)))
        (L2.add (L2.mul m (L2.add (L2.mul a₂ d₁) (L2.mul b₁ d₂)))
          (L2.mul (L2.mul d₁ d₂) c)) ↔
      q₁ - q₂ ≤ ofNat hB hI c / ofNat hB hI m := by
  let := field hB hI
  let := linearOrder hB hI
  let := L2.commSemiring hB hI
  let := L2.linearOrder hB hI
  let : CompatibleArith N := compatibleArithOfStructure (N := N)
  have hbound : ofNat hB hI c / ofNat hB hI m = mkRep hB hI c L2.zero m hm := by
    rw [mkRep_eq_ofInt_div hB hI, ← CodedInt.ofNat_eq_mkPair hB hI, ofInt_ofNat hB hI]
  rw [← mkRep_eq_of_ratRep hB hI h₁, ← mkRep_eq_of_ratRep hB hI h₂, hbound,
    sub_eq_add_neg, neg_eq hB hI, neg_mkRep hB hI,
    add_eq hB hI, add_mkRep hB hI, le_mkRep_iff hB hI, ratLe_iff, L2.le_iff]
  simp only [L2.add_eq, L2.mul_eq, L2.zero_eq]
  exact ⟨fun h => by convert h using 1 <;> ring, fun h => by convert h using 1 <;> ring⟩

/-- For canonical coded rationals and `0 < m`, `L2.RatDiffLeDiv q₁ q₂ c m` characterizes
`q₁ - q₂ ≤ ofNat c / ofNat m` in `CodedRat N` (over `basicAxioms` and `Σ⁰₀` induction). -/
theorem ratDiffLeDiv_iff (q₁ q₂ : CodedRat N) {c m : N} (hm : L2.lt L2.zero m) :
    letI := field hB hI
    letI := linearOrder hB hI
    RatDiffLeDiv q₁.val q₂.val c m ↔ q₁ - q₂ ≤ ofNat hB hI c / ofNat hB hI m := by
  rw [ratDiffLeDiv_def]
  simp only [exists_and_left, exists_ratRep_iff hB hI]
  exact le_div_ofNat_iff_of_ratRep hB hI (rep_spec q₁) (rep_spec q₂) hm

/-- For canonical coded rationals, `L2.RatDiffLeDiv` holds vacuously at denominator `0`
(over `basicAxioms` and `Σ⁰₀` induction). -/
theorem ratDiffLeDiv_zero (q₁ q₂ : CodedRat N) (c : N) :
    RatDiffLeDiv q₁.val q₂.val c L2.zero := by
  obtain ⟨a₁, b₁, d₁, hr₁⟩ := q₁.exists_ratRep
  obtain ⟨a₂, b₂, d₂, hr₂⟩ := q₂.exists_ratRep
  refine ⟨a₁, b₁, d₁, a₂, b₂, d₂, hr₁, hr₂, ?_⟩
  simp only [L2.zero_mul hB hI, L2.zero_add hB hI]
  exact L2.zero_le hB hI _

/-- Every coded rational is a quotient `ofInt z / ofNat d` with positive denominator `d`. -/
theorem exists_eq_ofInt_div (x : CodedRat N) :
    letI := field hB hI
    ∃ (z : CodedInt N) (d : N), L2.lt L2.zero d ∧ x = ofInt hB hI z / ofNat hB hI d := by
  obtain ⟨a, b, d, hd, rfl⟩ := exists_eq_mkRep hB hI x
  exact ⟨CodedInt.mkPair hB hI a b, d, hd, mkRep_eq_ofInt_div hB hI a b d hd⟩

/-- Every positive coded rational is bounded below by the reciprocal of a positive
natural number of the model. -/
theorem exists_inv_le_of_pos {x : CodedRat N}
    (hx : letI := field hB hI; letI := linearOrder hB hI; 0 < x) :
    letI := field hB hI
    letI := linearOrder hB hI
    ∃ d : N, L2.lt L2.zero d ∧ (ofNat hB hI d)⁻¹ ≤ x := by
  let := field hB hI
  let := linearOrder hB hI
  have := isStrictOrderedRing hB hI
  let := CodedInt.commRing hB hI
  let := CodedInt.linearOrder hB hI
  obtain ⟨a, b, d, hd, rfl⟩ := exists_eq_mkRep hB hI x
  have hnum : (1 : CodedInt N) ≤ CodedInt.mkPair hB hI a b := by
    simpa only [_root_.zero_add] using
      (CodedInt.add_one_le_iff hB hI).mpr ((zero_lt_mkRep_iff_codedInt hB hI hd).mp hx)
  have h1 : (1 : CodedRat N) ≤ ofInt hB hI (CodedInt.mkPair hB hI a b) := by
    rw [← ofInt_one hB hI]
    exact (ofInt_strictMono hB hI).monotone hnum
  refine ⟨d, hd, ?_⟩
  rw [mkRep_eq_ofInt_div hB hI a b d hd, ← one_div]
  exact div_le_div_of_nonneg_right h1 ((ofNat_pos hB hI).mpr hd).le

end Basic

end CodedRat

end TauCeti.SecondOrderArithmetic.L2
