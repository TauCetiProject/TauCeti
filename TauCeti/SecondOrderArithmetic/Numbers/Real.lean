/-
Copyright (c) 2027 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.SecondOrderArithmetic.Coding.Sequence.Total
public import TauCeti.SecondOrderArithmetic.Numbers.PowTwo
public import TauCeti.SecondOrderArithmetic.Numbers.Rat.Field
import Mathlib.Algebra.Order.Field.Basic
import Mathlib.Order.Antisymmetrization
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Coded real numbers, order, equivalence, and the rational embedding

This file defines coded fast-Cauchy real numbers inside an extensional `L₂`-model `M` [S, II.4.3–4].
A coded real `SecondOrder.CodedReal M` packages a total coded sequence (`CodedSet.IsNatSeq`)
assigning a canonical coded rational `q_k` (`L2.IsCodedRat`) to every element `k` of the number
sort, subject to the fast Cauchy modulus `|q_k - q_{k+i}| ≤ 2⁻ᵏ` (`L2.RatDistLeInv`).

On `CodedReal M`, we define the equivalence relation `CodedReal.Eq` (`|x_k - y_k| ≤ 2 / 2^k`), the
order `CodedReal.Le` (`x_k - y_k ≤ 2 / 2^k`, installed as `LE`), its strict counterpart
`CodedReal.Lt` (`¬ y ≤ x`, installed as `LT`), and the reciprocal distance predicate
`CodedReal.DistLeInv x y p` (`|x_m - y_m| ≤ 1 / p + 2 / 2^m`). Characterizing these predicates
directly in the ordered field `L2.CodedRat N` via `CodedReal.approx` (`le_iff_approx`,
`lt_iff_approx`, `eq_iff_approx`, `distLeInv_iff_approx`) yields:

* `SecondOrder.CodedReal.isCodedFun_approx` and `SecondOrder.CodedReal.ofCodedFun`: the
  coded-function interface connecting `CodedReal M` to `Model.IsCodedFun`;
* `SecondOrder.CodedReal.preorder`: `CodedReal M` is a preorder under `≤` and `<`, and `le_total`
  makes the order total;
* `SecondOrder.CodedReal.equivalence_eq`: `CodedReal.Eq` is an equivalence relation respected by
  `≤`, `<`, and `DistLeInv` (`le_congr`, `lt_congr`, `distLeInv_congr`);
* `SecondOrder.CodedReal.ofRat`: the constant-sequence embedding of `L2.CodedRat N` into
  `CodedReal M`, preserving equality, both orders, and `DistLeInv` (`ofRat_eq_iff`,
  `ofRat_le_iff`, `ofRat_lt_iff`, `ofRat_distLeInv_iff`).

## Hypotheses

Most results assume `M ⊨ basicAxioms` and `M ⊨ sigma0kInd 0` (the basic sequence and `approx`
accessors `pair_mem_iff_eq_approx`, `ext_approx`, `isCodedFun_approx`, and `distLeInv_symm` need
no model axioms). Transitivity (`le_trans`), `preorder`, `eq_trans`, `equivalence_eq`, `le_congr`,
`lt_congr`, `distLeInv_congr`, and the `ofRat_*_iff` lemmas additionally assume that every index
has an internal power of two (`∀ k, ∃ p, L2.IsPowTwo k p`), which `L2.isPowTwo_powTwo` supplies
in models of `RCA₀`. `L2.realRatSet_mem_sets`, `ofRat`, and the `ofRat_*_iff` lemmas also assume
`Σ⁰₀` comprehension (`M ⊨ sigma0kCA 0`).

## References

* [S] S. G. Simpson, *Subsystems of Second Order Arithmetic*, 2nd ed., Perspectives in Logic,
  Cambridge University Press, 2009, §§II.4.3–II.4.4.
-/

public section

universe w

namespace TauCeti.SecondOrderArithmetic.L2

open TauCeti.SecondOrder
open scoped FirstOrder TauCeti.SecondOrder

section Reals

variable {N : Type w} [L2.Structure N] {M : SecondOrder.Model N}

/-- One-sided rational difference bound `q₁ - q₂ ≤ 2 / p`, expressed without subtraction over
`L2.RatRep` witnesses (intended for `0 < p`). -/
def RatDiffLeTwoInv (q₁ q₂ p : N) : Prop :=
  RatDiffLeDiv q₁ q₂ (add one one) p

theorem ratDiffLeTwoInv_def (q₁ q₂ p : N) :
    RatDiffLeTwoInv q₁ q₂ p ↔ RatDiffLeDiv q₁ q₂ (add one one) p :=
  (Iff.rfl)

/-- Two-sided rational distance bound `|q₁ - q₂| ≤ 1 / p`, expressed without subtraction over
`L2.RatRep` witnesses (intended for `0 < p`). -/
def RatDistLeInv (q₁ q₂ p : N) : Prop :=
  RatDiffLeDiv q₁ q₂ one p ∧ RatDiffLeDiv q₂ q₁ one p

theorem ratDistLeInv_def (q₁ q₂ p : N) :
    RatDistLeInv q₁ q₂ p ↔ RatDiffLeDiv q₁ q₂ one p ∧ RatDiffLeDiv q₂ q₁ one p :=
  (Iff.rfl)

/-- For canonical coded rationals and `0 < p`, `RatDiffLeTwoInv q₁ q₂ p` says
`q₁ - q₂ ≤ 2 / p` in `CodedRat N`. -/
theorem ratDiffLeTwoInv_iff_codedRat (hB : M ⊨ basicAxioms) (hI : M ⊨ sigma0kInd 0)
    (q₁ q₂ : CodedRat N) {p : N} (hp : lt zero p) :
    letI := CodedRat.field hB hI
    letI := CodedRat.linearOrder hB hI
    RatDiffLeTwoInv q₁.val q₂.val p ↔ q₁ - q₂ ≤ 2 / CodedRat.ofNat hB hI p := by
  let := CodedRat.field hB hI
  let := CodedRat.linearOrder hB hI
  rw [ratDiffLeTwoInv_def, CodedRat.ratDiffLeDiv_iff hB hI q₁ q₂ hp, CodedRat.ofNat_two hB hI]

/-- For canonical coded rationals and `0 < p`, `RatDistLeInv q₁ q₂ p` says
`|q₁ - q₂| ≤ p⁻¹` in `CodedRat N`. -/
theorem ratDistLeInv_iff_codedRat (hB : M ⊨ basicAxioms) (hI : M ⊨ sigma0kInd 0)
    (q₁ q₂ : CodedRat N) {p : N} (hp : lt zero p) :
    letI := CodedRat.field hB hI
    letI := CodedRat.linearOrder hB hI
    RatDistLeInv q₁.val q₂.val p ↔ |q₁ - q₂| ≤ (CodedRat.ofNat hB hI p)⁻¹ := by
  let := CodedRat.field hB hI
  let := CodedRat.linearOrder hB hI
  have := CodedRat.isStrictOrderedRing hB hI
  let := commSemiring hB hI
  let := linearOrder hB hI
  let : CompatibleArith N := compatibleArithOfStructure (N := N)
  rw [ratDistLeInv_def, CodedRat.ratDiffLeDiv_iff hB hI q₁ q₂ hp,
    CodedRat.ratDiffLeDiv_iff hB hI q₂ q₁ hp, one_eq (M := N), CodedRat.ofNat_one hB hI,
    one_div, ← abs_sub_le_iff]

/-- If a coded rational is bounded above by `c / pk` whenever `k₀ ≤ k` and `IsPowTwo k pk`, then
it is nonpositive, assuming internal powers of two exist (over `basicAxioms` and `Σ⁰₀`
induction). -/
theorem CodedRat.nonpos_of_forall_le_div_isPowTwo (hB : M ⊨ basicAxioms) (hI : M ⊨ sigma0kInd 0)
    (hpow : ∀ k : N, ∃ p : N, IsPowTwo k p) {r : CodedRat N} (c k₀ : N)
    (hr : letI := CodedRat.field hB hI; letI := CodedRat.linearOrder hB hI
      ∀ k pk : N, le k₀ k → IsPowTwo k pk →
        r ≤ CodedRat.ofNat hB hI c / CodedRat.ofNat hB hI pk) :
    letI := CodedRat.field hB hI; letI := CodedRat.linearOrder hB hI; r ≤ 0 := by
  let := CodedRat.field hB hI
  let := CodedRat.linearOrder hB hI
  have := CodedRat.isStrictOrderedRing hB hI
  by_contra h
  obtain ⟨d, hd, hdr⟩ := CodedRat.exists_inv_le_of_pos hB hI (lt_of_not_ge h)
  let k := L2.add k₀ (L2.mul c d)
  obtain ⟨pk, hpk⟩ := hpow k
  have hbound : (CodedRat.ofNat hB hI d)⁻¹ ≤ CodedRat.ofNat hB hI c / CodedRat.ofNat hB hI pk :=
    hdr.trans (hr k pk (le_add_right hB hI k₀ _) hpk)
  have hd_pos := (CodedRat.ofNat_pos hB hI).mpr hd
  have hpk_pos := (CodedRat.ofNat_pos hB hI).mpr (hpk.pos hB hI)
  rw [← one_div, div_le_div_iff₀ hd_pos hpk_pos, _root_.one_mul] at hbound
  have hcd_lt : L2.lt (L2.mul c d) pk :=
    lt_of_le_of_lt hB hI (le_add_left hB hI k₀ (L2.mul c d)) (hpk.lt hB hI)
  have hcd_lt' : CodedRat.ofNat hB hI c * CodedRat.ofNat hB hI d < CodedRat.ofNat hB hI pk := by
    let := commSemiring hB hI
    let := L2.linearOrder hB hI
    let : CompatibleArith N := compatibleArithOfStructure (N := N)
    rw [← CodedRat.ofNat_mul hB hI, ← L2.mul_eq]
    exact CodedRat.ofNat_strictMono hB hI ((L2.lt_iff _ _).mp hcd_lt)
  exact (not_lt_of_ge hbound) hcd_lt'

/-- The set `{pair k q | k : N}` encoding the constant sequence with value `q`. -/
def realRatSet (q : N) : Set N :=
  { u | ∃ k : N, u = pair k q }

@[simp] theorem mem_realRatSet_iff {q u : N} :
    u ∈ realRatSet q ↔ ∃ k : N, u = pair k q :=
  (Iff.rfl)

private theorem coe_graph_isCodedFun_const (hB : M ⊨ basicAxioms) (hI : M ⊨ sigma0kInd 0)
    (hCA : M ⊨ sigma0kCA 0) (q : N) :
    ((Model.isCodedFun_const hB hI hCA (codedUniv hCA) q).graph : Set N) = realRatSet q :=
  Set.ext fun u => by
    rw [SetLike.mem_coe, Model.IsCodedFun.mem_graph, mem_realRatSet_iff]
    simp only [mem_codedUniv, true_and]

/-- Every constant rational sequence set belongs to any model of `basicAxioms`, `Σ⁰₀` induction,
and `Σ⁰₀` comprehension. -/
theorem realRatSet_mem_sets (hB : M ⊨ basicAxioms) (hI : M ⊨ sigma0kInd 0) (hCA : M ⊨ sigma0kCA 0)
    (q : N) : realRatSet q ∈ M.sets :=
  coe_graph_isCodedFun_const hB hI hCA q ▸
    (Model.isCodedFun_const hB hI hCA (codedUniv hCA) q).graph.coe_mem_sets

end Reals

end TauCeti.SecondOrderArithmetic.L2

namespace TauCeti.SecondOrder

open TauCeti.SecondOrderArithmetic
open scoped TauCeti.SecondOrder

/-- Coded fast-Cauchy real number in `M`: a total coded sequence (`CodedSet.IsNatSeq`)
`k ↦ q_k` of canonical coded rationals with `|q_k - q_{k+i}| ≤ 2⁻ᵏ` [S, II.4.3–II.4.4]. -/
@[ext]
structure CodedReal {N : Type w} [L2.Structure N] (M : Model N) where
  /-- The coded set encoding `k ↦ q_k` via `L2.pair k q_k`. -/
  toCodedSet : CodedSet M
  /-- `toCodedSet` codes a total sequence `N → N`. -/
  isNatSeq : toCodedSet.IsNatSeq
  /-- Every value assigned by `toCodedSet` is a canonical coded rational. -/
  isCodedRat : ∀ k q : N, L2.pair k q ∈ toCodedSet → L2.IsCodedRat q
  /-- Fast Cauchy modulus: `|q_k - q_{k+i}| ≤ 2⁻ᵏ`. -/
  cauchy : ∀ k i q₁ q₂ pk : N,
    L2.pair k q₁ ∈ toCodedSet → L2.pair (L2.add k i) q₂ ∈ toCodedSet → L2.IsPowTwo k pk →
    L2.RatDistLeInv q₁ q₂ pk

namespace CodedReal

section Defs

variable {N : Type w} [L2.Structure N] {M : Model N}

/-- The `k`-th canonical coded rational approximation to `x`. -/
noncomputable def approx (x : CodedReal M) (k : N) : L2.CodedRat N :=
  let hk := ((CodedSet.isNatSeq_def x.toCodedSet).mp x.isNatSeq).2 k
  ⟨hk.choose, x.isCodedRat k hk.choose hk.choose_spec.1⟩

/-- The pair `(k, x.approx k)` belongs to the underlying coded set of `x`. -/
theorem pair_approx_mem (x : CodedReal M) (k : N) :
    L2.pair k (x.approx k).val ∈ x.toCodedSet :=
  (((CodedSet.isNatSeq_def x.toCodedSet).mp x.isNatSeq).2 k).choose_spec.1

/-- A pair `(k, q)` lies in `x.toCodedSet` iff `q` is the code of `x.approx k`. -/
theorem pair_mem_iff_eq_approx (x : CodedReal M) {k q : N} :
    L2.pair k q ∈ x.toCodedSet ↔ q = (x.approx k).val :=
  ⟨fun hmem => x.isNatSeq.eq_of_mem hmem (x.pair_approx_mem k),
    fun h => h ▸ x.pair_approx_mem k⟩

/-- Two coded reals with identical rational approximations at every index are equal. -/
theorem ext_approx {x y : CodedReal M} (h : ∀ k : N, x.approx k = y.approx k) : x = y := by
  apply CodedReal.ext
  ext u
  constructor <;> intro hu
  · obtain ⟨k, q, rfl⟩ := ((CodedSet.isNatSeq_def x.toCodedSet).mp x.isNatSeq).1 u hu
    rw [y.pair_mem_iff_eq_approx, x.pair_mem_iff_eq_approx.mp hu, h k]
  · obtain ⟨k, q, rfl⟩ := ((CodedSet.isNatSeq_def y.toCodedSet).mp y.isNatSeq).1 u hu
    rw [x.pair_mem_iff_eq_approx, y.pair_mem_iff_eq_approx.mp hu, ← h k]

/-- The approximation sequence `k ↦ (x.approx k).val` is coded in `M` on any universal coded
domain `U` (with graph `x.toCodedSet`). -/
theorem isCodedFun_approx {U : CodedSet M} (hU : ∀ k : N, k ∈ U) (x : CodedReal M) :
    M.IsCodedFun U fun k => (x.approx k).val := by
  rw [Model.isCodedFun_def]
  have heq : (fun k => L2.pair k (x.approx k).val) '' (U : Set N) = (x.toCodedSet : Set N) := by
    ext u
    simp only [Set.mem_image, SetLike.mem_coe, hU, true_and]
    constructor
    · rintro ⟨k, rfl⟩
      exact x.pair_approx_mem k
    · intro hu
      obtain ⟨k, q, rfl⟩ := ((CodedSet.isNatSeq_def x.toCodedSet).mp x.isNatSeq).1 u hu
      exact ⟨k, (x.pair_mem_iff_eq_approx.mp hu).symm ▸ rfl⟩
  rw [heq]
  exact x.toCodedSet.coe_mem_sets

/-- Real equivalence `x =_ℝ y`: `∀ k, |x_k - y_k| ≤ 2 / 2^k` [S, II.4.4]. -/
protected def Eq (x y : CodedReal M) : Prop :=
  ∀ k q₁ q₂ pk : N,
    L2.pair k q₁ ∈ x.toCodedSet → L2.pair k q₂ ∈ y.toCodedSet → L2.IsPowTwo k pk →
    L2.RatDiffLeTwoInv q₁ q₂ pk ∧ L2.RatDiffLeTwoInv q₂ q₁ pk

theorem eq_def (x y : CodedReal M) :
    x.Eq y ↔ ∀ k q₁ q₂ pk : N,
      L2.pair k q₁ ∈ x.toCodedSet → L2.pair k q₂ ∈ y.toCodedSet → L2.IsPowTwo k pk →
      L2.RatDiffLeTwoInv q₁ q₂ pk ∧ L2.RatDiffLeTwoInv q₂ q₁ pk :=
  (Iff.rfl)

/-- Real order `x ≤_ℝ y`: `∀ k, x_k - y_k ≤ 2 / 2^k` [S, II.4.4]. -/
protected def Le (x y : CodedReal M) : Prop :=
  ∀ k q₁ q₂ pk : N,
    L2.pair k q₁ ∈ x.toCodedSet → L2.pair k q₂ ∈ y.toCodedSet → L2.IsPowTwo k pk →
    L2.RatDiffLeTwoInv q₁ q₂ pk

/-- Strict real order `x <_ℝ y`: `¬ (y ≤_ℝ x)` [S, II.4.4]. -/
protected def Lt (x y : CodedReal M) : Prop :=
  ¬ y.Le x

/-- Order relation `≤` on coded reals, given by `CodedReal.Le` [S, II.4.4]. -/
instance instLE : LE (CodedReal M) := ⟨CodedReal.Le⟩

/-- Strict order relation `<` on coded reals, given by `CodedReal.Lt` [S, II.4.4]. -/
instance instLT : LT (CodedReal M) := ⟨CodedReal.Lt⟩

theorem le_def (x y : CodedReal M) :
    x ≤ y ↔ ∀ k q₁ q₂ pk : N,
      L2.pair k q₁ ∈ x.toCodedSet → L2.pair k q₂ ∈ y.toCodedSet → L2.IsPowTwo k pk →
      L2.RatDiffLeTwoInv q₁ q₂ pk :=
  (Iff.rfl)

theorem lt_def (x y : CodedReal M) :
    x < y ↔ ¬ y ≤ x :=
  (Iff.rfl)

/-- Distance bound `|x - y|_ℝ ≤ 1 / p` on Cauchy approximants: for every `m`,
`|x_m - y_m| ≤ 1 / p + 2 / 2^m`. Intended for `0 < p` (at `p = 0`, `scale = 0` makes both
inequalities hold vacuously). -/
def DistLeInv (x y : CodedReal M) (p : N) : Prop :=
  ∀ m q₁ q₂ pm : N,
    L2.pair m q₁ ∈ x.toCodedSet → L2.pair m q₂ ∈ y.toCodedSet → L2.IsPowTwo m pm →
    L2.RatDiffLeDiv q₁ q₂ (L2.add pm (L2.add p p)) (L2.mul p pm) ∧
    L2.RatDiffLeDiv q₂ q₁ (L2.add pm (L2.add p p)) (L2.mul p pm)

theorem distLeInv_def (x y : CodedReal M) (p : N) :
    x.DistLeInv y p ↔
      ∀ m q₁ q₂ pm : N,
        L2.pair m q₁ ∈ x.toCodedSet → L2.pair m q₂ ∈ y.toCodedSet → L2.IsPowTwo m pm →
        L2.RatDiffLeDiv q₁ q₂ (L2.add pm (L2.add p p)) (L2.mul p pm) ∧
        L2.RatDiffLeDiv q₂ q₁ (L2.add pm (L2.add p p)) (L2.mul p pm) :=
  (Iff.rfl)

/-- Real equivalence is the conjunction of both order inequalities. -/
theorem eq_iff_le_and_le (x y : CodedReal M) : x.Eq y ↔ x ≤ y ∧ y ≤ x :=
  ⟨fun h => ⟨fun k q₁ q₂ pk h₁ h₂ hpk => (h k q₁ q₂ pk h₁ h₂ hpk).1,
      fun k q₁ q₂ pk h₁ h₂ hpk => (h k q₂ q₁ pk h₂ h₁ hpk).2⟩,
    fun ⟨hxy, hyx⟩ k q₁ q₂ pk h₁ h₂ hpk =>
      ⟨hxy k q₁ q₂ pk h₁ h₂ hpk, hyx k q₂ q₁ pk h₂ h₁ hpk⟩⟩

/-- Real equivalence is symmetric. -/
theorem eq_symm {x y : CodedReal M} (h : x.Eq y) : y.Eq x :=
  fun k q₁ q₂ pk h₁ h₂ hpk => (h k q₂ q₁ pk h₂ h₁ hpk).symm

/-- `DistLeInv` is symmetric in its two real arguments. -/
theorem distLeInv_symm {x y : CodedReal M} {p : N} (h : x.DistLeInv y p) : y.DistLeInv x p :=
  fun m q₁ q₂ pm h₁ h₂ hpm => (h m q₂ q₁ pm h₂ h₁ hpm).symm

end Defs

section OrderAndEquiv

variable {N : Type w} [L2.Structure N] {M : Model N}

/-- The fast Cauchy modulus stated in `L2.CodedRat N`. -/
theorem approx_cauchy (hB : M ⊨ basicAxioms) (hI : M ⊨ sigma0kInd 0)
    (x : CodedReal M) {k i pk : N} (hpk : L2.IsPowTwo k pk) :
    letI := L2.CodedRat.field hB hI
    letI := L2.CodedRat.linearOrder hB hI
    |x.approx k - x.approx (L2.add k i)| ≤ (L2.CodedRat.ofNat hB hI pk)⁻¹ :=
  (L2.ratDistLeInv_iff_codedRat hB hI _ _ (hpk.pos hB hI)).mp
    (x.cauchy k i _ _ pk (x.pair_approx_mem k) (x.pair_approx_mem (L2.add k i)) hpk)

/-- Two-sequence Cauchy bound: advancing both approximants from `k` to `k + i` changes
`x_k - y_k` by at most `2 / 2^k`. -/
private theorem approx_sub_le_add (hB : M ⊨ basicAxioms) (hI : M ⊨ sigma0kInd 0)
    (x y : CodedReal M) {k i pk : N} (hpk : L2.IsPowTwo k pk) :
    letI := L2.CodedRat.field hB hI
    letI := L2.CodedRat.linearOrder hB hI
    x.approx k - y.approx k ≤
      x.approx (L2.add k i) - y.approx (L2.add k i) + 2 / L2.CodedRat.ofNat hB hI pk := by
  let := L2.CodedRat.field hB hI
  let := L2.CodedRat.linearOrder hB hI
  have := L2.CodedRat.isStrictOrderedRing hB hI
  have hx := (abs_le.mp (approx_cauchy hB hI x (i := i) hpk)).2
  have hy := (abs_le.mp (approx_cauchy hB hI y (i := i) hpk)).1
  have htwo : (L2.CodedRat.ofNat hB hI pk)⁻¹ + (L2.CodedRat.ofNat hB hI pk)⁻¹ =
      2 / L2.CodedRat.ofNat hB hI pk := by rw [← two_mul, div_eq_mul_inv]
  linarith

/-- Characterization of `x ≤ y` in terms of `approx` in `L2.CodedRat N`. -/
theorem le_iff_approx (hB : M ⊨ basicAxioms) (hI : M ⊨ sigma0kInd 0) (x y : CodedReal M) :
    letI := L2.CodedRat.field hB hI
    letI := L2.CodedRat.linearOrder hB hI
    x ≤ y ↔ ∀ k pk : N, L2.IsPowTwo k pk →
      x.approx k - y.approx k ≤ 2 / L2.CodedRat.ofNat hB hI pk := by
  let := L2.CodedRat.field hB hI
  let := L2.CodedRat.linearOrder hB hI
  constructor
  · intro h k pk hpk
    exact (L2.ratDiffLeTwoInv_iff_codedRat hB hI _ _ (hpk.pos hB hI)).mp
      (h k _ _ pk (x.pair_approx_mem k) (y.pair_approx_mem k) hpk)
  · intro h k q₁ q₂ pk h₁ h₂ hpk
    rw [x.pair_mem_iff_eq_approx.mp h₁, y.pair_mem_iff_eq_approx.mp h₂]
    exact (L2.ratDiffLeTwoInv_iff_codedRat hB hI _ _ (hpk.pos hB hI)).mpr (h k pk hpk)

/-- Characterization of `x < y` in terms of `approx` in `L2.CodedRat N` (over `basicAxioms`
and `Σ⁰₀` induction). -/
theorem lt_iff_approx (hB : M ⊨ basicAxioms) (hI : M ⊨ sigma0kInd 0) (x y : CodedReal M) :
    letI := L2.CodedRat.field hB hI
    letI := L2.CodedRat.linearOrder hB hI
    x < y ↔ ∃ k pk : N, L2.IsPowTwo k pk ∧
      2 / L2.CodedRat.ofNat hB hI pk < y.approx k - x.approx k := by
  let := L2.CodedRat.field hB hI
  let := L2.CodedRat.linearOrder hB hI
  rw [lt_def, le_iff_approx hB hI]
  push Not
  rfl

/-- Characterization of `x.Eq y` in terms of `approx` in `L2.CodedRat N`. -/
theorem eq_iff_approx (hB : M ⊨ basicAxioms) (hI : M ⊨ sigma0kInd 0) (x y : CodedReal M) :
    letI := L2.CodedRat.field hB hI
    letI := L2.CodedRat.linearOrder hB hI
    x.Eq y ↔ ∀ k pk : N, L2.IsPowTwo k pk →
      |x.approx k - y.approx k| ≤ 2 / L2.CodedRat.ofNat hB hI pk := by
  let := L2.CodedRat.field hB hI
  let := L2.CodedRat.linearOrder hB hI
  have := L2.CodedRat.isStrictOrderedRing hB hI
  rw [eq_iff_le_and_le, le_iff_approx hB hI, le_iff_approx hB hI, ← forall_and]
  refine forall_congr' fun k => by
    rw [← forall_and]
    exact forall_congr' fun pk => by
      rw [← imp_and]
      exact imp_congr_right fun _ => abs_sub_le_iff.symm

/-- Characterization of `x.DistLeInv y p` for `0 < p` in terms of `approx` in `L2.CodedRat N`. -/
theorem distLeInv_iff_approx (hB : M ⊨ basicAxioms) (hI : M ⊨ sigma0kInd 0) (x y : CodedReal M)
    {p : N} (hp : L2.lt L2.zero p) :
    letI := L2.CodedRat.field hB hI
    letI := L2.CodedRat.linearOrder hB hI
    x.DistLeInv y p ↔ ∀ m pm : N, L2.IsPowTwo m pm →
      |x.approx m - y.approx m| ≤
        (L2.CodedRat.ofNat hB hI p)⁻¹ + 2 / L2.CodedRat.ofNat hB hI pm := by
  let := L2.CodedRat.field hB hI
  let := L2.CodedRat.linearOrder hB hI
  have := L2.CodedRat.isStrictOrderedRing hB hI
  let := L2.commSemiring hB hI
  let := L2.linearOrder hB hI
  let : L2.CompatibleArith N := L2.compatibleArithOfStructure (N := N)
  have hpoint : ∀ m pm : N, L2.IsPowTwo m pm →
      (L2.CodedRat.ofNat hB hI (L2.add pm (L2.add p p)) /
        L2.CodedRat.ofNat hB hI (L2.mul p pm) =
        (L2.CodedRat.ofNat hB hI p)⁻¹ + 2 / L2.CodedRat.ofNat hB hI pm) := fun m pm hpm => by
    have hp_ne := ((L2.CodedRat.ofNat_pos hB hI).mpr hp).ne'
    have hpm_ne := ((L2.CodedRat.ofNat_pos hB hI).mpr (hpm.pos hB hI)).ne'
    simp only [L2.add_eq, L2.mul_eq, L2.CodedRat.ofNat_add hB hI, L2.CodedRat.ofNat_mul hB hI]
    field_simp; ring
  have hscale : ∀ m pm : N, L2.IsPowTwo m pm → L2.lt L2.zero (L2.mul p pm) := fun m pm hpm => by
    simpa only [L2.mul_zero hB] using
      L2.mul_lt_mul_of_pos_left hB hI (hpm.pos hB hI) hp
  constructor
  · intro h m pm hpm
    obtain ⟨h1, h2⟩ := h m _ _ pm (x.pair_approx_mem m) (y.pair_approx_mem m) hpm
    rw [L2.CodedRat.ratDiffLeDiv_iff hB hI _ _ (hscale m pm hpm), hpoint m pm hpm] at h1 h2
    exact abs_sub_le_iff.mpr ⟨h1, h2⟩
  · intro h m q₁ q₂ pm h₁ h₂ hpm
    rw [x.pair_mem_iff_eq_approx.mp h₁, y.pair_mem_iff_eq_approx.mp h₂,
      L2.CodedRat.ratDiffLeDiv_iff hB hI _ _ (hscale m pm hpm),
      L2.CodedRat.ratDiffLeDiv_iff hB hI _ _ (hscale m pm hpm), hpoint m pm hpm]
    exact abs_sub_le_iff.mp (h m pm hpm)

/-- `DistLeInv` holds vacuously at `p = 0` (over `basicAxioms` and `Σ⁰₀` induction). -/
theorem distLeInv_zero (hB : M ⊨ basicAxioms) (hI : M ⊨ sigma0kInd 0) (x y : CodedReal M) :
    x.DistLeInv y L2.zero := by
  intro m q₁ q₂ pm h₁ h₂ _
  rw [x.pair_mem_iff_eq_approx.mp h₁, y.pair_mem_iff_eq_approx.mp h₂, L2.zero_mul hB hI]
  exact ⟨L2.CodedRat.ratDiffLeDiv_zero hB hI _ _ _, L2.CodedRat.ratDiffLeDiv_zero hB hI _ _ _⟩

/-- Equivalent coded reals satisfy `DistLeInv` at every modulus `p` (including `p = 0`). -/
theorem distLeInv_of_eq (hB : M ⊨ basicAxioms) (hI : M ⊨ sigma0kInd 0)
    {x y : CodedReal M} (h : x.Eq y) (p : N) : x.DistLeInv y p := by
  by_cases hp : p = L2.zero
  · subst hp
    exact distLeInv_zero hB hI x y
  · let := L2.CodedRat.field hB hI
    let := L2.CodedRat.linearOrder hB hI
    have := L2.CodedRat.isStrictOrderedRing hB hI
    have hp_pos := L2.zero_lt_of_ne_zero hB hI hp
    rw [distLeInv_iff_approx hB hI x y hp_pos]
    intro m pm hpm
    exact ((eq_iff_approx hB hI x y).mp h m pm hpm).trans
      (le_add_of_nonneg_left (inv_nonneg.mpr ((L2.CodedRat.ofNat_pos hB hI).mpr hp_pos).le))

/-- Two coded reals are equivalent iff `x.DistLeInv y p` holds for every positive `p`. -/
theorem eq_iff_forall_distLeInv (hB : M ⊨ basicAxioms) (hI : M ⊨ sigma0kInd 0)
    (x y : CodedReal M) :
    x.Eq y ↔ ∀ p : N, L2.lt L2.zero p → x.DistLeInv y p := by
  let := L2.CodedRat.field hB hI
  let := L2.CodedRat.linearOrder hB hI
  have := L2.CodedRat.isStrictOrderedRing hB hI
  refine ⟨fun h p _ => distLeInv_of_eq hB hI h p, fun h => (eq_iff_approx hB hI x y).mpr ?_⟩
  intro m pm hpm
  refine le_of_forall_sub_le fun ε hε => ?_
  obtain ⟨d, hd, hdε⟩ := L2.CodedRat.exists_inv_le_of_pos hB hI hε
  have hbd := (distLeInv_iff_approx hB hI x y hd).mp (h d hd) m pm hpm
  linarith

/-- Reflexivity of `≤` on coded reals. -/
theorem le_refl (hB : M ⊨ basicAxioms) (hI : M ⊨ sigma0kInd 0) (x : CodedReal M) : x ≤ x := by
  let := L2.CodedRat.field hB hI
  let := L2.CodedRat.linearOrder hB hI
  have := L2.CodedRat.isStrictOrderedRing hB hI
  refine (le_iff_approx hB hI x x).mpr fun k pk hpk => ?_
  have hpk_pos := (L2.CodedRat.ofNat_pos hB hI).mpr (hpk.pos hB hI)
  rw [sub_self]
  exact div_nonneg zero_le_two hpk_pos.le

/-- Totality of `≤` on coded reals. -/
theorem le_total (hB : M ⊨ basicAxioms) (hI : M ⊨ sigma0kInd 0) (x y : CodedReal M) :
    x ≤ y ∨ y ≤ x := by
  let := L2.CodedRat.field hB hI
  let := L2.CodedRat.linearOrder hB hI
  have := L2.CodedRat.isStrictOrderedRing hB hI
  by_contra h
  push Not at h
  obtain ⟨h₁, h₂⟩ := h
  obtain ⟨k₁, p₁, hp₁, h₁⟩ := (lt_iff_approx hB hI y x).mp h₁
  obtain ⟨k₂, p₂, hp₂, h₂⟩ := (lt_iff_approx hB hI x y).mp h₂
  have hm₁ := approx_sub_le_add hB hI x y (i := k₂) hp₁
  have hm₂ := approx_sub_le_add hB hI y x (i := k₁) hp₂
  rw [L2.add_comm hB hI k₂ k₁] at hm₂
  linarith

/-- Strict order on coded reals equals `x ≤ y ∧ ¬ y ≤ x`. -/
theorem lt_iff_le_not_ge (hB : M ⊨ basicAxioms) (hI : M ⊨ sigma0kInd 0) {x y : CodedReal M} :
    x < y ↔ x ≤ y ∧ ¬ y ≤ x :=
  ⟨fun h => ⟨(le_total hB hI x y).resolve_right h, h⟩, fun h => h.2⟩

/-- Transitivity of `≤` on coded reals, assuming internal powers of two exist. -/
theorem le_trans (hB : M ⊨ basicAxioms) (hI : M ⊨ sigma0kInd 0)
    (hpow : ∀ k : N, ∃ p : N, L2.IsPowTwo k p) {x y z : CodedReal M}
    (hxy : x ≤ y) (hyz : y ≤ z) : x ≤ z := by
  let := L2.CodedRat.field hB hI
  let := L2.CodedRat.linearOrder hB hI
  have := L2.CodedRat.isStrictOrderedRing hB hI
  refine (le_iff_approx hB hI x z).mpr fun k pk hpk => ?_
  have hr : x.approx k - z.approx k - 2 / L2.CodedRat.ofNat hB hI pk ≤ 0 := by
    refine L2.CodedRat.nonpos_of_forall_le_div_isPowTwo hB hI hpow
      (L2.add (L2.add L2.one L2.one) (L2.add L2.one L2.one)) k fun m pm hkm hpm => ?_
    obtain ⟨i, rfl⟩ := (L2.le_iff_exists_add hB hI).mp hkm
    have hxz := approx_sub_le_add hB hI x z (i := i) hpk
    have h1 := (le_iff_approx hB hI x y).mp hxy (L2.add k i) pm hpm
    have h2 := (le_iff_approx hB hI y z).mp hyz (L2.add k i) pm hpm
    have h4 : L2.CodedRat.ofNat hB hI (L2.add (L2.add L2.one L2.one) (L2.add L2.one L2.one)) =
        4 := by
      let := L2.commSemiring hB hI
      let := L2.linearOrder hB hI
      let : L2.CompatibleArith N := L2.compatibleArithOfStructure (N := N)
      rw [L2.add_eq, L2.CodedRat.ofNat_add hB hI, L2.CodedRat.ofNat_two hB hI]
      ring
    rw [h4]
    have hfour : 2 / L2.CodedRat.ofNat hB hI pm + 2 / L2.CodedRat.ofNat hB hI pm =
        4 / L2.CodedRat.ofNat hB hI pm := by ring
    linarith
  exact sub_nonpos.mp hr

/-- Preorder structure on `CodedReal M` reusing `instLE` and `instLT`, assuming internal powers of
two exist (over `basicAxioms` and `Σ⁰₀` induction). -/
@[expose, instance_reducible]
def preorder (hB : M ⊨ basicAxioms) (hI : M ⊨ sigma0kInd 0)
    (hpow : ∀ k : N, ∃ p : N, L2.IsPowTwo k p) : Preorder (CodedReal M) where
  toLE := instLE
  toLT := instLT
  le_refl := le_refl hB hI
  le_trans _ _ _ := le_trans hB hI hpow
  lt_iff_le_not_ge _ _ := lt_iff_le_not_ge hB hI

/-- Reflexivity of real equivalence. -/
theorem eq_refl (hB : M ⊨ basicAxioms) (hI : M ⊨ sigma0kInd 0) (x : CodedReal M) : x.Eq x :=
  (eq_iff_le_and_le x x).mpr ⟨le_refl hB hI x, le_refl hB hI x⟩

/-- Transitivity of real equivalence, assuming internal powers of two exist. -/
theorem eq_trans (hB : M ⊨ basicAxioms) (hI : M ⊨ sigma0kInd 0)
    (hpow : ∀ k : N, ∃ p : N, L2.IsPowTwo k p) {x y z : CodedReal M}
    (hxy : x.Eq y) (hyz : y.Eq z) : x.Eq z := by
  let := preorder hB hI hpow
  exact (eq_iff_le_and_le x z).mpr
    (AntisymmRel.trans (r := (· ≤ ·)) ((eq_iff_le_and_le x y).mp hxy)
      ((eq_iff_le_and_le y z).mp hyz))

/-- Real equivalence `CodedReal.Eq` is an equivalence relation, assuming internal powers of two
exist [S, II.4.4]. -/
theorem equivalence_eq (hB : M ⊨ basicAxioms) (hI : M ⊨ sigma0kInd 0)
    (hpow : ∀ k : N, ∃ p : N, L2.IsPowTwo k p) : Equivalence (CodedReal.Eq (M := M)) := by
  let := preorder hB hI hpow
  have hEq : (CodedReal.Eq (M := M)) = AntisymmRel (· ≤ ·) :=
    funext₂ fun x y => propext (eq_iff_le_and_le x y)
  rw [hEq]
  exact (AntisymmRel.setoid (CodedReal M) (· ≤ ·)).iseqv

/-- `≤` on coded reals respects `CodedReal.Eq` in both arguments, assuming internal powers of two
exist. -/
theorem le_congr (hB : M ⊨ basicAxioms) (hI : M ⊨ sigma0kInd 0)
    (hpow : ∀ k : N, ∃ p : N, L2.IsPowTwo k p) {x x' y y' : CodedReal M}
    (hx : x.Eq x') (hy : y.Eq y') : x ≤ y ↔ x' ≤ y' := by
  let := preorder hB hI hpow
  exact AntisymmRel.le_congr ((eq_iff_le_and_le x x').mp hx) ((eq_iff_le_and_le y y').mp hy)

/-- `<` on coded reals respects `CodedReal.Eq` in both arguments, assuming internal powers of two
exist. -/
theorem lt_congr (hB : M ⊨ basicAxioms) (hI : M ⊨ sigma0kInd 0)
    (hpow : ∀ k : N, ∃ p : N, L2.IsPowTwo k p) {x x' y y' : CodedReal M}
    (hx : x.Eq x') (hy : y.Eq y') : x < y ↔ x' < y' := by
  let := preorder hB hI hpow
  exact AntisymmRel.lt_congr ((eq_iff_le_and_le x x').mp hx) ((eq_iff_le_and_le y y').mp hy)

/-- `DistLeInv` respects `CodedReal.Eq` in both arguments, assuming internal powers of two exist
(over `basicAxioms` and `Σ⁰₀` induction). -/
theorem distLeInv_congr (hB : M ⊨ basicAxioms) (hI : M ⊨ sigma0kInd 0)
    (hpow : ∀ k : N, ∃ p : N, L2.IsPowTwo k p) {x x' y y' : CodedReal M} {p : N}
    (hx : x.Eq x') (hy : y.Eq y') : x.DistLeInv y p ↔ x'.DistLeInv y' p := by
  have hmp : ∀ {a a' b b' : CodedReal M},
      a.Eq a' → b.Eq b' → a.DistLeInv b p → a'.DistLeInv b' p := fun {a a' b b'} ha hb hab => by
    by_cases hp : p = L2.zero
    · exact hp ▸ distLeInv_zero hB hI a' b'
    · let := L2.CodedRat.field hB hI
      let := L2.CodedRat.linearOrder hB hI
      have := L2.CodedRat.isStrictOrderedRing hB hI
      have hp_pos := L2.zero_lt_of_ne_zero hB hI hp
      rw [distLeInv_iff_approx hB hI a' b' hp_pos]
      intro m pm hpm
      let two : N := L2.add L2.one L2.one
      refine sub_nonpos.mp (L2.CodedRat.nonpos_of_forall_le_div_isPowTwo hB hI hpow
        (L2.add (L2.add two two) two) m fun k pk hmk hpk => ?_)
      obtain ⟨i, rfl⟩ := (L2.le_iff_exists_add hB hI).mp hmk
      have hsub₁ := approx_sub_le_add hB hI a' b' (i := i) hpm
      have hsub₂ := approx_sub_le_add hB hI b' a' (i := i) hpm
      have ha' := abs_le.mp ((eq_iff_approx hB hI a a').mp ha (L2.add m i) pk hpk)
      have hb' := abs_le.mp ((eq_iff_approx hB hI b b').mp hb (L2.add m i) pk hpk)
      have hbd := abs_le.mp
        ((distLeInv_iff_approx hB hI a b hp_pos).mp hab (L2.add m i) pk hpk)
      have h6 : L2.CodedRat.ofNat hB hI (L2.add (L2.add two two) two) = 6 := by
        let := L2.commSemiring hB hI
        let := L2.linearOrder hB hI
        let : L2.CompatibleArith N := L2.compatibleArithOfStructure (N := N)
        simp only [two, L2.add_eq, L2.CodedRat.ofNat_add hB hI,
          L2.one_eq (M := N), L2.CodedRat.ofNat_one hB hI]
        ring
      have hsum : 2 / L2.CodedRat.ofNat hB hI pk + 2 / L2.CodedRat.ofNat hB hI pk +
          2 / L2.CodedRat.ofNat hB hI pk = 6 / L2.CodedRat.ofNat hB hI pk := by ring
      rw [h6]
      have habs : |a'.approx m - b'.approx m| ≤ (L2.CodedRat.ofNat hB hI p)⁻¹ +
          2 / L2.CodedRat.ofNat hB hI pm + 6 / L2.CodedRat.ofNat hB hI pk :=
        abs_le.mpr ⟨by linarith, by linarith⟩
      linarith
  exact ⟨hmp hx hy, hmp (eq_symm hx) (eq_symm hy)⟩

end OrderAndEquiv

section OfRat

variable {N : Type w} [L2.Structure N] {M : Model N}

/-- Construct a coded real from a total coded rational-valued function
`f : N → L2.CodedRat N` on a universal coded domain `U` satisfying the fast Cauchy modulus
`|f k - f (k + i)| ≤ 2⁻ᵏ` (over `basicAxioms` and `Σ⁰₀` induction) [S, II.4.3]. -/
def ofCodedFun (hB : M ⊨ basicAxioms) (hI : M ⊨ sigma0kInd 0)
    {U : CodedSet M} (hU : ∀ k : N, k ∈ U)
    (f : N → L2.CodedRat N) (hf : M.IsCodedFun U fun k => (f k).val)
    (hcauchy : letI := L2.CodedRat.field hB hI; letI := L2.CodedRat.linearOrder hB hI
      ∀ k i pk : N, L2.IsPowTwo k pk →
        |f k - f (L2.add k i)| ≤ (L2.CodedRat.ofNat hB hI pk)⁻¹) : CodedReal M where
  toCodedSet := hf.graph
  isNatSeq := (CodedSet.isNatSeq_def _).mpr
    ⟨fun p hp => by
      obtain ⟨k, -, rfl⟩ := hf.mem_graph.mp hp
      exact ⟨k, (f k).val, rfl⟩,
     fun k =>
      ⟨(f k).val, (hf.pair_mem_graph_iff hB hI (hU k)).mpr rfl,
        fun _ h => (hf.pair_mem_graph_iff hB hI (hU k)).mp h⟩⟩
  isCodedRat := fun k q h => by
    obtain rfl := (hf.pair_mem_graph_iff hB hI (hU k)).mp h
    exact (f k).isCodedRat
  cauchy := fun k i q₁ q₂ pk h₁ h₂ hpk => by
    obtain rfl := (hf.pair_mem_graph_iff hB hI (hU k)).mp h₁
    obtain rfl := (hf.pair_mem_graph_iff hB hI (hU _)).mp h₂
    exact (L2.ratDistLeInv_iff_codedRat hB hI _ _ (hpk.pos hB hI)).mpr (hcauchy k i pk hpk)

@[simp] theorem ofCodedFun_toCodedSet (hB : M ⊨ basicAxioms) (hI : M ⊨ sigma0kInd 0)
    {U : CodedSet M} (hU : ∀ k : N, k ∈ U)
    (f : N → L2.CodedRat N) (hf : M.IsCodedFun U fun k => (f k).val)
    (hcauchy : letI := L2.CodedRat.field hB hI; letI := L2.CodedRat.linearOrder hB hI
      ∀ k i pk : N, L2.IsPowTwo k pk →
        |f k - f (L2.add k i)| ≤ (L2.CodedRat.ofNat hB hI pk)⁻¹) :
    (ofCodedFun hB hI hU f hf hcauchy).toCodedSet = hf.graph :=
  (rfl)

@[simp] theorem ofCodedFun_approx (hB : M ⊨ basicAxioms) (hI : M ⊨ sigma0kInd 0)
    {U : CodedSet M} (hU : ∀ k : N, k ∈ U)
    (f : N → L2.CodedRat N) (hf : M.IsCodedFun U fun k => (f k).val)
    (hcauchy : letI := L2.CodedRat.field hB hI; letI := L2.CodedRat.linearOrder hB hI
      ∀ k i pk : N, L2.IsPowTwo k pk →
        |f k - f (L2.add k i)| ≤ (L2.CodedRat.ofNat hB hI pk)⁻¹) (k : N) :
    (ofCodedFun hB hI hU f hf hcauchy).approx k = f k :=
  L2.CodedRat.ext <|
    (hf.pair_mem_graph_iff hB hI (hU k)).mp
      ((ofCodedFun hB hI hU f hf hcauchy).pair_approx_mem k)

/-- Embed a canonical coded rational `q` as a constant coded real (over `basicAxioms`, `Σ⁰₀`
induction, and `Σ⁰₀` comprehension) [S, II.4.4]. -/
def ofRat (hB : M ⊨ basicAxioms) (hI : M ⊨ sigma0kInd 0) (hCA : M ⊨ sigma0kCA 0)
    (q : L2.CodedRat N) : CodedReal M :=
  ofCodedFun hB hI (mem_codedUniv hCA) (fun _ => q)
    (Model.isCodedFun_const hB hI hCA (codedUniv hCA) q.val)
    fun _ _ _ hpk => by
      let := L2.CodedRat.field hB hI
      let := L2.CodedRat.linearOrder hB hI
      have := L2.CodedRat.isStrictOrderedRing hB hI
      rw [sub_self, abs_zero]
      exact inv_nonneg.mpr ((L2.CodedRat.ofNat_pos hB hI).mpr (hpk.pos hB hI)).le

@[simp] theorem ofRat_toCodedSet (hB : M ⊨ basicAxioms) (hI : M ⊨ sigma0kInd 0)
    (hCA : M ⊨ sigma0kCA 0) (q : L2.CodedRat N) :
    ((ofRat hB hI hCA q).toCodedSet : Set N) = L2.realRatSet q.val :=
  L2.coe_graph_isCodedFun_const hB hI hCA q.val

@[simp] theorem ofRat_approx (hB : M ⊨ basicAxioms) (hI : M ⊨ sigma0kInd 0)
    (hCA : M ⊨ sigma0kCA 0) (q : L2.CodedRat N) (k : N) :
    (ofRat hB hI hCA q).approx k = q :=
  ofCodedFun_approx hB hI _ _ _ _ k

/-- `ofRat` preserves and reflects `≤`, assuming internal powers of two exist. -/
@[simp] theorem ofRat_le_iff (hB : M ⊨ basicAxioms) (hI : M ⊨ sigma0kInd 0) (hCA : M ⊨ sigma0kCA 0)
    (hpow : ∀ k : N, ∃ p : N, L2.IsPowTwo k p) {q₁ q₂ : L2.CodedRat N} :
    letI := L2.CodedRat.linearOrder hB hI
    ofRat hB hI hCA q₁ ≤ ofRat hB hI hCA q₂ ↔ q₁ ≤ q₂ := by
  let := L2.CodedRat.field hB hI
  let := L2.CodedRat.linearOrder hB hI
  have := L2.CodedRat.isStrictOrderedRing hB hI
  rw [le_iff_approx hB hI]
  simp only [ofRat_approx hB hI hCA]
  constructor
  · intro h
    refine sub_nonpos.mp (L2.CodedRat.nonpos_of_forall_le_div_isPowTwo hB hI hpow
      (L2.add L2.one L2.one) L2.zero fun k pk _ hpk => ?_)
    rw [L2.CodedRat.ofNat_two hB hI]
    exact h k pk hpk
  · intro h k pk hpk
    have hpk_pos := (L2.CodedRat.ofNat_pos hB hI).mpr (hpk.pos hB hI)
    exact (sub_nonpos.mpr h).trans (div_nonneg zero_le_two hpk_pos.le)

/-- `ofRat` reflects real equivalence to equality of canonical coded rationals, assuming internal
powers of two exist. -/
@[simp] theorem ofRat_eq_iff (hB : M ⊨ basicAxioms) (hI : M ⊨ sigma0kInd 0) (hCA : M ⊨ sigma0kCA 0)
    (hpow : ∀ k : N, ∃ p : N, L2.IsPowTwo k p) {q₁ q₂ : L2.CodedRat N} :
    (ofRat hB hI hCA q₁).Eq (ofRat hB hI hCA q₂) ↔ q₁ = q₂ := by
  let := L2.CodedRat.linearOrder hB hI
  rw [eq_iff_le_and_le, ofRat_le_iff hB hI hCA hpow, ofRat_le_iff hB hI hCA hpow,
    le_antisymm_iff]

/-- `ofRat` preserves and reflects `<`, assuming internal powers of two exist. -/
@[simp] theorem ofRat_lt_iff (hB : M ⊨ basicAxioms) (hI : M ⊨ sigma0kInd 0) (hCA : M ⊨ sigma0kCA 0)
    (hpow : ∀ k : N, ∃ p : N, L2.IsPowTwo k p) {q₁ q₂ : L2.CodedRat N} :
    letI := L2.CodedRat.linearOrder hB hI
    ofRat hB hI hCA q₁ < ofRat hB hI hCA q₂ ↔ q₁ < q₂ := by
  let := L2.CodedRat.linearOrder hB hI
  rw [lt_def, ofRat_le_iff hB hI hCA hpow, not_le]

/-- For `0 < p`, `DistLeInv` between embedded rationals agrees with `|q₁ - q₂| ≤ (ofNat p)⁻¹`,
assuming internal powers of two exist. -/
@[simp] theorem ofRat_distLeInv_iff (hB : M ⊨ basicAxioms) (hI : M ⊨ sigma0kInd 0)
    (hCA : M ⊨ sigma0kCA 0) (hpow : ∀ k : N, ∃ p : N, L2.IsPowTwo k p)
    {q₁ q₂ : L2.CodedRat N} {p : N} (hp : L2.lt L2.zero p) :
    letI := L2.CodedRat.field hB hI
    letI := L2.CodedRat.linearOrder hB hI
    (ofRat hB hI hCA q₁).DistLeInv (ofRat hB hI hCA q₂) p ↔
      |q₁ - q₂| ≤ (L2.CodedRat.ofNat hB hI p)⁻¹ := by
  let := L2.CodedRat.field hB hI
  let := L2.CodedRat.linearOrder hB hI
  have := L2.CodedRat.isStrictOrderedRing hB hI
  rw [distLeInv_iff_approx hB hI _ _ hp]
  simp only [ofRat_approx hB hI hCA]
  constructor
  · intro h
    refine sub_nonpos.mp (L2.CodedRat.nonpos_of_forall_le_div_isPowTwo hB hI hpow
      (L2.add L2.one L2.one) L2.zero fun m pm _ hpm => ?_)
    rw [L2.CodedRat.ofNat_two hB hI]
    linarith [h m pm hpm]
  · intro h m pm hpm
    have hpm_pos := (L2.CodedRat.ofNat_pos hB hI).mpr (hpm.pos hB hI)
    exact h.trans (le_add_of_nonneg_right (div_nonneg zero_le_two hpm_pos.le))

end OfRat

end CodedReal

end TauCeti.SecondOrder
