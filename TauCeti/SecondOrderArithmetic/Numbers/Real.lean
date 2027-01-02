/-
Copyright (c) 2027 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.SecondOrderArithmetic.Numbers.PowTwo
public import TauCeti.SecondOrderArithmetic.Numbers.Rat.Field
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Coded real numbers, order, equivalence, and the rational embedding

This file defines coded fast-Cauchy real numbers inside an extensional `L₂`-model `M` [S, II.4.3–4].
A coded real `SecondOrder.CodedReal M` is a coded set `k ↦ q_k` assigning a canonical coded
rational `q_k` (`L2.IsCodedRat`) to every element `k` of the number sort, subject to the fast
Cauchy modulus `|q_k - q_{k+i}| ≤ 2⁻ᵏ` (`L2.RatDistLeInv`).

On `CodedReal M`, we define the equivalence relation `CodedReal.Eq` (`|x_k - y_k| ≤ 2 / 2^k`), the
order `CodedReal.Le` (`x_k - y_k ≤ 2 / 2^k`, installed as `LE`), its strict counterpart
`CodedReal.Lt` (`¬ y ≤ x`, installed as `LT`), and the reciprocal distance predicate
`CodedReal.DistLeInv x y p` (`|x_m - y_m| ≤ 1 / p + 2 / 2^m`). Characterizing these predicates
directly in the ordered field `L2.CodedRat N` via `CodedReal.approx` yields:

* `SecondOrder.CodedReal.preorder`: `CodedReal M` is a preorder under `≤` and `<`, and `le_total`
  makes the order total;
* `SecondOrder.CodedReal.equivalence_eq`: `CodedReal.Eq` is an equivalence relation respected by
  `≤` and `<` (`le_congr`, `lt_congr`);
* `SecondOrder.CodedReal.ofRat`: the constant-sequence embedding of `L2.CodedRat N` into
  `CodedReal M`, preserving equality and both orders (`ofRat_eq_iff`, `ofRat_le_iff`,
  `ofRat_lt_iff`).

## References

* [S] S. G. Simpson, *Subsystems of Second Order Arithmetic*, 2nd ed., Perspectives in Logic,
  Cambridge University Press, 2009, §§II.4.3–II.4.4.
-/

public section

universe w

namespace TauCeti.SecondOrderArithmetic.L2

open TauCeti.SecondOrder FirstOrder.Language
open scoped FirstOrder TauCeti.SecondOrder

section Reals

variable {N : Type w} [L2.Structure N] {M : SecondOrder.Model N}

/-- One-sided rational difference bound `q₁ - q₂ ≤ 2 / p`, expressed without subtraction over
`L2.RatRep` witnesses (intended for `0 < p`). -/
def RatDiffLeTwoInv (q₁ q₂ p : N) : Prop :=
  ∃ a₁ b₁ d₁ a₂ b₂ d₂ : N, RatRep q₁ a₁ b₁ d₁ ∧ RatRep q₂ a₂ b₂ d₂ ∧
    let lhs := add (mul a₁ d₂) (mul b₂ d₁)
    let rhs := add (mul a₂ d₁) (mul b₁ d₂)
    let twoD := add (mul d₁ d₂) (mul d₁ d₂)
    le (mul p lhs) (add (mul p rhs) twoD)

theorem ratDiffLeTwoInv_def (q₁ q₂ p : N) :
    RatDiffLeTwoInv q₁ q₂ p ↔
      ∃ a₁ b₁ d₁ a₂ b₂ d₂ : N, RatRep q₁ a₁ b₁ d₁ ∧ RatRep q₂ a₂ b₂ d₂ ∧
        le (mul p (add (mul a₁ d₂) (mul b₂ d₁)))
          (add (mul p (add (mul a₂ d₁) (mul b₁ d₂))) (add (mul d₁ d₂) (mul d₁ d₂))) :=
  (Iff.rfl)

/-- Two-sided rational distance bound `|q₁ - q₂| ≤ 1 / p`, expressed without subtraction over
`L2.RatRep` witnesses (intended for `0 < p`). -/
def RatDistLeInv (q₁ q₂ p : N) : Prop :=
  ∃ a₁ b₁ d₁ a₂ b₂ d₂ : N, RatRep q₁ a₁ b₁ d₁ ∧ RatRep q₂ a₂ b₂ d₂ ∧
    let lhs := add (mul a₁ d₂) (mul b₂ d₁)
    let rhs := add (mul a₂ d₁) (mul b₁ d₂)
    le (mul p lhs) (add (mul p rhs) (mul d₁ d₂)) ∧
    le (mul p rhs) (add (mul p lhs) (mul d₁ d₂))

theorem ratDistLeInv_def (q₁ q₂ p : N) :
    RatDistLeInv q₁ q₂ p ↔
      ∃ a₁ b₁ d₁ a₂ b₂ d₂ : N, RatRep q₁ a₁ b₁ d₁ ∧ RatRep q₂ a₂ b₂ d₂ ∧
        le (mul p (add (mul a₁ d₂) (mul b₂ d₁)))
          (add (mul p (add (mul a₂ d₁) (mul b₁ d₂))) (mul d₁ d₂)) ∧
        le (mul p (add (mul a₂ d₁) (mul b₁ d₂)))
          (add (mul p (add (mul a₁ d₂) (mul b₂ d₁))) (mul d₁ d₂)) :=
  (Iff.rfl)

private theorem exists_ratRep_codedRat (q : CodedRat N) :
    ∃ a b d : N, RatRep q.val a b d := by
  obtain ⟨a, b, d, hrep, -⟩ := (isCodedRat_def q.val).mp q.isCodedRat
  exact ⟨a, b, d, hrep⟩

private theorem ofNat_pos_of_lt (hB : M ⊨ basicAxioms) (hI : M ⊨ sigma0kInd 0)
    {x : N} (hx : lt zero x) :
    letI := CodedRat.field hB hI
    letI := CodedRat.linearOrder hB hI
    (0 : CodedRat N) < CodedRat.ofNat hB hI x := by
  let := CodedRat.field hB hI
  let := CodedRat.linearOrder hB hI
  let := commSemiring hB hI
  let := linearOrder hB hI
  let : CompatibleArith N := compatibleArithOfStructure
  rw [← CodedRat.ofNat_zero hB hI]
  exact CodedRat.ofNat_strictMono hB hI hx

private theorem ofNat_one_eq (hB : M ⊨ basicAxioms) (hI : M ⊨ sigma0kInd 0) :
    letI := CodedRat.field hB hI
    CodedRat.ofNat hB hI one = (1 : CodedRat N) := by
  let := CodedRat.field hB hI
  let := commSemiring hB hI
  let := linearOrder hB hI
  let : CompatibleArith N := compatibleArithOfStructure
  rw [one_eq (M := N), CodedRat.ofNat_one hB hI]

private theorem ofNat_two_eq (hB : M ⊨ basicAxioms) (hI : M ⊨ sigma0kInd 0) :
    letI := CodedRat.field hB hI
    CodedRat.ofNat hB hI (add one one) = (2 : CodedRat N) := by
  let := CodedRat.field hB hI
  let := commSemiring hB hI
  let := linearOrder hB hI
  let : CompatibleArith N := compatibleArithOfStructure
  rw [add_eq, CodedRat.ofNat_add hB hI, one_eq (M := N), CodedRat.ofNat_one hB hI]
  ring

private theorem ofInt_mkPair_eq_sub (hB : M ⊨ basicAxioms) (hI : M ⊨ sigma0kInd 0) (a b : N) :
    letI := CodedRat.field hB hI
    CodedRat.ofInt hB hI (CodedInt.mkPair hB hI a b) =
      CodedRat.ofNat hB hI a - CodedRat.ofNat hB hI b := by
  let := CodedRat.field hB hI
  let := CodedInt.commRing hB hI
  have h1 : CodedInt.mkPair hB hI a b = CodedInt.ofNat hB hI a + -CodedInt.ofNat hB hI b := by
    simp [CodedInt.ofNat_eq_mkPair, CodedInt.neg_eq, CodedInt.neg_mkPair,
      CodedInt.add_eq, CodedInt.add_mkPair, add_zero hB, zero_add hB hI]
  rw [h1, CodedRat.ofInt_add hB hI, CodedRat.ofInt_neg hB hI, CodedRat.ofInt_ofNat hB hI,
    CodedRat.ofInt_ofNat hB hI, sub_eq_add_neg]

private theorem le_div_ofNat_iff_of_ratRep (hB : M ⊨ basicAxioms) (hI : M ⊨ sigma0kInd 0)
    {q₁ q₂ : CodedRat N} {a₁ b₁ d₁ a₂ b₂ d₂ c m : N}
    (h₁ : RatRep q₁.val a₁ b₁ d₁) (h₂ : RatRep q₂.val a₂ b₂ d₂) (hm : lt zero m) :
    letI := CodedRat.field hB hI
    letI := CodedRat.linearOrder hB hI
    le (mul m (add (mul a₁ d₂) (mul b₂ d₁)))
        (add (mul m (add (mul a₂ d₁) (mul b₁ d₂))) (mul (mul d₁ d₂) c)) ↔
      q₁ - q₂ ≤ CodedRat.ofNat hB hI c / CodedRat.ofNat hB hI m := by
  let := CodedRat.field hB hI
  let := CodedRat.linearOrder hB hI
  have := CodedRat.isStrictOrderedRing hB hI
  let := commSemiring hB hI
  let := linearOrder hB hI
  let : CompatibleArith N := compatibleArithOfStructure
  have hd₁ : lt zero d₁ := ((ratRep_def _ _ _ _).mp h₁).2
  have hd₂ : lt zero d₂ := ((ratRep_def _ _ _ _).mp h₂).2
  have hrep : ∀ {q : CodedRat N} {a b d : N}, RatRep q.val a b d →
      q = (CodedRat.ofNat hB hI a - CodedRat.ofNat hB hI b) / CodedRat.ofNat hB hI d := fun h => by
    rw [← CodedRat.mkRep_eq_of_ratRep hB hI h, CodedRat.mkRep_eq_ofInt_div hB hI,
      ofInt_mkPair_eq_sub hB hI]
  have hle := (le_iff (mul m (add (mul a₁ d₂) (mul b₂ d₁)))
      (add (mul m (add (mul a₂ d₁) (mul b₁ d₂))) (mul (mul d₁ d₂) c))).trans
    (CodedRat.ofNat_strictMono hB hI).le_iff_le.symm
  rw [hle]
  simp only [add_eq, mul_eq, CodedRat.ofNat_add hB hI, CodedRat.ofNat_mul hB hI]
  rw [hrep h₁, hrep h₂]
  have h1 := (ofNat_pos_of_lt hB hI hd₁).ne'
  have h2 := (ofNat_pos_of_lt hB hI hd₂).ne'
  have h3 := (ofNat_pos_of_lt hB hI hm).ne'
  have hposD : (0 : CodedRat N) <
      CodedRat.ofNat hB hI m * CodedRat.ofNat hB hI d₁ * CodedRat.ofNat hB hI d₂ :=
    mul_pos (mul_pos (ofNat_pos_of_lt hB hI hm) (ofNat_pos_of_lt hB hI hd₁))
      (ofNat_pos_of_lt hB hI hd₂)
  conv_rhs => rw [← mul_le_mul_iff_right₀ hposD]
  have hL : CodedRat.ofNat hB hI m * CodedRat.ofNat hB hI d₁ * CodedRat.ofNat hB hI d₂ *
      ((CodedRat.ofNat hB hI a₁ - CodedRat.ofNat hB hI b₁) / CodedRat.ofNat hB hI d₁ -
        (CodedRat.ofNat hB hI a₂ - CodedRat.ofNat hB hI b₂) / CodedRat.ofNat hB hI d₂) =
      CodedRat.ofNat hB hI m *
        (CodedRat.ofNat hB hI a₁ * CodedRat.ofNat hB hI d₂ +
          CodedRat.ofNat hB hI b₂ * CodedRat.ofNat hB hI d₁) -
      CodedRat.ofNat hB hI m *
        (CodedRat.ofNat hB hI a₂ * CodedRat.ofNat hB hI d₁ +
          CodedRat.ofNat hB hI b₁ * CodedRat.ofNat hB hI d₂) := by field_simp; ring
  have hR : CodedRat.ofNat hB hI m * CodedRat.ofNat hB hI d₁ * CodedRat.ofNat hB hI d₂ *
      (CodedRat.ofNat hB hI c / CodedRat.ofNat hB hI m) =
      CodedRat.ofNat hB hI d₁ * CodedRat.ofNat hB hI d₂ * CodedRat.ofNat hB hI c := by field_simp
  rw [hL, hR, sub_le_iff_le_add]
  exact iff_of_eq (congrArg _ (_root_.add_comm _ _))

private theorem ratDist_le_div_ofNat_iff_codedRat (hB : M ⊨ basicAxioms) (hI : M ⊨ sigma0kInd 0)
    (q₁ q₂ : CodedRat N) {c m : N} (hm : lt zero m) :
    letI := CodedRat.field hB hI
    letI := CodedRat.linearOrder hB hI
    (∃ a₁ b₁ d₁ a₂ b₂ d₂ : N, RatRep q₁.val a₁ b₁ d₁ ∧ RatRep q₂.val a₂ b₂ d₂ ∧
      let lhs := add (mul a₁ d₂) (mul b₂ d₁)
      let rhs := add (mul a₂ d₁) (mul b₁ d₂)
      let err := mul (mul d₁ d₂) c
      le (mul m lhs) (add (mul m rhs) err) ∧ le (mul m rhs) (add (mul m lhs) err)) ↔
    |q₁ - q₂| ≤ CodedRat.ofNat hB hI c / CodedRat.ofNat hB hI m := by
  let := CodedRat.field hB hI
  let := CodedRat.linearOrder hB hI
  have := CodedRat.isStrictOrderedRing hB hI
  obtain ⟨a₁, b₁, d₁, hr₁⟩ := exists_ratRep_codedRat q₁
  obtain ⟨a₂, b₂, d₂, hr₂⟩ := exists_ratRep_codedRat q₂
  have h12 := le_div_ofNat_iff_of_ratRep hB hI hr₁ hr₂ (c := c) hm
  have h21 := le_div_ofNat_iff_of_ratRep hB hI hr₂ hr₁ (c := c) hm
  rw [mul_comm hB hI d₂ d₁] at h21
  rw [abs_sub_le_iff]
  constructor
  · rintro ⟨a₁', b₁', d₁', a₂', b₂', d₂', hr₁', hr₂', hle₁, hle₂⟩
    obtain ⟨rfl, rfl, rfl⟩ := hr₁'.eq_of_ratRep hB hI hr₁
    obtain ⟨rfl, rfl, rfl⟩ := hr₂'.eq_of_ratRep hB hI hr₂
    exact ⟨h12.mp hle₁, h21.mp hle₂⟩
  · rintro ⟨hle₁, hle₂⟩
    exact ⟨a₁, b₁, d₁, a₂, b₂, d₂, hr₁, hr₂, h12.mpr hle₁, h21.mpr hle₂⟩

private theorem isPowTwo_pos (hB : M ⊨ basicAxioms) (hI : M ⊨ sigma0kInd 0)
    {k pk : N} (hpk : IsPowTwo k pk) : lt zero pk :=
  lt_of_le_of_lt hB hI (zero_le hB hI k) (hpk.lt hB hI)

/-- For canonical coded rationals and `0 < p`, `RatDiffLeTwoInv q₁ q₂ p` says
`q₁ - q₂ ≤ 2 / p` in `CodedRat N`. -/
theorem ratDiffLeTwoInv_iff_codedRat (hB : M ⊨ basicAxioms) (hI : M ⊨ sigma0kInd 0)
    (q₁ q₂ : CodedRat N) {p : N} (hp : lt zero p) :
    letI := CodedRat.field hB hI
    letI := CodedRat.linearOrder hB hI
    RatDiffLeTwoInv q₁.val q₂.val p ↔ q₁ - q₂ ≤ 2 / CodedRat.ofNat hB hI p := by
  let := CodedRat.field hB hI
  let := CodedRat.linearOrder hB hI
  obtain ⟨a₁, b₁, d₁, h₁⟩ := exists_ratRep_codedRat q₁
  obtain ⟨a₂, b₂, d₂, h₂⟩ := exists_ratRep_codedRat q₂
  have hiff := le_div_ofNat_iff_of_ratRep hB hI h₁ h₂ (c := add one one) hp
  rw [ofNat_two_eq hB hI] at hiff
  have hmul : mul (mul d₁ d₂) (add one one) = add (mul d₁ d₂) (mul d₁ d₂) := by
    rw [mul_add hB hI, mul_one hB hI]
  rw [hmul] at hiff
  refine ⟨fun h => ?_, fun h => ⟨a₁, b₁, d₁, a₂, b₂, d₂, h₁, h₂, hiff.mpr h⟩⟩
  obtain ⟨a₁', b₁', d₁', a₂', b₂', d₂', h₁', h₂', hle⟩ := (ratDiffLeTwoInv_def _ _ _).mp h
  obtain ⟨rfl, rfl, rfl⟩ := h₁'.eq_of_ratRep hB hI h₁
  obtain ⟨rfl, rfl, rfl⟩ := h₂'.eq_of_ratRep hB hI h₂
  exact hiff.mp hle

/-- For canonical coded rationals and `0 < p`, `RatDistLeInv q₁ q₂ p` says
`|q₁ - q₂| ≤ p⁻¹` in `CodedRat N`. -/
theorem ratDistLeInv_iff_codedRat (hB : M ⊨ basicAxioms) (hI : M ⊨ sigma0kInd 0)
    (q₁ q₂ : CodedRat N) {p : N} (hp : lt zero p) :
    letI := CodedRat.field hB hI
    letI := CodedRat.linearOrder hB hI
    RatDistLeInv q₁.val q₂.val p ↔ |q₁ - q₂| ≤ (CodedRat.ofNat hB hI p)⁻¹ := by
  let := CodedRat.field hB hI
  let := CodedRat.linearOrder hB hI
  simpa only [ratDistLeInv_def, mul_one hB hI, ofNat_one_eq hB hI, one_div] using
    ratDist_le_div_ofNat_iff_codedRat hB hI q₁ q₂ (c := one) hp

/-- If a coded rational is bounded above by `c / 2^k` for all `k ≥ k₀`, then it is nonpositive. -/
theorem le_zero_of_forall_le_div_powTwo (hB : M ⊨ basicAxioms) (hI : M ⊨ sigma0kInd 0)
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
  let k := add k₀ (mul c d)
  obtain ⟨pk, hpk⟩ := hpow k
  have hbound : (CodedRat.ofNat hB hI d)⁻¹ ≤ CodedRat.ofNat hB hI c / CodedRat.ofNat hB hI pk :=
    hdr.trans (hr k pk (le_add_right hB hI k₀ _) hpk)
  have hd_pos := ofNat_pos_of_lt hB hI hd
  have hpk_pos := ofNat_pos_of_lt hB hI (isPowTwo_pos hB hI hpk)
  rw [← one_div, div_le_div_iff₀ hd_pos hpk_pos, _root_.one_mul] at hbound
  have hcd_lt : lt (mul c d) pk :=
    lt_of_le_of_lt hB hI (le_add_left hB hI k₀ (mul c d)) (hpk.lt hB hI)
  have hcd_lt' : CodedRat.ofNat hB hI c * CodedRat.ofNat hB hI d < CodedRat.ofNat hB hI pk := by
    let := commSemiring hB hI
    let := linearOrder hB hI
    let : CompatibleArith N := compatibleArithOfStructure
    rw [← CodedRat.ofNat_mul hB hI, ← mul_eq]
    exact CodedRat.ofNat_strictMono hB hI hcd_lt
  exact (not_lt_of_ge hbound) hcd_lt'

/-- The set `{pair k q | k : N}` encoding the constant sequence with value `q`. -/
def realRatSet (q : N) : Set N :=
  { u | ∃ k : N, u = pair k q }

@[simp] theorem mem_realRatSet_iff {q u : N} :
    u ∈ realRatSet q ↔ ∃ k : N, u = pair k q :=
  (Iff.rfl)

/-- Every constant rational sequence set belongs to any model of `basicAxioms`, `Σ⁰₀` induction,
and `Σ⁰₀` comprehension. -/
theorem realRatSet_mem_sets (hB : M ⊨ basicAxioms) (hI : M ⊨ sigma0kInd 0) (hCA : M ⊨ sigma0kCA 0)
    (q : N) : realRatSet q ∈ M.sets := by
  let φ : BareFormula L2 2 0 := exLtN (&1 + 1) (&1 =' pairTerm (&2) (&0))
  obtain ⟨X, hX⟩ := (M.satisfies_caInstance φ).mp
    (models_sigma0kCA_iff.mp hCA 1 0 φ (.of_isSigma00 (by simp [φ]))) ![q] Fin.elim0
  have hEq : (X : Set N) = realRatSet q := Set.ext fun u => by
    rw [SetLike.mem_coe, hX u, mem_realRatSet_iff]
    simp only [φ, BareFormula.Realize, realize_exLtN, BoundedFormula.realize_equal,
      realize_pairTerm, realize_add, realize_one, Term.realize_var, Function.comp_apply,
      Sum.elim_inr]
    exact ⟨fun ⟨k, _, hk⟩ => ⟨k, hk⟩,
      fun ⟨k, hk⟩ => ⟨k, (lt_add_one_iff hB).mpr (hk ▸ left_le_pair hB hI k q), hk⟩⟩
  exact hEq ▸ X.coe_mem_sets

end Reals

end TauCeti.SecondOrderArithmetic.L2

namespace TauCeti.SecondOrder

open TauCeti.SecondOrderArithmetic
open scoped TauCeti.SecondOrder

/-- Coded fast-Cauchy real number in `M`: a coded set encoding a sequence `k ↦ q_k` of canonical
coded rationals with `|q_k - q_{k+i}| ≤ 2⁻ᵏ` [S, II.4.3–II.4.4]. -/
@[ext]
structure CodedReal {N : Type w} [L2.Structure N] (M : Model N) where
  /-- The coded set encoding `k ↦ q_k` via `L2.pair k q_k`. -/
  toCodedSet : CodedSet M
  /-- Every element of `toCodedSet` is a pair `(k, q)` with `q` a canonical coded rational. -/
  mem_pair : ∀ u ∈ toCodedSet, ∃ k q : N, L2.IsCodedRat q ∧ u = L2.pair k q
  /-- Each index `k` is assigned a unique canonical coded rational. -/
  unique_approx : ∀ k : N, ∃! q : N, L2.IsCodedRat q ∧ L2.pair k q ∈ toCodedSet
  /-- Fast Cauchy modulus: `|q_k - q_{k+i}| ≤ 2⁻ᵏ`. -/
  cauchy : ∀ k i q₁ q₂ pk : N,
    L2.pair k q₁ ∈ toCodedSet → L2.pair (L2.add k i) q₂ ∈ toCodedSet → L2.IsPowTwo k pk →
    L2.RatDistLeInv q₁ q₂ pk

namespace CodedReal

section Defs

variable {N : Type w} [L2.Structure N] {M : Model N}

/-- The `k`-th canonical coded rational approximation to `x`. -/
noncomputable def approx (x : CodedReal M) (k : N) : L2.CodedRat N :=
  ⟨(x.unique_approx k).choose, (x.unique_approx k).choose_spec.1.1⟩

/-- The pair `(k, x.approx k)` belongs to the underlying coded set of `x`. -/
theorem pair_approx_mem (x : CodedReal M) (k : N) :
    L2.pair k (x.approx k).val ∈ x.toCodedSet :=
  (x.unique_approx k).choose_spec.1.2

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
    ∃ a₁ b₁ d₁ a₂ b₂ d₂ : N, L2.RatRep q₁ a₁ b₁ d₁ ∧ L2.RatRep q₂ a₂ b₂ d₂ ∧
      let lhs := L2.add (L2.mul a₁ d₂) (L2.mul b₂ d₁)
      let rhs := L2.add (L2.mul a₂ d₁) (L2.mul b₁ d₂)
      let scale := L2.mul p pm
      let err := L2.mul (L2.mul d₁ d₂) (L2.add pm (L2.add p p))
      L2.le (L2.mul scale lhs) (L2.add (L2.mul scale rhs) err) ∧
      L2.le (L2.mul scale rhs) (L2.add (L2.mul scale lhs) err)

theorem distLeInv_def (x y : CodedReal M) (p : N) :
    x.DistLeInv y p ↔
      ∀ m q₁ q₂ pm : N,
        L2.pair m q₁ ∈ x.toCodedSet → L2.pair m q₂ ∈ y.toCodedSet → L2.IsPowTwo m pm →
        ∃ a₁ b₁ d₁ a₂ b₂ d₂ : N, L2.RatRep q₁ a₁ b₁ d₁ ∧ L2.RatRep q₂ a₂ b₂ d₂ ∧
          let lhs := L2.add (L2.mul a₁ d₂) (L2.mul b₂ d₁)
          let rhs := L2.add (L2.mul a₂ d₁) (L2.mul b₁ d₂)
          let scale := L2.mul p pm
          let err := L2.mul (L2.mul d₁ d₂) (L2.add pm (L2.add p p))
          L2.le (L2.mul scale lhs) (L2.add (L2.mul scale rhs) err) ∧
          L2.le (L2.mul scale rhs) (L2.add (L2.mul scale lhs) err) :=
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
theorem distLeInv_symm (hB : M ⊨ basicAxioms) (hI : M ⊨ sigma0kInd 0)
    {x y : CodedReal M} {p : N} (h : x.DistLeInv y p) : y.DistLeInv x p := by
  intro m q₁ q₂ pm h₁ h₂ hpm
  obtain ⟨a₂, b₂, d₂, a₁, b₁, d₁, hr₂, hr₁, hle₁, hle₂⟩ := h m q₂ q₁ pm h₂ h₁ hpm
  exact ⟨a₁, b₁, d₁, a₂, b₂, d₂, hr₁, hr₂,
    by simpa only [L2.mul_comm hB hI d₂ d₁] using hle₂,
    by simpa only [L2.mul_comm hB hI d₂ d₁] using hle₁⟩

end Defs

section OrderAndEquiv

variable {N : Type w} [L2.Structure N] {M : Model N}

/-- A pair `(k, q)` lies in `x.toCodedSet` iff `q` is the code of `x.approx k`. -/
theorem pair_mem_iff_eq_approx (hB : M ⊨ basicAxioms) (hI : M ⊨ sigma0kInd 0)
    (x : CodedReal M) {k q : N} :
    L2.pair k q ∈ x.toCodedSet ↔ q = (x.approx k).val := by
  constructor
  · intro hmem
    obtain ⟨k', q', hq', heq⟩ := x.mem_pair _ hmem
    obtain ⟨rfl, rfl⟩ := (L2.pair_inj hB hI).mp heq
    exact (x.unique_approx k).unique ⟨hq', hmem⟩ (x.unique_approx k).choose_spec.1
  · rintro rfl
    exact x.pair_approx_mem k

/-- Two coded reals with identical rational approximations at every index are equal. -/
theorem ext_approx (hB : M ⊨ basicAxioms) (hI : M ⊨ sigma0kInd 0) {x y : CodedReal M}
    (h : ∀ k : N, x.approx k = y.approx k) : x = y := by
  apply CodedReal.ext
  ext u
  constructor <;> intro hu
  · obtain ⟨k, q, -, rfl⟩ := x.mem_pair u hu
    have hq := (pair_mem_iff_eq_approx hB hI x).mp hu
    rw [pair_mem_iff_eq_approx hB hI y, hq, h k]
  · obtain ⟨k, q, -, rfl⟩ := y.mem_pair u hu
    have hq := (pair_mem_iff_eq_approx hB hI y).mp hu
    rw [pair_mem_iff_eq_approx hB hI x, hq, ← h k]

/-- The fast Cauchy modulus stated in `L2.CodedRat N`. -/
theorem approx_cauchy (hB : M ⊨ basicAxioms) (hI : M ⊨ sigma0kInd 0)
    (x : CodedReal M) {k i pk : N} (hpk : L2.IsPowTwo k pk) :
    letI := L2.CodedRat.field hB hI
    letI := L2.CodedRat.linearOrder hB hI
    |x.approx k - x.approx (L2.add k i)| ≤ (L2.CodedRat.ofNat hB hI pk)⁻¹ := by
  exact (L2.ratDistLeInv_iff_codedRat hB hI _ _ (L2.isPowTwo_pos hB hI hpk)).mp
    (x.cauchy k i _ _ pk (x.pair_approx_mem k) (x.pair_approx_mem (L2.add k i)) hpk)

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
    exact (L2.ratDiffLeTwoInv_iff_codedRat hB hI _ _ (L2.isPowTwo_pos hB hI hpk)).mp
      (h k _ _ pk (x.pair_approx_mem k) (y.pair_approx_mem k) hpk)
  · intro h k q₁ q₂ pk h₁ h₂ hpk
    rw [(pair_mem_iff_eq_approx hB hI x).mp h₁, (pair_mem_iff_eq_approx hB hI y).mp h₂]
    exact (L2.ratDiffLeTwoInv_iff_codedRat hB hI _ _ (L2.isPowTwo_pos hB hI hpk)).mpr (h k pk hpk)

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
  let : L2.CompatibleArith N := L2.compatibleArithOfStructure
  have hpoint : ∀ m pm : N, L2.IsPowTwo m pm →
      (L2.CodedRat.ofNat hB hI (L2.add pm (L2.add p p)) /
        L2.CodedRat.ofNat hB hI (L2.mul p pm) =
        (L2.CodedRat.ofNat hB hI p)⁻¹ + 2 / L2.CodedRat.ofNat hB hI pm) := fun m pm hpm => by
    have hp_ne := (L2.ofNat_pos_of_lt hB hI hp).ne'
    have hpm_ne := (L2.ofNat_pos_of_lt hB hI (L2.isPowTwo_pos hB hI hpm)).ne'
    simp only [L2.add_eq, L2.mul_eq, L2.CodedRat.ofNat_add hB hI, L2.CodedRat.ofNat_mul hB hI]
    field_simp; ring
  have hscale : ∀ m pm : N, L2.IsPowTwo m pm → L2.lt L2.zero (L2.mul p pm) := fun m pm hpm => by
    simpa only [L2.mul_zero hB] using
      L2.mul_lt_mul_of_pos_left hB hI (L2.isPowTwo_pos hB hI hpm) hp
  constructor
  · intro h m pm hpm
    rw [← hpoint m pm hpm]
    exact (L2.ratDist_le_div_ofNat_iff_codedRat hB hI _ _ (hscale m pm hpm)).mp
      (h m _ _ pm (x.pair_approx_mem m) (y.pair_approx_mem m) hpm)
  · intro h m q₁ q₂ pm h₁ h₂ hpm
    rw [(pair_mem_iff_eq_approx hB hI x).mp h₁, (pair_mem_iff_eq_approx hB hI y).mp h₂]
    refine (L2.ratDist_le_div_ofNat_iff_codedRat hB hI _ _ (hscale m pm hpm)).mpr ?_
    rw [hpoint m pm hpm]
    exact h m pm hpm

/-- Equivalent coded reals satisfy `DistLeInv` at every modulus `p` (including `p = 0`). -/
theorem distLeInv_of_eq (hB : M ⊨ basicAxioms) (hI : M ⊨ sigma0kInd 0)
    {x y : CodedReal M} (h : x.Eq y) (p : N) : x.DistLeInv y p := by
  by_cases hp : p = L2.zero
  · subst hp
    intro m q₁ q₂ pm h₁ h₂ _
    rw [(pair_mem_iff_eq_approx hB hI x).mp h₁, (pair_mem_iff_eq_approx hB hI y).mp h₂]
    obtain ⟨a₁, b₁, d₁, hr₁⟩ := L2.exists_ratRep_codedRat (x.approx m)
    obtain ⟨a₂, b₂, d₂, hr₂⟩ := L2.exists_ratRep_codedRat (y.approx m)
    refine ⟨a₁, b₁, d₁, a₂, b₂, d₂, hr₁, hr₂, ?_, ?_⟩ <;>
      simp only [L2.zero_mul hB hI, L2.zero_add hB hI] <;>
      exact L2.zero_le hB hI _
  · let := L2.CodedRat.field hB hI
    let := L2.CodedRat.linearOrder hB hI
    have := L2.CodedRat.isStrictOrderedRing hB hI
    have hp_pos := L2.zero_lt_of_ne_zero hB hI hp
    rw [distLeInv_iff_approx hB hI x y hp_pos]
    intro m pm hpm
    exact ((eq_iff_approx hB hI x y).mp h m pm hpm).trans
      (le_add_of_nonneg_left (inv_nonneg.mpr (L2.ofNat_pos_of_lt hB hI hp_pos).le))

/-- Two coded reals are equivalent iff `x.DistLeInv y p` holds for every positive `p`. -/
theorem eq_iff_forall_distLeInv (hB : M ⊨ basicAxioms) (hI : M ⊨ sigma0kInd 0)
    (x y : CodedReal M) :
    x.Eq y ↔ ∀ p : N, L2.lt L2.zero p → x.DistLeInv y p := by
  let := L2.CodedRat.field hB hI
  let := L2.CodedRat.linearOrder hB hI
  have := L2.CodedRat.isStrictOrderedRing hB hI
  refine ⟨fun h p _ => distLeInv_of_eq hB hI h p, fun h => (eq_iff_approx hB hI x y).mpr ?_⟩
  intro m pm hpm
  by_contra hlt
  have hr : (0 : L2.CodedRat N) <
      |x.approx m - y.approx m| - 2 / L2.CodedRat.ofNat hB hI pm := sub_pos.mpr (lt_of_not_ge hlt)
  obtain ⟨d, hd, hdr⟩ := L2.CodedRat.exists_inv_le_of_pos hB hI hr
  let p := L2.add d L2.one
  have hp_pos : L2.lt L2.zero p := L2.lt_trans hB hI hd (L2.lt_add_one hB d)
  have hdp : (L2.CodedRat.ofNat hB hI p)⁻¹ < (L2.CodedRat.ofNat hB hI d)⁻¹ :=
    inv_strictAnti₀ (L2.ofNat_pos_of_lt hB hI hd)
      (L2.CodedRat.ofNat_strictMono hB hI (L2.lt_add_one hB d))
  have hbd := (distLeInv_iff_approx hB hI x y hp_pos).mp (h p hp_pos) m pm hpm
  linarith [hdp.trans_le hdr]

/-- Reflexivity of `≤` on coded reals. -/
theorem le_refl (hB : M ⊨ basicAxioms) (hI : M ⊨ sigma0kInd 0) (x : CodedReal M) : x ≤ x := by
  let := L2.CodedRat.field hB hI
  let := L2.CodedRat.linearOrder hB hI
  have := L2.CodedRat.isStrictOrderedRing hB hI
  refine (le_iff_approx hB hI x x).mpr fun k pk hpk => ?_
  have hpk_pos := L2.ofNat_pos_of_lt hB hI (L2.isPowTwo_pos hB hI hpk)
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
  rw [le_iff_approx hB hI, le_iff_approx hB hI] at h
  push Not at h
  obtain ⟨⟨k₁, p₁, hp₁, h₁⟩, ⟨k₂, p₂, hp₂, h₂⟩⟩ := h
  have hsep : ∀ {u v : CodedReal M} {k j pk : N}, L2.IsPowTwo k pk →
      2 / L2.CodedRat.ofNat hB hI pk < u.approx k - v.approx k →
      v.approx (L2.add k j) < u.approx (L2.add k j) := by
    intro u v k j pk hpk hgt
    have hu := (abs_le.mp (approx_cauchy hB hI u (i := j) hpk)).2
    have hv := (abs_le.mp (approx_cauchy hB hI v (i := j) hpk)).1
    have htwo : (L2.CodedRat.ofNat hB hI pk)⁻¹ + (L2.CodedRat.ofNat hB hI pk)⁻¹ =
        2 / L2.CodedRat.ofNat hB hI pk := by rw [← two_mul, div_eq_mul_inv]
    linarith
  have hm₁ := hsep (j := k₂) hp₁ h₁
  have hm₂ := hsep (j := k₁) hp₂ h₂
  rw [L2.add_comm hB hI k₂ k₁] at hm₂
  exact lt_asymm hm₁ hm₂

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
    refine L2.le_zero_of_forall_le_div_powTwo hB hI hpow
      (L2.add (L2.add L2.one L2.one) (L2.add L2.one L2.one)) k fun m pm hkm hpm => ?_
    obtain ⟨i, rfl⟩ := (L2.le_iff_exists_add hB hI).mp hkm
    have hx := (abs_le.mp (approx_cauchy hB hI x (i := i) hpk)).2
    have hz := (abs_le.mp (approx_cauchy hB hI z (i := i) hpk)).1
    have h1 := (le_iff_approx hB hI x y).mp hxy (L2.add k i) pm hpm
    have h2 := (le_iff_approx hB hI y z).mp hyz (L2.add k i) pm hpm
    have h4 : L2.CodedRat.ofNat hB hI (L2.add (L2.add L2.one L2.one) (L2.add L2.one L2.one)) =
        4 := by
      let := L2.commSemiring hB hI
      let := L2.linearOrder hB hI
      let : L2.CompatibleArith N := L2.compatibleArithOfStructure
      rw [L2.add_eq, L2.CodedRat.ofNat_add hB hI, L2.ofNat_two_eq hB hI]
      ring
    rw [h4]
    have htwo : (L2.CodedRat.ofNat hB hI pk)⁻¹ + (L2.CodedRat.ofNat hB hI pk)⁻¹ =
        2 / L2.CodedRat.ofNat hB hI pk := by rw [← two_mul, div_eq_mul_inv]
    have hfour : 2 / L2.CodedRat.ofNat hB hI pm + 2 / L2.CodedRat.ofNat hB hI pm =
        4 / L2.CodedRat.ofNat hB hI pm := by ring
    linarith
  exact sub_nonpos.mp hr

/-- Preorder structure on `CodedReal M` reusing `instLE` and `instLT`. -/
@[instance_reducible]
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

/-- Transitivity of real equivalence. -/
theorem eq_trans (hB : M ⊨ basicAxioms) (hI : M ⊨ sigma0kInd 0)
    (hpow : ∀ k : N, ∃ p : N, L2.IsPowTwo k p) {x y z : CodedReal M}
    (hxy : x.Eq y) (hyz : y.Eq z) : x.Eq z := by
  obtain ⟨h1, h2⟩ := (eq_iff_le_and_le x y).mp hxy
  obtain ⟨h3, h4⟩ := (eq_iff_le_and_le y z).mp hyz
  exact (eq_iff_le_and_le x z).mpr
    ⟨le_trans hB hI hpow h1 h3, le_trans hB hI hpow h4 h2⟩

/-- Real equivalence `CodedReal.Eq` is an equivalence relation [S, II.4.4]. -/
theorem equivalence_eq (hB : M ⊨ basicAxioms) (hI : M ⊨ sigma0kInd 0)
    (hpow : ∀ k : N, ∃ p : N, L2.IsPowTwo k p) : Equivalence (CodedReal.Eq (M := M)) :=
  ⟨eq_refl hB hI, fun h => eq_symm h, fun h₁ h₂ => eq_trans hB hI hpow h₁ h₂⟩

/-- `≤` on coded reals respects `CodedReal.Eq` in both arguments. -/
theorem le_congr (hB : M ⊨ basicAxioms) (hI : M ⊨ sigma0kInd 0)
    (hpow : ∀ k : N, ∃ p : N, L2.IsPowTwo k p) {x x' y y' : CodedReal M}
    (hx : x.Eq x') (hy : y.Eq y') : x ≤ y ↔ x' ≤ y' := by
  obtain ⟨hxx', hx'x⟩ := (eq_iff_le_and_le x x').mp hx
  obtain ⟨hyy', hy'y⟩ := (eq_iff_le_and_le y y').mp hy
  exact ⟨fun h => le_trans hB hI hpow (le_trans hB hI hpow hx'x h) hyy',
    fun h => le_trans hB hI hpow (le_trans hB hI hpow hxx' h) hy'y⟩

/-- `<` on coded reals respects `CodedReal.Eq` in both arguments. -/
theorem lt_congr (hB : M ⊨ basicAxioms) (hI : M ⊨ sigma0kInd 0)
    (hpow : ∀ k : N, ∃ p : N, L2.IsPowTwo k p) {x x' y y' : CodedReal M}
    (hx : x.Eq x') (hy : y.Eq y') : x < y ↔ x' < y' :=
  not_congr (le_congr hB hI hpow hy hx)

end OrderAndEquiv

section OfRat

variable {N : Type w} [L2.Structure N] {M : Model N}

/-- Embed a canonical coded rational `q` as a constant coded real [S, II.4.4]. -/
def ofRat (hB : M ⊨ basicAxioms) (hI : M ⊨ sigma0kInd 0) (hCA : M ⊨ sigma0kCA 0)
    (q : L2.CodedRat N) : CodedReal M where
  toCodedSet := ⟨L2.realRatSet q.val, L2.realRatSet_mem_sets hB hI hCA q.val⟩
  mem_pair u hu := by
    obtain ⟨k, rfl⟩ := L2.mem_realRatSet_iff.mp hu
    exact ⟨k, q.val, q.isCodedRat, rfl⟩
  unique_approx k := ⟨q.val, ⟨q.isCodedRat, L2.mem_realRatSet_iff.mpr ⟨k, rfl⟩⟩, by
    rintro q' ⟨-, hmem⟩
    obtain ⟨k', heq⟩ := L2.mem_realRatSet_iff.mp hmem
    exact ((L2.pair_inj hB hI).mp heq).2⟩
  cauchy k i q₁ q₂ pk h₁ h₂ hpk := by
    obtain ⟨_, heq₁⟩ := L2.mem_realRatSet_iff.mp h₁
    obtain ⟨_, heq₂⟩ := L2.mem_realRatSet_iff.mp h₂
    obtain ⟨-, rfl⟩ := (L2.pair_inj hB hI).mp heq₁
    obtain ⟨-, rfl⟩ := (L2.pair_inj hB hI).mp heq₂
    let := L2.CodedRat.field hB hI
    let := L2.CodedRat.linearOrder hB hI
    have := L2.CodedRat.isStrictOrderedRing hB hI
    have hpk_pos := L2.isPowTwo_pos hB hI hpk
    rw [L2.ratDistLeInv_iff_codedRat hB hI q q hpk_pos, sub_self, abs_zero]
    exact inv_nonneg.mpr (L2.ofNat_pos_of_lt hB hI hpk_pos).le

@[simp] theorem ofRat_toCodedSet (hB : M ⊨ basicAxioms) (hI : M ⊨ sigma0kInd 0)
    (hCA : M ⊨ sigma0kCA 0) (q : L2.CodedRat N) :
    ((ofRat hB hI hCA q).toCodedSet : Set N) = L2.realRatSet q.val :=
  (rfl)

@[simp] theorem ofRat_approx (hB : M ⊨ basicAxioms) (hI : M ⊨ sigma0kInd 0)
    (hCA : M ⊨ sigma0kCA 0) (q : L2.CodedRat N) (k : N) :
    (ofRat hB hI hCA q).approx k = q := by
  apply L2.CodedRat.ext
  have hmem := (ofRat hB hI hCA q).pair_approx_mem k
  rw [← SetLike.mem_coe, ofRat_toCodedSet, L2.mem_realRatSet_iff] at hmem
  obtain ⟨_, heq⟩ := hmem
  exact ((L2.pair_inj hB hI).mp heq).2

/-- `ofRat` preserves and reflects `≤`. -/
theorem ofRat_le_iff (hB : M ⊨ basicAxioms) (hI : M ⊨ sigma0kInd 0) (hCA : M ⊨ sigma0kCA 0)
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
    refine sub_nonpos.mp (L2.le_zero_of_forall_le_div_powTwo hB hI hpow
      (L2.add L2.one L2.one) L2.zero fun k pk _ hpk => ?_)
    rw [L2.ofNat_two_eq hB hI]
    exact h k pk hpk
  · intro h k pk hpk
    have hpk_pos := L2.ofNat_pos_of_lt hB hI (L2.isPowTwo_pos hB hI hpk)
    exact (sub_nonpos.mpr h).trans (div_nonneg zero_le_two hpk_pos.le)

/-- `ofRat` reflects real equivalence to equality of canonical coded rationals. -/
theorem ofRat_eq_iff (hB : M ⊨ basicAxioms) (hI : M ⊨ sigma0kInd 0) (hCA : M ⊨ sigma0kCA 0)
    (hpow : ∀ k : N, ∃ p : N, L2.IsPowTwo k p) {q₁ q₂ : L2.CodedRat N} :
    (ofRat hB hI hCA q₁).Eq (ofRat hB hI hCA q₂) ↔ q₁ = q₂ := by
  let := L2.CodedRat.linearOrder hB hI
  rw [eq_iff_le_and_le, ofRat_le_iff hB hI hCA hpow, ofRat_le_iff hB hI hCA hpow,
    le_antisymm_iff]

/-- `ofRat` preserves and reflects `<`. -/
theorem ofRat_lt_iff (hB : M ⊨ basicAxioms) (hI : M ⊨ sigma0kInd 0) (hCA : M ⊨ sigma0kCA 0)
    (hpow : ∀ k : N, ∃ p : N, L2.IsPowTwo k p) {q₁ q₂ : L2.CodedRat N} :
    letI := L2.CodedRat.linearOrder hB hI
    ofRat hB hI hCA q₁ < ofRat hB hI hCA q₂ ↔ q₁ < q₂ := by
  let := L2.CodedRat.linearOrder hB hI
  rw [lt_def, ofRat_le_iff hB hI hCA hpow, not_le]

end OfRat

end CodedReal

end TauCeti.SecondOrder
