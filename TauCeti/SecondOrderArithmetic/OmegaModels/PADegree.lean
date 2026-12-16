/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Computability.Hierarchy.Basic
public import TauCeti.Computability.SingleOracle.Code
public import TauCeti.Computability.SingleOracle.Evaln
public import TauCeti.SecondOrderArithmetic.OmegaModels.BasisTheorems
import TauCeti.Computability.Hierarchy.One
import TauCeti.Computability.Hierarchy.Post
import TauCeti.Computability.Primrec.List
import TauCeti.Computability.SingleOracle.Relative
import TauCeti.Computability.SingleOracle.Universal

/-!
# Relativized Kleene tree, 2-valued DNC functions, and PA degrees

This file develops the computability-theoretic theory of 2-valued diagonally non-computable
functions (`DNC₂`), the relativized Kleene tree (`dnc2Tree`), and degrees of complete extensions
of Peano arithmetic (`PA` degrees) relative to an oracle `X : Set ℕ`:

* `TauCeti.SecondOrderArithmetic.IsDNC2`: `f : ℕ → Bool` avoids every diagonal `X`-computable
  value `Code.eval X.oracle c c.encodeCode`.
* `TauCeti.SecondOrderArithmetic.dnc2Tree`,
  `TauCeti.SecondOrderArithmetic.exists_infinite_binaryTree_no_computable_branch`: the
  relativized Kleene tree is an infinite `X`-computable binary tree whose infinite branches are
  precisely the `DNC₂(X)` functions, so it has no `X`-computable infinite branch.
* `TauCeti.SecondOrderArithmetic.IsPAOver`: `P` has PA degree over `X` when `P` computes an
  infinite branch through every infinite `X`-computable binary tree. We prove the standard
  equivalences between `IsPAOver P X`, computing a `DNC₂(X)` function, extending every 2-valued
  partial `X`-computable function, and uniformly selecting a true `Π⁰₁(X)` disjunct, together
  with existence of `X.jump` and low PA degrees via the relativized low basis theorem.

## References

* S. G. Simpson, *Subsystems of Second Order Arithmetic*, 2nd ed., Cambridge University Press,
  2009, §§I.8.8, VIII.2.15–16.
* D. D. Dzhafarov and C. Mummert, *Reverse Mathematics: Problems, Reductions, and Proofs*,
  Springer, 2022, §§2.8.14–15, 2.8.18, 2.8.25.
-/

public section

open Encodable Denumerable TauCeti.ArithmeticalHierarchy TauCeti.Oracle.Single

namespace TauCeti.SecondOrderArithmetic

private theorem computableIn_evaln_setAnswers (X : Set ℕ) :
    ComputableIn {X.oracle} fun p : ℕ × Code × ℕ =>
      Code.evaln (Code.setAnswers X) p.1 p.2.1 p.2.2 := by
  have hσ : ComputableIn₂ {X.oracle} (fun (_ : ℕ) z => X.indicator 1 z) :=
    X.computableIn_indicator.comp ComputableIn.snd
  refine ((Code.computableIn_evaln hσ).comp ((ComputableIn.const 0).pair ComputableIn.id)).of_eq
    fun p => congrArg Part.some ?_
  have hfun : (fun z => some (X.indicator 1 z)) = Code.setAnswers X :=
    funext fun z => (Code.setAnswers_apply X z).symm
  rw [hfun]
  rfl

/-! ### 2-valued DNC functions and the relativized Kleene tree -/

/-- `f : ℕ → Bool` is a 2-valued diagonally non-computable function relative to `X` (`DNC₂(X)`)
[DM, Prop. 2.8.14, Thm. 2.8.25]. -/
def IsDNC2 (X : Set ℕ) (f : ℕ → Bool) : Prop :=
  ∀ c : Code, Code.eval X.oracle c c.encodeCode ≠ Part.some (if f c.encodeCode then 1 else 0)

/-- Characterization of `IsDNC2` using `Bool.toNat`. -/
theorem isDNC2_iff {X : Set ℕ} {f : ℕ → Bool} :
    IsDNC2 X f ↔ ∀ c : Code, Code.eval X.oracle c (encode c) ≠ Part.some (f (encode c)).toNat := by
  refine forall_congr' fun c => ?_
  cases f (encode c) <;> simp [Code.encodeCode_eq]

/-- Every oracle `X` admits a 2-valued `X`-DNC function. -/
theorem exists_isDNC2 (X : Set ℕ) : ∃ f : ℕ → Bool, IsDNC2 X f := by
  classical
  refine ⟨fun e => decide (Code.eval X.oracle (ofNat Code e) e = Part.some 0), fun c h => ?_⟩
  rw [← Code.encodeCode_eq] at h
  dsimp only at h
  by_cases hc : Code.eval X.oracle c (encode c) = Part.some 0
  · have h0 :
        decide (Code.eval X.oracle (ofNat Code (encode c)) (encode c) = Part.some 0) = true :=
      decide_eq_true (by simpa [ofNat_encode] using hc)
    simp only [h0, ↓reduceIte] at h
    exact absurd (Part.some_inj.1 (hc.symm.trans h)) (by decide)
  · have h0 :
        decide (Code.eval X.oracle (ofNat Code (encode c)) (encode c) = Part.some 0) = false :=
      decide_eq_false (by simpa [ofNat_encode] using hc)
    simp only [h0, Bool.false_eq_true, ↓reduceIte] at h
    exact hc h

/-- No 2-valued `X`-DNC function is `X`-computable. -/
theorem IsDNC2.not_computableIn {X : Set ℕ} {f : ℕ → Bool} (hf : IsDNC2 X f) :
    ¬ ComputableIn {X.oracle} f := by
  intro hc
  have hnat : Nat.RecursiveIn {X.oracle} fun n => Part.some (f n).toNat := by
    have htoNat : Primrec Bool.toNat := Primrec.cond Primrec.id (Primrec.const 1) (Primrec.const 0)
    exact (RecursiveIn.iff_nat_map_encode.1 (htoNat.computableIn.comp hc)).of_eq fun n => by simp
  obtain ⟨c, hc_eval⟩ := Code.exists_code.1 hnat
  have heq : Code.eval X.oracle c (encode c) = Part.some (f (encode c)).toNat := congrFun hc_eval _
  exact (isDNC2_iff.1 hf) c heq

/-- The **relativized Kleene tree** of 2-valued `X`-DNC prefixes: strings `σ : List Bool` not
refuted within `σ.length` steps of bounded evaluation against `X`. -/
def dnc2Tree (X : Set ℕ) : Descriptive.tree Bool where
  val := {σ : List Bool | ∀ (e : ℕ) (he : e < σ.length) (d : Code.Halt),
    Code.evaln (Code.setAnswers X) σ.length (ofNat Code e) e = some d → d.output ≠ σ[e].toNat}
  property := by
    rintro σ a hmem e he d hd
    have he' : e < (σ ++ [a]).length := by simp; omega
    have hd' := Code.evaln_mono (by simp : σ.length ≤ (σ ++ [a]).length) hd
    simpa [List.getElem_append_left he] using hmem e he' d hd'

/-- Membership in `dnc2Tree X`. -/
theorem mem_dnc2Tree_iff {X : Set ℕ} {σ : List Bool} :
    σ ∈ dnc2Tree X ↔ ∀ (e : ℕ) (he : e < σ.length) (d : Code.Halt),
      Code.evaln (Code.setAnswers X) σ.length (ofNat Code e) e = some d → d.output ≠ σ[e].toNat :=
  Iff.rfl

/-- Infinite branches of `dnc2Tree X` are precisely the `DNC₂(X)` functions. -/
theorem isBranch_dnc2Tree_iff {X : Set ℕ} {f : ℕ → Bool} :
    Descriptive.Tree.IsBranch (dnc2Tree X) f ↔ IsDNC2 X f := by
  rw [Descriptive.Tree.isBranch_iff, isDNC2_iff]
  constructor
  · intro hf c hceval
    obtain ⟨k, d, hd, hdout⟩ :=
      Code.exists_evaln_eq_some_of_mem_eval (σ := Code.setAnswers X) (by simp)
        (hceval ▸ Part.mem_some _)
    let n := max k (encode c + 1)
    have hlt : encode c < (Descriptive.Tree.initialSegment f n).length := by
      rw [Descriptive.Tree.length_initialSegment]
      exact Nat.lt_of_lt_of_le (Nat.lt_succ_self _) (le_max_right _ _)
    have hd' : Code.evaln (Code.setAnswers X)
        (Descriptive.Tree.initialSegment f n).length (ofNat Code (encode c)) (encode c) =
        some d := by
      rw [ofNat_encode, Descriptive.Tree.length_initialSegment]
      exact Code.evaln_mono (le_max_left _ _) hd
    have hne := (mem_dnc2Tree_iff.1 (hf n)) (encode c) hlt d hd'
    simp only [Descriptive.Tree.initialSegment_def, List.getElem_ofFn] at hne
    exact hne hdout
  · intro hf n e he d hd
    have hmem : d.output ∈ Code.eval X.oracle (ofNat Code e) e :=
      Code.evaln_sound hd (by simp)
    have heq : Code.eval X.oracle (ofNat Code e) e = Part.some d.output :=
      Part.eq_some_iff.2 hmem
    have hne := hf (ofNat Code e)
    rw [encode_ofNat] at hne
    simp only [Descriptive.Tree.initialSegment_def, List.getElem_ofFn]
    intro hdeq
    exact hne (by simpa [hdeq] using heq)

/-- `dnc2Tree X` is an infinite binary tree. -/
theorem infinite_dnc2Tree (X : Set ℕ) : (dnc2Tree X : Set (List Bool)).Infinite := by
  obtain ⟨f, hf⟩ := exists_isDNC2 X
  have hbranch := isBranch_dnc2Tree_iff.2 hf
  exact Descriptive.Tree.infinite_iff_forall_exists_length.2 fun n =>
    ⟨Descriptive.Tree.initialSegment f n, Descriptive.Tree.isBranch_iff.1 hbranch n,
      Descriptive.Tree.length_initialSegment f n⟩

/-- Membership in `dnc2Tree X` is `Σ⁰₀(X)`. -/
theorem isSigma_zero_mem_dnc2Tree (X : Set ℕ) :
    IsSigma X 0 (· ∈ (dnc2Tree X : Set (List Bool))) := by
  let check : Option Code.Halt × ℕ → Bool := fun p =>
    Option.casesOn p.1 true fun d => !(d.output == p.2)
  have hcheck : Primrec check :=
    Primrec.option_casesOn Primrec.fst (Primrec.const true)
      (Primrec₂.mk (Primrec.not.comp (Primrec.beq.comp
        (Code.Halt.primrec_output.comp Primrec.snd) (Primrec.snd.comp Primrec.fst))))
  have hev : ComputableIn {X.oracle} fun q : List Bool × ℕ =>
      Code.evaln (Code.setAnswers X) q.1.length (ofNat Code q.2) q.2 :=
    (computableIn_evaln_setAnswers X).comp
      ((Primrec.list_length.comp Primrec.fst).computableIn.pair
        (((Primrec.ofNat Code).computableIn.comp ComputableIn.snd).pair ComputableIn.snd))
  have hbit : Primrec fun q : List Bool × ℕ => (q.1[q.2]?.getD false).toNat :=
    (Primrec.cond Primrec.id (Primrec.const 1) (Primrec.const 0)).comp
      (Primrec.option_getD.comp (Primrec.list_getElem?.comp Primrec.fst Primrec.snd)
        (Primrec.const false))
  have hpred : IsSigma X 0 fun q : List Bool × ℕ =>
      ∀ d : Code.Halt, Code.evaln (Code.setAnswers X) q.1.length (ofNat Code q.2) q.2 = some d →
        d.output ≠ (q.1[q.2]?.getD false).toNat := by
    refine isSigma_zero_iff.2
      ⟨_, hcheck.computableIn.comp (hev.pair hbit.computableIn), fun q => ?_⟩
    cases Code.evaln (Code.setAnswers X) q.1.length (ofNat Code q.2) q.2 <;> simp [check]
  refine (hpred.forall_lt Primrec.list_length.computableIn).of_eq fun σ => ?_
  rw [SetLike.mem_coe, mem_dnc2Tree_iff]
  exact forall₂_congr fun e he => by simp [List.getElem?_eq_getElem he]

/-- The encoded node set of `dnc2Tree X` is Turing reducible to `X`. -/
theorem turingReducible_encode_dnc2Tree (X : Set ℕ) :
    TuringReducible (Encodable.encode '' (dnc2Tree X : Set (List Bool))).oracle X.oracle :=
  isSigma_zero_mem_iff_turingReducible_encode_image.1 (isSigma_zero_mem_dnc2Tree X)

/-- **Relativized Kleene tree**: for every oracle `X`, there is an infinite `X`-computable binary
tree with no `X`-computable infinite branch [S, I.8.8, VIII.2.15; DM, 2.8.15]. -/
theorem exists_infinite_binaryTree_no_computable_branch (X : Set ℕ) :
    ∃ T : Descriptive.tree Bool, (T : Set (List Bool)).Infinite ∧
      TuringReducible (Encodable.encode '' (T : Set (List Bool))).oracle X.oracle ∧
      ∀ f : ℕ → Bool, Descriptive.Tree.IsBranch T f →
        ¬ TuringReducible ({n | f n = true}).oracle X.oracle := by
  refine ⟨dnc2Tree X, infinite_dnc2Tree X, turingReducible_encode_dnc2Tree X, fun f hf hred => ?_⟩
  exact (isBranch_dnc2Tree_iff.1 hf).not_computableIn (computableIn_bool_iff_turingReducible.2 hred)

/-! ### PA degrees over an oracle and equivalences -/

/-- `P` has **PA degree over `X`**: `P` computes an infinite branch through every infinite
`X`-computable binary tree [DM, §2.8, §3.6]. -/
def IsPAOver (P X : Set ℕ) : Prop :=
  ∀ T : Descriptive.tree Bool, (T : Set (List Bool)).Infinite →
    TuringReducible (Encodable.encode '' (T : Set (List Bool))).oracle X.oracle →
    ∃ f : ℕ → Bool, Descriptive.Tree.IsBranch T f ∧
      TuringReducible ({n | f n = true}).oracle P.oracle

/-- Unfolding `IsPAOver`. -/
theorem isPAOver_def {P X : Set ℕ} :
    IsPAOver P X ↔ ∀ T : Descriptive.tree Bool, (T : Set (List Bool)).Infinite →
      TuringReducible (Encodable.encode '' (T : Set (List Bool))).oracle X.oracle →
      ∃ f : ℕ → Bool, Descriptive.Tree.IsBranch T f ∧
        TuringReducible ({n | f n = true}).oracle P.oracle :=
  Iff.rfl

/-- `IsPAOver` is upward closed in the computing oracle under Turing reducibility. -/
theorem IsPAOver.mono_left {P Q X : Set ℕ} (hPX : IsPAOver P X)
    (hPQ : TuringReducible P.oracle Q.oracle) : IsPAOver Q X := fun T hT hTX =>
  let ⟨f, hfT, hfP⟩ := hPX T hT hTX
  ⟨f, hfT, hfP.trans hPQ⟩

/-- `IsPAOver` is downward closed in the base oracle under Turing reducibility. -/
theorem IsPAOver.mono_right {P X Y : Set ℕ} (hPX : IsPAOver P X)
    (hYX : TuringReducible Y.oracle X.oracle) : IsPAOver P Y := fun T hT hTY =>
  hPX T hT (hTY.trans hYX)

/-- No set has PA degree over a set that computes it. -/
theorem IsPAOver.not_turingReducible {P X : Set ℕ} (hP : IsPAOver P X) :
    ¬ TuringReducible P.oracle X.oracle := by
  intro hPX
  obtain ⟨f, hfT, hfP⟩ := hP (dnc2Tree X) (infinite_dnc2Tree X) (turingReducible_encode_dnc2Tree X)
  exact (isBranch_dnc2Tree_iff.1 hfT).not_computableIn
    (computableIn_bool_iff_turingReducible.2 (hfP.trans hPX))

private theorem computableIn_parityMux {X : Set ℕ} {α : Type*} [Primcodable α]
    {f₀ f₁ : α × ℕ → Bool} (hf₀ : ComputableIn {X.oracle} f₀) (hf₁ : ComputableIn {X.oracle} f₁) :
    ComputableIn {X.oracle} fun q : α × ℕ =>
      if q.2 % 2 = 0 then f₀ (q.1, q.2 / 2) else f₁ (q.1, q.2 / 2) := by
  have hsel : Primrec fun p : Bool × Bool × Bool => if p.1 = true then p.2.1 else p.2.2 :=
    Primrec.ite (Primrec.eq.comp Primrec.fst (Primrec.const true))
      (Primrec.fst.comp Primrec.snd) (Primrec.snd.comp Primrec.snd)
  have hmod : Primrec fun q : α × ℕ => decide (q.2 % 2 = 0) :=
    Primrec.eq.decide.comp (Primrec.nat_mod.comp Primrec.snd (Primrec.const 2)) (Primrec.const 0)
  have harg : ComputableIn {X.oracle} fun q : α × ℕ => (q.1, q.2 / 2) :=
    ComputableIn.fst.pair (Primrec.nat_div.comp Primrec.snd (Primrec.const 2)).computableIn
  exact (hsel.computableIn.comp
    (hmod.computableIn.pair ((hf₀.comp harg).pair (hf₁.comp harg)))).of_eq fun q => by
      by_cases h : q.2 % 2 = 0 <;> simp [h]

private theorem exists_dncBranchTest {X : Set ℕ} {T : Descriptive.tree Bool}
    (hTX : TuringReducible (Encodable.encode '' (T : Set (List Bool))).oracle X.oracle) :
    ∃ ext : List Bool × ℕ → Bool, ComputableIn {X.oracle} ext ∧
      (∀ q : List Bool × ℕ, ext q = true ↔ ∃ τ : List Bool, τ.length = q.2 ∧ q.1 ++ τ ∈ T) ∧
      RecursiveIn {X.oracle} fun σ : List Bool =>
        (Nat.rfind fun k => Part.some (if k % 2 = 0 then !ext (σ ++ [false], k / 2)
          else !ext (σ ++ [true], k / 2))).map (· % 2) := by
  have hTσ : IsSigma X 0 (· ∈ (T : Set (List Bool))) :=
    isSigma_zero_mem_iff_turingReducible_encode_image.2 hTX
  have hlen : IsSigma X 0 fun q : List Bool × ℕ =>
      ∃ τ : List Bool, τ.length = q.2 ∧ q.1 ++ τ ∈ T :=
    isSigma_zero_exists_boolList_length (α := List Bool)
      (hTσ.preimage (Primrec.list_append.comp Primrec.fst Primrec.snd).computableIn)
  obtain ⟨ext, hext_comp, hext⟩ := isSigma_zero_iff.1 hlen
  have hside (b : Bool) : ComputableIn {X.oracle} fun q : List Bool × ℕ => !ext (q.1 ++ [b], q.2) :=
    Primrec.not.computableIn.comp (hext_comp.comp
      ((Primrec.list_concat.comp Primrec.fst (Primrec.const b)).computableIn.pair ComputableIn.snd))
  have htest := computableIn_parityMux (hside false) (hside true)
  have hr := RecursiveIn.rfind
    (p := fun σ k => Part.some
      (if k % 2 = 0 then !ext (σ ++ [false], k / 2) else !ext (σ ++ [true], k / 2)))
    (ComputableIn₂.recursiveIn₂ htest)
  have hmod : Nat.Primrec (· % 2) :=
    Primrec.nat_iff.1 (Primrec.nat_mod.comp Primrec.id (Primrec.const 2))
  exact ⟨ext, hext_comp, hext, (Nat.RecursiveIn.map_primrec hr hmod).of_eq fun n => by
    cases decode (α := List Bool) n <;> simp [Part.map_map, Function.comp_def, encode_nat]⟩

private theorem exists_dncBranchSearch_code {X : Set ℕ} {T : Descriptive.tree Bool}
    (hTX : TuringReducible (Encodable.encode '' (T : Set (List Bool))).oracle X.oracle) :
    ∃ c : Code, ∀ σ : List Bool, (Descriptive.Tree.subAt T σ : Set (List Bool)).Infinite →
      ∀ b : Bool,
        (0 ∈ Code.eval X.oracle c (encode σ) → b = true) ∧
        (1 ∈ Code.eval X.oracle c (encode σ) → b = false) →
        (Descriptive.Tree.subAt T (σ ++ [b]) : Set (List Bool)).Infinite := by
  classical
  obtain ⟨ext, _, hext, hrec⟩ := exists_dncBranchTest (T := T) hTX
  let test : List Bool × ℕ → Bool := fun q =>
    if q.2 % 2 = 0 then !ext (q.1 ++ [false], q.2 / 2) else !ext (q.1 ++ [true], q.2 / 2)
  let φ : List Bool →. ℕ := fun σ => (Nat.rfind fun k => Part.some (test (σ, k))).map (· % 2)
  have hφ_nat : Nat.RecursiveIn {X.oracle}
      fun n => (Part.ofOption (decode (α := List Bool) n)).bind φ := by
    unfold RecursiveIn at hrec
    exact hrec.of_eq fun n => by
      cases decode (α := List Bool) n <;> simp [φ, test, Part.map_map, Function.comp_def]
  obtain ⟨c, hc⟩ := Code.exists_code.1 hφ_nat
  refine ⟨c, fun σ hσ b hb => ?_⟩
  have hφσ : Code.eval X.oracle c (encode σ) = φ σ := by
    rw [hc]; simp only [encodek, Part.coe_some]; exact Part.bind_some σ φ
  rw [hφσ] at hb
  by_contra hfin
  obtain ⟨b', hb'⟩ := Descriptive.Tree.exists_infinite_subAt_concat hσ
  obtain rfl : b' = !b := by cases b <;> cases b' <;> simp_all
  have hfin' : ¬ (Descriptive.Tree.subAt T (σ ++ [b]) : Set (List Bool)).Infinite := hfin
  rw [Descriptive.Tree.infinite_iff_forall_exists_length] at hfin'
  push Not at hfin'
  obtain ⟨m, hm⟩ := hfin'
  have hext_false : ext (σ ++ [b], m) = false := Bool.eq_false_iff.2 fun ht =>
    let ⟨τ, hlenτ, hmemτ⟩ := (hext (σ ++ [b], m)).1 ht
    hm τ ((Descriptive.Tree.mem_subAt T (σ ++ [b]) τ).2 hmemτ) hlenτ
  have hdom : (Nat.rfind (p := fun k => Part.some (test (σ, k)))).Dom :=
    Nat.rfind_dom.2 ⟨if b then 2 * m + 1 else 2 * m,
      by cases b <;> simp [test, hext_false, Nat.mul_add_div],
      fun {k} _ => Part.some_dom (test (σ, k))⟩
  obtain ⟨k, hk⟩ := Part.dom_iff_mem.1 hdom
  have htrue : test (σ, k) = true := by simpa using (Nat.mem_rfind.1 hk).1
  have hinf_other : ext (σ ++ [!b], k / 2) = true := (hext (σ ++ [!b], k / 2)).2 (by
    have := (Descriptive.Tree.infinite_iff_forall_exists_length.1 hb') (k / 2)
    simpa [Descriptive.Tree.mem_subAt, and_comm] using this)
  rcases Nat.mod_two_eq_zero_or_one k with hkmod | hkmod
  · cases b
    · exact Bool.noConfusion (hb.1 ((Part.mem_map_iff _).2 ⟨k, hk, by simp [hkmod]⟩))
    · simp only [test, hkmod, ↓reduceIte, Bool.not_eq_true', Bool.not_true] at htrue hinf_other
      exact absurd (hinf_other.symm.trans htrue) (by decide)
  · cases b
    · simp only [test, hkmod, one_ne_zero, ↓reduceIte, Bool.not_eq_true', Bool.not_false]
        at htrue hinf_other
      exact absurd (hinf_other.symm.trans htrue) (by decide)
    · exact Bool.noConfusion (hb.2 ((Part.mem_map_iff _).2 ⟨k, hk, by simp [hkmod]⟩))

private theorem exists_isBranch_of_isDNC2 {P X : Set ℕ} {f : ℕ → Bool}
    (hf_comp : ComputableIn {P.oracle} f) (hf_dnc : IsDNC2 X f)
    {T : Descriptive.tree Bool} (hT : (T : Set (List Bool)).Infinite)
    (hTX : TuringReducible (Encodable.encode '' (T : Set (List Bool))).oracle X.oracle) :
    ∃ g : ℕ → Bool, Descriptive.Tree.IsBranch T g ∧
      TuringReducible ({n | g n = true}).oracle P.oracle := by
  obtain ⟨c, hc⟩ := exists_dncBranchSearch_code hTX
  let choice : List Bool → Bool := fun σ => f (c.haltingIndex (encode σ))
  have hchoice : ComputableIn {P.oracle} choice :=
    hf_comp.comp ((Code.primrec₂_haltingIndex.comp (Primrec.const c) Primrec.encode).computableIn)
  have hchoice_ok : ∀ σ, (Descriptive.Tree.subAt T σ : Set (List Bool)).Infinite →
      (Descriptive.Tree.subAt T (σ ++ [choice σ]) : Set (List Bool)).Infinite := by
    intro σ hσ
    have hne := isDNC2_iff.1 hf_dnc (c.fixInput (encode σ))
    have hcode : encode (c.fixInput (encode σ)) = c.haltingIndex (encode σ) := by
      rw [← Code.ofNat_haltingIndex, encode_ofNat]
    rw [Code.eval_fixInput, hcode] at hne
    refine hc σ hσ (choice σ) ⟨fun h0 => ?_, fun h1 => ?_⟩
    · cases h : choice σ
      · exact False.elim (hne ((Part.eq_some_iff.2 h0).trans (by simp [choice, h])))
      · rfl
    · cases h : choice σ
      · rfl
      · exact False.elim (hne ((Part.eq_some_iff.2 h1).trans (by simp [choice, h])))
  let p : ℕ → List Bool := Nat.rec [] fun _ σ => σ ++ [choice σ]
  have hp_comp : ComputableIn {P.oracle} p :=
    ComputableIn.nat_rec (h := fun (_ : ℕ) (q : ℕ × List Bool) => q.2 ++ [choice q.2])
      ComputableIn.id (ComputableIn.const [])
      (Primrec.list_concat.computableIn.comp
        ((ComputableIn.snd.comp ComputableIn.snd).pair
          (hchoice.comp (ComputableIn.snd.comp ComputableIn.snd))))
  let g : ℕ → Bool := fun n => choice (p n)
  have hinv : ∀ n, (Descriptive.Tree.subAt T (p n) : Set (List Bool)).Infinite ∧
      p n = Descriptive.Tree.initialSegment g n := by
    intro n
    induction n with
    | zero => exact ⟨by simpa [p] using hT, (Descriptive.Tree.initialSegment_zero g).symm⟩
    | succ n ih =>
      exact ⟨hchoice_ok (p n) ih.1,
        by simp [p, ih.2, g, Descriptive.Tree.initialSegment_succ]⟩
  refine ⟨g, Descriptive.Tree.isBranch_iff.2 fun n => ?_,
    computableIn_bool_iff_turingReducible.1 (hchoice.comp hp_comp)⟩
  obtain ⟨τ, hτ⟩ := (hinv n).1.nonempty
  rw [← (hinv n).2]
  exact Descriptive.Tree.mem_of_append ((Descriptive.Tree.mem_subAt T (p n) τ).1 hτ)

/-- `P` has PA degree over `X` if and only if `P` computes a 2-valued `X`-DNC function
[DM, Thm. 2.8.25]. -/
theorem isPAOver_iff_exists_computableIn_isDNC2 {P X : Set ℕ} :
    IsPAOver P X ↔ ∃ f : ℕ → Bool, ComputableIn {P.oracle} f ∧ IsDNC2 X f := by
  constructor
  · intro hP
    obtain ⟨f, hfT, hfP⟩ :=
      hP (dnc2Tree X) (infinite_dnc2Tree X) (turingReducible_encode_dnc2Tree X)
    exact ⟨f, computableIn_bool_iff_turingReducible.2 hfP, isBranch_dnc2Tree_iff.1 hfT⟩
  · rintro ⟨f, hf_comp, hf_dnc⟩ T hT hTX
    exact exists_isBranch_of_isDNC2 hf_comp hf_dnc hT hTX

private def extensionTree (X : Set ℕ) (c : Code) : Descriptive.tree Bool where
  val := {σ : List Bool | ∀ (x : ℕ) (hx : x < σ.length) (d : Code.Halt),
    Code.evaln (Code.setAnswers X) σ.length c x = some d → d.output = encode σ[x]}
  property := by
    rintro σ a hmem x hx d hd
    have hx' : x < (σ ++ [a]).length := by simp; omega
    have hd' := Code.evaln_mono (by simp : σ.length ≤ (σ ++ [a]).length) hd
    simpa [List.getElem_append_left hx] using hmem x hx' d hd'

private theorem mem_extensionTree_iff {X : Set ℕ} {c : Code} {σ : List Bool} :
    σ ∈ extensionTree X c ↔ ∀ (x : ℕ) (hx : x < σ.length) (d : Code.Halt),
      Code.evaln (Code.setAnswers X) σ.length c x = some d → d.output = encode σ[x] :=
  Iff.rfl

private theorem isSigma_zero_mem_extensionTree (X : Set ℕ) (c : Code) :
    IsSigma X 0 (· ∈ (extensionTree X c : Set (List Bool))) := by
  let check : Option Code.Halt × ℕ → Bool := fun p =>
    Option.casesOn p.1 true fun d => d.output == p.2
  have hcheck : Primrec check :=
    Primrec.option_casesOn Primrec.fst (Primrec.const true)
      (Primrec₂.mk (Primrec.beq.comp
        (Code.Halt.primrec_output.comp Primrec.snd) (Primrec.snd.comp Primrec.fst)))
  have hev : ComputableIn {X.oracle} fun q : List Bool × ℕ =>
      Code.evaln (Code.setAnswers X) q.1.length c q.2 :=
    (computableIn_evaln_setAnswers X).comp
      ((Primrec.list_length.comp Primrec.fst).computableIn.pair
        ((ComputableIn.const c).pair ComputableIn.snd))
  have henc : Primrec fun q : List Bool × ℕ => encode (q.1[q.2]?.getD false) :=
    Primrec.encode.comp (Primrec.option_getD.comp
      (Primrec.list_getElem?.comp Primrec.fst Primrec.snd) (Primrec.const false))
  have hpred : IsSigma X 0 fun q : List Bool × ℕ =>
      ∀ d : Code.Halt, Code.evaln (Code.setAnswers X) q.1.length c q.2 = some d →
        d.output = encode (q.1[q.2]?.getD false) := by
    refine isSigma_zero_iff.2
      ⟨_, hcheck.computableIn.comp (hev.pair henc.computableIn), fun q => ?_⟩
    cases Code.evaln (Code.setAnswers X) q.1.length c q.2 <;> simp [check]
  refine (hpred.forall_lt Primrec.list_length.computableIn).of_eq fun σ => ?_
  rw [SetLike.mem_coe, mem_extensionTree_iff]
  exact forall₂_congr fun x hx => by simp [List.getElem?_eq_getElem hx]

private theorem isPAOver_imp_forall_recursiveIn_exists_extension {P X : Set ℕ} (hP : IsPAOver P X)
    {φ : ℕ →. Bool} (hφ : RecursiveIn {X.oracle} φ) :
    ∃ g : ℕ → Bool, ComputableIn {P.oracle} g ∧ ∀ x b, b ∈ φ x → g x = b := by
  classical
  have hnat : Nat.RecursiveIn {X.oracle} fun n => (φ n).map encode :=
    RecursiveIn.iff_nat_map_encode.1 hφ
  obtain ⟨c, hc⟩ := Code.exists_code.1 hnat
  have hTinf : (extensionTree X c : Set (List Bool)).Infinite := by
    let g₀ : ℕ → Bool := fun x => if h : (φ x).Dom then (φ x).get h else false
    refine Descriptive.Tree.infinite_iff_forall_exists_length.2 fun n =>
      ⟨Descriptive.Tree.initialSegment g₀ n, ?_, Descriptive.Tree.length_initialSegment g₀ n⟩
    intro x hx d hd
    have hmem : d.output ∈ Code.eval X.oracle c x := Code.evaln_sound hd (by simp)
    rw [hc] at hmem
    obtain ⟨b, hbφ, hbout⟩ := (Part.mem_map_iff _).1 hmem
    have hdom : (φ x).Dom := Part.dom_iff_mem.2 ⟨b, hbφ⟩
    have hg₀ : g₀ x = b := by
      simp only [g₀, dite_eq_left hdom]
      exact Part.get_eq_of_mem hbφ hdom
    simp only [Descriptive.Tree.initialSegment_def, List.getElem_ofFn, hg₀, hbout]
  have hTX :
      TuringReducible (Encodable.encode '' (extensionTree X c : Set (List Bool))).oracle
        X.oracle :=
    isSigma_zero_mem_iff_turingReducible_encode_image.1 (isSigma_zero_mem_extensionTree X c)
  obtain ⟨g, hgT, hgP⟩ := hP (extensionTree X c) hTinf hTX
  refine ⟨g, computableIn_bool_iff_turingReducible.2 hgP, fun x b hb => ?_⟩
  have hmem : encode b ∈ Code.eval X.oracle c x := hc ▸ (Part.mem_map_iff _).2 ⟨b, hb, rfl⟩
  obtain ⟨k, d, hd, hdout⟩ :=
    Code.exists_evaln_eq_some_of_mem_eval (σ := Code.setAnswers X) (by simp) hmem
  let n := max k (x + 1)
  have hlt : x < (Descriptive.Tree.initialSegment g n).length := by
    rw [Descriptive.Tree.length_initialSegment]
    exact Nat.lt_of_lt_of_le (Nat.lt_succ_self x) (le_max_right _ _)
  have hd' : Code.evaln (Code.setAnswers X) (Descriptive.Tree.initialSegment g n).length c x =
      some d := by
    rw [Descriptive.Tree.length_initialSegment]
    exact Code.evaln_mono (le_max_left _ _) hd
  have heq := (Descriptive.Tree.isBranch_iff.1 hgT n) x hlt d hd'
  simp only [Descriptive.Tree.initialSegment_def, List.getElem_ofFn] at heq
  exact encode_injective (heq.symm.trans hdout)

/-- `P` has PA degree over `X` if and only if `P` computes a total extension of every 2-valued
partial `X`-computable function [DM, Prop. 2.8.14, Thm. 2.8.25]. -/
theorem isPAOver_iff_forall_recursiveIn_exists_extension {P X : Set ℕ} :
    IsPAOver P X ↔ ∀ φ : ℕ →. Bool, RecursiveIn {X.oracle} φ →
      ∃ g : ℕ → Bool, ComputableIn {P.oracle} g ∧ ∀ x b, b ∈ φ x → g x = b := by
  refine ⟨fun hP _ hφ => isPAOver_imp_forall_recursiveIn_exists_extension hP hφ, fun h => ?_⟩
  let dec : ℕ → Option Bool :=
    fun y => if y = 0 then some true else if y = 1 then some false else none
  have hdec : Partrec fun y : ℕ => (Part.ofOption (dec y)).map encode :=
    (Computable.ofOption (Primrec.ite (Primrec.eq.comp Primrec.id (Primrec.const 0))
      (Primrec.const (some true))
      (Primrec.ite (Primrec.eq.comp Primrec.id (Primrec.const 1))
        (Primrec.const (some false)) (Primrec.const none))).to_comp).map
      (Primrec.encode.comp Primrec.snd).to_comp.to₂
  let φ : ℕ →. Bool := fun e => (Code.eval X.oracle (ofNat Code e) e).bind (Part.ofOption ∘ dec)
  have hφ : RecursiveIn {X.oracle} φ := by
    have hev : Nat.RecursiveIn {X.oracle} fun e : ℕ => Code.eval X.oracle (ofNat Code e) e := by
      have hev' : RecursiveIn {X.oracle} fun e : ℕ => Code.eval X.oracle (ofNat Code e) e := by
        rw [X.oracle_eq_indicator]
        exact (Code.recursiveIn₂_eval (X.indicator 1)).comp
          ((Primrec.ofNat Code).pair Primrec.id).computableIn
      exact (RecursiveIn.iff_nat_map_encode.1 hev').of_eq fun _ =>
        Part.map_id' (fun m => encode_nat m) _
    refine RecursiveIn.iff_nat_map_encode.2
      (((Partrec.nat_iff.1 hdec).recursiveIn.comp hev).of_eq fun e => ?_)
    simp [φ, Part.map_bind]
  obtain ⟨g, hg_comp, hg_ext⟩ := h φ hφ
  refine isPAOver_iff_exists_computableIn_isDNC2.2 ⟨g, hg_comp, fun c hc => ?_⟩
  rw [← Code.encodeCode_eq] at hc
  cases hg : g (encode c)
  · have hmem : true ∈ φ (encode c) := by simp [φ, hc, hg, dec]
    exact Bool.noConfusion (hg.symm.trans (hg_ext (encode c) true hmem))
  · have hmem : false ∈ φ (encode c) := by simp [φ, hc, hg, dec]
    exact Bool.noConfusion (hg.symm.trans (hg_ext (encode c) false hmem))

private theorem isPAOver_imp_forall_isPi_one_select {P X : Set ℕ} (hP : IsPAOver P X)
    {p₀ p₁ : ℕ → Prop} (hp₀ : IsPi X 1 p₀) (hp₁ : IsPi X 1 p₁) (hcov : ∀ n, p₀ n ∨ p₁ n) :
    ∃ h : ℕ → Bool, ComputableIn {P.oracle} h ∧ ∀ n, if h n then p₁ n else p₀ n := by
  obtain ⟨b₀, hb₀, heq₀⟩ := isSigma_one_iff.1 (isSigma_not_iff.2 hp₀)
  obtain ⟨b₁, hb₁, heq₁⟩ := isSigma_one_iff.1 (isSigma_not_iff.2 hp₁)
  let test : ℕ × ℕ → Bool := fun q =>
    if q.2 % 2 = 0 then b₁ (q.1, q.2 / 2) else b₀ (q.1, q.2 / 2)
  let φ : ℕ →. Bool := fun n =>
    (Nat.rfind fun k => Part.some (test (n, k))).map fun k => decide (k % 2 = 1)
  have hφ : RecursiveIn {X.oracle} φ := by
    have hr := RecursiveIn.rfind (p := fun n k => Part.some (test (n, k)))
      (ComputableIn₂.recursiveIn₂ (computableIn_parityMux hb₁ hb₀))
    have hdec : Nat.Primrec fun k => encode (decide (k % 2 = 1)) :=
      Primrec.nat_iff.1 (Primrec.encode.comp
        (Primrec.eq.decide.comp (Primrec.nat_mod.comp Primrec.id (Primrec.const 2))
          (Primrec.const 1)))
    exact RecursiveIn.iff_nat_map_encode.2 ((Nat.RecursiveIn.map_primrec hr hdec).of_eq fun n => by
      simp [φ, Part.map_map, Function.comp_def])
  obtain ⟨h, hh_comp, hh_ext⟩ := isPAOver_imp_forall_recursiveIn_exists_extension hP hφ
  refine ⟨h, hh_comp, fun n => ?_⟩
  cases hn : h n
  · by_contra hnp0
    obtain ⟨m, hm⟩ := (heq₀ n).1 hnp0
    obtain ⟨k, hk⟩ := Part.dom_iff_mem.1 (Nat.rfind_dom.2
      ⟨2 * m + 1, by simp [test, hm, Nat.mul_add_div], fun {k} _ => Part.some_dom (test (n, k))⟩)
    have hspec : test (n, k) = true := by simpa using (Nat.mem_rfind.1 hk).1
    rcases Nat.mod_two_eq_zero_or_one k with hkmod | hkmod
    · exact (heq₁ n).2 ⟨k / 2, by simpa [test, hkmod] using hspec⟩ ((hcov n).resolve_left hnp0)
    · exact Bool.noConfusion
        (hn.symm.trans (hh_ext n true ((Part.mem_map_iff _).2 ⟨k, hk, by simp [hkmod]⟩)))
  · by_contra hnp1
    obtain ⟨m, hm⟩ := (heq₁ n).1 hnp1
    obtain ⟨k, hk⟩ := Part.dom_iff_mem.1 (Nat.rfind_dom.2
      ⟨2 * m, by simp [test, hm], fun {k} _ => Part.some_dom (test (n, k))⟩)
    have hspec : test (n, k) = true := by simpa using (Nat.mem_rfind.1 hk).1
    rcases Nat.mod_two_eq_zero_or_one k with hkmod | hkmod
    · exact Bool.noConfusion
        (hn.symm.trans (hh_ext n false ((Part.mem_map_iff _).2 ⟨k, hk, by simp [hkmod]⟩)))
    · exact (heq₀ n).2 ⟨k / 2, by simpa [test, hkmod] using hspec⟩ ((hcov n).resolve_right hnp1)

private theorem isSigma_one_mem_recursiveIn_bool {X : Set ℕ} {φ : ℕ →. Bool}
    (hφ : RecursiveIn {X.oracle} φ) (b : Bool) : IsSigma X 1 fun n => b ∈ φ n := by
  have hnat := RecursiveIn.iff_nat_map_encode.1 hφ
  obtain ⟨c, hc⟩ := Code.exists_code.1 hnat
  let check : Option Code.Halt → Bool :=
    fun o => Option.casesOn o false fun d => d.output == encode b
  have hcheck : Primrec check :=
    Primrec.option_casesOn Primrec.id (Primrec.const false)
      (Primrec₂.mk (Primrec.beq.comp
        (Code.Halt.primrec_output.comp Primrec.snd) (Primrec.const (encode b))))
  have hev : ComputableIn {X.oracle} fun p : ℕ × ℕ =>
      check (Code.evaln (Code.setAnswers X) p.2 c p.1) :=
    hcheck.computableIn.comp ((computableIn_evaln_setAnswers X).comp
      (ComputableIn.snd.pair ((ComputableIn.const c).pair ComputableIn.fst)))
  refine isSigma_one_iff.2 ⟨_, hev, fun n => ?_⟩
  constructor
  · intro hmem
    have hmem' : encode b ∈ Code.eval X.oracle c n :=
      hc ▸ (Part.mem_map_iff _).2 ⟨b, hmem, rfl⟩
    obtain ⟨k, d, hd, hdout⟩ :=
      Code.exists_evaln_eq_some_of_mem_eval (σ := Code.setAnswers X) (by simp) hmem'
    exact ⟨k, by simp [check, hd, hdout]⟩
  · rintro ⟨k, hk⟩
    cases hrun : Code.evaln (Code.setAnswers X) k c n with
    | none => simp [check, hrun] at hk
    | some d =>
      have hdout : d.output = encode b := by simpa [check, hrun] using hk
      have hmem' : d.output ∈ Code.eval X.oracle c n := Code.evaln_sound hrun (by simp)
      rw [hc, hdout] at hmem'
      obtain ⟨b', hbφ, hbeq⟩ := (Part.mem_map_iff _).1 hmem'
      exact encode_injective hbeq ▸ hbφ

/-- `P` has PA degree over `X` if and only if `P` uniformly selects a true disjunct from every
covering pair of `Π⁰₁(X)` predicates [DM, Thm. 2.8.25]. -/
theorem isPAOver_iff_forall_isPi_one_select {P X : Set ℕ} :
    IsPAOver P X ↔ ∀ p₀ p₁ : ℕ → Prop, IsPi X 1 p₀ → IsPi X 1 p₁ → (∀ n, p₀ n ∨ p₁ n) →
      ∃ h : ℕ → Bool, ComputableIn {P.oracle} h ∧ ∀ n, if h n then p₁ n else p₀ n := by
  refine ⟨fun hP _ _ hp₀ hp₁ hcov => isPAOver_imp_forall_isPi_one_select hP hp₀ hp₁ hcov,
    fun hsel => isPAOver_iff_forall_recursiveIn_exists_extension.2 fun φ hφ => ?_⟩
  have hcov : ∀ n, ¬ (true ∈ φ n) ∨ ¬ (false ∈ φ n) := fun n => by
    by_cases ht : true ∈ φ n
    · exact Or.inr fun hf => Bool.noConfusion (Part.mem_unique ht hf)
    · exact Or.inl ht
  obtain ⟨h, hh_comp, hh⟩ := hsel (fun n => ¬ true ∈ φ n) (fun n => ¬ false ∈ φ n)
    (isPi_not_iff.2 (isSigma_one_mem_recursiveIn_bool hφ true))
    (isPi_not_iff.2 (isSigma_one_mem_recursiveIn_bool hφ false)) hcov
  refine ⟨h, hh_comp, fun x b hb => ?_⟩
  have hx := hh x
  cases b <;> cases hbx : h x <;> simp_all

/-- Every Turing jump `X.jump` has PA degree over `X`. -/
theorem isPAOver_jump (X : Set ℕ) : IsPAOver X.jump X := by
  let check : Option Code.Halt → Bool := fun o => Option.casesOn o false fun d => d.output == 0
  have hcheck : Primrec check :=
    Primrec.option_casesOn Primrec.id (Primrec.const false)
      (Primrec₂.mk (Primrec.beq.comp
        (Code.Halt.primrec_output.comp Primrec.snd) (Primrec.const 0)))
  have hev : ComputableIn {X.oracle} fun p : ℕ × ℕ =>
      check (Code.evaln (Code.setAnswers X) p.2 (ofNat Code p.1) p.1) :=
    hcheck.computableIn.comp ((computableIn_evaln_setAnswers X).comp
      (ComputableIn.snd.pair
        (((Primrec.ofNat Code).computableIn.comp ComputableIn.fst).pair ComputableIn.fst)))
  have hs1 : IsSigma X 1 fun e : ℕ => Code.eval X.oracle (ofNat Code e) e = Part.some 0 := by
    refine isSigma_one_iff.2 ⟨_, hev, fun e => ?_⟩
    constructor
    · intro heq
      obtain ⟨k, d, hd, hdout⟩ := Code.exists_evaln_eq_some_of_mem_eval (σ := Code.setAnswers X)
        (by simp) (heq ▸ Part.mem_some 0)
      exact ⟨k, by simp [check, hd, hdout]⟩
    · rintro ⟨k, hk⟩
      cases hrun : Code.evaln (Code.setAnswers X) k (ofNat Code e) e with
      | none => simp [check, hrun] at hk
      | some d =>
        have hdout : d.output = 0 := by simpa [check, hrun] using hk
        exact Part.eq_some_iff.2 (hdout ▸ Code.evaln_sound hrun (by simp))
  have hs0 : IsSigma X.jump 0 fun e : ℕ => Code.eval X.oracle (ofNat Code e) e = Part.some 0 :=
    isDelta_one_iff_isSigma_zero.1 (isDelta_two_iff_isDelta_one_jump.1 hs1.delta_succ)
  obtain ⟨f, hf_comp, hf⟩ := isSigma_zero_iff.1 hs0
  refine isPAOver_iff_exists_computableIn_isDNC2.2 ⟨f, hf_comp, fun c hc => ?_⟩
  rw [← Code.encodeCode_eq] at hc
  by_cases h0 : Code.eval X.oracle c (encode c) = Part.some 0
  · have hft : f (encode c) = true := (hf (encode c)).2 (by simpa using h0)
    simp only [hft, ↓reduceIte] at hc
    exact absurd (Part.some_inj.1 (h0.symm.trans hc)) (by decide)
  · have hff : f (encode c) = false :=
      Bool.eq_false_iff.2 fun h => h0 (by simpa using (hf (encode c)).1 h)
    simp only [hff, Bool.false_eq_true, ↓reduceIte] at hc
    exact h0 hc

/-- Existence of a PA degree over `X` that is low relative to `X`. -/
theorem exists_low_isPAOver (X : Set ℕ) :
    ∃ P : Set ℕ, IsPAOver P X ∧ TuringReducible (P.join X).jump.oracle X.jump.oracle := by
  obtain ⟨f, hfT, hfj⟩ :=
    low_basis_theorem X (dnc2Tree X) (infinite_dnc2Tree X) (turingReducible_encode_dnc2Tree X)
  refine ⟨{n | f n = true}, ?_, hfj⟩
  exact isPAOver_iff_exists_computableIn_isDNC2.2
    ⟨f, computableIn_bool_iff_turingReducible.2 .rfl, isBranch_dnc2Tree_iff.1 hfT⟩

/-- Existence of a low PA degree over `∅`. -/
theorem exists_low_isPAOver_empty : ∃ P : Set ℕ, P.Low ∧ IsPAOver P ∅ := by
  obtain ⟨P, hPA, hlow⟩ := exists_low_isPAOver ∅
  exact ⟨P, Set.low_iff_jump_turingReducible.2
    ((Set.turingReducible_jump_jump Set.turingReducible_join_left).trans hlow), hPA⟩

end TauCeti.SecondOrderArithmetic
