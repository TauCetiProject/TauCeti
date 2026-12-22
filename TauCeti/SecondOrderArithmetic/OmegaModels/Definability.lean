/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Computability.Hierarchy.Basic
public import TauCeti.Computability.Jump.Basic
public import TauCeti.Computability.SingleOracle.Code
public import TauCeti.SecondOrderArithmetic.Subsystems.Basic
import Mathlib.Logic.Godel.GodelBetaFunction
import Mathlib.Tactic.FinCases
import TauCeti.Computability.Hierarchy.Closure
import TauCeti.Computability.Hierarchy.One
import TauCeti.Computability.Primrec.List
import TauCeti.Computability.SingleOracle.Trace
import TauCeti.ModelTheory.Semantics
import TauCeti.SecondOrderArithmetic.Syntax.Prenex

/-!
# Definability bridge for `ω`-models of second-order arithmetic

This file connects syntactic `L₂`-formulas realized in an `ω`-model `M : SecondOrder.Model ℕ`
(with the standard arithmetic `L2.instCompatibleArithNat`) to the quantifier-defined arithmetical
hierarchy `TauCeti.ArithmeticalHierarchy` and single-oracle programs `TauCeti.Oracle.Single.Code`:

* **Soundness:** every `L₂`-term evaluates primitive recursively on `Fin n → ℕ`
  (`TauCeti.SecondOrderArithmetic.L2.primrec_realize_term`), every `Σ⁰₀` formula defines a `Σ⁰₀(Y)`
  predicate whenever all its set parameters Turing-reduce to `Y`, every `Σ⁰ₖ` (respectively `Π⁰ₖ`)
  formula defines a `Σ⁰ₖ(Y)` (respectively `Π⁰ₖ(Y)`) predicate, and every arithmetical formula
  defines a `Σ⁰ₖ(Y)` predicate for some `k`.
* **Uniform `Σ⁰₁` halting formula:** `TauCeti.SecondOrderArithmetic.evalDomFormula` encodes
  valid finite computation traces (`TauCeti.Oracle.Single.Code.ValidTrace`) via Gödel's
  `β`-function as a single `Σ⁰₁` formula of `L₂` expressing `(Code.eval Y.oracle (ofNat Code e)
  x).Dom` uniformly in `e`, `x`, and `Y`.
* **Exact characterizations and comprehension corollaries:** relative to any `Y : CodedSet M`,
  the `Σ⁰₁(Y)`, `Π⁰₁(Y)`, and Turing-reducible (`Δ⁰₁(Y)`) sets coincide with the sets definable
  in `M` by `Σ⁰₁`, `Π⁰₁`, and `Δ⁰₁` formulas with set parameter `Y`. Consequently, any `ω`-model
  of `delta01CA` is closed downward under Turing reducibility, and any `ω`-model of `sigma0kCA 1`
  is closed under the Turing jump.

## References

* S. G. Simpson, *Subsystems of Second Order Arithmetic*, 2nd ed., Perspectives in Logic,
  Cambridge University Press, 2009, §II.1.6.
-/

public section

open FirstOrder.Language (Term)
open TauCeti.Oracle.Single TauCeti.ArithmeticalHierarchy
open scoped FirstOrder TauCeti.SecondOrder TauCeti.SecondOrderArithmetic.L2

namespace TauCeti.SecondOrderArithmetic.L2

/-- Evaluating a closed-in-free-variables `L₂`-term on `Fin n → ℕ` under standard arithmetic is
primitive recursive. -/
theorem primrec_realize_term {n : ℕ} (t : L2.Term (Empty ⊕ Fin n)) :
    Primrec (fun xs : Fin n → ℕ => t.realize (Sum.elim Empty.elim xs)) := by
  induction t with
  | var v =>
    rcases v with e | i
    · exact e.elim
    · exact Primrec.fin_app.comp Primrec.id (Primrec.const i)
  | func f ts ih =>
    cases f with
    | zero =>
      exact (Primrec.const 0).of_eq fun xs => (CompatibleArith.funMap_zero (M := ℕ) _).symm
    | one =>
      exact (Primrec.const 1).of_eq fun xs => (CompatibleArith.funMap_one (M := ℕ) _).symm
    | add =>
      exact (Primrec.nat_add.comp (ih 0) (ih 1)).of_eq fun xs => by
        exact (CompatibleArith.funMap_add (M := ℕ) fun i => (ts i).realize _).symm
    | mul =>
      exact (Primrec.nat_mul.comp (ih 0) (ih 1)).of_eq fun xs => by
        exact (CompatibleArith.funMap_mul (M := ℕ) fun i => (ts i).realize _).symm

end TauCeti.SecondOrderArithmetic.L2

namespace TauCeti.SecondOrder.BoundedFormula

open TauCeti.SecondOrderArithmetic

section Soundness

variable {M : SecondOrder.Model ℕ} {n s : ℕ} {Xs : Fin s → CodedSet M} {Y : Set ℕ}

/-- Every `Σ⁰₀` formula of `L₂` realized in an `ω`-model defines a `Σ⁰₀(Y)` predicate whenever
each set parameter Turing-reduces to `Y`. -/
theorem IsSigma00.isSigma_zero_realize {φ : BareFormula L2 n s} (hφ : φ.IsSigma00)
    (hY : ∀ j : Fin s, TuringReducible (Xs j : Set ℕ).oracle Y.oracle) :
    IsSigma Y 0 (fun xs : Fin n → ℕ => φ.Realize M xs Xs) := by
  induction hφ with
  | falsum => exact isSigma_zero_iff.2 ⟨fun _ => false, ComputableIn.const false, by simp⟩
  | equal t₁ t₂ =>
    exact ((isSigma_zero_empty_iff_computablePred.2
      (Primrec.eq.comp (L2.primrec_realize_term t₁) (L2.primrec_realize_term t₂)).computablePred
      ).of_empty (Z := Y)).of_eq fun xs => by simp [BareFormula.Realize]
  | rel R ts =>
    cases R
    have hlt := (isSigma_zero_empty_iff_computablePred.2
      (Primrec.nat_lt.comp (L2.primrec_realize_term (ts 0))
        (L2.primrec_realize_term (ts 1))).computablePred).of_empty (Z := Y)
    exact hlt.of_eq fun xs =>
      (L2.CompatibleArith.relMap_lt (M := ℕ) fun i => (ts i).realize (Sum.elim Empty.elim xs)).symm
      |>.trans (realize_rel L2Rel.lt ts).symm
  | mem t X =>
    rcases X with e | j
    · exact e.elim
    · exact ((isSigma_zero_mem_iff_turingReducible.2 (hY j)).preimage
        (L2.primrec_realize_term t).computableIn).of_eq fun xs => by simp [BareFormula.Realize]
  | imp _ _ ih₁ ih₂ =>
    exact (IsSigma.imp (isPi_zero_iff.2 (ih₁ hY)) (ih₂ hY)).of_eq fun xs => by
      simp [BareFormula.Realize]
  | allLtN t _ ih =>
    exact (((ih hY).preimage Primrec.fin_snoc.computableIn).forall_lt
      (L2.primrec_realize_term t).computableIn).of_eq fun xs => by
        simp [BareFormula.Realize, L2.realize_allLtN, L2.lt_iff]

private theorem IsArithLevel.isArith_realize {b : Bool} {k : ℕ} {φ : BareFormula L2 n s}
    (hφ : φ.IsArithLevel b k)
    (hY : ∀ j : Fin s, TuringReducible (Xs j : Set ℕ).oracle Y.oracle) :
    (if b then IsSigma Y k else IsPi Y k)
      (fun xs : Fin n → ℕ => φ.Realize M xs Xs) := by
  induction hφ with
  | @sigma00 b _ _ _ h =>
    cases b
    · simpa using isPi_zero_iff.2 (h.isSigma_zero_realize hY)
    · simpa using h.isSigma_zero_realize hY
  | @lift b _ _ _ _ _ ih =>
    cases b
    · simpa using (ih hY).pi_succ
    · simpa using (ih hY).sigma_succ
  | exN _ ih =>
    exact (((ih hY).preimage Primrec.fin_snoc.computableIn).exists_nat).of_eq fun xs => by
      simp [BareFormula.Realize]
  | allN _ ih =>
    exact (((ih hY).preimage Primrec.fin_snoc.computableIn).forall_nat).of_eq fun xs => by
      simp [BareFormula.Realize]

/-- Every `Σ⁰ₖ` formula of `L₂` realized in an `ω`-model defines a `Σ⁰ₖ(Y)` predicate whenever
each set parameter Turing-reduces to `Y`. -/
theorem IsArithLevel.isSigma_realize {k : ℕ} {φ : BareFormula L2 n s} (hφ : φ.IsSigma0 k)
    (hY : ∀ j : Fin s, TuringReducible (Xs j : Set ℕ).oracle Y.oracle) :
    IsSigma Y k (fun xs : Fin n → ℕ => φ.Realize M xs Xs) := by
  simpa using hφ.isArith_realize hY

/-- Every `Π⁰ₖ` formula of `L₂` realized in an `ω`-model defines a `Π⁰ₖ(Y)` predicate whenever
each set parameter Turing-reduces to `Y`. -/
theorem IsArithLevel.isPi_realize {k : ℕ} {φ : BareFormula L2 n s} (hφ : φ.IsPi0 k)
    (hY : ∀ j : Fin s, TuringReducible (Xs j : Set ℕ).oracle Y.oracle) :
    IsPi Y k (fun xs : Fin n → ℕ => φ.Realize M xs Xs) := by
  simpa using hφ.isArith_realize hY

/-- Specialization of `IsArithLevel.isSigma_realize` to the last bound number variable with
fixed preceding number parameters `ρ`. -/
theorem IsArithLevel.isSigma_realize_snoc {k : ℕ} {φ : BareFormula L2 (n + 1) s}
    (hφ : φ.IsSigma0 k) (ρ : Fin n → ℕ)
    (hY : ∀ j : Fin s, TuringReducible (Xs j : Set ℕ).oracle Y.oracle) :
    IsSigma Y k (fun x : ℕ => φ.Realize M (Fin.snoc ρ x) Xs) :=
  (hφ.isSigma_realize hY).preimage
    (Primrec.fin_snoc.comp (Primrec.const ρ) Primrec.id).computableIn

/-- Specialization of `IsArithLevel.isPi_realize` to the last bound number variable with fixed
preceding number parameters `ρ`. -/
theorem IsArithLevel.isPi_realize_snoc {k : ℕ} {φ : BareFormula L2 (n + 1) s}
    (hφ : φ.IsPi0 k) (ρ : Fin n → ℕ)
    (hY : ∀ j : Fin s, TuringReducible (Xs j : Set ℕ).oracle Y.oracle) :
    IsPi Y k (fun x : ℕ => φ.Realize M (Fin.snoc ρ x) Xs) :=
  (hφ.isPi_realize hY).preimage
    (Primrec.fin_snoc.comp (Primrec.const ρ) Primrec.id).computableIn

/-- Every arithmetical formula of `L₂` realized in an `ω`-model defines a `Σ⁰ₖ(Y)` predicate for
some `k` whenever each set parameter Turing-reduces to `Y`. -/
theorem IsSetQF.exists_isSigma_realize {φ : BareFormula L2 n s} (hφ : φ.IsArithmetical)
    (hY : ∀ j : Fin s, TuringReducible (Xs j : Set ℕ).oracle Y.oracle) :
    ∃ k : ℕ, IsSigma Y k (fun xs : Fin n → ℕ => φ.Realize M xs Xs) :=
  ⟨φ.prenexLevel, (hφ.isSigma0_toPrenex.isSigma_realize hY).of_eq fun _ => by
    simp [BareFormula.Realize]⟩

/-- Specialization of `IsSetQF.exists_isSigma_realize` to the last bound number variable with
fixed preceding number parameters `ρ`. -/
theorem IsSetQF.exists_isSigma_realize_snoc {φ : BareFormula L2 (n + 1) s}
    (hφ : φ.IsArithmetical) (ρ : Fin n → ℕ)
    (hY : ∀ j : Fin s, TuringReducible (Xs j : Set ℕ).oracle Y.oracle) :
    ∃ k : ℕ, IsSigma Y k (fun x : ℕ => φ.Realize M (Fin.snoc ρ x) Xs) :=
  let ⟨k, hk⟩ := hφ.exists_isSigma_realize hY
  ⟨k, hk.preimage (Primrec.fin_snoc.comp (Primrec.const ρ) Primrec.id).computableIn⟩

end Soundness

end TauCeti.SecondOrder.BoundedFormula

namespace TauCeti.SecondOrderArithmetic

open TauCeti.SecondOrder

section TraceEncoding

private abbrev lift1 {n : ℕ} (t : L2.Term (Empty ⊕ Fin n)) : L2.Term (Empty ⊕ Fin (n + 1)) :=
  t.liftAt 1 n

private abbrev eqF {n s : ℕ} (t₁ t₂ : L2.Term (Empty ⊕ Fin n)) : BareFormula L2 n s :=
  BoundedFormula.equal t₁ t₂

/-- `Σ⁰₀` formula expressing Mathlib's pairing equation `Nat.pair a b = z`. -/
private def natPairFormula {n s : ℕ} (a b z : L2.Term (Empty ⊕ Fin n)) : BareFormula L2 n s :=
  (L2.ltFormula a b ⊓ eqF z (b * b + a)) ⊔ (L2.leFormula b a ⊓ eqF z (a * a + a + b))

@[simp] private theorem isSigma00_natPairFormula {n s : ℕ} (a b z : L2.Term (Empty ⊕ Fin n)) :
    (natPairFormula (s := s) a b z).IsSigma00 := by
  simp [natPairFormula, eqF]

@[simp] private theorem realize_natPairFormula {M : SecondOrder.Model ℕ} {n s : ℕ}
    {xs : Fin n → ℕ} {Xs : Fin s → CodedSet M} (a b z : L2.Term (Empty ⊕ Fin n)) :
    (natPairFormula a b z).Realize M xs Xs ↔
      Nat.pair (a.realize (Sum.elim Empty.elim xs)) (b.realize (Sum.elim Empty.elim xs)) =
        z.realize (Sum.elim Empty.elim xs) := by
  simp only [natPairFormula, eqF, BareFormula.Realize, BoundedFormula.realize_sup,
    BoundedFormula.realize_inf, L2.realize_ltFormula, L2.realize_leFormula,
    BoundedFormula.realize_equal, L2.realize_add, L2.realize_mul, L2.lt_iff, L2.le_iff,
    L2.add_eq, L2.mul_eq, Nat.pair]
  split_ifs <;> omega

/-- `Σ⁰₀` formula expressing `c % ((i + 1) * d + 1) = val` (Gödel's `β`-function). -/
private def betaEqFormula {n s : ℕ} (c d i val : L2.Term (Empty ⊕ Fin n)) : BareFormula L2 n s :=
  L2.ltFormula val ((i + 1) * d + 1) ⊓
    L2.exLtN (c + 1) (eqF (lift1 c) (&(Fin.last n) * ((lift1 i + 1) * lift1 d + 1) + lift1 val))

@[simp] private theorem isSigma00_betaEqFormula {n s : ℕ} (c d i val : L2.Term (Empty ⊕ Fin n)) :
    (betaEqFormula (s := s) c d i val).IsSigma00 := by
  simp [betaEqFormula, eqF]

@[simp] private theorem realize_betaEqFormula {M : SecondOrder.Model ℕ} {n s : ℕ}
    {xs : Fin n → ℕ} {Xs : Fin s → CodedSet M} (c d i val : L2.Term (Empty ⊕ Fin n)) :
    (betaEqFormula c d i val).Realize M xs Xs ↔
      c.realize (Sum.elim Empty.elim xs) %
          ((i.realize (Sum.elim Empty.elim xs) + 1) * d.realize (Sum.elim Empty.elim xs) + 1) =
        val.realize (Sum.elim Empty.elim xs) := by
  simp only [betaEqFormula, eqF, lift1, BareFormula.Realize, BoundedFormula.realize_inf,
    L2.realize_ltFormula, L2.realize_exLtN, BoundedFormula.realize_equal, L2.realize_add,
    L2.realize_mul, L2.realize_one, Function.comp_apply, Term.realize_var, Sum.elim_inr,
    Fin.snoc_last, Term.realize_liftAt_one_snoc, L2.lt_iff, L2.add_eq, L2.mul_eq, L2.one_eq]
  generalize c.realize (Sum.elim Empty.elim xs) = c'
  generalize d.realize (Sum.elim Empty.elim xs) = d'
  generalize i.realize (Sum.elim Empty.elim xs) = i'
  generalize val.realize (Sum.elim Empty.elim xs) = v'
  constructor
  · rintro ⟨hv, q, _, hq⟩
    rw [hq, Nat.add_comm, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt hv]
  · intro hmod
    refine ⟨hmod ▸ Nat.mod_lt c' (Nat.succ_pos _), c' / ((i' + 1) * d' + 1),
      Nat.lt_succ_of_le (Nat.div_le_self _ _), ?_⟩
    rw [← hmod, Nat.mul_comm, Nat.div_add_mod]

/-- Decode the `t`-th trace entry from a Gödel-`β` pair `(c, d)` at indices `3t, 3t+1, 3t+2`. -/
private def traceAt (c d t : ℕ) : Code.TraceEntry where
  code := c % ((3 * t + 1) * d + 1)
  input := c % ((3 * t + 2) * d + 1)
  output := c % ((3 * t + 3) * d + 1)

private theorem traceAt_code_le (c d t : ℕ) : (traceAt c d t).code ≤ c := Nat.mod_le _ _
private theorem traceAt_input_le (c d t : ℕ) : (traceAt c d t).input ≤ c := Nat.mod_le _ _
private theorem traceAt_output_le (c d t : ℕ) : (traceAt c d t).output ≤ c := Nat.mod_le _ _

/-- Every finite computation trace admits a Gödel-`β` encoding `(c, d)`. -/
private theorem exists_traceAt_eq {l : ℕ} (τ : Fin (l + 1) → Code.TraceEntry) :
    ∃ c d : ℕ, ∀ t : Fin (l + 1), traceAt c d t = τ t := by
  let vals : Fin (3 * (l + 1)) → ℕ := fun k =>
    let t : Fin (l + 1) := ⟨k.val / 3, Nat.div_lt_of_lt_mul k.isLt⟩
    match k.val % 3 with
    | 0 => (τ t).code
    | 1 => (τ t).input
    | _ => (τ t).output
  let u := Nat.unbeta (List.ofFn vals)
  refine ⟨u.unpair.1, u.unpair.2, fun t => ?_⟩
  have hval (r : ℕ) (hr : r < 3) :
      u.unpair.1 % ((3 * t.val + r + 1) * u.unpair.2 + 1) =
        vals ⟨3 * t.val + r, by omega⟩ := by
    have hk : 3 * t.val + r < (List.ofFn vals).length := by simp; omega
    have hbeta := Nat.beta_unbeta_coe (List.ofFn vals) ⟨3 * t.val + r, hk⟩
    exact hbeta.trans (by simp only [Fin.getElem_fin, List.getElem_ofFn])
  have hdiv (r : ℕ) (hr : r < 3) :
      (⟨(3 * t.val + r) / 3, Nat.div_lt_of_lt_mul (by omega : 3 * t.val + r < 3 * (l + 1))⟩ :
        Fin (l + 1)) = t :=
    Fin.ext (by dsimp; omega)
  apply Code.TraceEntry.ext
  · simpa [traceAt, vals, hdiv 0 (by omega), Nat.mul_add_mod_self_left] using hval 0 (by omega)
  · simpa [traceAt, vals, hdiv 1 (by omega), Nat.mul_add_mod_self_left] using hval 1 (by omega)
  · simpa [traceAt, vals, hdiv 2 (by omega), Nat.mul_add_mod_self_left] using hval 2 (by omega)

/-- `Σ⁰₀` formula expressing `traceAt c d t = ⟨e, x, y⟩`. -/
private def entryFormula {n s : ℕ} (c d t e x y : L2.Term (Empty ⊕ Fin n)) :
    BareFormula L2 n s :=
  betaEqFormula c d (L2.numTerm 3 * t) e ⊓
    betaEqFormula c d (L2.numTerm 3 * t + 1) x ⊓
    betaEqFormula c d (L2.numTerm 3 * t + L2.numTerm 2) y

@[simp] private theorem isSigma00_entryFormula {n s : ℕ}
    (c d t e x y : L2.Term (Empty ⊕ Fin n)) :
    (entryFormula (s := s) c d t e x y).IsSigma00 := by
  simp [entryFormula]

@[simp] private theorem realize_entryFormula {M : SecondOrder.Model ℕ} {n s : ℕ}
    {xs : Fin n → ℕ} {Xs : Fin s → CodedSet M} (c d t e x y : L2.Term (Empty ⊕ Fin n)) :
    (entryFormula c d t e x y).Realize M xs Xs ↔
      traceAt (c.realize (Sum.elim Empty.elim xs)) (d.realize (Sum.elim Empty.elim xs))
          (t.realize (Sum.elim Empty.elim xs)) =
        ⟨e.realize (Sum.elim Empty.elim xs),
         x.realize (Sum.elim Empty.elim xs),
         y.realize (Sum.elim Empty.elim xs)⟩ := by
  simp only [entryFormula, BareFormula.Realize, BoundedFormula.realize_inf, realize_betaEqFormula,
    L2.realize_add, L2.realize_mul, L2.realize_one, L2.realize_numTerm,
    L2.add_eq, L2.mul_eq, L2.one_eq, L2.numOfNat_eq, Nat.cast_ofNat, Code.TraceEntry.ext_iff,
    traceAt, Nat.add_assoc, and_assoc, Nat.reduceAdd]

/-- `Σ⁰₀` formula expressing `∃ t₁ < t, traceAt c d t₁ = ⟨e, x, y⟩`. -/
private def hasEntryLtFormula {n s : ℕ} (c d t e x y : L2.Term (Empty ⊕ Fin n)) :
    BareFormula L2 n s :=
  L2.exLtN t (entryFormula (lift1 c) (lift1 d) (&(Fin.last n)) (lift1 e) (lift1 x) (lift1 y))

@[simp] private theorem isSigma00_hasEntryLtFormula {n s : ℕ}
    (c d t e x y : L2.Term (Empty ⊕ Fin n)) :
    (hasEntryLtFormula (s := s) c d t e x y).IsSigma00 := by
  simp [hasEntryLtFormula]

@[simp] private theorem realize_hasEntryLtFormula {M : SecondOrder.Model ℕ} {n s : ℕ}
    {xs : Fin n → ℕ} {Xs : Fin s → CodedSet M} (c d t e x y : L2.Term (Empty ⊕ Fin n)) :
    (hasEntryLtFormula c d t e x y).Realize M xs Xs ↔
      ∃ t₁ < t.realize (Sum.elim Empty.elim xs),
        traceAt (c.realize (Sum.elim Empty.elim xs)) (d.realize (Sum.elim Empty.elim xs)) t₁ =
          ⟨e.realize (Sum.elim Empty.elim xs),
           x.realize (Sum.elim Empty.elim xs),
           y.realize (Sum.elim Empty.elim xs)⟩ := by
  simp [hasEntryLtFormula, lift1, L2.realize_exLtN, L2.lt_iff]

/-- Bind two code components `ef, eg ≤ e` with `e = 4 * Nat.pair ef eg + k`. -/
private def withPairCode {n s : ℕ} (e : L2.Term (Empty ⊕ Fin n)) (k : ℕ)
    (φ : BareFormula L2 (n + 2) s) : BareFormula L2 n s :=
  L2.exLtN (e + 1) <| L2.exLtN (lift1 e + 1) <|
    L2.exLtN (lift1 (lift1 e) + 1)
      (natPairFormula (&(Fin.last n).castSucc.castSucc) (&(Fin.last (n + 1)).castSucc)
          (&(Fin.last (n + 2))) ⊓
        eqF (lift1 (lift1 (lift1 e))) (L2.numTerm 4 * &(Fin.last (n + 2)) + L2.numTerm k)) ⊓ φ

@[simp] private theorem isSigma00_withPairCode {n s : ℕ} (e : L2.Term (Empty ⊕ Fin n)) (k : ℕ)
    {φ : BareFormula L2 (n + 2) s} (hφ : φ.IsSigma00) :
    (withPairCode e k φ).IsSigma00 := by
  simp [withPairCode, eqF, hφ]

private theorem realize_withPairCode {M : SecondOrder.Model ℕ} {n s : ℕ}
    {xs : Fin n → ℕ} {Xs : Fin s → CodedSet M} (e : L2.Term (Empty ⊕ Fin n)) (k : ℕ)
    (φ : BareFormula L2 (n + 2) s) :
    (withPairCode e k φ).Realize M xs Xs ↔
      ∃ ef ≤ e.realize (Sum.elim Empty.elim xs),
      ∃ eg ≤ e.realize (Sum.elim Empty.elim xs),
        e.realize (Sum.elim Empty.elim xs) = 4 * Nat.pair ef eg + k ∧
        φ.Realize M (Fin.snoc (Fin.snoc xs ef) eg) Xs := by
  set e' := e.realize (Sum.elim Empty.elim xs)
  simp only [withPairCode, eqF, lift1, BareFormula.Realize, L2.realize_exLtN,
    BoundedFormula.realize_inf, realize_natPairFormula, BoundedFormula.realize_equal,
    L2.realize_add, L2.realize_mul, L2.realize_one, L2.realize_numTerm, Function.comp_apply,
    Term.realize_var, Sum.elim_inr, Fin.snoc_last, Fin.snoc_castSucc, Term.realize_liftAt_one_snoc,
    L2.lt_iff, L2.add_eq, L2.mul_eq, L2.one_eq, L2.numOfNat_eq, Nat.cast_id, Nat.lt_add_one_iff]
  refine exists_congr fun ef => and_congr_right fun _ =>
    exists_congr fun eg => and_congr_right fun _ => and_congr_left fun _ => ?_
  constructor
  · rintro ⟨p, _, hp, he⟩; exact he.trans (by rw [hp])
  · intro he
    exact ⟨Nat.pair ef eg, by omega, rfl, he⟩

/-- Bind two input components `a, b ≤ x` with `Nat.pair a b = x`. -/
private def withPairInput {n s : ℕ} (x : L2.Term (Empty ⊕ Fin n))
    (φ : BareFormula L2 (n + 2) s) : BareFormula L2 n s :=
  L2.exLtN (x + 1) <| L2.exLtN (lift1 x + 1) <|
    natPairFormula (&(Fin.last n).castSucc) (&(Fin.last (n + 1))) (lift1 (lift1 x)) ⊓ φ

@[simp] private theorem isSigma00_withPairInput {n s : ℕ} (x : L2.Term (Empty ⊕ Fin n))
    {φ : BareFormula L2 (n + 2) s} (hφ : φ.IsSigma00) :
    (withPairInput x φ).IsSigma00 := by
  simp [withPairInput, hφ]

private theorem realize_withPairInput {M : SecondOrder.Model ℕ} {n s : ℕ}
    {xs : Fin n → ℕ} {Xs : Fin s → CodedSet M} (x : L2.Term (Empty ⊕ Fin n))
    (φ : BareFormula L2 (n + 2) s) :
    (withPairInput x φ).Realize M xs Xs ↔
      ∃ a ≤ x.realize (Sum.elim Empty.elim xs),
      ∃ b ≤ x.realize (Sum.elim Empty.elim xs),
        Nat.pair a b = x.realize (Sum.elim Empty.elim xs) ∧
        φ.Realize M (Fin.snoc (Fin.snoc xs a) b) Xs := by
  simp [withPairInput, lift1, BareFormula.Realize, Nat.lt_add_one_iff]

/-- Clauses `0..4` (`zero`, `succ`, `left`, `right`, `oracle`) of `Code.TraceStep`. -/
private def stepBasicFormula {n : ℕ} (e x y : L2.Term (Empty ⊕ Fin n)) : BareFormula L2 n 1 :=
  (eqF e 0 ⊓ eqF y 0) ⊔
  (eqF e 1 ⊓ eqF y (x + 1)) ⊔
  (eqF e (L2.numTerm 2) ⊓ L2.exLtN (x + 1) (natPairFormula (lift1 y) (&(Fin.last n)) (lift1 x))) ⊔
  (eqF e (L2.numTerm 3) ⊓ L2.exLtN (x + 1) (natPairFormula (&(Fin.last n)) (lift1 y) (lift1 x))) ⊔
  (eqF e (L2.numTerm 4) ⊓
    ((BoundedFormula.bdMem x 0 ⊓ eqF y 1) ⊔ (∼(BoundedFormula.bdMem x 0) ⊓ eqF y 0)))

@[simp] private theorem isSigma00_stepBasicFormula {n : ℕ} (e x y : L2.Term (Empty ⊕ Fin n)) :
    (stepBasicFormula e x y).IsSigma00 := by
  simp [stepBasicFormula, eqF]

private theorem realize_stepBasicFormula {M : SecondOrder.Model ℕ} {n : ℕ}
    {xs : Fin n → ℕ} {Xs : Fin 1 → CodedSet M} (e x y : L2.Term (Empty ⊕ Fin n)) :
    (stepBasicFormula e x y).Realize M xs Xs ↔
      let e' := e.realize (Sum.elim Empty.elim xs)
      let x' := x.realize (Sum.elim Empty.elim xs)
      let y' := y.realize (Sum.elim Empty.elim xs)
      (e' = 0 ∧ y' = 0) ∨
      (e' = 1 ∧ y' = x' + 1) ∨
      (e' = 2 ∧ ∃ r ≤ x', Nat.pair y' r = x') ∨
      (e' = 3 ∧ ∃ a ≤ x', Nat.pair a y' = x') ∨
      (e' = 4 ∧ y' ∈ (Xs 0 : Set ℕ).oracle x') := by
  simp only [stepBasicFormula, eqF, BareFormula.Realize, BoundedFormula.realize_sup,
    BoundedFormula.realize_inf, BoundedFormula.realize_equal, BoundedFormula.realize_not,
    BoundedFormula.realize_bdMem, L2.realize_exLtN, realize_natPairFormula,
    L2.realize_add, L2.realize_one, L2.realize_zero, L2.realize_numTerm,
    Function.comp_apply, Term.realize_var, Sum.elim_inr, Fin.snoc_last,
    Term.realize_liftAt_one_snoc, L2.lt_iff, L2.add_eq, L2.one_eq, L2.zero_eq,
    L2.numOfNat_eq, Nat.cast_id, Nat.lt_add_one_iff, Set.mem_oracle_iff, SetLike.mem_coe, or_assoc]

/-- Clause `5` (`pair`) of `Code.TraceStep`. -/
private def stepPairFormula {n : ℕ} (c d t e x y : L2.Term (Empty ⊕ Fin n)) : BareFormula L2 n 1 :=
  withPairCode e 5 <|
    L2.exLtN (lift1 (lift1 c) + 1) <| L2.exLtN (lift1 (lift1 (lift1 c)) + 1) <|
      natPairFormula (&(Fin.last (n + 2)).castSucc) (&(Fin.last (n + 3)))
          (lift1 (lift1 (lift1 (lift1 y)))) ⊓
      hasEntryLtFormula (lift1 (lift1 (lift1 (lift1 c)))) (lift1 (lift1 (lift1 (lift1 d))))
        (lift1 (lift1 (lift1 (lift1 t)))) (&(Fin.last n).castSucc.castSucc.castSucc)
        (lift1 (lift1 (lift1 (lift1 x)))) (&(Fin.last (n + 2)).castSucc) ⊓
      hasEntryLtFormula (lift1 (lift1 (lift1 (lift1 c)))) (lift1 (lift1 (lift1 (lift1 d))))
        (lift1 (lift1 (lift1 (lift1 t)))) (&(Fin.last (n + 1)).castSucc.castSucc)
        (lift1 (lift1 (lift1 (lift1 x)))) (&(Fin.last (n + 3)))

@[simp] private theorem isSigma00_stepPairFormula {n : ℕ}
    (c d t e x y : L2.Term (Empty ⊕ Fin n)) :
    (stepPairFormula c d t e x y).IsSigma00 := by
  simp [stepPairFormula]

private theorem realize_stepPairFormula {M : SecondOrder.Model ℕ} {n : ℕ}
    {xs : Fin n → ℕ} {Xs : Fin 1 → CodedSet M} (c d t e x y : L2.Term (Empty ⊕ Fin n)) :
    (stepPairFormula c d t e x y).Realize M xs Xs ↔
      let c' := c.realize (Sum.elim Empty.elim xs)
      let d' := d.realize (Sum.elim Empty.elim xs)
      let t' := t.realize (Sum.elim Empty.elim xs)
      let e' := e.realize (Sum.elim Empty.elim xs)
      let x' := x.realize (Sum.elim Empty.elim xs)
      let y' := y.realize (Sum.elim Empty.elim xs)
      ∃ ef ≤ e', ∃ eg ≤ e', e' = 4 * Nat.pair ef eg + 5 ∧
        ∃ t₁ < t', ∃ t₂ < t',
          (traceAt c' d' t₁).code = ef ∧ (traceAt c' d' t₁).input = x' ∧
          (traceAt c' d' t₂).code = eg ∧ (traceAt c' d' t₂).input = x' ∧
          Nat.pair (traceAt c' d' t₁).output (traceAt c' d' t₂).output = y' := by
  simp only [stepPairFormula, realize_withPairCode, lift1, BareFormula.Realize, L2.realize_exLtN,
    BoundedFormula.realize_inf, realize_natPairFormula, realize_hasEntryLtFormula,
    L2.realize_add, L2.realize_one, Function.comp_apply, Term.realize_var, Sum.elim_inr,
    Fin.snoc_last, Fin.snoc_castSucc, Term.realize_liftAt_one_snoc,
    L2.lt_iff, L2.add_eq, L2.one_eq, Nat.lt_add_one_iff]
  refine exists_congr fun ef => and_congr_right fun _ =>
    exists_congr fun eg => and_congr_right fun _ => and_congr_right fun _ => ?_
  constructor
  · rintro ⟨y₁, _, y₂, _, ⟨hp, ⟨t₁, ht₁, h₁⟩⟩, ⟨t₂, ht₂, h₂⟩⟩
    exact ⟨t₁, ht₁, t₂, ht₂, by simp [h₁, h₂, hp]⟩
  · rintro ⟨t₁, ht₁, t₂, ht₂, h₁e, h₁x, h₂e, h₂x, hp⟩
    refine ⟨_, traceAt_output_le _ _ t₁, _, traceAt_output_le _ _ t₂,
      ⟨hp, ⟨t₁, ht₁, by cases h : traceAt _ _ t₁; simp_all⟩⟩,
      ⟨t₂, ht₂, by cases h : traceAt _ _ t₂; simp_all⟩⟩

/-- Clause `6` (`comp`) of `Code.TraceStep`. -/
private def stepCompFormula {n : ℕ} (c d t e x y : L2.Term (Empty ⊕ Fin n)) : BareFormula L2 n 1 :=
  withPairCode e 6 <|
    L2.exLtN (lift1 (lift1 c) + 1) <|
      hasEntryLtFormula (lift1 (lift1 (lift1 c))) (lift1 (lift1 (lift1 d)))
        (lift1 (lift1 (lift1 t))) (&(Fin.last (n + 1)).castSucc)
        (lift1 (lift1 (lift1 x))) (&(Fin.last (n + 2))) ⊓
      hasEntryLtFormula (lift1 (lift1 (lift1 c))) (lift1 (lift1 (lift1 d)))
        (lift1 (lift1 (lift1 t))) (&(Fin.last n).castSucc.castSucc)
        (&(Fin.last (n + 2))) (lift1 (lift1 (lift1 y)))

@[simp] private theorem isSigma00_stepCompFormula {n : ℕ}
    (c d t e x y : L2.Term (Empty ⊕ Fin n)) :
    (stepCompFormula c d t e x y).IsSigma00 := by
  simp [stepCompFormula]

private theorem realize_stepCompFormula {M : SecondOrder.Model ℕ} {n : ℕ}
    {xs : Fin n → ℕ} {Xs : Fin 1 → CodedSet M} (c d t e x y : L2.Term (Empty ⊕ Fin n)) :
    (stepCompFormula c d t e x y).Realize M xs Xs ↔
      let c' := c.realize (Sum.elim Empty.elim xs)
      let d' := d.realize (Sum.elim Empty.elim xs)
      let t' := t.realize (Sum.elim Empty.elim xs)
      let e' := e.realize (Sum.elim Empty.elim xs)
      let x' := x.realize (Sum.elim Empty.elim xs)
      let y' := y.realize (Sum.elim Empty.elim xs)
      ∃ ef ≤ e', ∃ eg ≤ e', e' = 4 * Nat.pair ef eg + 6 ∧
        ∃ t₁ < t', ∃ t₂ < t',
          (traceAt c' d' t₁).code = eg ∧ (traceAt c' d' t₁).input = x' ∧
          (traceAt c' d' t₂).code = ef ∧ (traceAt c' d' t₂).input = (traceAt c' d' t₁).output ∧
          (traceAt c' d' t₂).output = y' := by
  simp only [stepCompFormula, realize_withPairCode, lift1, BareFormula.Realize, L2.realize_exLtN,
    BoundedFormula.realize_inf, realize_hasEntryLtFormula,
    L2.realize_add, L2.realize_one, Function.comp_apply, Term.realize_var, Sum.elim_inr,
    Fin.snoc_last, Fin.snoc_castSucc, Term.realize_liftAt_one_snoc,
    L2.lt_iff, L2.add_eq, L2.one_eq, Nat.lt_add_one_iff]
  refine exists_congr fun ef => and_congr_right fun _ =>
    exists_congr fun eg => and_congr_right fun _ => and_congr_right fun _ => ?_
  constructor
  · rintro ⟨z, _, ⟨t₁, ht₁, h₁⟩, ⟨t₂, ht₂, h₂⟩⟩
    exact ⟨t₁, ht₁, t₂, ht₂, by simp [h₁, h₂]⟩
  · rintro ⟨t₁, ht₁, t₂, ht₂, h₁e, h₁x, h₂e, h₂x, h₂y⟩
    refine ⟨_, traceAt_output_le _ _ t₁,
      ⟨t₁, ht₁, by cases h : traceAt _ _ t₁; simp_all⟩,
      ⟨t₂, ht₂, by cases h : traceAt _ _ t₂; simp_all⟩⟩

/-- Clause `7` (`prec`) of `Code.TraceStep`. -/
private def stepPrecFormula {n : ℕ} (c d t e x y : L2.Term (Empty ⊕ Fin n)) : BareFormula L2 n 1 :=
  withPairCode e 7 <| withPairInput (lift1 (lift1 x)) <|
    let c₄ := lift1 (lift1 (lift1 (lift1 c)))
    let d₄ := lift1 (lift1 (lift1 (lift1 d)))
    let t₄ := lift1 (lift1 (lift1 (lift1 t)))
    let e₄ := lift1 (lift1 (lift1 (lift1 e)))
    let y₄ := lift1 (lift1 (lift1 (lift1 y)))
    let ef := &(Fin.last n).castSucc.castSucc.castSucc
    let eg := &(Fin.last (n + 1)).castSucc.castSucc
    let a := &(Fin.last (n + 2)).castSucc
    let b := &(Fin.last (n + 3))
    ((eqF b 0) ⊓ hasEntryLtFormula c₄ d₄ t₄ ef a y₄) ⊔
    L2.exLtN b (
      (eqF (lift1 b) (&(Fin.last (n + 4)) + 1)) ⊓
      L2.exLtN (lift1 c₄ + 1) (L2.exLtN (lift1 (lift1 c₄) + 1) (
        let b' := &(Fin.last (n + 4)).castSucc.castSucc
        let x₁ := &(Fin.last (n + 5)).castSucc
        let y₁ := &(Fin.last (n + 6))
        natPairFormula (lift1 (lift1 (lift1 a))) b' x₁ ⊓
        hasEntryLtFormula (lift1 (lift1 (lift1 c₄))) (lift1 (lift1 (lift1 d₄)))
          (lift1 (lift1 (lift1 t₄))) (lift1 (lift1 (lift1 e₄))) x₁ y₁ ⊓
        L2.exLtN (lift1 (lift1 (lift1 c₄)) + 1) (L2.exLtN (lift1 (lift1 (lift1 (lift1 c₄))) + 1) (
          let p₂ := &(Fin.last (n + 7)).castSucc
          let x₂ := &(Fin.last (n + 8))
          natPairFormula (lift1 (lift1 b')) (lift1 (lift1 y₁)) p₂ ⊓
          natPairFormula (lift1 (lift1 (lift1 (lift1 (lift1 a))))) p₂ x₂ ⊓
          hasEntryLtFormula (lift1 (lift1 (lift1 (lift1 (lift1 c₄)))))
            (lift1 (lift1 (lift1 (lift1 (lift1 d₄)))))
            (lift1 (lift1 (lift1 (lift1 (lift1 t₄)))))
            (lift1 (lift1 (lift1 (lift1 (lift1 eg))))) x₂
            (lift1 (lift1 (lift1 (lift1 (lift1 y₄))))))))))

@[simp] private theorem isSigma00_stepPrecFormula {n : ℕ}
    (c d t e x y : L2.Term (Empty ⊕ Fin n)) :
    (stepPrecFormula c d t e x y).IsSigma00 := by
  simp [stepPrecFormula, eqF]

private theorem realize_stepPrecFormula {M : SecondOrder.Model ℕ} {n : ℕ}
    {xs : Fin n → ℕ} {Xs : Fin 1 → CodedSet M} (c d t e x y : L2.Term (Empty ⊕ Fin n)) :
    (stepPrecFormula c d t e x y).Realize M xs Xs ↔
      let c' := c.realize (Sum.elim Empty.elim xs)
      let d' := d.realize (Sum.elim Empty.elim xs)
      let t' := t.realize (Sum.elim Empty.elim xs)
      let e' := e.realize (Sum.elim Empty.elim xs)
      let x' := x.realize (Sum.elim Empty.elim xs)
      let y' := y.realize (Sum.elim Empty.elim xs)
      ∃ ef ≤ e', ∃ eg ≤ e', e' = 4 * Nat.pair ef eg + 7 ∧
        ∃ a ≤ x', ∃ b ≤ x', Nat.pair a b = x' ∧
          ((b = 0 ∧ ∃ t₁ < t',
              (traceAt c' d' t₁).code = ef ∧ (traceAt c' d' t₁).input = a ∧
              (traceAt c' d' t₁).output = y') ∨
           (∃ b' < b, b = b' + 1 ∧ ∃ t₁ < t', ∃ t₂ < t',
              (traceAt c' d' t₁).code = e' ∧ (traceAt c' d' t₁).input = Nat.pair a b' ∧
              (traceAt c' d' t₂).code = eg ∧
              (traceAt c' d' t₂).input = Nat.pair a (Nat.pair b' (traceAt c' d' t₁).output) ∧
              (traceAt c' d' t₂).output = y')) := by
  simp only [stepPrecFormula, eqF, realize_withPairCode, realize_withPairInput, lift1,
    BareFormula.Realize, BoundedFormula.realize_sup, BoundedFormula.realize_inf,
    BoundedFormula.realize_equal, L2.realize_exLtN, realize_natPairFormula,
    realize_hasEntryLtFormula, L2.realize_add, L2.realize_one, L2.realize_zero,
    Function.comp_apply, Term.realize_var, Sum.elim_inr, Fin.snoc_last, Fin.snoc_castSucc,
    Term.realize_liftAt_one_snoc, L2.lt_iff, L2.add_eq, L2.one_eq, L2.zero_eq, Nat.lt_add_one_iff]
  refine exists_congr fun ef => and_congr_right fun _ =>
    exists_congr fun eg => and_congr_right fun _ => and_congr_right fun _ =>
    exists_congr fun a => and_congr_right fun _ =>
    exists_congr fun b => and_congr_right fun _ => and_congr_right fun _ =>
    or_congr ?_ ?_
  · refine and_congr_right fun _ => exists_congr fun t₁ => and_congr_right fun _ =>
      Code.TraceEntry.ext_iff
  · refine exists_congr fun b' => and_congr_right fun _ => and_congr_right fun _ => ?_
    constructor
    · rintro ⟨x₁, _, y₁, _, ⟨hp₁, ⟨t₁, ht₁, h₁⟩⟩, ⟨p₂, _, x₂, _, ⟨⟨hp₂, hpx₂⟩, ⟨t₂, ht₂, h₂⟩⟩⟩⟩
      exact ⟨t₁, ht₁, t₂, ht₂, by rw [h₁, h₂, hp₁, hp₂, hpx₂]; simp⟩
    · rintro ⟨t₁, ht₁, t₂, ht₂, h₁e, h₁x, h₂e, h₂x, h₂y⟩
      refine ⟨_, h₁x ▸ traceAt_input_le _ _ t₁, _, traceAt_output_le _ _ t₁,
        ⟨rfl, ⟨t₁, ht₁, by cases h : traceAt _ _ t₁; simp_all⟩⟩,
        ⟨_, le_trans (Nat.right_le_pair a _) (h₂x ▸ traceAt_input_le _ _ t₂),
         _, h₂x ▸ traceAt_input_le _ _ t₂,
         ⟨⟨rfl, rfl⟩, ⟨t₂, ht₂, by cases h : traceAt _ _ t₂; simp_all⟩⟩⟩⟩

/-- Clause `8` (`rfind'`) of `Code.TraceStep`. -/
private def stepRfindFormula {n : ℕ} (c d t e x y : L2.Term (Empty ⊕ Fin n)) : BareFormula L2 n 1 :=
  L2.exLtN (e + 1) <|
    eqF (lift1 e) (L2.numTerm 4 * &(Fin.last n) + L2.numTerm 8) ⊓
    withPairInput (lift1 x) (
      let c₃ := lift1 (lift1 (lift1 c))
      let d₃ := lift1 (lift1 (lift1 d))
      let t₃ := lift1 (lift1 (lift1 t))
      let e₃ := lift1 (lift1 (lift1 e))
      let x₃ := lift1 (lift1 (lift1 x))
      let y₃ := lift1 (lift1 (lift1 y))
      let ef := &(Fin.last n).castSucc.castSucc
      let a := &(Fin.last (n + 1)).castSucc
      let m := &(Fin.last (n + 2))
      (eqF y₃ m ⊓ hasEntryLtFormula c₃ d₃ t₃ ef x₃ 0) ⊔
      L2.exLtN (c₃ + 1) (L2.exLtN (lift1 c₃ + 1) (
        let y₁ := &(Fin.last (n + 3)).castSucc
        let x₂ := &(Fin.last (n + 4))
        L2.ltFormula 0 y₁ ⊓
        hasEntryLtFormula (lift1 (lift1 c₃)) (lift1 (lift1 d₃)) (lift1 (lift1 t₃))
          (lift1 (lift1 ef)) (lift1 (lift1 x₃)) y₁ ⊓
        natPairFormula (lift1 (lift1 a)) (lift1 (lift1 m) + 1) x₂ ⊓
        hasEntryLtFormula (lift1 (lift1 c₃)) (lift1 (lift1 d₃)) (lift1 (lift1 t₃))
          (lift1 (lift1 e₃)) x₂ (lift1 (lift1 y₃)))))

@[simp] private theorem isSigma00_stepRfindFormula {n : ℕ}
    (c d t e x y : L2.Term (Empty ⊕ Fin n)) :
    (stepRfindFormula c d t e x y).IsSigma00 := by
  simp [stepRfindFormula, eqF]

private theorem realize_stepRfindFormula {M : SecondOrder.Model ℕ} {n : ℕ}
    {xs : Fin n → ℕ} {Xs : Fin 1 → CodedSet M} (c d t e x y : L2.Term (Empty ⊕ Fin n)) :
    (stepRfindFormula c d t e x y).Realize M xs Xs ↔
      let c' := c.realize (Sum.elim Empty.elim xs)
      let d' := d.realize (Sum.elim Empty.elim xs)
      let t' := t.realize (Sum.elim Empty.elim xs)
      let e' := e.realize (Sum.elim Empty.elim xs)
      let x' := x.realize (Sum.elim Empty.elim xs)
      let y' := y.realize (Sum.elim Empty.elim xs)
      ∃ ef ≤ e', e' = 4 * ef + 8 ∧
        ∃ a ≤ x', ∃ m ≤ x', Nat.pair a m = x' ∧
          ((y' = m ∧ ∃ t₁ < t',
              (traceAt c' d' t₁).code = ef ∧ (traceAt c' d' t₁).input = x' ∧
              (traceAt c' d' t₁).output = 0) ∨
           (∃ t₁ < t', ∃ t₂ < t',
              (traceAt c' d' t₁).code = ef ∧ (traceAt c' d' t₁).input = x' ∧
              0 < (traceAt c' d' t₁).output ∧
              (traceAt c' d' t₂).code = e' ∧ (traceAt c' d' t₂).input = Nat.pair a (m + 1) ∧
              (traceAt c' d' t₂).output = y')) := by
  simp only [stepRfindFormula, eqF, realize_withPairInput, lift1, BareFormula.Realize,
    BoundedFormula.realize_sup, BoundedFormula.realize_inf, BoundedFormula.realize_equal,
    L2.realize_exLtN, L2.realize_ltFormula, realize_natPairFormula, realize_hasEntryLtFormula,
    L2.realize_add, L2.realize_mul, L2.realize_one, L2.realize_zero, L2.realize_numTerm,
    Function.comp_apply, Term.realize_var, Sum.elim_inr, Fin.snoc_last, Fin.snoc_castSucc,
    Term.realize_liftAt_one_snoc,
    L2.lt_iff, L2.add_eq, L2.mul_eq, L2.one_eq, L2.zero_eq, L2.numOfNat_eq, Nat.lt_add_one_iff]
  refine exists_congr fun ef => and_congr_right fun _ => and_congr_right fun _ =>
    exists_congr fun a => and_congr_right fun _ =>
    exists_congr fun m => and_congr_right fun _ => and_congr_right fun _ =>
    or_congr ?_ ?_
  · refine and_congr_right fun _ => exists_congr fun t₁ => and_congr_right fun _ =>
      Code.TraceEntry.ext_iff
  · constructor
    · rintro ⟨y₁, _, x₂, _, ⟨⟨⟨hpos, ⟨t₁, ht₁, h₁⟩⟩, hpx₂⟩, ⟨t₂, ht₂, h₂⟩⟩⟩
      exact ⟨t₁, ht₁, t₂, ht₂, by simp [h₁, h₂, hpos, hpx₂]⟩
    · rintro ⟨t₁, ht₁, t₂, ht₂, h₁e, h₁x, hpos, h₂e, h₂x, h₂y⟩
      exact ⟨_, traceAt_output_le _ _ t₁, _, h₂x ▸ traceAt_input_le _ _ t₂,
        ⟨⟨⟨hpos, ⟨t₁, ht₁, by cases h : traceAt _ _ t₁; simp_all⟩⟩, rfl⟩,
          ⟨t₂, ht₂, by cases h : traceAt _ _ t₂; simp_all⟩⟩⟩

/-- `Σ⁰₀` formula expressing `Code.TraceStep (Xs 0).oracle (traceAt c d) t` for entry
`⟨e, x, y⟩`. -/
private def traceStepFormula {n : ℕ} (c d t e x y : L2.Term (Empty ⊕ Fin n)) : BareFormula L2 n 1 :=
  stepBasicFormula e x y ⊔
    stepPairFormula c d t e x y ⊔
    stepCompFormula c d t e x y ⊔
    stepPrecFormula c d t e x y ⊔
    stepRfindFormula c d t e x y

@[simp] private theorem isSigma00_traceStepFormula {n : ℕ}
    (c d t e x y : L2.Term (Empty ⊕ Fin n)) :
    (traceStepFormula c d t e x y).IsSigma00 := by
  simp [traceStepFormula]

private theorem exists_fin_lt_iff {l : ℕ} {t : Fin (l + 1)} {P : ℕ → Prop} :
    (∃ t₁ : ℕ, t₁ < t.val ∧ P t₁) ↔ ∃ t₁ : Fin (l + 1), t₁ < t ∧ P t₁.val :=
  ⟨fun ⟨t₁, hlt, hp⟩ => ⟨⟨t₁, lt_trans hlt t.isLt⟩, hlt, hp⟩,
   fun ⟨t₁, hlt, hp⟩ => ⟨t₁.val, hlt, hp⟩⟩

private theorem realize_traceStepFormula {M : SecondOrder.Model ℕ} {n l : ℕ}
    {xs : Fin n → ℕ} {Xs : Fin 1 → CodedSet M} (c d t e x y : L2.Term (Empty ⊕ Fin n))
    (hτ : t.realize (Sum.elim Empty.elim xs) < l + 1)
    (he : e.realize (Sum.elim Empty.elim xs) =
      (traceAt (c.realize (Sum.elim Empty.elim xs)) (d.realize (Sum.elim Empty.elim xs))
        (t.realize (Sum.elim Empty.elim xs))).code)
    (hx : x.realize (Sum.elim Empty.elim xs) =
      (traceAt (c.realize (Sum.elim Empty.elim xs)) (d.realize (Sum.elim Empty.elim xs))
        (t.realize (Sum.elim Empty.elim xs))).input)
    (hy : y.realize (Sum.elim Empty.elim xs) =
      (traceAt (c.realize (Sum.elim Empty.elim xs)) (d.realize (Sum.elim Empty.elim xs))
        (t.realize (Sum.elim Empty.elim xs))).output) :
    (traceStepFormula c d t e x y).Realize M xs Xs ↔
      Code.TraceStep (Xs 0 : Set ℕ).oracle
        (fun k : Fin (l + 1) =>
          traceAt (c.realize (Sum.elim Empty.elim xs)) (d.realize (Sum.elim Empty.elim xs)) k.val)
        ⟨t.realize (Sum.elim Empty.elim xs), hτ⟩ := by
  simp only [traceStepFormula, BoundedFormula.realize_sup, realize_stepBasicFormula,
    realize_stepPairFormula, realize_stepCompFormula, realize_stepPrecFormula,
    realize_stepRfindFormula, Code.traceStep_iff, he, hx, hy,
    exists_fin_lt_iff (l := l) (t := ⟨_, hτ⟩), or_assoc]

/-- `Σ⁰₀` matrix checking that `(l, c, d)` codes a valid trace of length `l + 1` whose last
entry has code `e` and input `x`. Bound variables: `&0 = e`, `&1 = x`, `&2 = l`, `&3 = c`,
`&4 = d`; set variable `0 = Y`. -/
private def validTraceCodeFormula : BareFormula L2 5 1 :=
  let e : L2.Term (Empty ⊕ Fin 5) := &0
  let x : L2.Term (Empty ⊕ Fin 5) := &1
  let l : L2.Term (Empty ⊕ Fin 5) := &2
  let c : L2.Term (Empty ⊕ Fin 5) := &3
  let d : L2.Term (Empty ⊕ Fin 5) := &4
  L2.allLtN (l + 1) (
    L2.exLtN (lift1 c + 1) <| L2.exLtN (lift1 (lift1 c) + 1) <|
      L2.exLtN (lift1 (lift1 (lift1 c)) + 1) <|
        let t := &(Fin.last 5).castSucc.castSucc.castSucc
        let e' := &(Fin.last 6).castSucc.castSucc
        let x' := &(Fin.last 7).castSucc
        let y' := &(Fin.last 8)
        let c₄ := lift1 (lift1 (lift1 (lift1 c)))
        let d₄ := lift1 (lift1 (lift1 (lift1 d)))
        entryFormula c₄ d₄ t e' x' y' ⊓ traceStepFormula c₄ d₄ t e' x' y') ⊓
  L2.exLtN (c + 1) (entryFormula (lift1 c) (lift1 d) (lift1 l) (lift1 e) (lift1 x) (&(Fin.last 5)))

@[simp] private theorem isSigma00_validTraceCodeFormula :
    validTraceCodeFormula.IsSigma00 := by
  simp [validTraceCodeFormula]

private theorem realize_traceStep_snoc4 {M : SecondOrder.Model ℕ} {e x l c d t e' x' y' : ℕ}
    {Y : CodedSet M} :
    (traceStepFormula
      (lift1 (lift1 (lift1 (lift1 (&3))))) (lift1 (lift1 (lift1 (lift1 (&4)))))
      (&(Fin.last 5).castSucc.castSucc.castSucc) (&(Fin.last 6).castSucc.castSucc)
      (&(Fin.last 7).castSucc) (&(Fin.last 8))).Realize M
        (Fin.snoc (Fin.snoc (Fin.snoc (Fin.snoc ![e, x, l, c, d] t) e') x') y') ![Y] ↔
      (traceStepFormula (&3) (&4) (&5) (&6) (&7) (&8)).Realize M
        ![e, x, l, c, d, t, e', x', y'] ![Y] := by
  have hsnoc : Fin.snoc (Fin.snoc (Fin.snoc (Fin.snoc ![e, x, l, c, d] t) e') x') y' =
      ![e, x, l, c, d, t, e', x', y'] := by funext i; fin_cases i <;> rfl
  have hvar (j : Fin 5) :
      lift1 (lift1 (lift1 (lift1 (&j : L2.Term (Empty ⊕ Fin 5))))) =
        (&j.castSucc.castSucc.castSucc.castSucc : L2.Term (Empty ⊕ Fin 9)) := by
    simp [lift1, Term.liftAt]; rfl
  rw [hsnoc, hvar 3, hvar 4]
  rfl

private theorem realize_validTraceCodeFormula {M : SecondOrder.Model ℕ}
    (e x l c d : ℕ) (Y : CodedSet M) :
    validTraceCodeFormula.Realize M ![e, x, l, c, d] ![Y] ↔
      let τ : Fin (l + 1) → Code.TraceEntry := fun k => traceAt c d k.val
      Code.ValidTrace (Y : Set ℕ).oracle τ ∧
        (τ (Fin.last l)).code = e ∧ (τ (Fin.last l)).input = x := by
  simp only [validTraceCodeFormula, BareFormula.Realize, BoundedFormula.realize_inf,
    L2.realize_allLtN, L2.realize_exLtN, realize_entryFormula, L2.realize_add, L2.realize_one,
    Function.comp_apply, Term.realize_var, Sum.elim_inr, Fin.snoc_last, Fin.snoc_castSucc,
    Term.realize_liftAt_one_snoc, L2.lt_iff, L2.add_eq, L2.one_eq, Nat.lt_add_one_iff,
    Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
  refine and_congr ?_ ?_
  · rw [Code.validTrace_iff]
    constructor
    · intro h k
      obtain ⟨e', _, x', _, y', _, hentry, hstep⟩ := h k.val (Nat.le_of_lt_succ k.isLt)
      have hhe : e' = (traceAt c d k.val).code := (congrArg Code.TraceEntry.code hentry).symm
      have hhx : x' = (traceAt c d k.val).input := (congrArg Code.TraceEntry.input hentry).symm
      have hhy : y' = (traceAt c d k.val).output := (congrArg Code.TraceEntry.output hentry).symm
      exact (realize_traceStepFormula (M := M) (l := l)
        (xs := ![e, x, l, c, d, k.val, e', x', y']) (Xs := ![Y])
        (&3) (&4) (&5) (&6) (&7) (&8) k.isLt hhe hhx hhy).mp (realize_traceStep_snoc4.mp hstep)
    · intro h t ht
      have hlt : t < l + 1 := Nat.lt_succ_of_le ht
      refine ⟨(traceAt c d t).code, traceAt_code_le c d t,
        (traceAt c d t).input, traceAt_input_le c d t,
        (traceAt c d t).output, traceAt_output_le c d t, rfl, ?_⟩
      exact realize_traceStep_snoc4.mpr <| (realize_traceStepFormula (M := M) (l := l)
        (xs := ![e, x, l, c, d, t, (traceAt c d t).code, (traceAt c d t).input,
          (traceAt c d t).output]) (Xs := ![Y])
        (&3) (&4) (&5) (&6) (&7) (&8) hlt rfl rfl rfl).mpr (h ⟨t, hlt⟩)
  · constructor
    · rintro ⟨y, _, hy⟩
      rw [Fin.val_last]
      exact ⟨congrArg Code.TraceEntry.code hy, congrArg Code.TraceEntry.input hy⟩
    · rintro ⟨he, hx⟩
      rw [Fin.val_last] at he hx
      exact ⟨(traceAt c d l).output, traceAt_output_le c d l, by
        cases h : traceAt c d l; simp_all⟩

/-- Uniform `Σ⁰₁` formula of `L₂` (with bound number variables `&0 = e`, `&1 = x`, and bound set
variable `0 = Y`) expressing that the single-oracle program numbered `e` halts on input `x`
relative to `Y`, via the existence of a Gödel-`β`-coded valid computation trace [S, II.1.6]. -/
def evalDomFormula : BareFormula L2 2 1 :=
  ∃ⁿ (∃ⁿ (∃ⁿ validTraceCodeFormula))

/-- `evalDomFormula` is a `Σ⁰₁` formula of `L₂`. -/
theorem isSigma0_one_evalDomFormula : evalDomFormula.IsSigma0 1 :=
  .exN (.exN (.exN (.lift (.sigma00 isSigma00_validTraceCodeFormula))))

/-- Semantic correctness of `evalDomFormula` in every `ω`-model `M`: it holds at `(e, x, Y)`
if and only if the program numbered `e` halts on input `x` relative to `Y.oracle`. -/
theorem realize_evalDomFormula (M : SecondOrder.Model ℕ) (e x : ℕ) (Y : CodedSet M) :
    evalDomFormula.Realize M ![e, x] ![Y] ↔
      (Code.eval (Y : Set ℕ).oracle (Denumerable.ofNat Code e) x).Dom := by
  simp only [evalDomFormula, BoundedFormula.realize_exN]
  have hsnoc (l c d : ℕ) :
      Fin.snoc (Fin.snoc (Fin.snoc ![e, x] l) c) d = ![e, x, l, c, d] := by
    funext i; fin_cases i <;> rfl
  simp only [hsnoc, realize_validTraceCodeFormula]
  rw [Code.dom_eval_iff_exists_validTrace_last, Denumerable.encode_ofNat]
  constructor
  · rintro ⟨l, c, d, hvalid, hcode, hinput⟩
    exact ⟨l, fun k => traceAt c d k.val, hvalid, hcode, hinput⟩
  · rintro ⟨l, τ, hvalid, hcode, hinput⟩
    obtain ⟨c, d, hcd⟩ := exists_traceAt_eq τ
    refine ⟨l, c, d, ?_, ?_, ?_⟩
    · have hτ : (fun k : Fin (l + 1) => traceAt c d k.val) = τ := funext hcd
      rwa [hτ]
    · exact (hcd (Fin.last l)) ▸ hcode
    · exact (hcd (Fin.last l)) ▸ hinput

/-- Specialization of `realize_evalDomFormula` to an encoded program `c : Code`. -/
theorem realize_evalDomFormula_encode (M : SecondOrder.Model ℕ) (c : Code) (x : ℕ)
    (Y : CodedSet M) :
    evalDomFormula.Realize M ![Encodable.encode c, x] ![Y] ↔
      (Code.eval (Y : Set ℕ).oracle c x).Dom := by
  simpa using realize_evalDomFormula M (Encodable.encode c) x Y

end TraceEncoding

section DefinabilityBridge

private theorem snoc_elim0 {α : Type*} (x : α) : Fin.snoc Fin.elim0 x = ![x] :=
  funext fun i => by fin_cases i; rfl

/-- A subset `X ⊆ ℕ` is `Σ⁰₁` relative to `Y` if and only if it is definable in an `ω`-model `M`
containing `Y` by a `Σ⁰₁` formula of `L₂` with set parameter `Y` [S, II.1.6]. -/
theorem isSigma_one_iff_exists_sigma01_formula (M : SecondOrder.Model ℕ) (Y : CodedSet M)
    (X : Set ℕ) :
    IsSigma (Y : Set ℕ) 1 (· ∈ X) ↔
      ∃ φ : BareFormula L2 1 1, φ.IsSigma0 1 ∧
        ∀ x : ℕ, x ∈ X ↔ φ.Realize M ![x] ![Y] := by
  constructor
  · intro hX
    obtain ⟨c, hc⟩ := isSigma_one_iff_exists_code.mp hX
    refine ⟨evalDomFormula.substBoundN ![L2.numTerm (Encodable.encode c), &(Fin.last 0)],
      isSigma0_one_evalDomFormula.substBoundN _, fun x => ?_⟩
    rw [hc x, ← realize_evalDomFormula_encode M c (Encodable.encode x) Y]
    simp only [BareFormula.Realize, BoundedFormula.realize_substBoundN]
    refine iff_of_eq (congrArg (fun xs => evalDomFormula.Realize M xs ![Y])
      (funext fun i => by fin_cases i <;> simp))
  · rintro ⟨φ, hφ, hdef⟩
    exact (hφ.isSigma_realize_snoc (M := M) (Xs := ![Y]) (Y := (Y : Set ℕ)) Fin.elim0
      (fun j => by fin_cases j; exact TuringReducible.refl _)).of_eq fun x => by
        rw [hdef x, snoc_elim0]

/-- A subset `X ⊆ ℕ` is `Π⁰₁` relative to `Y` if and only if it is definable in an `ω`-model `M`
containing `Y` by a `Π⁰₁` formula of `L₂` with set parameter `Y`. -/
theorem isPi_one_iff_exists_pi01_formula (M : SecondOrder.Model ℕ) (Y : CodedSet M)
    (X : Set ℕ) :
    IsPi (Y : Set ℕ) 1 (· ∈ X) ↔
      ∃ ψ : BareFormula L2 1 1, ψ.IsPi0 1 ∧
        ∀ x : ℕ, x ∈ X ↔ ψ.Realize M ![x] ![Y] := by
  constructor
  · intro hX
    obtain ⟨φ, hφ, hdef⟩ :=
      (isSigma_one_iff_exists_sigma01_formula M Y Xᶜ).mp (isSigma_not_iff.mpr hX)
    refine ⟨φ.pushNot, by simpa using hφ.pushNot, fun x => ?_⟩
    rw [BareFormula.Realize, BoundedFormula.realize_pushNot, ← BareFormula.Realize, ← hdef x]
    simp
  · rintro ⟨ψ, hψ, hdef⟩
    exact (hψ.isPi_realize_snoc (M := M) (Xs := ![Y]) (Y := (Y : Set ℕ)) Fin.elim0
      (fun j => by fin_cases j; exact TuringReducible.refl _)).of_eq fun x => by
        rw [hdef x, snoc_elim0]

/-- A subset `X ⊆ ℕ` is Turing reducible to `Y` if and only if it is `Δ⁰₁`-definable in an
`ω`-model `M` containing `Y` with set parameter `Y` [S, II.1.6]. -/
theorem turingReducible_iff_exists_delta01_formula (M : SecondOrder.Model ℕ) (Y : CodedSet M)
    (X : Set ℕ) :
    TuringReducible X.oracle (Y : Set ℕ).oracle ↔
      ∃ (φ ψ : BareFormula L2 1 1), φ.IsSigma0 1 ∧ ψ.IsPi0 1 ∧
        (∀ x : ℕ, φ.Realize M ![x] ![Y] ↔
          ψ.Realize M ![x] ![Y]) ∧
        ∀ x : ℕ, x ∈ X ↔ φ.Realize M ![x] ![Y] := by
  rw [← isDelta_one_mem_iff_turingReducible, isDelta_iff]
  constructor
  · rintro ⟨hS, hP⟩
    obtain ⟨φ, hφ, hφdef⟩ := (isSigma_one_iff_exists_sigma01_formula M Y X).mp hS
    obtain ⟨ψ, hψ, hψdef⟩ := (isPi_one_iff_exists_pi01_formula M Y X).mp hP
    exact ⟨φ, ψ, hφ, hψ, fun x => (hφdef x).symm.trans (hψdef x), hφdef⟩
  · rintro ⟨φ, ψ, hφ, hψ, hiff, hdef⟩
    exact ⟨(isSigma_one_iff_exists_sigma01_formula M Y X).mpr ⟨φ, hφ, hdef⟩,
      (isPi_one_iff_exists_pi01_formula M Y X).mpr ⟨ψ, hψ, fun x => (hdef x).trans (hiff x)⟩⟩

/-- Every `ω`-model of `delta01CA` is closed downward under Turing reducibility. -/
theorem mem_sets_of_turingReducible_of_models_delta01CA {M : SecondOrder.Model ℕ}
    (hM : M ⊨ delta01CA) {X Y : Set ℕ} (hY : Y ∈ M.sets)
    (hXY : TuringReducible X.oracle Y.oracle) : X ∈ M.sets := by
  let Y' : CodedSet M := ⟨Y, hY⟩
  obtain ⟨φ, ψ, hφ, hψ, hiff, hdef⟩ :=
    (turingReducible_iff_exists_delta01_formula M Y' X).mp hXY
  have hca := (M.satisfies_deltaCAInstance φ ψ).mp
    (models_delta0kCA_iff.mp hM 0 1 φ ψ hφ hψ) Fin.elim0 ![Y']
    (fun x => by rw [snoc_elim0]; exact hiff x)
  obtain ⟨Z, hZ⟩ := hca
  have hXZ : (Z : Set ℕ) = X := Set.ext fun x => by
    have hx := hZ x
    rw [snoc_elim0] at hx
    exact (SetLike.mem_coe.trans hx).trans (hdef x).symm
  exact hXZ ▸ Z.coe_mem_sets

/-- Every `ω`-model of `sigma0kCA 1` is closed under the Turing jump. -/
theorem jump_mem_sets_of_models_sigma0kCA_one {M : SecondOrder.Model ℕ}
    (hM : M ⊨ sigma0kCA 1) {Y : Set ℕ} (hY : Y ∈ M.sets) : Y.jump ∈ M.sets := by
  let Y' : CodedSet M := ⟨Y, hY⟩
  let φ : BareFormula L2 1 1 := evalDomFormula.substBoundN ![&(Fin.last 0), &(Fin.last 0)]
  have hφ : φ.IsSigma0 1 := isSigma0_one_evalDomFormula.substBoundN _
  obtain ⟨Z, hZ⟩ := (M.satisfies_caInstance φ).mp
    (models_sigma0kCA_iff.mp hM 0 1 φ hφ) Fin.elim0 ![Y']
  have hZY : (Z : Set ℕ) = Y.jump := Set.ext fun e => by
    have hmem : e ∈ Z ↔ φ.Realize M ![e] ![Y'] := by
      have he := hZ e
      rwa [snoc_elim0] at he
    have heval : φ.Realize M ![e] ![Y'] ↔ e ∈ Y.jump := by
      rw [Set.mem_jump]
      have hdom : evalDomFormula.Realize M ![e, e] ![Y'] ↔
          (Code.eval Y.oracle (Denumerable.ofNat Code e) e).Dom :=
        realize_evalDomFormula M e e Y'
      rw [← hdom]
      simp only [φ, BareFormula.Realize, BoundedFormula.realize_substBoundN]
      exact iff_of_eq (congrArg (fun xs => evalDomFormula.Realize M xs ![Y'])
        (funext fun i => by fin_cases i <;> simp))
    exact (SetLike.mem_coe.trans hmem).trans heval
  exact hZY ▸ Z.coe_mem_sets

end DefinabilityBridge

end TauCeti.SecondOrderArithmetic
