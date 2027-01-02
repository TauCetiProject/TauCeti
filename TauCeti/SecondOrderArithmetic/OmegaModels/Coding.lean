/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Computability.RE
public import TauCeti.Computability.TuringDegree
public import TauCeti.SecondOrderArithmetic.Coding.Sequence.Total
public import TauCeti.SecondOrderArithmetic.OmegaModels.Axioms
import Mathlib.Data.List.GetD
import TauCeti.Computability.Hierarchy.Closure
import TauCeti.Computability.Hierarchy.One
import TauCeti.Computability.Primrec.Basic
import TauCeti.Computability.Primrec.List
import TauCeti.SecondOrderArithmetic.OmegaModels.Definability

/-!
# Computability of arithmetic coding in ω-models

Quadratic pairing on the standard numbers is primitive recursive. In any ω-model, the
coded total sequences are exactly the quadratic graphs of functions `ℕ → ℕ`
(`TauCeti.SecondOrder.CodedSet.isNatSeq_iff_exists_natSeqGraph`). Such a graph is Turing
reducible to a set precisely when its sequence is computable relative to that set.

The bounded formulas for sequence codes and entries give computable tests for both
relations. Using `natSeqGraph` and unique coding in the full standard model, we identify
lists of natural numbers with canonical finite sequence codes (Simpson, *Subsystems of
Second Order Arithmetic*, §II.2). The encoding `List.seqCode` and its restriction
`List.binarySeqCode` to lists of bits are computable injections with computable ranges.
-/

public section

open TauCeti.SecondOrder TauCeti.SecondOrderArithmetic TauCeti.ArithmeticalHierarchy
open scoped FirstOrder TauCeti.SecondOrder TauCeti.SecondOrderArithmetic.L2

namespace TauCeti.SecondOrderArithmetic.L2

/-- Standard quadratic pairing is primitive recursive. -/
theorem primrec_pair : Primrec₂ (L2.pair (N := ℕ)) :=
  (Primrec.nat_add.comp (Primrec.nat_mul.comp Primrec.nat_add Primrec.nat_add)
    Primrec.fst).to₂.of_eq fun i j => (L2.pair_eq i j).symm

private theorem computablePred_realize₂ {φ : BareFormula L2 2 0} (hφ : φ.IsSigma00) :
    ComputablePred fun p : ℕ × ℕ => φ.Realize stdModel ![p.1, p.2] Fin.elim0 := by
  have hxs : Primrec fun p : ℕ × ℕ => ![p.1, p.2] :=
    Primrec.fin_cons.comp .fst (Primrec.fin_cons.comp .snd (.const ![]))
  exact isSigma_zero_empty_iff_computablePred.mp
    ((hφ.isSigma_zero_realize (M := stdModel) (Xs := Fin.elim0)
      (fun i => i.elim0)).preimage hxs.computableIn)

/-- Validity of a canonical sequence code is computable uniformly in the length. -/
theorem computablePred_isSeqCode :
    ComputablePred fun p : ℕ × ℕ => IsSeqCode p.1 p.2 := by
  let φ : BareFormula L2 2 0 := isSeqCodeFormula (&0) (&1)
  refine (computablePred_realize₂ (φ := φ) (by simp [φ])).of_eq fun p => ?_
  simp [φ, realize_isSeqCodeFormula (models_basicAxioms_nat stdModel)
    (models_sigma0kInd_nat stdModel 0)]

/-- The binary code test on the standard numbers is computable uniformly in the length. -/
theorem computablePred_isBinarySeqCode :
    ComputablePred fun p : ℕ × ℕ => IsBinarySeqCode p.1 p.2 := by
  let φ : BareFormula L2 2 0 := isBinarySeqCodeFormula (&0) (&1)
  refine (computablePred_realize₂ (φ := φ) (by simp [φ])).of_eq fun p => ?_
  simp [φ, realize_isBinarySeqCodeFormula (models_basicAxioms_nat stdModel)
    (models_sigma0kInd_nat stdModel 0)]

/-- The entry relation on standard sequence codes is computable in all three arguments. -/
theorem computablePred_seqAt :
    ComputablePred fun p : ℕ × ℕ × ℕ => SeqAt p.1 p.2.1 p.2.2 := by
  let φ : BareFormula L2 3 0 := seqAtFormula (&0) (&1) (&2)
  have hφ : φ.IsSigma00 := by simp [φ]
  have hxs : Primrec fun p : ℕ × ℕ × ℕ => ![p.1, p.2.1, p.2.2] :=
    Primrec.fin_cons.comp .fst (Primrec.fin_cons.comp (Primrec.fst.comp .snd)
      (Primrec.fin_cons.comp (Primrec.snd.comp .snd) (.const ![])))
  apply isSigma_zero_empty_iff_computablePred.mp
  refine ((hφ.isSigma_zero_realize (M := stdModel) (Xs := Fin.elim0)
    (fun i => i.elim0)).preimage hxs.computableIn).of_eq fun p => ?_
  simp [φ, realize_seqAtFormula (models_basicAxioms_nat stdModel)
    (models_sigma0kInd_nat stdModel 0)]

end TauCeti.SecondOrderArithmetic.L2

namespace TauCeti.SecondOrderArithmetic

/-- The graph of a sequence of natural numbers under quadratic pairing. -/
def natSeqGraph (f : ℕ → ℕ) : Set ℕ :=
  Set.range fun i => L2.pair i (f i)

theorem natSeqGraph_def (f : ℕ → ℕ) :
    natSeqGraph f = Set.range fun i => L2.pair i (f i) :=
  (rfl)

theorem mem_natSeqGraph_iff {f : ℕ → ℕ} {p : ℕ} :
    p ∈ natSeqGraph f ↔ ∃ i, L2.pair i (f i) = p :=
  (Iff.rfl)

-- Read the graph before the simplifier expands the quadratic polynomial.
@[simp↓]
theorem pair_mem_natSeqGraph_iff {f : ℕ → ℕ} {i j : ℕ} :
    L2.pair i j ∈ natSeqGraph f ↔ j = f i := by
  rw [mem_natSeqGraph_iff]
  simp [-L2.pair_eq, eq_comm,
    L2.pair_inj (models_basicAxioms_nat stdModel) (models_sigma0kInd_nat stdModel 0)]

/-- A quadratic graph determines its sequence. -/
theorem natSeqGraph_injective : Function.Injective natSeqGraph := by
  intro f g h
  funext i
  rw [← pair_mem_natSeqGraph_iff, ← h, pair_mem_natSeqGraph_iff]

@[simp]
theorem natSeqGraph_inj {f g : ℕ → ℕ} : natSeqGraph f = natSeqGraph g ↔ f = g :=
  natSeqGraph_injective.eq_iff

/-- A sequence of natural numbers is computable in `P` exactly when its quadratic graph
is Turing reducible to `P`. -/
theorem turingReducible_natSeqGraph_iff_computableIn (f : ℕ → ℕ) (P : Set ℕ) :
    TuringReducible (natSeqGraph f).oracle P.oracle ↔ ComputableIn {P.oracle} f := by
  rw [← isSigma_zero_mem_iff_turingReducible]
  constructor
  · intro h
    have hg : IsSigma P 0 fun p : ℕ × ℕ => p.2 = f p.1 :=
      (h.preimage L2.primrec_pair.computableIn).of_eq fun _ => pair_mem_natSeqGraph_iff
    exact hg.one_of_zero.computableIn_of_graph
  · intro hf
    have hpair : ComputableIn {P.oracle} (fun i => L2.pair i (f i)) :=
      L2.primrec_pair.computableIn.comp (ComputableIn.id.pair hf)
    have heq : IsSigma P 0 fun p : ℕ × ℕ => L2.pair p.2 (f p.2) = p.1 :=
      isSigma_zero_iff.mpr ⟨_, Primrec.beq.computableIn.comp
        ((hpair.comp ComputableIn.snd).pair ComputableIn.fst), by simp⟩
    refine (heq.exists_le ComputableIn.id).of_eq fun p => ?_
    rw [mem_natSeqGraph_iff]
    refine ⟨fun ⟨i, _, hi⟩ => ⟨i, hi⟩, ?_⟩
    rintro ⟨i, rfl⟩
    exact ⟨i, (L2.le_iff _ _).mp (L2.left_le_pair (models_basicAxioms_nat stdModel)
      (models_sigma0kInd_nat stdModel 0) _ _), rfl⟩

end TauCeti.SecondOrderArithmetic

namespace TauCeti.SecondOrder.CodedSet

/-- A set in an ω-model codes a total sequence iff it is the quadratic graph of
a function on the natural numbers. -/
theorem isNatSeq_iff_exists_natSeqGraph {M : Model ℕ} {F : CodedSet M} :
    F.IsNatSeq ↔ ∃ f, (F : Set ℕ) = natSeqGraph f := by
  constructor
  · intro hseq
    obtain ⟨hp, htotal⟩ := (isNatSeq_def F).mp hseq
    choose f hf using fun i => (htotal i).exists
    refine ⟨f, Set.ext fun p => ?_⟩
    rw [mem_natSeqGraph_iff]
    refine ⟨fun hmem => ?_, ?_⟩
    · obtain ⟨i, j, rfl⟩ := hp p hmem
      exact ⟨i, congrArg (L2.pair i) (hseq.eq_of_mem (hf i) hmem)⟩
    · rintro ⟨i, rfl⟩
      exact hf i
  · rintro ⟨f, hf⟩
    rw [isNatSeq_def]
    simp only [← SetLike.mem_coe, hf, pair_mem_natSeqGraph_iff, existsUnique_eq,
      forall_const, and_true]
    intro p hp
    obtain ⟨i, rfl⟩ := mem_natSeqGraph_iff.mp hp
    exact ⟨i, _, rfl⟩

end TauCeti.SecondOrder.CodedSet

namespace List

private theorem exists_seqCode (σ : List ℕ) :
    ∃ s, L2.IsSeqCode s σ.length ∧
      ∀ i (hi : i < σ.length) j, L2.SeqAt s i j ↔ j = σ[i] := by
  let f := fun i => σ.getD i 0
  let G : CodedSet stdModel := ⟨natSeqGraph f, mem_sets_stdModel _⟩
  have hG : G.IsNatSeq := CodedSet.isNatSeq_iff_exists_natSeqGraph.mpr
    ⟨f, CodedSet.coe_mk (mem_sets_stdModel _)⟩
  obtain ⟨s, ⟨hs, h⟩, -⟩ := hG.existsUnique_prefix (models_basicAxioms_nat stdModel)
    (models_sigma0kInd_nat stdModel 1) σ.length
  refine ⟨s, hs, fun i hi j => ?_⟩
  rw [h i j ((L2.lt_iff _ _).mpr hi), CodedSet.mem_mk, pair_mem_natSeqGraph_iff]
  dsimp only [f]
  rw [getD_eq_getElem _ _ hi]

/-- The unique canonical sequence code in standard arithmetic for the entries of `σ`. -/
noncomputable def seqCode (σ : List ℕ) : ℕ :=
  (exists_seqCode σ).choose

/-- Inside the length of the list, the coded entries are precisely its elements. -/
@[simp]
theorem seqAt_seqCode_iff {σ : List ℕ} {i j : ℕ} (hi : i < σ.length) :
    L2.SeqAt σ.seqCode i j ↔ j = σ[i] :=
  (exists_seqCode σ).choose_spec.2 i hi j

/-- A list codes a canonical sequence of its own length. -/
@[simp↓]
theorem isSeqCode_seqCode (σ : List ℕ) : L2.IsSeqCode σ.seqCode σ.length :=
  (exists_seqCode σ).choose_spec.1

@[simp↓]
theorem isSeqPrefix_seqCode_iff {σ τ : List ℕ} :
    L2.IsSeqPrefix σ.seqCode τ.seqCode ↔ σ <+: τ := by
  rw [L2.isSeqPrefix_iff_of_isSeqCode (models_basicAxioms_nat stdModel)
    (models_sigma0kInd_nat stdModel 0) σ.isSeqCode_seqCode
    τ.isSeqCode_seqCode, L2.le_iff, prefix_iff_getElem]
  refine ⟨fun ⟨hle, h⟩ => ⟨hle, fun i hi => ?_⟩, fun ⟨hle, h⟩ => ⟨hle, fun i j hi => ?_⟩⟩
  · have he := h i σ[i] ((L2.lt_iff _ _).mpr hi)
    rw [seqAt_seqCode_iff hi, seqAt_seqCode_iff (hi.trans_le hle)] at he
    exact he.mp rfl
  · have hi' := (L2.lt_iff _ _).mp hi
    rw [seqAt_seqCode_iff hi', seqAt_seqCode_iff (hi'.trans_le hle), h i hi']

/-- Distinct lists of natural numbers have distinct canonical codes. -/
theorem seqCode_injective : Function.Injective seqCode := by
  intro σ τ h
  have hp := L2.IsSeqPrefix.refl σ.isSeqCode_seqCode
  have hστ : σ <+: τ := isSeqPrefix_seqCode_iff.mp (by rwa [← h])
  have hτσ : τ <+: σ := isSeqPrefix_seqCode_iff.mp (by rwa [← h])
  exact hστ.eq_of_length_le hτσ.length_le

@[simp↓]
theorem seqCode_inj {σ τ : List ℕ} : σ.seqCode = τ.seqCode ↔ σ = τ :=
  seqCode_injective.eq_iff

@[simp]
theorem seqCode_nil : ([] : List ℕ).seqCode = 0 := by
  have hs : L2.IsSeqCode ([] : List ℕ).seqCode L2.zero := by
    simpa only [L2.zero_eq, length_nil] using isSeqCode_seqCode []
  simpa using hs.eq_zero_of_isSeqCode_zero (models_basicAxioms_nat stdModel)
    (models_sigma0kInd_nat stdModel 0)

/-- A number codes a given list iff it is a valid code of the right length with the
specified entries. -/
theorem eq_seqCode_iff {s : ℕ} {σ : List ℕ} :
    s = σ.seqCode ↔ L2.IsSeqCode s σ.length ∧
      ∀ i < σ.length, L2.SeqAt s i (σ.getD i 0) := by
  have hB := models_basicAxioms_nat stdModel
  have hI := models_sigma0kInd_nat stdModel 0
  constructor
  · rintro rfl
    exact ⟨σ.isSeqCode_seqCode, fun i hi => by
      rw [getD_eq_getElem _ _ hi, seqAt_seqCode_iff hi]⟩
  · rintro ⟨hs, h⟩
    refine hs.ext hB hI σ.isSeqCode_seqCode fun i j hi => ?_
    have hi' := (L2.lt_iff _ _).mp hi
    have hat := h i hi'
    rw [getD_eq_getElem _ _ hi'] at hat
    rw [seqAt_seqCode_iff hi']
    exact ⟨fun hj => hs.eq_of_seqAt hB hI hj hat, fun hj => hj.symm ▸ hat⟩

/-- Translation from lists of natural numbers to canonical Gödel codes is computable. -/
theorem computable_seqCode : Computable seqCode := by
  have hseq : IsSigma ∅ 0 fun p : List ℕ × ℕ => L2.IsSeqCode p.2 p.1.length :=
    (isSigma_zero_empty_iff_computablePred.mpr L2.computablePred_isSeqCode).preimage
      (Primrec.snd.pair (Primrec.list_length.comp .fst)).computableIn
  have hat : IsSigma ∅ 0 fun p : (List ℕ × ℕ) × ℕ =>
      L2.SeqAt p.1.2 p.2 (p.1.1.getD p.2 0) :=
    (isSigma_zero_empty_iff_computablePred.mpr L2.computablePred_seqAt).preimage
      ((Primrec.snd.comp .fst).pair (Primrec.snd.pair
        ((Primrec.list_getD 0).comp (Primrec.fst.comp .fst) .snd))).computableIn
  have hgraph : IsSigma ∅ 0 fun p : List ℕ × ℕ => p.2 = p.1.seqCode :=
    (hseq.and (hat.forall_lt (Primrec.list_length.comp .fst).computableIn)).of_eq
      fun _ => eq_seqCode_iff.symm
  simpa using hgraph.one_of_zero.computableIn_of_graph

end List

namespace TauCeti.SecondOrderArithmetic.L2

open List

/-- Every canonical sequence code over the standard numbers comes from a list. -/
theorem isSeqCode_iff_exists_list {s n : ℕ} :
    IsSeqCode s n ↔ ∃ σ : List ℕ, σ.length = n ∧ σ.seqCode = s := by
  constructor
  · intro hs
    have hex := fun i : Fin n => (hs.existsUnique_seqAt (models_basicAxioms_nat stdModel)
      (models_sigma0kInd_nat stdModel 0) ((L2.lt_iff _ _).mpr i.isLt)).exists
    choose f hf using hex
    refine ⟨ofFn f, length_ofFn, ?_⟩
    rw [eq_comm, eq_seqCode_iff, length_ofFn]
    refine ⟨hs, fun i hi => ?_⟩
    rw [getD_eq_getElem _ _ (by simpa using hi), List.getElem_ofFn]
    exact hf ⟨i, hi⟩
  · rintro ⟨σ, rfl, rfl⟩
    exact σ.isSeqCode_seqCode

end TauCeti.SecondOrderArithmetic.L2

namespace List

/-- The canonical sequence code of a bit string, using the digits zero and one. -/
noncomputable def binarySeqCode (σ : List Bool) : ℕ :=
  (σ.map Bool.toNat).seqCode

theorem binarySeqCode_def (σ : List Bool) : σ.binarySeqCode = (σ.map Bool.toNat).seqCode :=
  (rfl)

/-- Inside the length of the list, the coded entries are precisely its bits. -/
@[simp]
theorem seqAt_binarySeqCode_iff {σ : List Bool} {i j : ℕ} (hi : i < σ.length) :
    L2.SeqAt σ.binarySeqCode i j ↔ j = σ[i].toNat := by
  rw [binarySeqCode_def, seqAt_seqCode_iff (by simpa using hi), getElem_map]

/-- The code of a list of bits is a binary sequence code of the same length. -/
@[simp↓]
theorem isBinarySeqCode_binarySeqCode (σ : List Bool) :
    L2.IsBinarySeqCode σ.binarySeqCode σ.length := by
  rw [L2.isBinarySeqCode_def]
  refine ⟨?_, fun i j hi hj => ?_⟩
  · simpa only [binarySeqCode_def, length_map] using (σ.map Bool.toNat).isSeqCode_seqCode
  · have hi' := (L2.lt_iff _ _).mp hi
    rw [(seqAt_binarySeqCode_iff hi').mp hj, L2.zero_eq, L2.one_eq]
    cases σ[i] <;> simp

@[simp↓]
theorem isSeqPrefix_binarySeqCode_iff {σ τ : List Bool} :
    L2.IsSeqPrefix σ.binarySeqCode τ.binarySeqCode ↔ σ <+: τ := by
  rw [binarySeqCode_def, binarySeqCode_def, isSeqPrefix_seqCode_iff]
  exact prefix_map_iff_of_injective (Function.LeftInverse.injective
    (g := fun n => n == 1) Bool.toNat_beq_one)

/-- Distinct lists of bits have distinct canonical codes. -/
theorem binarySeqCode_injective : Function.Injective binarySeqCode :=
  seqCode_injective.comp (map_injective_iff.mpr
    (Function.LeftInverse.injective (g := fun n => n == 1) Bool.toNat_beq_one))

@[simp↓]
theorem binarySeqCode_inj {σ τ : List Bool} : σ.binarySeqCode = τ.binarySeqCode ↔ σ = τ :=
  binarySeqCode_injective.eq_iff

@[simp]
theorem binarySeqCode_nil : ([] : List Bool).binarySeqCode = 0 := by
  rw [binarySeqCode_def, map_nil, seqCode_nil]

/-- A binary code represents a given bit string iff its length and entries agree. -/
theorem eq_binarySeqCode_iff {s : ℕ} {σ : List Bool} :
    s = σ.binarySeqCode ↔ L2.IsBinarySeqCode s σ.length ∧
      ∀ i < σ.length, L2.SeqAt s i (σ.getD i false).toNat := by
  constructor
  · rintro rfl
    exact ⟨σ.isBinarySeqCode_binarySeqCode, fun i hi => by
      rw [getD_eq_getElem _ _ hi, seqAt_binarySeqCode_iff hi]⟩
  · rintro ⟨hs, h⟩
    rw [binarySeqCode_def, eq_seqCode_iff, length_map]
    refine ⟨hs.isSeqCode, fun i hi => ?_⟩
    simpa only [← getD_map σ false Bool.toNat, Bool.toNat_false] using h i hi

/-- Translation from Boolean lists to canonical Gödel codes is computable. -/
theorem computable_binarySeqCode : Computable binarySeqCode := by
  have hmap : Primrec (map Bool.toNat) :=
    Primrec.list_map .id (Primrec.bool_toNat.comp .snd).to₂
  exact computable_seqCode.comp hmap.to_comp

end List

namespace TauCeti.SecondOrderArithmetic.L2

open List

/-- Every canonical binary sequence code over the standard numbers comes from a list of bits. -/
theorem isBinarySeqCode_iff_exists_list {s n : ℕ} :
    IsBinarySeqCode s n ↔ ∃ σ : List Bool, σ.length = n ∧ σ.binarySeqCode = s := by
  constructor
  · intro hs
    obtain ⟨σ, rfl, rfl⟩ := isSeqCode_iff_exists_list.mp hs.isSeqCode
    refine ⟨σ.map (· == 1), length_map _, ?_⟩
    rw [binarySeqCode_def, seqCode_inj, map_map]
    apply List.ext_getElem
    · simp
    intro i _ hi
    rw [getElem_map, Function.comp_apply]
    have hb := ((isBinarySeqCode_def _ _).mp hs).2 i σ[i] ((L2.lt_iff _ _).mpr hi)
      ((seqAt_seqCode_iff hi).mpr rfl)
    rw [zero_eq, one_eq] at hb
    rcases hb with h | h <;> simp [h]
  · rintro ⟨σ, rfl, rfl⟩
    exact σ.isBinarySeqCode_binarySeqCode

end TauCeti.SecondOrderArithmetic.L2

namespace List

private theorem computablePred_range_seqCode_comp {α : Type*} (f : α → List ℕ)
    (h : ComputablePred fun p : ℕ × ℕ => ∃ a, (f a).length = p.2 ∧ (f a).seqCode = p.1) :
    ComputablePred (· ∈ Set.range (seqCode ∘ f)) := by
  -- The length never exceeds the proposed code, so a bounded search suffices.
  apply isSigma_zero_empty_iff_computablePred.mp
  refine ((isSigma_zero_empty_iff_computablePred.mpr h).exists_le ComputableIn.id).of_eq
    fun s => ?_
  constructor
  · rintro ⟨_, -, a, _, ha⟩
    exact ⟨a, ha⟩
  · rintro ⟨a, rfl⟩
    exact ⟨_, (L2.le_iff _ _).mp ((f a).isSeqCode_seqCode.le_self
      (models_basicAxioms_nat stdModel) (models_sigma0kInd_nat stdModel 0)), a, rfl, rfl⟩

/-- The set of canonical codes of lists of natural numbers is computable. -/
theorem computablePred_range_seqCode : ComputablePred (· ∈ Set.range seqCode) :=
  computablePred_range_seqCode_comp id
    (L2.computablePred_isSeqCode.of_eq fun _ => L2.isSeqCode_iff_exists_list)

/-- The set of canonical codes of lists of bits is computable. -/
theorem computablePred_range_binarySeqCode :
    ComputablePred (· ∈ Set.range binarySeqCode) := by
  apply computablePred_range_seqCode_comp (map Bool.toNat)
  refine L2.computablePred_isBinarySeqCode.of_eq fun p => ?_
  simp only [length_map, ← binarySeqCode_def, L2.isBinarySeqCode_iff_exists_list]

end List
