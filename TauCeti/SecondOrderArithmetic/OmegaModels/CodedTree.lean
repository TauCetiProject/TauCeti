/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.SecondOrderArithmetic.Coding.Tree
public import TauCeti.SecondOrderArithmetic.OmegaModels.ScottSet
import Mathlib.Data.List.GetD
import TauCeti.Computability.Hierarchy.Closure
import TauCeti.Computability.Hierarchy.One
import TauCeti.Computability.Primrec.Basic
import TauCeti.Computability.Primrec.List
import TauCeti.SecondOrderArithmetic.OmegaModels.Axioms
import TauCeti.SecondOrderArithmetic.OmegaModels.Definability

/-!
# Binary trees in ω-models

The internal formulation of weak König's lemma uses canonical Gödel codes of finite
sequences and graphs under quadratic pairing. Scott sets use lists of bits and sets of
positions of ones. This file identifies the two representations, including their Turing
degrees, so that one can transfer path existence without enlarging the second-order part.

The main result `TauCeti.SecondOrderArithmetic.isScottSet_iff_forall_exists_codedPath`
characterizes Scott sets as Turing ideals closed under taking coded paths through
infinite binary trees. The individual tree and path correspondences hold in any ω-model,
even before assuming closure under Turing reducibility.

## References

* S. G. Simpson, *Subsystems of Second Order Arithmetic*, 2nd ed., §§II.2, VIII.2.
* D. D. Dzhafarov and C. Mummert, *Reverse Mathematics*, §§4.6, 5.6.
-/

public section

open TauCeti.SecondOrder TauCeti.SecondOrderArithmetic
open scoped FirstOrder TauCeti.SecondOrder Computability TauCeti.SecondOrderArithmetic.L2

namespace TauCeti.SecondOrderArithmetic

/-- The graph of a bit sequence under the quadratic pairing of second-order arithmetic. -/
def binaryPathGraph (f : ℕ → Bool) : Set ℕ :=
  Set.range fun i => L2.pair i (f i).toNat

theorem binaryPathGraph_def (f : ℕ → Bool) :
    binaryPathGraph f = Set.range fun i => L2.pair i (f i).toNat :=
  (rfl)

theorem mem_binaryPathGraph_iff {f : ℕ → Bool} {p : ℕ} :
    p ∈ binaryPathGraph f ↔ ∃ i, L2.pair i (f i).toNat = p :=
  (Iff.rfl)

-- Read the graph before the simplifier expands the quadratic polynomial.
@[simp↓]
theorem pair_mem_binaryPathGraph_iff {f : ℕ → Bool} {i j : ℕ} :
    L2.pair i j ∈ binaryPathGraph f ↔ j = (f i).toNat := by
  rw [mem_binaryPathGraph_iff]
  simp [-L2.pair_eq, eq_comm,
    L2.pair_inj (models_basicAxioms_nat stdModel) (models_sigma0kInd_nat stdModel 0)]

/-- The ones column of the quadratic graph recovers the set coding the path. -/
theorem pathSet_eq_preimage_binaryPathGraph (f : ℕ → Bool) :
    pathSet f = (fun i => L2.pair i 1) ⁻¹' binaryPathGraph f := by
  ext i
  rw [Set.mem_preimage, pair_mem_binaryPathGraph_iff, eq_comm, Bool.toNat_eq_one,
    mem_pathSet_iff]

/-- A quadratic graph determines the entire bit sequence. -/
theorem binaryPathGraph_injective : Function.Injective binaryPathGraph := by
  intro f g h
  apply pathSet_injective
  rw [pathSet_eq_preimage_binaryPathGraph, h, ← pathSet_eq_preimage_binaryPathGraph]

@[simp]
theorem binaryPathGraph_inj {f g : ℕ → Bool} : binaryPathGraph f = binaryPathGraph g ↔ f = g :=
  binaryPathGraph_injective.eq_iff

end TauCeti.SecondOrderArithmetic

namespace List

private theorem exists_binarySeqCode (σ : List Bool) :
    ∃ s, L2.IsSeqCode s σ.length ∧
      ∀ i (hi : i < σ.length) j, L2.SeqAt s i j ↔ j = σ[i].toNat := by
  let f := fun i => σ.getD i false
  let G : CodedSet stdModel := ⟨binaryPathGraph f, mem_sets_stdModel _⟩
  have hG : ∀ i j, L2.pair i j ∈ G ↔ j = (f i).toNat := fun i j =>
    (CodedSet.mem_mk _ _).trans pair_mem_binaryPathGraph_iff
  obtain ⟨s, ⟨hs, h⟩, -⟩ := L2.existsUnique_seqCode (models_basicAxioms_nat stdModel)
    (models_sigma0kInd_nat stdModel 1) (models_sigma0kCA_zero_of_models_RCA0 stdModel_models_RCA0)
    σ.length G (fun i _ => by simp only [hG, existsUnique_eq])
  refine ⟨s, hs, fun i hi j => ?_⟩
  rw [h i j ((L2.lt_iff _ _).mpr hi), hG]
  dsimp only [f]
  rw [getD_eq_getElem _ _ hi]

/-- The unique canonical sequence code in standard arithmetic for the bits of `σ`. -/
noncomputable def binarySeqCode (σ : List Bool) : ℕ :=
  (exists_binarySeqCode σ).choose

/-- Inside the length of the list, the coded entries are precisely its bits. -/
@[simp]
theorem seqAt_binarySeqCode_iff {σ : List Bool} {i j : ℕ} (hi : i < σ.length) :
    L2.SeqAt σ.binarySeqCode i j ↔ j = σ[i].toNat :=
  (exists_binarySeqCode σ).choose_spec.2 i hi j

/-- The code of a list of bits is a binary sequence code of the same length. -/
@[simp]
theorem isBinarySeqCode_binarySeqCode (σ : List Bool) :
    L2.IsBinarySeqCode σ.binarySeqCode σ.length := by
  rw [L2.isBinarySeqCode_def]
  refine ⟨(exists_binarySeqCode σ).choose_spec.1, fun i j hi hj => ?_⟩
  have hi' := (L2.lt_iff _ _).mp hi
  rw [(seqAt_binarySeqCode_iff hi').mp hj, L2.zero_eq, L2.one_eq]
  cases σ[i] <;> simp

@[simp]
theorem isSeqPrefix_binarySeqCode_iff {σ τ : List Bool} :
    L2.IsSeqPrefix σ.binarySeqCode τ.binarySeqCode ↔ σ <+: τ := by
  rw [L2.isSeqPrefix_iff_of_isSeqCode (models_basicAxioms_nat stdModel)
    (models_sigma0kInd_nat stdModel 0) σ.isBinarySeqCode_binarySeqCode.isSeqCode
    τ.isBinarySeqCode_binarySeqCode.isSeqCode, L2.le_iff, prefix_iff_getElem]
  refine ⟨fun ⟨hle, h⟩ => ⟨hle, fun i hi => ?_⟩, fun ⟨hle, h⟩ => ⟨hle, fun i j hi => ?_⟩⟩
  · have he := h i σ[i].toNat ((L2.lt_iff _ _).mpr hi)
    rw [seqAt_binarySeqCode_iff hi, seqAt_binarySeqCode_iff (hi.trans_le hle)] at he
    exact Bool.eq_iff_iff.mpr (by rw [← Bool.toNat_eq_one, ← Bool.toNat_eq_one, he.mp rfl])
  · have hi' := (L2.lt_iff _ _).mp hi
    rw [seqAt_binarySeqCode_iff hi', seqAt_binarySeqCode_iff (hi'.trans_le hle), h i hi']

/-- Distinct lists of bits have distinct canonical codes. -/
theorem binarySeqCode_injective : Function.Injective binarySeqCode := by
  intro σ τ h
  have hp := L2.IsSeqPrefix.refl σ.isBinarySeqCode_binarySeqCode.isSeqCode
  have hστ : σ <+: τ := isSeqPrefix_binarySeqCode_iff.mp (by rwa [← h])
  have hτσ : τ <+: σ := isSeqPrefix_binarySeqCode_iff.mp (by rwa [← h])
  exact hστ.eq_of_length_le hτσ.length_le

@[simp]
theorem binarySeqCode_inj {σ τ : List Bool} : σ.binarySeqCode = τ.binarySeqCode ↔ σ = τ :=
  binarySeqCode_injective.eq_iff

@[simp]
theorem binarySeqCode_nil : ([] : List Bool).binarySeqCode = 0 := by
  have hB := models_basicAxioms_nat stdModel
  have hz : L2.IsSeqCode (0 : ℕ) 0 := by simpa using L2.isSeqCode_zero_zero hB
  exact (isBinarySeqCode_binarySeqCode []).isSeqCode.ext hB (models_sigma0kInd_nat stdModel 0)
    hz (by simp)

end List

namespace TauCeti.SecondOrderArithmetic.L2

open List ArithmeticalHierarchy

/-- Every canonical binary sequence code over the standard numbers comes from a list. -/
theorem isBinarySeqCode_iff_exists_list {s n : ℕ} :
    L2.IsBinarySeqCode s n ↔ ∃ σ : List Bool, σ.length = n ∧ σ.binarySeqCode = s := by
  refine ⟨fun hs => ?_, ?_⟩
  · have hB := models_basicAxioms_nat stdModel
    have hI := models_sigma0kInd_nat stdModel 0
    have hex : ∀ i : Fin n, ∃ b : Bool, L2.SeqAt s i b.toNat := by
      intro i
      have hi := (L2.lt_iff _ _).mpr i.isLt
      obtain ⟨j, hj, -⟩ := hs.isSeqCode.existsUnique_seqAt hB hI hi
      rcases ((L2.isBinarySeqCode_def _ _).mp hs).2 i j hi hj with rfl | rfl
      · exact ⟨false, by simpa using hj⟩
      · exact ⟨true, by simpa using hj⟩
    choose f hf using hex
    refine ⟨ofFn f, length_ofFn, ?_⟩
    have hseq := (ofFn f).isBinarySeqCode_binarySeqCode.isSeqCode
    rw [length_ofFn] at hseq
    refine hseq.ext hB hI hs.isSeqCode fun i j hi => ?_
    have hi' := (L2.lt_iff _ _).mp hi
    have hi₁ : i < (ofFn f).length := by simpa using hi'
    rw [seqAt_binarySeqCode_iff hi₁, List.getElem_ofFn]
    exact ⟨fun h => h.symm ▸ hf ⟨i, hi'⟩, fun h => hs.isSeqCode.eq_of_seqAt hB hI h (hf ⟨i, hi'⟩)⟩
  · rintro ⟨σ, rfl, rfl⟩
    exact σ.isBinarySeqCode_binarySeqCode

/-- Standard quadratic pairing is primitive recursive. -/
theorem primrec_pair : Primrec₂ (L2.pair (N := ℕ)) :=
  (Primrec.nat_add.comp (Primrec.nat_mul.comp Primrec.nat_add Primrec.nat_add)
    Primrec.fst).to₂.of_eq fun i j => (L2.pair_eq i j).symm

/-- The binary code test on the standard numbers is computable uniformly in the length. -/
theorem computablePred_isBinarySeqCode :
    ComputablePred fun p : ℕ × ℕ => IsBinarySeqCode p.1 p.2 := by
  let φ : BareFormula L2 2 0 := isBinarySeqCodeFormula (&0) (&1)
  have hφ : φ.IsSigma00 := by simp [φ]
  have hxs : Primrec fun p : ℕ × ℕ => ![p.1, p.2] :=
    Primrec.fin_cons.comp .fst (Primrec.fin_cons.comp .snd (.const ![]))
  apply isSigma_zero_empty_iff_computablePred.mp
  refine ((hφ.isSigma_zero_realize (M := stdModel) (Xs := Fin.elim0)
    (fun i => i.elim0)).preimage hxs.computableIn).of_eq fun p => ?_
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

open TauCeti.ArithmeticalHierarchy

namespace List

/-- Testing a proposed code only requires checking the length, validity and finitely many
entries. -/
theorem eq_binarySeqCode_iff {s : ℕ} {σ : List Bool} :
    s = σ.binarySeqCode ↔ L2.IsBinarySeqCode s σ.length ∧
      ∀ i < σ.length, L2.SeqAt s i (σ.getD i false).toNat := by
  have hB := models_basicAxioms_nat stdModel
  have hI := models_sigma0kInd_nat stdModel 0
  constructor
  · rintro rfl
    exact ⟨σ.isBinarySeqCode_binarySeqCode, fun i hi => by
      rw [getD_eq_getElem _ _ hi, seqAt_binarySeqCode_iff hi]⟩
  · rintro ⟨hs, h⟩
    refine hs.isSeqCode.ext hB hI σ.isBinarySeqCode_binarySeqCode.isSeqCode fun i j hi => ?_
    have hi' := (L2.lt_iff _ _).mp hi
    have hat := h i hi'
    rw [getD_eq_getElem _ _ hi'] at hat
    rw [seqAt_binarySeqCode_iff hi']
    exact ⟨fun hj => hs.isSeqCode.eq_of_seqAt hB hI hj hat, fun hj => hj.symm ▸ hat⟩

/-- Translation from Boolean lists to canonical Gödel codes is computable. -/
theorem computable_binarySeqCode : Computable binarySeqCode := by
  have hseq : IsSigma ∅ 0 fun p : List Bool × ℕ => L2.IsBinarySeqCode p.2 p.1.length :=
    (isSigma_zero_empty_iff_computablePred.mpr L2.computablePred_isBinarySeqCode).preimage
      (Primrec.snd.pair (Primrec.list_length.comp .fst)).computableIn
  have hat : IsSigma ∅ 0 fun p : (List Bool × ℕ) × ℕ =>
      L2.SeqAt p.1.2 p.2 (p.1.1.getD p.2 false).toNat :=
    (isSigma_zero_empty_iff_computablePred.mpr L2.computablePred_seqAt).preimage
      ((Primrec.snd.comp .fst).pair (Primrec.snd.pair (Primrec.bool_toNat.comp
        ((Primrec.list_getD false).comp (Primrec.fst.comp .fst) .snd)))).computableIn
  have hgraph : IsSigma ∅ 0 fun p : List Bool × ℕ => p.2 = p.1.binarySeqCode :=
    (hseq.and (hat.forall_lt (Primrec.list_length.comp .fst).computableIn)).of_eq
      fun _ => eq_binarySeqCode_iff.symm
  obtain ⟨b, hb, h⟩ := isSigma_zero_iff.mp hgraph
  have hex : ∀ σ, ∃ s, b (σ, s) = true := fun σ =>
    ⟨σ.binarySeqCode, (h _).mpr rfl⟩
  have hb₂ : ComputableIn₂ {(∅ : Set ℕ).oracle} (fun σ s => b (σ, s)) := hb
  have hfind : ComputableIn {(∅ : Set ℕ).oracle} (fun σ => Nat.find (hex σ)) :=
    ComputableIn.find (by simpa using hb₂) hex
  exact (by simpa using hfind : Computable fun σ => Nat.find (hex σ)).of_eq fun σ =>
    (h _).mp (Nat.find_spec (hex σ))

/-- Invalid codes can be rejected by checking only lengths up to the proposed code. -/
theorem computablePred_range_binarySeqCode :
    ComputablePred (· ∈ Set.range binarySeqCode) := by
  apply isSigma_zero_empty_iff_computablePred.mp
  refine ((isSigma_zero_empty_iff_computablePred.mpr
    L2.computablePred_isBinarySeqCode).exists_le ComputableIn.id).of_eq fun s => ?_
  constructor
  · rintro ⟨n, -, hs⟩
    obtain ⟨σ, -, hσ⟩ := L2.isBinarySeqCode_iff_exists_list.mp hs
    exact ⟨σ, hσ⟩
  · rintro ⟨σ, rfl⟩
    have hs := σ.isBinarySeqCode_binarySeqCode
    exact ⟨_, (L2.le_iff _ _).mp (hs.isSeqCode.le_self (models_basicAxioms_nat stdModel)
      (models_sigma0kInd_nat stdModel 0)), hs⟩

end List

namespace TauCeti.SecondOrderArithmetic

/-- For any set of binary strings, passing from list codes to internal sequence codes
preserves its Turing degree. -/
theorem turingEquivalent_image_binarySeqCode_encodeTree (T : Set (List Bool)) :
    (List.binarySeqCode '' T).oracle ≡ᵀ (encodeTree T).oracle := by
  constructor
  · have hT : IsSigma (encodeTree T) 0 (· ∈ T) := turingReducible_encodeTree_iff.mp .rfl
    have hc : ComputableIn {(encodeTree T).oracle} List.binarySeqCode :=
      List.computable_binarySeqCode.computableIn
    have hr : IsSigma (encodeTree T) 0 (· ∈ Set.range List.binarySeqCode) :=
      (isSigma_zero_empty_iff_computablePred.mpr List.computablePred_range_binarySeqCode).of_empty
    -- Enumerate both the image and its complement, accounting for invalid codes.
    apply isDelta_one_mem_iff_turingReducible.mp
    refine isDelta_iff.mpr ⟨hc.isSigma_one_mem_image hT.one_of_zero, isSigma_not_iff.mp ?_⟩
    have hcompl : IsSigma (encodeTree T) 0 (· ∈ Tᶜ) :=
      isSigma_not_iff.mpr (isPi_zero_iff.mpr hT)
    have hout := (isSigma_not_iff.mpr (isPi_zero_iff.mpr hr)).one_of_zero
    refine (hout.or (hc.isSigma_one_mem_image hcompl.one_of_zero)).of_eq fun s => ?_
    by_cases hs : s ∈ Set.range List.binarySeqCode
    · obtain ⟨σ, rfl⟩ := hs
      simp [List.binarySeqCode_injective.mem_set_image]
    · exact iff_of_true (.inl hs) (fun h => hs (Set.image_subset_range _ _ h))
  · apply turingReducible_encodeTree_iff.mpr
    have him : IsSigma (List.binarySeqCode '' T) 0 (· ∈ List.binarySeqCode '' T) :=
      isSigma_zero_mem_iff_turingReducible.mpr .rfl
    exact (him.preimage List.computable_binarySeqCode.computableIn).of_eq fun _ =>
      List.binarySeqCode_injective.mem_set_image

/-- The graph under quadratic pairing and the set of positions of ones encode the same
Turing degree. -/
theorem turingEquivalent_binaryPathGraph_pathSet (f : ℕ → Bool) :
    (binaryPathGraph f).oracle ≡ᵀ (pathSet f).oracle := by
  constructor
  · have hf := (turingReducible_pathSet_iff_computableIn f (pathSet f)).mp .rfl
    have hpair : ComputableIn {(pathSet f).oracle} (fun i => L2.pair i (f i).toNat) :=
      L2.primrec_pair.computableIn.comp
        (ComputableIn.id.pair (Primrec.bool_toNat.computableIn.comp hf))
    have heq : IsSigma (pathSet f) 0 fun p : ℕ × ℕ => L2.pair p.2 (f p.2).toNat = p.1 :=
      isSigma_zero_iff.mpr ⟨_, Primrec.beq.computableIn.comp
        ((hpair.comp ComputableIn.snd).pair ComputableIn.fst), by simp⟩
    refine isSigma_zero_mem_iff_turingReducible.mp
      ((heq.exists_le ComputableIn.id).of_eq fun p => ?_)
    rw [mem_binaryPathGraph_iff]
    refine ⟨fun ⟨i, _, hi⟩ => ⟨i, hi⟩, ?_⟩
    rintro ⟨i, rfl⟩
    exact ⟨i, (L2.le_iff _ _).mp (L2.left_le_pair (models_basicAxioms_nat stdModel)
      (models_sigma0kInd_nat stdModel 0) _ _), rfl⟩
  · rw [pathSet_eq_preimage_binaryPathGraph]
    exact Set.oracle_preimage_turingReducible _ (L2.primrec_pair.comp .id (.const 1)).to_comp

end TauCeti.SecondOrderArithmetic

namespace TauCeti.SecondOrder.CodedSet

open Descriptive.Tree

variable {M : Model ℕ} {T F : CodedSet M}

/-- In an ω-model a binary tree is exactly the image of a prefix-closed set of bit strings
under canonical sequence coding. -/
theorem isBinaryTree_iff_exists_image :
    T.IsBinaryTree ↔ ∃ U : Set (List Bool), SecondOrderArithmetic.IsBinaryTree U ∧
      (T : Set ℕ) = List.binarySeqCode '' U := by
  rw [isBinaryTree_def]
  constructor
  · rintro ⟨hcode, hdown⟩
    refine ⟨List.binarySeqCode ⁻¹' (T : Set ℕ), isTree_iff.mpr ?_,
      (Set.image_preimage_eq_of_subset ?_).symm⟩
    · intro σ a h
      exact hdown _ _ h (List.isSeqPrefix_binarySeqCode_iff.mpr (List.prefix_append σ [a]))
    · intro s hs
      obtain ⟨n, hn⟩ := hcode s hs
      obtain ⟨σ, -, rfl⟩ := L2.isBinarySeqCode_iff_exists_list.mp hn
      exact ⟨σ, rfl⟩
  · rintro ⟨U, hU, hT⟩
    simp only [← SetLike.mem_coe, hT, Set.mem_image]
    constructor
    · rintro _ ⟨σ, -, rfl⟩
      exact ⟨_, σ.isBinarySeqCode_binarySeqCode⟩
    · rintro s _ ⟨τ, hτ, rfl⟩ hp
      obtain ⟨n, -, hn⟩ := hp.isBinarySeqCode (models_basicAxioms_nat M)
        (models_sigma0kInd_nat M 0) τ.isBinarySeqCode_binarySeqCode
      obtain ⟨σ, -, rfl⟩ := L2.isBinarySeqCode_iff_exists_list.mp hn
      exact ⟨σ, hU.mem_of_prefix (List.isSeqPrefix_binarySeqCode_iff.mp hp) hτ, rfl⟩

/-- For binary trees in an ω-model the internal condition of having nodes at all lengths
corresponds to infinitude of the external tree. -/
theorem isInfiniteBinaryTree_iff_exists_image :
    T.IsInfiniteBinaryTree ↔ ∃ U : Set (List Bool), SecondOrderArithmetic.IsInfiniteBinaryTree U ∧
      (T : Set ℕ) = List.binarySeqCode '' U := by
  rw [isInfiniteBinaryTree_def, isBinaryTree_iff_exists_image]
  constructor
  · rintro ⟨⟨U, hU, hT⟩, hlen⟩
    refine ⟨U, isInfiniteTree_iff.mpr ⟨hU, ?_⟩, hT⟩
    have hex : ∀ n, ∃ σ ∈ U, σ.length = n := by
      intro n
      obtain ⟨s, hs, hn⟩ := hlen n
      rw [← SetLike.mem_coe, hT] at hs
      obtain ⟨σ, hσ, rfl⟩ := hs
      exact ⟨σ, hσ, σ.isBinarySeqCode_binarySeqCode.isSeqCode.unique_length
        (models_basicAxioms_nat M) (models_sigma0kInd_nat M 0) hn.isSeqCode⟩
    choose σ hσ heq using hex
    exact Set.infinite_of_injective_forall_mem (Function.LeftInverse.injective heq) hσ
  · rintro ⟨U, hU, hT⟩
    refine ⟨⟨U, hU.isTree, hT⟩, fun n => ?_⟩
    obtain ⟨σ, hσ, rfl⟩ := hU.exists_length (isFinitelyBranching_of_finite U) n
    exact ⟨σ.binarySeqCode, by rw [← SetLike.mem_coe, hT]; exact Set.mem_image_of_mem _ hσ,
      σ.isBinarySeqCode_binarySeqCode⟩

/-- The graphs of bit sequences are exactly the coded total sequences with binary values. -/
theorem exists_binaryPathGraph_iff :
    (∃ f, (F : Set ℕ) = binaryPathGraph f) ↔ F.IsNatSeq ∧
      ∀ i j : ℕ, L2.pair i j ∈ F → j = L2.zero ∨ j = L2.one := by
  constructor
  · rintro ⟨f, hf⟩
    rw [isNatSeq_def]
    simp only [← SetLike.mem_coe, hf, pair_mem_binaryPathGraph_iff, existsUnique_eq,
      forall_const, and_true, L2.zero_eq, L2.one_eq]
    constructor
    · intro p hp
      obtain ⟨i, rfl⟩ := mem_binaryPathGraph_iff.mp hp
      exact ⟨i, _, rfl⟩
    · rintro i j rfl
      cases f i <;> simp
  · rintro ⟨hseq, hbin⟩
    obtain ⟨hp, htotal⟩ := (isNatSeq_def F).mp hseq
    have hex : ∀ i, ∃ b : Bool, L2.pair i b.toNat ∈ F := by
      intro i
      obtain ⟨j, hj, -⟩ := htotal i
      rcases hbin i j hj with rfl | rfl
      · exact ⟨false, by simpa using hj⟩
      · exact ⟨true, by simpa using hj⟩
    choose f hf using hex
    refine ⟨f, Set.ext fun p => ?_⟩
    rw [mem_binaryPathGraph_iff]
    refine ⟨fun hmem => ?_, ?_⟩
    · obtain ⟨i, j, rfl⟩ := hp p hmem
      exact ⟨i, congrArg (L2.pair i) (hseq.eq_of_mem (hf i) hmem)⟩
    · rintro ⟨i, rfl⟩
      exact hf i

private theorem initialSegment_spec (f : ℕ → Bool) (k : ℕ) :
    L2.IsSeqCode (initialSegment f k).binarySeqCode k ∧
      ∀ i j : ℕ, L2.lt i k → (L2.SeqAt (initialSegment f k).binarySeqCode i j ↔
        j = (f i).toNat) := by
  have hs := (initialSegment f k).isBinarySeqCode_binarySeqCode.isSeqCode
  rw [length_initialSegment] at hs
  refine ⟨hs, fun i j hi => ?_⟩
  have hi' : i < (initialSegment f k).length := by simpa using hi
  rw [List.seqAt_binarySeqCode_iff hi', getElem_initialSegment]

/-- Binary paths in an ω-model correspond to external paths whose quadratic graphs belong
to the model. This also applies to sets of nodes that are not prefix closed. -/
theorem isPath_iff_exists_binaryPathGraph :
    F.IsPath T ↔ ∃ f, (F : Set ℕ) = binaryPathGraph f ∧
      SecondOrderArithmetic.IsPath f (List.binarySeqCode ⁻¹' (T : Set ℕ)) := by
  constructor
  · intro h
    obtain ⟨f, hf⟩ := exists_binaryPathGraph_iff.mpr
      ⟨h.isNatPath.isNatSeq, ((isPath_def F T).mp h).2⟩
    refine ⟨f, hf, isPath_iff.mpr fun k => ?_⟩
    obtain ⟨s, hs, hsk, hagree⟩ := ((isNatPath_def F T).mp h.isNatPath).2 k
    obtain ⟨hcode, hat⟩ := initialSegment_spec f k
    rw [Set.mem_preimage, hcode.ext (models_basicAxioms_nat M) (models_sigma0kInd_nat M 0) hsk
      (fun i j hi => by
        rw [hat i j hi, ← hagree i j hi, ← SetLike.mem_coe, hf, pair_mem_binaryPathGraph_iff])]
    exact hs
  · rintro ⟨f, hf, hpath⟩
    obtain ⟨hseq, hbin⟩ := (exists_binaryPathGraph_iff (F := F)).mp ⟨f, hf⟩
    rw [isPath_def, isNatPath_def]
    refine ⟨⟨hseq, fun k => ?_⟩, hbin⟩
    obtain ⟨hcode, hat⟩ := initialSegment_spec f k
    refine ⟨_, hpath.mem k, hcode, fun i j hi => ?_⟩
    rw [hat i j hi, ← SetLike.mem_coe, hf, pair_mem_binaryPathGraph_iff]

end TauCeti.SecondOrder.CodedSet

namespace TauCeti.SecondOrderArithmetic

/-- The second-order part of an ω-model is a Scott set exactly when it is a Turing ideal
and every internally infinite binary tree has an internal binary path. -/
theorem isScottSet_iff_forall_exists_codedPath {M : Model ℕ} :
    IsScottSet M.sets ↔ IsTuringIdeal M.sets ∧
      ∀ T : CodedSet M, T.IsInfiniteBinaryTree → ∃ F : CodedSet M, F.IsPath T := by
  constructor
  · intro hS
    have hI := hS.toIsTuringIdeal
    refine ⟨hI, fun T hT => ?_⟩
    obtain ⟨U, hU, heq⟩ := CodedSet.isInfiniteBinaryTree_iff_exists_image.mp hT
    have hmem := (hI.mem_iff_of_turingEquivalent
      (turingEquivalent_image_binarySeqCode_encodeTree U)).mp (heq ▸ T.coe_mem_sets)
    obtain ⟨f, hf, hfs⟩ := hS.has_path hU hmem
    have hg := (hI.mem_iff_of_turingEquivalent (turingEquivalent_binaryPathGraph_pathSet f)).mpr hfs
    refine ⟨⟨_, hg⟩, CodedSet.isPath_iff_exists_binaryPathGraph.mpr
      ⟨f, CodedSet.coe_mk hg, ?_⟩⟩
    rwa [heq, Set.preimage_image_eq _ List.binarySeqCode_injective]
  · rintro ⟨hI, hpath⟩
    refine isScottSet_iff.mpr ⟨hI, fun {U} hU hmem => ?_⟩
    have hg := (hI.mem_iff_of_turingEquivalent
      (turingEquivalent_image_binarySeqCode_encodeTree U)).mpr hmem
    obtain ⟨F, hF⟩ := hpath ⟨_, hg⟩
      (CodedSet.isInfiniteBinaryTree_iff_exists_image.mpr ⟨U, hU, CodedSet.coe_mk hg⟩)
    obtain ⟨f, heq, hf⟩ := CodedSet.isPath_iff_exists_binaryPathGraph.mp hF
    rw [CodedSet.coe_mk, Set.preimage_image_eq _ List.binarySeqCode_injective] at hf
    exact ⟨f, hf, (hI.mem_iff_of_turingEquivalent
      (turingEquivalent_binaryPathGraph_pathSet f)).mp (heq ▸ F.coe_mem_sets)⟩

end TauCeti.SecondOrderArithmetic
