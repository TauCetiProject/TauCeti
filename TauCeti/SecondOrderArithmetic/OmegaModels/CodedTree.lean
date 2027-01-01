/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.SecondOrderArithmetic.Coding.Tree
public import TauCeti.SecondOrderArithmetic.OmegaModels.Coding
public import TauCeti.SecondOrderArithmetic.OmegaModels.ScottSet
import TauCeti.Computability.Hierarchy.One
import TauCeti.Computability.Primrec.Basic

/-!
# Binary trees in ω-models

The internal formulation of weak König's lemma uses canonical Gödel codes of finite
sequences and graphs under quadratic pairing. Scott sets use lists of bits and sets of
positions of ones. This file identifies the two representations, including their Turing
degrees, so that one can transfer path existence without enlarging the second-order part.

The main result `TauCeti.SecondOrderArithmetic.isScottSet_iff_forall_exists_codedPath`
characterizes Scott sets as Turing ideals closed under taking coded paths through
infinite binary trees. The individual tree and path correspondences hold in any ω-model,
even before assuming closure under Turing reducibility. Building on
`CodedSet.isNatSeq_iff_exists_natSeqGraph` from `OmegaModels.Coding`, we identify coded
paths with quadratic graphs of paths through the corresponding trees of lists
(`CodedSet.isNatPath_iff_exists_natSeqGraph` and `CodedSet.isPath_iff_exists_binaryPathGraph`).

## References

* S. G. Simpson, *Subsystems of Second Order Arithmetic*, 2nd ed., §§II.2, VIII.2.
* D. D. Dzhafarov and C. Mummert, *Reverse Mathematics*, §§4.6, 5.6.
-/

public section

open TauCeti.SecondOrder TauCeti.SecondOrderArithmetic
open scoped TauCeti.SecondOrder Computability TauCeti.SecondOrderArithmetic.L2

namespace TauCeti.SecondOrderArithmetic

/-- The graph of a bit sequence under the quadratic pairing of second-order arithmetic. -/
def binaryPathGraph (f : ℕ → Bool) : Set ℕ :=
  natSeqGraph (Bool.toNat ∘ f)

theorem binaryPathGraph_def (f : ℕ → Bool) :
    binaryPathGraph f = natSeqGraph (Bool.toNat ∘ f) :=
  (rfl)

theorem mem_binaryPathGraph_iff {f : ℕ → Bool} {p : ℕ} :
    p ∈ binaryPathGraph f ↔ ∃ i, L2.pair i (f i).toNat = p :=
  mem_natSeqGraph_iff (f := Bool.toNat ∘ f)

-- Read the graph before the simplifier expands the quadratic polynomial.
@[simp↓]
theorem pair_mem_binaryPathGraph_iff {f : ℕ → Bool} {i j : ℕ} :
    L2.pair i j ∈ binaryPathGraph f ↔ j = (f i).toNat :=
  pair_mem_natSeqGraph_iff (f := Bool.toNat ∘ f)

/-- The ones column of the quadratic graph recovers the set coding the path. -/
theorem pathSet_eq_preimage_binaryPathGraph (f : ℕ → Bool) :
    pathSet f = (fun i => L2.pair i 1) ⁻¹' binaryPathGraph f := by
  ext i
  rw [Set.mem_preimage, pair_mem_binaryPathGraph_iff, eq_comm, Bool.toNat_eq_one,
    mem_pathSet_iff]

/-- A quadratic graph determines the entire bit sequence. -/
theorem binaryPathGraph_injective : Function.Injective binaryPathGraph := by
  intro f g h
  rw [binaryPathGraph_def, binaryPathGraph_def, natSeqGraph_inj] at h
  funext i
  simpa using congrArg (fun g => g i == 1) h

@[simp]
theorem binaryPathGraph_inj {f g : ℕ → Bool} : binaryPathGraph f = binaryPathGraph g ↔ f = g :=
  binaryPathGraph_injective.eq_iff

end TauCeti.SecondOrderArithmetic

namespace Set

/-- For any set of lists of natural numbers, canonical sequence codes and standard
list codes give the same Turing degree. -/
theorem turingEquivalent_image_seqCode_encodeTree (T : Set (List ℕ)) :
    (List.seqCode '' T).oracle ≡ᵀ (encodeTree T).oracle := by
  rw [encodeTree_def]
  exact T.oracle_image_turingEquivalent_image_encode List.computable_seqCode
    List.seqCode_injective List.computablePred_range_seqCode

/-- For any set of binary strings, passing from list codes to internal sequence codes
preserves its Turing degree. -/
theorem turingEquivalent_image_binarySeqCode_encodeTree (T : Set (List Bool)) :
    (List.binarySeqCode '' T).oracle ≡ᵀ (encodeTree T).oracle := by
  rw [encodeTree_def]
  exact T.oracle_image_turingEquivalent_image_encode List.computable_binarySeqCode
    List.binarySeqCode_injective List.computablePred_range_binarySeqCode

end Set

namespace TauCeti.SecondOrderArithmetic

/-- The graph under quadratic pairing and the set of positions of ones encode the same
Turing degree. -/
theorem turingEquivalent_binaryPathGraph_pathSet (f : ℕ → Bool) :
    (binaryPathGraph f).oracle ≡ᵀ (pathSet f).oracle := by
  constructor
  · rw [binaryPathGraph_def, turingReducible_natSeqGraph_iff_computableIn]
    exact Primrec.bool_toNat.computableIn.comp
      ((turingReducible_pathSet_iff_computableIn f (pathSet f)).mp .rfl)
  · rw [pathSet_eq_preimage_binaryPathGraph]
    exact Set.oracle_preimage_turingReducible _ (L2.primrec_pair.comp .id (.const 1)).to_comp

end TauCeti.SecondOrderArithmetic

namespace TauCeti.SecondOrder.CodedSet

open Descriptive.Tree

variable {M : Model ℕ} {T F : CodedSet M}

/-- In an ω-model a tree of natural numbers is exactly the image of a prefix-closed set of lists
under canonical sequence coding. -/
theorem isNatTree_iff_exists_image :
    T.IsNatTree ↔ ∃ U : Set (List ℕ), SecondOrderArithmetic.IsTree U ∧
      (T : Set ℕ) = List.seqCode '' U := by
  rw [isNatTree_def]
  constructor
  · rintro ⟨hcode, hdown⟩
    refine ⟨List.seqCode ⁻¹' (T : Set ℕ), isTree_iff.mpr ?_,
      (Set.image_preimage_eq_of_subset ?_).symm⟩
    · intro σ a h
      exact hdown _ _ h (List.isSeqPrefix_seqCode_iff.mpr (List.prefix_append σ [a]))
    · intro s hs
      obtain ⟨n, hn⟩ := hcode s hs
      obtain ⟨σ, -, rfl⟩ := L2.isSeqCode_iff_exists_list.mp hn
      exact ⟨σ, rfl⟩
  · rintro ⟨U, hU, hT⟩
    simp only [← SetLike.mem_coe, hT, Set.mem_image]
    constructor
    · rintro _ ⟨σ, -, rfl⟩
      exact ⟨_, σ.isSeqCode_seqCode⟩
    · rintro s _ ⟨τ, hτ, rfl⟩ hp
      obtain ⟨n, -, hn, -⟩ := (L2.isSeqPrefix_def _ _).mp hp
      obtain ⟨σ, -, rfl⟩ := L2.isSeqCode_iff_exists_list.mp hn
      exact ⟨σ, hU.mem_of_prefix (List.isSeqPrefix_seqCode_iff.mp hp) hτ, rfl⟩

/-- In an ω-model a binary tree is exactly the image of a prefix-closed set of bit strings
under canonical sequence coding. -/
theorem isBinaryTree_iff_exists_image :
    T.IsBinaryTree ↔ ∃ U : Set (List Bool), SecondOrderArithmetic.IsBinaryTree U ∧
      (T : Set ℕ) = List.binarySeqCode '' U := by
  have himage (V : Set (List Bool)) :
      List.seqCode '' (List.map Bool.toNat '' V) = List.binarySeqCode '' V := by
    simp_rw [Set.image_image, ← List.binarySeqCode_def]
  constructor
  · intro h
    obtain ⟨U, hU, hT⟩ := isNatTree_iff_exists_image.mp h.isNatTree
    have hsub : U ⊆ Set.range (List.map Bool.toNat) := by
      intro σ hσ
      have hs : σ.seqCode ∈ (T : Set ℕ) := by rw [hT]; exact Set.mem_image_of_mem _ hσ
      obtain ⟨_, hn⟩ := h.exists_isBinarySeqCode hs
      obtain ⟨τ, -, hτ⟩ := L2.isBinarySeqCode_iff_exists_list.mp hn
      rw [List.binarySeqCode_def, List.seqCode_inj] at hτ
      exact ⟨τ, hτ⟩
    refine ⟨List.map Bool.toNat ⁻¹' U, isTree_iff.mpr ?_, ?_⟩
    · intro σ a hs
      exact hU.mem_of_prefix ((List.prefix_append σ [a]).map Bool.toNat) hs
    · rw [← himage, Set.image_preimage_eq_of_subset hsub, hT]
  · rintro ⟨U, hU, hT⟩
    have hnat : T.IsNatTree := by
      refine isNatTree_iff_exists_image.mpr ⟨List.map Bool.toNat '' U, isTree_iff.mpr ?_, ?_⟩
      · rintro σ a ⟨τ, hτ, he⟩
        have hp := List.prefix_append σ [a]
        rw [← he] at hp
        obtain ⟨ρ, hρ, rfl⟩ := List.prefix_map_iff.mp hp
        exact ⟨ρ, hU.mem_of_prefix hρ hτ, rfl⟩
      · rw [himage, hT]
    refine (isBinaryTree_def T).mpr ⟨?_, fun _ _ => hnat.mem_of_isSeqPrefix⟩
    simp only [← SetLike.mem_coe, hT, Set.mem_image]
    rintro _ ⟨σ, -, rfl⟩
    exact ⟨_, σ.isBinarySeqCode_binarySeqCode⟩

/-- For binary trees in an ω-model the internal condition of having nodes at all lengths
corresponds to infinitude of the external tree. -/
theorem isInfiniteBinaryTree_iff_exists_image :
    T.IsInfiniteBinaryTree ↔ ∃ U : Set (List Bool), SecondOrderArithmetic.IsInfiniteBinaryTree U ∧
      (T : Set ℕ) = List.binarySeqCode '' U := by
  constructor
  · intro h
    obtain ⟨U, hU, hT⟩ := isBinaryTree_iff_exists_image.mp h.isBinaryTree
    refine ⟨U, isInfiniteTree_iff.mpr ⟨hU, Set.Infinite.of_image List.binarySeqCode ?_⟩, hT⟩
    rw [← hT]
    refine Set.infinite_of_forall_exists_gt fun n => ?_
    obtain ⟨s, hs, hn⟩ := T.infinite_def.mp (h.isInfiniteNatTree.infinite
      (models_basicAxioms_nat M) (models_sigma0kInd_nat M 0)) n
    exact ⟨s, hs, (L2.lt_iff _ _).mp hn⟩
  · rintro ⟨U, hU, hT⟩
    rw [isInfiniteBinaryTree_def, isBinaryTree_iff_exists_image]
    refine ⟨⟨U, hU.isTree, hT⟩, fun n => ?_⟩
    obtain ⟨σ, hσ, rfl⟩ := hU.exists_length (isFinitelyBranching_of_finite U) n
    exact ⟨σ.binarySeqCode, by rw [← SetLike.mem_coe, hT]; exact Set.mem_image_of_mem _ hσ,
      σ.isBinarySeqCode_binarySeqCode⟩

/-- The graphs of bit sequences are exactly the coded total sequences with binary values. -/
theorem exists_binaryPathGraph_iff :
    (∃ f, (F : Set ℕ) = binaryPathGraph f) ↔ F.IsNatSeq ∧
      ∀ i j : ℕ, L2.pair i j ∈ F → j = L2.zero ∨ j = L2.one := by
  rw [isNatSeq_iff_exists_natSeqGraph]
  constructor
  · rintro ⟨f, hf⟩
    refine ⟨⟨_, hf.trans (binaryPathGraph_def f)⟩, ?_⟩
    simp only [← SetLike.mem_coe, hf, pair_mem_binaryPathGraph_iff, L2.zero_eq, L2.one_eq]
    rintro i j rfl
    cases f i <;> simp
  · rintro ⟨⟨g, hg⟩, hbin⟩
    refine ⟨fun i => g i == 1, ?_⟩
    rw [hg, binaryPathGraph_def, natSeqGraph_inj]
    funext i
    have hi := hbin i (g i) (by rw [← SetLike.mem_coe, hg, pair_mem_natSeqGraph_iff])
    rw [L2.zero_eq, L2.one_eq] at hi
    rcases hi with h | h <;> simp [h]

private theorem initialSegment_spec (f : ℕ → ℕ) (k : ℕ) :
    L2.IsSeqCode (initialSegment f k).seqCode k ∧
      ∀ i j : ℕ, L2.lt i k → (L2.SeqAt (initialSegment f k).seqCode i j ↔ j = f i) := by
  have hs := (initialSegment f k).isSeqCode_seqCode
  rw [length_initialSegment] at hs
  refine ⟨hs, fun i j hi => ?_⟩
  have hi' : i < (initialSegment f k).length := by simpa using hi
  rw [List.seqAt_seqCode_iff hi', getElem_initialSegment]

/-- A coded path in an ω-model is the quadratic graph of a sequence all of whose
initial segments have codes in the given set of nodes. -/
theorem isNatPath_iff_exists_natSeqGraph :
    F.IsNatPath T ↔ ∃ f, (F : Set ℕ) = natSeqGraph f ∧
      SecondOrderArithmetic.IsNatPath f (List.seqCode ⁻¹' (T : Set ℕ)) := by
  rw [isNatPath_def, isNatSeq_iff_exists_natSeqGraph]
  constructor
  · rintro ⟨⟨f, hf⟩, hpath⟩
    refine ⟨f, hf, isPath_iff.mpr fun k => ?_⟩
    obtain ⟨s, hs, hsk, hagree⟩ := hpath k
    obtain ⟨hcode, hat⟩ := initialSegment_spec f k
    rw [Set.mem_preimage, hcode.ext (models_basicAxioms_nat M) (models_sigma0kInd_nat M 0) hsk
      (fun i j hi => by
        rw [hat i j hi, ← hagree i j hi, ← SetLike.mem_coe, hf, pair_mem_natSeqGraph_iff])]
    exact hs
  · rintro ⟨f, hf, hpath⟩
    refine ⟨⟨f, hf⟩, fun k => ?_⟩
    obtain ⟨hcode, hat⟩ := initialSegment_spec f k
    refine ⟨_, hpath.mem k, hcode, fun i j hi => ?_⟩
    rw [hat i j hi, ← SetLike.mem_coe, hf, pair_mem_natSeqGraph_iff]

/-- Binary paths in an ω-model correspond to external paths whose quadratic graphs belong
to the model. This also applies to sets of nodes that are not prefix closed. -/
theorem isPath_iff_exists_binaryPathGraph :
    F.IsPath T ↔ ∃ f, (F : Set ℕ) = binaryPathGraph f ∧
      SecondOrderArithmetic.IsPath f (List.binarySeqCode ⁻¹' (T : Set ℕ)) := by
  rw [isPath_def, isNatPath_iff_exists_natSeqGraph]
  constructor
  · rintro ⟨⟨g, hg, hpath⟩, hbin⟩
    obtain ⟨f, hf⟩ := exists_binaryPathGraph_iff.mpr
      ⟨isNatSeq_iff_exists_natSeqGraph.mpr ⟨g, hg⟩, hbin⟩
    rw [hg, binaryPathGraph_def, natSeqGraph_inj] at hf
    subst g
    refine ⟨f, hg.trans (binaryPathGraph_def f).symm, isPath_iff.mpr fun k => ?_⟩
    simpa only [Set.mem_preimage, initialSegment_comp, List.binarySeqCode_def] using hpath.mem k
  · rintro ⟨f, hf, hpath⟩
    refine ⟨⟨_, hf.trans (binaryPathGraph_def f), isPath_iff.mpr fun k => ?_⟩,
      (exists_binaryPathGraph_iff.mp ⟨f, hf⟩).2⟩
    simpa only [Set.mem_preimage, initialSegment_comp, List.binarySeqCode_def] using hpath.mem k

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
      U.turingEquivalent_image_binarySeqCode_encodeTree).mp (heq ▸ T.coe_mem_sets)
    obtain ⟨f, hf, hfs⟩ := hS.has_path hU hmem
    have hg := (hI.mem_iff_of_turingEquivalent (turingEquivalent_binaryPathGraph_pathSet f)).mpr hfs
    refine ⟨⟨_, hg⟩, CodedSet.isPath_iff_exists_binaryPathGraph.mpr
      ⟨f, CodedSet.coe_mk hg, ?_⟩⟩
    rwa [heq, Set.preimage_image_eq _ List.binarySeqCode_injective]
  · rintro ⟨hI, hpath⟩
    refine isScottSet_iff.mpr ⟨hI, fun {U} hU hmem => ?_⟩
    have hg := (hI.mem_iff_of_turingEquivalent
      U.turingEquivalent_image_binarySeqCode_encodeTree).mpr hmem
    obtain ⟨F, hF⟩ := hpath ⟨_, hg⟩
      (CodedSet.isInfiniteBinaryTree_iff_exists_image.mpr ⟨U, hU, CodedSet.coe_mk hg⟩)
    obtain ⟨f, heq, hf⟩ := CodedSet.isPath_iff_exists_binaryPathGraph.mp hF
    rw [CodedSet.coe_mk, Set.preimage_image_eq _ List.binarySeqCode_injective] at hf
    exact ⟨f, hf, (hI.mem_iff_of_turingEquivalent
      (turingEquivalent_binaryPathGraph_pathSet f)).mp (heq ▸ F.coe_mem_sets)⟩

end TauCeti.SecondOrderArithmetic
