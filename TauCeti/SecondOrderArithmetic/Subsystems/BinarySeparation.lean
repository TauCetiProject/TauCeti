/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.SecondOrderArithmetic.Coding.Tree

/-!
# Binary paths give Σ⁰₁ separation

In an arbitrary model of `RCA₀`, two disjoint `Σ⁰₁` predicates determine an infinite coded
binary tree. Its paths are exactly the binary sequences whose sets of ones separate the
predicates. Thus the binary path principle implies the full separation scheme, including
instances with number and set parameters [S, IV.4.4].

This is the internal analogue of `separatingTree` in
`TauCeti.SecondOrderArithmetic.OmegaModels.KleeneTree`. We use coded witness relations
in place of oracle computations. A node of length `k` must respect witnesses below `k`
at coordinates below `k`. Bounded comprehension suffices to test this condition and to
form the graph of a finite approximation, even for nonstandard `k`.

## References

* [S] S. G. Simpson, *Subsystems of Second Order Arithmetic*, 2nd ed., Cambridge University
  Press, 2009, §IV.4.
-/

public section

universe w

namespace TauCeti.SecondOrderArithmetic

open TauCeti.SecondOrder
open scoped FirstOrder TauCeti.SecondOrder

variable {N : Type w} [L2.Structure N] {M : SecondOrder.Model N}

private def SeparatesBelow (A B : CodedSet M) (s k : N) : Prop :=
  ∀ i : N, L2.lt i k → ∀ u : N, L2.lt u k →
    (L2.pair i u ∈ A → L2.SeqAt s i L2.one) ∧
    (L2.pair i u ∈ B → ¬ L2.SeqAt s i L2.one)

private theorem exists_separatingTree (hB : M ⊨ basicAxioms) (hI : M ⊨ sigma0kInd 0)
    (hCA : M ⊨ sigma0kCA 0) (A B : CodedSet M) :
    ∃ T : CodedSet M, T.IsBinaryTree ∧ ∀ s : N, s ∈ T ↔
      ∃ k : N, L2.IsBinarySeqCode s k ∧ SeparatesBelow A B s k := by
  let φ : BareFormula L2 1 2 :=
    L2.exLtN (&0 + 1) (L2.isBinarySeqCodeFormula (&0) (&1) ⊓
      L2.allLtN (&1) (L2.allLtN (&1)
        ((.bdMem (L2.pairTerm (&2) (&3)) 0 ⟹ L2.seqAtFormula (&0) (&2) 1) ⊓
         (.bdMem (L2.pairTerm (&2) (&3)) 1 ⟹ ∼(L2.seqAtFormula (&0) (&2) 1)))))
  obtain ⟨T, hT⟩ := (M.satisfies_caInstance φ).mp
    (models_sigma0kCA_iff.mp hCA 0 2 φ (.of_isSigma00 (by simp [φ]))) Fin.elim0 ![A, B]
  have hmem : ∀ s : N, s ∈ T ↔ ∃ k : N, L2.IsBinarySeqCode s k ∧ SeparatesBelow A B s k := by
    intro s
    have hreal : φ.Realize M (Fin.snoc Fin.elim0 s) ![A, B] ↔
        ∃ k : N, L2.lt k (L2.add s L2.one) ∧ L2.IsBinarySeqCode s k ∧
          SeparatesBelow A B s k := by
      simp [φ, SeparatesBelow, Fin.snoc, L2.realize_isBinarySeqCodeFormula hB hI,
        L2.realize_seqAtFormula hB hI]
    rw [hT, hreal]
    exact ⟨fun ⟨k, _, hk⟩ => ⟨k, hk⟩, fun ⟨k, hk, hp⟩ =>
      ⟨k, hk.isSeqCode.lt_add_one hB hI, hk, hp⟩⟩
  refine ⟨T, (CodedSet.isBinaryTree_def T).mpr ⟨fun s hs => ?_, fun s t ht hp => ?_⟩, hmem⟩
  · obtain ⟨k, hk, -⟩ := (hmem s).mp hs
    exact ⟨k, hk⟩
  · obtain ⟨l, hl, hsep⟩ := (hmem t).mp ht
    obtain ⟨k, hkl, hk⟩ := hp.isBinarySeqCode hB hI hl
    obtain ⟨_, _, hs, -, -, hagree⟩ := (L2.isSeqPrefix_def s t).mp hp
    obtain rfl := hk.isSeqCode.unique_length hB hI hs
    refine (hmem s).mpr ⟨k, hk, fun i hi u hu => ?_⟩
    rw [hagree i L2.one hi]
    exact hsep i (L2.lt_of_lt_of_le hB hI hi hkl) u (L2.lt_of_lt_of_le hB hI hu hkl)

-- At level k set a bit precisely when the first relation has a witness below k.
private theorem exists_separatorNode (hB : M ⊨ basicAxioms) (hI : M ⊨ sigma0kInd 1)
    (hCA : M ⊨ sigma0kCA 0) {A B : CodedSet M} (k : N)
    (hd : ∀ i u v : N, L2.lt i k → L2.lt u k → L2.lt v k →
      L2.pair i u ∈ A → L2.pair i v ∉ B) :
    ∃ s : N, L2.IsBinarySeqCode s k ∧ SeparatesBelow A B s k := by
  have hI0 : M ⊨ sigma0kInd 0 := hI.mono (sigma0kInd_mono zero_le_one)
  let P (i : N) := ∃ u : N, L2.lt u k ∧ L2.pair i u ∈ A
  let ψ : BareFormula L2 3 1 := L2.exLtN (&0) (.bdMem (L2.pairTerm (&1) (&3)) 0)
  let φ : BareFormula L2 3 1 := (ψ ⊓ (&2 =' 1)) ⊔ (∼ψ ⊓ (&2 =' 0))
  have hr : ∀ i j : N, φ.Realize M (Fin.snoc (Fin.snoc ![k] i) j) ![A] ↔
      (P i ∧ j = L2.one) ∨ (¬ P i ∧ j = L2.zero) := by
    intro i j
    simp [φ, ψ, P]
  obtain ⟨G, hG⟩ := L2.exists_codedSet_pair_rel hB hI0 hCA φ (by simp [φ, ψ]) ![k] ![A] hr
  have hpair : ∀ i j : N, L2.pair i j ∈ G ↔ (P i ∧ j = L2.one) ∨ (¬ P i ∧ j = L2.zero) :=
    fun i j => by simp [hG, L2.pair_inj hB hI0]
  have hfun : ∀ i : N, L2.lt i k → ∃! j : N, L2.pair i j ∈ G := by
    intro i _
    by_cases h : P i <;> simp [hpair, h]
  obtain ⟨s, ⟨hs, hat⟩, -⟩ := L2.existsUnique_seqCode hB hI hCA k G hfun
  refine ⟨s, (L2.isBinarySeqCode_def s k).mpr ⟨hs, fun i j hi hij => ?_⟩, fun i hi u hu => ?_⟩
  · rw [hat i j hi, hpair] at hij
    exact hij.elim (fun h => .inr h.2) (fun h => .inl h.2)
  · rw [hat i L2.one hi, hpair]
    simp only [L2.one_ne_zero hB, and_false, or_false, and_true]
    exact ⟨fun ha => ⟨u, hu, ha⟩, fun hb ⟨v, hv, ha⟩ => hd i v u hi hv hu ha hb⟩

private theorem isPath_iff_separates (hB : M ⊨ basicAxioms) (hI : M ⊨ sigma0kInd 1)
    (hCA : M ⊨ sigma0kCA 0) {A B T : CodedSet M}
    (hT : ∀ s : N, s ∈ T ↔ ∃ k : N, L2.IsBinarySeqCode s k ∧ SeparatesBelow A B s k)
    (f : CodedSet M) :
    f.IsPath T ↔ f.IsNatSeq ∧ (∀ i j : N, L2.pair i j ∈ f → j = L2.zero ∨ j = L2.one) ∧
      ∀ i : N, ((∃ u : N, L2.pair i u ∈ A) → L2.pair i L2.one ∈ f) ∧
        ((∃ u : N, L2.pair i u ∈ B) → L2.pair i L2.one ∉ f) := by
  have hI0 : M ⊨ sigma0kInd 0 := hI.mono (sigma0kInd_mono zero_le_one)
  rw [CodedSet.isPath_def, CodedSet.isNatPath_def]
  constructor
  · rintro ⟨⟨hf, hp⟩, hb⟩
    refine ⟨hf, hb, fun i => ?_⟩
    -- A single prefix sees both the coordinate and the witness.
    have hboth (u : N) : (L2.pair i u ∈ A → L2.pair i L2.one ∈ f) ∧
        (L2.pair i u ∈ B → L2.pair i L2.one ∉ f) := by
      let k := L2.add (L2.add i u) L2.one
      have hi : L2.lt i k := (L2.lt_add_one_iff hB).mpr (L2.le_add_right hB hI0 i u)
      have hu : L2.lt u k := (L2.lt_add_one_iff hB).mpr (L2.le_add_left hB hI0 i u)
      obtain ⟨s, hs, hsk, hagree⟩ := hp k
      obtain ⟨l, hl, hsep⟩ := (hT s).mp hs
      obtain rfl := hl.isSeqCode.unique_length hB hI0 hsk
      rw [hagree i L2.one hi]
      exact hsep i hi u hu
    exact ⟨fun ⟨u, ha⟩ => (hboth u).1 ha, fun ⟨u, hb⟩ => (hboth u).2 hb⟩
  · rintro ⟨hf, hb, hsep⟩
    refine ⟨⟨hf, fun k => ?_⟩, hb⟩
    obtain ⟨s, ⟨hs, hagree⟩, -⟩ := hf.existsUnique_prefix hB hI hCA k
    have hbin := (L2.isBinarySeqCode_def s k).mpr
      ⟨hs, fun i j hi hij => hb i j ((hagree i j hi).mp hij)⟩
    refine ⟨s, (hT s).mpr ⟨k, hbin, ?_⟩, hs, fun i j hi => (hagree i j hi).symm⟩
    intro i hi u _
    rw [hagree i L2.one hi]
    exact ⟨fun ha => (hsep i).1 ⟨u, ha⟩, fun hb => (hsep i).2 ⟨u, hb⟩⟩

/-- Two disjoint `Σ⁰₁` predicates with parameters admit an infinite coded binary tree
whose paths are precisely the binary sequences separating them by their sets of ones. -/
theorem exists_isInfiniteBinaryTree_isPath_iff_separates_of_isSigma0_one
    (hB : M ⊨ basicAxioms) (hI : M ⊨ sigma0kInd 1) (hCA : M ⊨ sigma0kCA 0)
    {n s : ℕ} {φ₀ φ₁ : BareFormula L2 (n + 1) s} (h₀ : φ₀.IsSigma0 1) (h₁ : φ₁.IsSigma0 1)
    (ρ : Fin n → N) (σ : Fin s → CodedSet M)
    (hd : ¬ ∃ i : N, φ₀.Realize M (Fin.snoc ρ i) σ ∧ φ₁.Realize M (Fin.snoc ρ i) σ) :
    ∃ T : CodedSet M, T.IsInfiniteBinaryTree ∧ ∀ f : CodedSet M,
      f.IsPath T ↔ f.IsNatSeq ∧ (∀ i j : N, L2.pair i j ∈ f → j = L2.zero ∨ j = L2.one) ∧
        ∀ i : N, (φ₀.Realize M (Fin.snoc ρ i) σ → L2.pair i L2.one ∈ f) ∧
          (φ₁.Realize M (Fin.snoc ρ i) σ → L2.pair i L2.one ∉ f) := by
  have hI0 : M ⊨ sigma0kInd 0 := hI.mono (sigma0kInd_mono zero_le_one)
  obtain ⟨A, hA⟩ := L2.exists_codedSet_projection_of_isSigma0_one hB hI0 hCA h₀ ρ σ
  obtain ⟨B, hB'⟩ := L2.exists_codedSet_projection_of_isSigma0_one hB hI0 hCA h₁ ρ σ
  obtain ⟨T, ht, hT⟩ := exists_separatingTree hB hI0 hCA A B
  refine ⟨T, (CodedSet.isInfiniteBinaryTree_def T).mpr ⟨ht, fun k => ?_⟩, fun f => ?_⟩
  · obtain ⟨t, hk, hsep⟩ := exists_separatorNode hB hI hCA (A := A) (B := B) k
      (fun i u v _ _ _ ha hb => hd ⟨i, (hA i).mpr ⟨u, ha⟩, (hB' i).mpr ⟨v, hb⟩⟩)
    exact ⟨t, (hT t).mpr ⟨k, hk, hsep⟩, hk⟩
  · simpa only [hA, hB'] using isPath_iff_separates hB hI hCA hT f

/-- The binary path principle implies `Σ⁰₁` separation [S, IV.4.4]. Only bounded
comprehension and `Σ⁰₁` induction are needed over the basic arithmetic axioms. -/
theorem models_sigma01Sep_of_forall_exists_path (hB : M ⊨ basicAxioms)
    (hI : M ⊨ sigma0kInd 1) (hCA : M ⊨ sigma0kCA 0)
    (hpath : ∀ T : CodedSet M, T.IsInfiniteBinaryTree → ∃ f : CodedSet M, f.IsPath T) :
    M ⊨ sigma01Sep := by
  refine models_sigma01Sep_iff.mpr fun _ _ φ₀ φ₁ h₀ h₁ =>
    (M.satisfies_sepInstance φ₀ φ₁).mpr fun ρ σ hd => ?_
  obtain ⟨T, hT, hsep⟩ :=
    exists_isInfiniteBinaryTree_isPath_iff_separates_of_isSigma0_one hB hI hCA h₀ h₁ ρ σ hd
  obtain ⟨f, hf⟩ := hpath T hT
  let ψ : BareFormula L2 1 1 := .bdMem (L2.pairTerm (&0) 1) 0
  obtain ⟨X, hX⟩ := (M.satisfies_caInstance ψ).mp
    (models_sigma0kCA_iff.mp hCA 0 1 ψ (.of_isSigma00 (by simp [ψ]))) Fin.elim0 ![f]
  refine ⟨X, fun i => ?_⟩
  have hi : i ∈ X ↔ L2.pair i L2.one ∈ f := by simpa [ψ, Fin.snoc_zero] using hX i
  rw [hi]
  exact ((hsep f).mp hf).2.2 i

end TauCeti.SecondOrderArithmetic
