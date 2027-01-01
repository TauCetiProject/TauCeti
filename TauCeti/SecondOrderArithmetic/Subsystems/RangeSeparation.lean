/-
Copyright (c) 2027 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.SecondOrderArithmetic.Coding.Function.Basic
import TauCeti.SecondOrderArithmetic.Subsystems.ACA0

/-!
# Separating disjoint ranges of coded injections

In models of the basic arithmetic axioms, set induction and bounded comprehension,
`models_sigma01Sep_iff_injective_range_separation` identifies two forms of separation
from Simpson, *Subsystems of Second Order Arithmetic*, 2nd ed., §§IV.1, IV.4. One separates
disjoint `Σ⁰₁` predicates with parameters. The other separates disjoint ranges of total
coded injections. Neither range has to exist as a set in the model.

The reduction uses `exists_injective_isNatSeq_of_isSigma0_one` from
`TauCeti.SecondOrderArithmetic.Subsystems.ACA0`, which represents a predicate by
the even outputs of an injection. The odd outputs of two such injections can coincide.
Pair each output with a second coordinate that distinguishes the two sides only on
odd outputs. This works even when one or both predicates have no solutions.
-/

public section

universe w

namespace TauCeti.SecondOrderArithmetic

open TauCeti.SecondOrder
open scoped FirstOrder TauCeti.SecondOrder

variable {N : Type w} [L2.Structure N] {M : SecondOrder.Model N}

open scoped Classical in
private noncomputable def rangeTag (b y : N) : N :=
  L2.pair y (if L2.dvd (L2.add L2.one L2.one) y then L2.zero else b)

private theorem rangeTag_injective (hB : M ⊨ basicAxioms) (hI : M ⊨ sigma0kInd 0)
    (b : N) : Function.Injective (rangeTag b) := by
  intro y z h
  simp only [rangeTag, L2.pair_inj hB hI] at h
  exact h.1

private theorem isCodedFun_rangeTag (hB : M ⊨ basicAxioms) (hI : M ⊨ sigma0kInd 0)
    (hCA : M ⊨ sigma0kCA 0) (b : N) {u : N → N} (G : CodedSet M)
    (hu : ∀ i y : N, L2.pair i y ∈ G ↔ y = u i) :
    M.IsCodedFun (codedUniv hCA) (rangeTag b ∘ u) := by
  -- In context (b, i, z), decode the proposed output z into y and its tag.
  let even : BareFormula L2 5 1 := L2.dvdFormula (1 + 1) (&3)
  let ψ : BareFormula L2 3 1 :=
    L2.exPairFormula (&2) (.bdMem (L2.pairTerm (&1) (&3)) 0 ⊓
      ((even ⊓ (&4 =' 0)) ⊔ (∼even ⊓ (&4 =' &0))))
  refine Model.isCodedFun_of_sigma00_graph hB hI hCA ψ (by simp [ψ, even])
    ![b] ![G] fun i _ z => ?_
  simp [ψ, even, L2.realize_exPairFormula hB hI, L2.realize_dvdFormula hB hI,
    hu, rangeTag]
  split <;> simp [*]

private theorem exists_tagged_injection (hB : M ⊨ basicAxioms) (hInd : M ⊨ setInd)
    (hCA : M ⊨ sigma0kCA 0) (b : N) {n s : ℕ} {φ : BareFormula L2 (n + 1) s}
    (hφ : φ.IsSigma0 1) (ρ : Fin n → N) (σ : Fin s → CodedSet M) :
    ∃ u : N → N, M.IsCodedFun (codedUniv hCA) (rangeTag b ∘ u) ∧
      Function.Injective (rangeTag b ∘ u) ∧
      ∀ x : N, φ.Realize M (Fin.snoc ρ x) σ ↔ L2.add x x ∈ Set.range u := by
  have hI := models_sigma0kInd_of_models_sigma0kCA hInd hCA
  obtain ⟨G, hG, hinj, hmem⟩ :=
    exists_injective_isNatSeq_of_isSigma0_one hB hInd hCA φ hφ ρ σ
  have htotal := ((CodedSet.isNatSeq_def G).mp hG).2
  choose u hu using fun i => (htotal i).exists
  have heq (i y : N) : L2.pair i y ∈ G ↔ y = u i :=
    ⟨fun h => hG.eq_of_mem h (hu i), fun h => h ▸ hu i⟩
  refine ⟨u, isCodedFun_rangeTag hB hI hCA b G heq, ?_, fun x => ?_⟩
  · refine (rangeTag_injective hB hI b).comp ?_
    intro i j h
    exact hinj i j (u i) (hu i) ((heq j _).mpr h)
  · rw [hmem, Set.mem_range]
    exact exists_congr fun i => (heq i _).trans eq_comm

private theorem mem_range_rangeTag_iff (hB : M ⊨ basicAxioms) (hI : M ⊨ sigma0kInd 0)
    (b : N) (u : N → N) (x : N) :
    L2.pair (L2.add x x) L2.zero ∈ Set.range (rangeTag b ∘ u) ↔ L2.add x x ∈ Set.range u := by
  have heven : L2.dvd (L2.add L2.one L2.one) (L2.add x x) :=
    (L2.dvd_def _ _).mpr ⟨x, (L2.add_self_eq_two_mul hB hI x).symm⟩
  have htag : rangeTag b (L2.add x x) = L2.pair (L2.add x x) L2.zero := by
    simp [rangeTag, heven]
  rw [← htag, Set.range_comp, (rangeTag_injective hB hI b).mem_set_image]

/-- Two disjoint `Σ⁰₁` predicates reduce simultaneously to disjoint ranges of coded
injections, even with different parameters on the two sides, via the same map `x ↦ (x + x, 0)`. -/
theorem exists_disjoint_injections_of_isSigma0_one (hB : M ⊨ basicAxioms)
    (hInd : M ⊨ setInd) (hCA : M ⊨ sigma0kCA 0)
    {n s m t : ℕ} {φ : BareFormula L2 (n + 1) s} {ψ : BareFormula L2 (m + 1) t}
    (hφ : φ.IsSigma0 1) (hψ : ψ.IsSigma0 1)
    (ρ : Fin n → N) (σ : Fin s → CodedSet M) (ρ' : Fin m → N) (σ' : Fin t → CodedSet M)
    (hd : ¬ ∃ x, φ.Realize M (Fin.snoc ρ x) σ ∧ ψ.Realize M (Fin.snoc ρ' x) σ') :
    ∃ f g : N → N, M.IsCodedFun (codedUniv hCA) f ∧ M.IsCodedFun (codedUniv hCA) g ∧
      Function.Injective f ∧ Function.Injective g ∧ Disjoint (Set.range f) (Set.range g) ∧
      ∀ x, (φ.Realize M (Fin.snoc ρ x) σ ↔ L2.pair (L2.add x x) L2.zero ∈ Set.range f) ∧
        (ψ.Realize M (Fin.snoc ρ' x) σ' ↔ L2.pair (L2.add x x) L2.zero ∈ Set.range g) := by
  have hI := models_sigma0kInd_of_models_sigma0kCA hInd hCA
  obtain ⟨u, hf, hfi, hu⟩ := exists_tagged_injection hB hInd hCA L2.zero hφ ρ σ
  obtain ⟨v, hg, hgi, hv⟩ := exists_tagged_injection hB hInd hCA L2.one hψ ρ' σ'
  refine ⟨_, _, hf, hg, hfi, hgi, Set.disjoint_range_iff.mpr ?_, fun x =>
    ⟨(hu x).trans (mem_range_rangeTag_iff hB hI _ u x).symm,
     (hv x).trans (mem_range_rangeTag_iff hB hI _ v x).symm⟩⟩
  intro i j hij
  simp only [Function.comp_apply, rangeTag, L2.pair_inj hB hI, ite_self] at hij
  obtain ⟨heq, htag⟩ := hij
  split at htag
  next heven =>
    obtain ⟨x, hx⟩ := (L2.dvd_def _ _).mp heven
    have hx' := (L2.add_self_eq_two_mul hB hI x).trans hx
    exact hd ⟨x, (hu x).mpr ⟨i, heq.trans hx'.symm⟩, (hv x).mpr ⟨j, hx'.symm⟩⟩
  next => exact L2.one_ne_zero hB htag.symm

/-- Over basic arithmetic, set induction and bounded comprehension (in particular over
`RCA₀`), `Σ⁰₁` separation is equivalent to separation of disjoint injective ranges by a
coded set. The functions are total on the number sort and their graphs belong to the model. -/
theorem models_sigma01Sep_iff_injective_range_separation (hB : M ⊨ basicAxioms)
    (hInd : M ⊨ setInd) (hCA : M ⊨ sigma0kCA 0) :
    M ⊨ sigma01Sep ↔
      ∀ f g : N → N, M.IsCodedFun (codedUniv hCA) f → M.IsCodedFun (codedUniv hCA) g →
        Function.Injective f → Function.Injective g → Disjoint (Set.range f) (Set.range g) →
        ∃ X : CodedSet M, ∀ i, f i ∈ X ∧ g i ∉ X := by
  constructor
  · intro hS f g hf hg _ _ hd
    have hI := models_sigma0kInd_of_models_sigma0kCA hInd hCA
    obtain ⟨X, hX⟩ := L2.exists_separating_codedSet_of_disjoint_snd_proj hS hf.graph hg.graph
      fun i j y hi hj => Set.disjoint_range_iff.mp hd i j
        (((hf.pair_mem_graph_iff hB hI (mem_codedUniv hCA i)).mp hi).symm.trans
          ((hg.pair_mem_graph_iff hB hI (mem_codedUniv hCA j)).mp hj))
    exact ⟨X, fun i =>
      ⟨(hX _).1 i (hf.mem_graph.mpr ⟨i, mem_codedUniv hCA i, rfl⟩),
       (hX _).2 i (hg.mem_graph.mpr ⟨i, mem_codedUniv hCA i, rfl⟩)⟩⟩
  · intro hsep
    refine models_sigma01Sep_iff.mpr fun n s φ ψ hφ hψ =>
      (M.satisfies_sepInstance φ ψ).mpr fun ρ σ hd => ?_
    obtain ⟨f, g, hf, hg, hfi, hgi, hdisj, hred⟩ :=
      exists_disjoint_injections_of_isSigma0_one hB hInd hCA hφ hψ ρ σ ρ σ hd
    obtain ⟨X, hX⟩ := hsep f g hf hg hfi hgi hdisj
    let θ : BareFormula L2 1 1 := .bdMem (L2.pairTerm (&0 + &0) 0) 0
    obtain ⟨Y, hY⟩ := (M.satisfies_caInstance θ).mp
      (models_sigma0kCA_iff.mp hCA 0 1 θ (.of_isSigma00 (by simp [θ]))) Fin.elim0 ![X]
    have hmem (x : N) : x ∈ Y ↔ L2.pair (L2.add x x) L2.zero ∈ X := by
      simpa [θ, Fin.snoc_zero] using hY x
    refine ⟨Y, fun x => ?_⟩
    rw [hmem, (hred x).1, (hred x).2]
    constructor
    · rintro ⟨i, hi⟩
      exact hi ▸ (hX i).1
    · rintro ⟨i, hi⟩
      exact hi ▸ (hX i).2

end TauCeti.SecondOrderArithmetic
