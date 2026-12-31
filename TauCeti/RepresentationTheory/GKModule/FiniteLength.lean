/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RepresentationTheory.GKModule.Contragredient
import TauCeti.Algebra.Lie.UniversalEnveloping.PBW.Noetherian.Basic
import TauCeti.RepresentationTheory.GKModule.Contragredient.Biduality

/-!
# Chain conditions and finite length for `(𝔤, K)`-modules

A `(𝔤, K)`-module has finite length when its `(𝔤, K)`-submodules satisfy both chain conditions. For
a finite-dimensional Lie algebra `𝔤`, the ascending chain condition is finite generation over `𝔤`,
since the enveloping algebra is Noetherian and every vector lies in a `(𝔤, K)`-submodule which is
finitely generated over `𝔤`. So the Harish-Chandra modules are the admissible modules with the
ascending chain condition.

If `K` acts semisimply, the contragredient reverses the inclusions between the submodules of an
admissible module `M` (`TauCeti.GKModule.contragredientAnnihilatorOrderIso`), so the descending
chain condition for `M` is finite generation of `M^∨`. Hence an admissible `M` has finite length
exactly when both `M` and `M^∨` are finitely generated, and in this case it has a composition
series.

## Main statements

* `TauCeti.GKModule.wellFoundedGT_iff_exists_lieSpan_eq_top`: the ascending chain condition is
  finite generation.
* `TauCeti.GKModule.wellFoundedLT_iff_isHarishChandraModule_contragredient`: the descending chain
  condition for an admissible `M` says that `M^∨` is a Harish-Chandra module.
* `TauCeti.GKModule.wellFoundedLT_and_wellFoundedGT_iff`: an admissible `M` has finite length
  exactly when `M` and `M^∨` are Harish-Chandra modules.
* `TauCeti.GKModule.IsHarishChandraModule.exists_covBy_seq`: in this case, `M` has a composition
  series.

## References

* J. Bernstein and B. Krötz, *Smooth Fréchet globalizations of Harish-Chandra modules*, Israel J.
  Math. 199 (2014), 45–111, §4.1.
* N. R. Wallach, *Real Reductive Groups I*, Academic Press (1988), Chapter 3.
-/

public section

namespace TauCeti.GKModule

open Representation

section Noetherian

variable {k 𝔤 K : Type*} [Field k] [LieRing 𝔤] [LieAlgebra k 𝔤] [FiniteDimensional k 𝔤] [Monoid K]
  {Ad : Representation k K 𝔤} [IsLieAction Ad] {V : Type*} [AddCommGroup V] [Module k V]
  [LieRingModule 𝔤 V] [LieModule k 𝔤 V] {M : GKModule Ad V}

/-- **The `(𝔤, K)`-submodules of `M` satisfy the ascending chain condition exactly when `M` is
finitely generated over `𝔤`.** -/
theorem wellFoundedGT_iff_exists_lieSpan_eq_top :
    WellFoundedGT (GKSubmodule M) ↔
      ∃ s : Finset V, LieSubmodule.lieSpan k 𝔤 (s : Set V) = ⊤ := by
  classical
  refine ⟨fun _ ↦ ?_, fun h ↦ ?_⟩
  · -- A maximal finitely generated submodule contains every vector.
    obtain ⟨N, ⟨s, hs⟩, hN⟩ := exists_maximal_of_wellFoundedGT
      (fun N : GKSubmodule M ↦
        ∃ s : Finset V, N.toLieSubmodule = LieSubmodule.lieSpan k 𝔤 (s : Set V))
      ⟨⊥, ∅, by simp⟩
    refine ⟨s, hs ▸ (eq_top_iff.2 fun v _ ↦ ?_)⟩
    obtain ⟨N', hv, t, ht⟩ := GKSubmodule.exists_mem_and_toLieSubmodule_eq_lieSpan M v
    refine hN (y := N ⊔ N') ⟨s ∪ t, ?_⟩ le_sup_left ((le_sup_right : N' ≤ N ⊔ N') hv)
    rw [GKSubmodule.toLieSubmodule_sup, hs, ht, Finset.coe_union, LieSubmodule.span_union]
  · have := wellFoundedGT_lieSubmodule_of_exists_finset_lieSpan_eq_top h
    exact (OrderEmbedding.ofMapLEIff GKSubmodule.toLieSubmodule
      fun _ _ ↦ GKSubmodule.toLieSubmodule_le_toLieSubmodule).strictMono.wellFoundedGT

/-- **A Harish-Chandra module is an admissible module with the ascending chain condition** on
`(𝔤, K)`-submodules. -/
theorem isHarishChandraModule_iff_hasFiniteMultiplicities_and_wellFoundedGT :
    M.IsHarishChandraModule ↔ M.ρ.HasFiniteMultiplicities ∧ WellFoundedGT (GKSubmodule M) := by
  rw [isHarishChandraModule_iff, wellFoundedGT_iff_exists_lieSpan_eq_top]

end Noetherian

variable {k 𝔤 K : Type*} [Field k] [LieRing 𝔤] [LieAlgebra k 𝔤] [FiniteDimensional k 𝔤] [Group K]
  {Ad : Representation k K 𝔤} [IsLieAction Ad] {V : Type*} [AddCommGroup V] [Module k V]
  [LieRingModule 𝔤 V] [LieModule k 𝔤 V] {M : GKModule Ad V} [M.ρ.IsSemisimpleRepresentation]

/-- **The `(𝔤, K)`-submodules of an admissible module `M` satisfy the descending chain condition
exactly when the contragredient `M^∨` is a Harish-Chandra module**, if the action of `K` is
semisimple. -/
theorem wellFoundedLT_iff_isHarishChandraModule_contragredient
    (hM : M.ρ.HasFiniteMultiplicities) :
    WellFoundedLT (GKSubmodule M) ↔ M.contragredient.IsHarishChandraModule := by
  rw [isHarishChandraModule_iff_hasFiniteMultiplicities_and_wellFoundedGT,
    and_iff_right (M.hasFiniteMultiplicities_contragredient hM), ← wellFoundedLT_dual_iff]
  let e := contragredientAnnihilatorOrderIso hM
  exact ⟨fun _ ↦ e.symm.strictMono.wellFoundedLT, fun _ ↦ e.strictMono.wellFoundedLT⟩

/-- **Finite length and duality.** An admissible module `M` has finite length, that is, its
`(𝔤, K)`-submodules satisfy both chain conditions, exactly when `M` and its contragredient are
Harish-Chandra modules, if the action of `K` is semisimple. -/
theorem wellFoundedLT_and_wellFoundedGT_iff (hM : M.ρ.HasFiniteMultiplicities) :
    WellFoundedLT (GKSubmodule M) ∧ WellFoundedGT (GKSubmodule M) ↔
      M.IsHarishChandraModule ∧ M.contragredient.IsHarishChandraModule := by
  rw [wellFoundedLT_iff_isHarishChandraModule_contragredient hM,
    isHarishChandraModule_iff_hasFiniteMultiplicities_and_wellFoundedGT (M := M),
    and_iff_right hM, and_comm]

/-- **A composition series.** If `M` and its contragredient are Harish-Chandra modules and the
action of `K` is semisimple, then there is a finite chain of `(𝔤, K)`-submodules from `⊥` to `⊤` in
which each is covered by the next. -/
theorem IsHarishChandraModule.exists_covBy_seq (hM : M.IsHarishChandraModule)
    (hM' : M.contragredient.IsHarishChandraModule) :
    ∃ N : ℕ → GKSubmodule M, N 0 = ⊥ ∧ ∃ n, N n = ⊤ ∧ ∀ i < n, N i ⋖ N (i + 1) :=
  have ⟨_, _⟩ := (wellFoundedLT_and_wellFoundedGT_iff hM.hasFiniteMultiplicities).2 ⟨hM, hM'⟩
  exists_covBy_seq_of_wellFoundedLT_wellFoundedGT_of_le bot_le

end TauCeti.GKModule
