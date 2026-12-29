/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RingTheory.GradedAlgebra.Generators
import TauCeti.Data.Finsupp.LetterCounts

/-!
# Word spans of reindexed generators

Let `e : I → A` be a family of generators, graded by multidegree. For a map `f : I' → I`, injective
or not, the words of degree `β` in the reindexed family `e ∘ f` span the same submodule as the words
of degree `β.mapDomain f` in `e`.

## Main results

* `TauCeti.GradedAlgebra.wordSpan_comp_single`: the word spans of `e ∘ f` are those of `e` in the
  degrees `β.mapDomain f`.
-/

public section

namespace TauCeti.GradedAlgebra

variable {I A : Type*} (R : Type*) [CommSemiring R] [Semiring A] [Algebra R A]

/-- Reindexing the generators along a map `f`, injective or not, identifies the multidegree word
span of `e ∘ f` in degree `β` with that of `e` in degree `β.mapDomain f`. -/
theorem wordSpan_comp_single {I' : Type*} (f : I' → I) (e : I → A) (β : I' →₀ ℕ) :
    wordSpan R (e ∘ f) (fun i => Finsupp.single i 1) β =
      wordSpan R e (fun i => Finsupp.single i 1) (β.mapDomain f) := by
  refine le_antisymm (fun x hx => ?_) ((wordSpan_le_iff _ _).2 fun w hw => ?_)
  · exact map_mem_of_mem_wordSpan (ℬ := wordSpan R e fun i => Finsupp.single i 1) (AlgHom.id R A)
      (Finsupp.mapDomain.addMonoidHom f)
      (fun s => by simpa using mem_wordSpan_self e (fun i => Finsupp.single i 1) (f s)) hx
  · obtain ⟨w, rfl, hw'⟩ := List.exists_map_eq_of_sum_map_single_one_eq_mapDomain hw
    rw [List.map_map]
    exact prod_mem_wordSpan_of_eq hw'

end TauCeti.GradedAlgebra
