/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Topology.Homotopy.Isotopy.FinitePunctures
public import TauCeti.Topology.Homotopy.Isotopy.Homogeneity

/-!
# Every permutation of the punctures is realized

Let `X` be a compact connected Hausdorff topological manifold of real dimension greater than one
and `P ⊆ X` a finite set of punctures with a connected puncture basis. Every permutation of `P`
is induced by a homeomorphism of `X` which is ambient isotopic to the identity and preserves `P`
(`TauCeti.exists_ambientIsotopy_final_eq_perm`): the ambient isotopy moving the configuration of
punctures to its permutation (`TauCeti.AmbientIsotopy.exists_final_comp_eq_of_isPreconnected`).
Hence the permutation homomorphism `TauCeti.punctureMappingClassPerm` from the ambient mapping
classes of `Pᶜ` to `Perm P` is onto, and the pure mapping classes have index exactly `(#P)!`.

## Main results

* `TauCeti.punctureMappingClassPerm_surjective`: every permutation of the punctures comes from an
  ambient mapping class of the punctured complement.
* `TauCeti.index_punctureMappingClassPerm_ker`: the pure mapping classes have index `(#P)!`.
-/

public section

open Set

namespace TauCeti

variable {E X : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace X] [T2Space X] [ChartedSpace E X] [PreconnectedSpace X] {P : Set X}

/-- **Realizing a permutation of finitely many points.** In a connected finite-dimensional
Hausdorff topological manifold of real dimension greater than one, every permutation of a finite
set `P` is the restriction to `P` of the final map of a compactly supported ambient isotopy. -/
theorem exists_ambientIsotopy_final_eq_perm (hdim : 1 < Module.rank ℝ E) (hP : P.Finite)
    (σ : Equiv.Perm P) :
    ∃ Φ : AmbientIsotopy X, ∃ K : Set X, IsCompact K ∧ (∀ p : P, Φ.final p = σ p) ∧
      ∀ t x, x ∉ K → Φ.toContinuousMap (t, x) = x := by
  have : Finite P := hP.to_subtype
  obtain ⟨Φ, K, hK, -, hΦ, hfix⟩ := AmbientIsotopy.exists_final_comp_eq_of_isPreconnected
    (E := E) hdim isOpen_univ isPreconnected_univ (f := Subtype.val) (g := Subtype.val ∘ σ)
    Subtype.val_injective (Subtype.val_injective.comp σ.injective) (fun _ ↦ mem_univ _)
    (fun _ ↦ mem_univ _)
  exact ⟨Φ, K, hK, fun p ↦ congrFun hΦ p, hfix⟩

variable [CompactSpace X]

/-- **Every permutation of the punctures is realized.** For a compact connected Hausdorff
topological manifold of real dimension greater than one, the permutation homomorphism from the
ambient mapping classes of the punctured complement to the permutations of the punctures is
onto. -/
theorem punctureMappingClassPerm_surjective (hdim : 1 < Module.rank ℝ E) (hP : P.Finite)
    (hloc : HasConnectedPunctureBasis P) :
    Function.Surjective (punctureMappingClassPerm hP hloc) := by
  intro σ
  obtain ⟨Φ, -, -, hΦ, -⟩ := exists_ambientIsotopy_final_eq_perm (E := E) hdim hP σ
  have hmem : Φ.finalHomeomorph ∈ homeomorphPreservingSet P := by
    rw [mem_homeomorphPreservingSet]
    ext x
    constructor
    · rintro ⟨p, hp, rfl⟩
      rw [AmbientIsotopy.finalHomeomorph_apply, hΦ ⟨p, hp⟩]
      exact (σ ⟨p, hp⟩).property
    · intro hx
      refine ⟨σ.symm ⟨x, hx⟩, (σ.symm ⟨x, hx⟩).property, ?_⟩
      rw [AmbientIsotopy.finalHomeomorph_apply, hΦ, Equiv.apply_symm_apply]
  let e : homeomorphPreservingSet P := ⟨Φ.finalHomeomorph, hmem⟩
  refine ⟨QuotientGroup.mk (restrictComplHomeomorph P e), ?_⟩
  rw [punctureMappingClassPerm_mk, puncturePerm_restrictComplHomeomorph]
  ext p
  rw [coe_markedSetPerm_apply, ← hΦ p]
  exact AmbientIsotopy.finalHomeomorph_apply Φ p

/-- **The pure mapping classes have index `(#P)!`.** For a compact connected Hausdorff topological
manifold of real dimension greater than one, the kernel of the permutation action of the ambient
mapping classes of `Pᶜ` on the punctures has index the factorial of the number of punctures. -/
theorem index_punctureMappingClassPerm_ker (hdim : 1 < Module.rank ℝ E) (hP : P.Finite)
    (hloc : HasConnectedPunctureBasis P) :
    (punctureMappingClassPerm hP hloc).ker.index = (Nat.card P).factorial := by
  have : Finite P := hP.to_subtype
  rw [Subgroup.index_ker, MonoidHom.range_eq_top_of_surjective _
    (punctureMappingClassPerm_surjective (E := E) hdim hP hloc), Subgroup.card_top,
    Nat.card_perm]

end TauCeti
