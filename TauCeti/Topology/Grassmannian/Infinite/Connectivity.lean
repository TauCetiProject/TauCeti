/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Topology.Grassmannian.Infinite.Basic
public import TauCeti.Topology.Homotopy.HomotopyGroup.ConnectedMap.Colimit

/-!
# Connectivity of the finite stages of an infinite Grassmannian

The infinite Grassmannian `TauCeti.infiniteGrassmannian 𝕜 k` is the colimit in `TopCat` of the
finite Grassmannians `Gr_k(𝕜ᵐ)` along ambient stabilization, with its final topology. In a
sequential colimit of `T1` spaces along closed embeddings every compact set lies in a finite stage,
so a stage is as connected as the one-step maps after it
(`TauCeti.TopCat.isNConnected_ι_app_of_isColimit`).

This file records that consequence for models of the finite Grassmannians: if spaces `X m` are
identified with `Gr_k(𝕜ᵐ⁺¹)` by homeomorphisms carrying maps `X m → X (m + 1)` to ambient
stabilization, and these maps are `n`-connected from `m = N` on, then the stage `X N → Gr_k(𝕜^∞)`
is `n`-connected (`TauCeti.infiniteGrassmannian.isNConnected_cocone_ι_app_comp`). The
sphere-quotient models of `RPᴺ` and `CPᴺ`, whose inclusions are inclusions of skeleta, are the
instances.

## References

* A. Hatcher, [*Algebraic Topology*](https://pi.math.cornell.edu/~hatcher/AT/AT.pdf),
  Section 4.1, Corollary 4.12 and Proposition 4.13.
-/

public section

noncomputable section

open CategoryTheory

namespace TauCeti.infiniteGrassmannian

variable {𝕜 : Type*} [RCLike 𝕜] {k : ℕ}

/-- **The finite stages of an infinite Grassmannian are as connected as the maps after them.**
Let `φ m : X m ≃ₜ Gr_k(𝕜ᵐ⁺¹)` be homeomorphisms carrying maps `ι m : X m → X (m + 1)` to ambient
stabilization. If `ι m` is `n`-connected for every `m ≥ N`, the stage `X N → Gr_k(𝕜^∞)` is
`n`-connected. -/
theorem isNConnected_cocone_ι_app_comp {X : ℕ → Type*} [∀ m, TopologicalSpace (X m)]
    (φ : ∀ m, X m ≃ₜ finiteGrassmannian 𝕜 k (m + 1)) (ι : ∀ m, C(X m, X (m + 1)))
    (hφ : ∀ m x, φ (m + 1) (ι m x) = (φ m x).ambientStabilization) {N n : ℕ}
    (hι : ∀ m, N ≤ m → (ι m).IsNConnected n) :
    (((cocone 𝕜 k).ι.app (N + 1)).hom.comp (φ N).toContinuousMap).IsNConnected n := by
  -- From `Gr_k(𝕜ᴺ⁺¹)` on, the one-step maps of the sequence are the maps `ι m`, read through the
  -- homeomorphisms `φ`.
  have hF (m : ℕ) (hm : N + 1 ≤ m) :
      ((diagram 𝕜 k).map (homOfLE m.le_succ)).hom.IsNConnected n := by
    obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' (by omega : 1 ≤ m)
    have hsq : (φ (m + 1)).toContinuousMap.comp (ι m) =
        ((diagram 𝕜 k).map (homOfLE (m + 1).le_succ)).hom.comp (φ m).toContinuousMap :=
      ContinuousMap.ext fun x ↦ (hφ m x).trans
        ((finiteGrassmannian.ambientInclusion_succ _).symm.trans
          (diagram_map_apply k (homOfLE (m + 1).le_succ) _).symm)
    exact ((φ m).isWeakHomotopyEquivalence.isNConnected_iff_of_comp_eq
      (φ (m + 1)).isWeakHomotopyEquivalence hsq).2 (hι m (by omega))
  have : ∀ m, T1Space ((diagram 𝕜 k).obj m) := fun m ↦
    inferInstanceAs (T1Space (finiteGrassmannian 𝕜 k m))
  exact ((φ N).isWeakHomotopyEquivalence.isNConnected_comp_iff').2
    (TopCat.isNConnected_ι_app_of_isColimit (isColimit 𝕜 k)
      (fun _ ↦ finiteGrassmannian.isClosedEmbedding_toInfinite.isEmbedding) hF)

end TauCeti.infiniteGrassmannian
