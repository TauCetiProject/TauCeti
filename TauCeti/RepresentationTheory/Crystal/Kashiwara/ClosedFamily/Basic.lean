/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RepresentationTheory.Crystal.Kashiwara.Component

/-!
# Closed families of crystals

Let `D` be a Cartan datum with dominant weights `X⁺` (`TauCeti.CartanDatum.dominantWeights`). A
*closed family* of crystals consists of a seminormal crystal `B_λ` for each `λ ∈ X⁺`, with an
element `b_λ` of weight `λ` from which every element is reached by the lowering operators, such that
for all `λ, μ ∈ X⁺` the connected component of `b_λ ⊗ b_μ` in `B_λ ⊗ B_μ` is strictly isomorphic to
`B_(λ+μ)` by a map sending `b_λ ⊗ b_μ` to `b_(λ+μ)`.

As `λ + μ = μ + λ`, the components of `b_λ ⊗ b_μ` and of `b_μ ⊗ b_λ` are isomorphic. So two lowering
words agree on `b_λ ⊗ b_μ` exactly when they agree on `b_μ ⊗ b_λ`, although they act on the two
factors in different ways. Here two words agree on an element if they have the same value there or
are both undefined. Joseph's uniqueness theorem, in
`TauCeti/RepresentationTheory/Crystal/Kashiwara/ClosedFamily/Uniqueness.lean`, rests on this.

## Main definitions

* `TauCeti.KashiwaraCrystal.IsClosedFamily`: closed families of crystals.

## Main results

* `TauCeti.KashiwaraCrystal.IsClosedFamily.φ_eq_coweight`: `φᵢ b_λ = ⟨λ, hᵢ⟩`.
* `TauCeti.KashiwaraCrystal.IsClosedFamily.fWord_tensor_eq_iff`: two lowering words agree on
  `b_λ ⊗ b_μ` exactly when they agree on `b_(λ+μ)`.
* `TauCeti.KashiwaraCrystal.IsClosedFamily.fWord_tensor_eq_comm`: two lowering words agree on
  `b_λ ⊗ b_μ` exactly when they agree on `b_μ ⊗ b_λ`.
* `TauCeti.KashiwaraCrystal.IsClosedFamily.ε_eq_of_fWord_eq_some`,
  `TauCeti.KashiwaraCrystal.IsClosedFamily.tensor_ε_eq_of_fWord_eq_some`: a lowering word leads from
  all the elements `b_λ` and `b_λ ⊗ b_μ` on which it is defined to elements with the same `εᵢ`.

## References

* A. Joseph, *Quantum groups and their primitive ideals*, Ergebnisse der Mathematik (3) 29,
  Springer, 1995, §6.4.
-/

public section

namespace TauCeti

namespace KashiwaraCrystal

variable {ι X Y : Type*} [AddCommGroup X] [AddCommGroup Y] {D : CartanDatum ι X Y}

/-- A **closed family** of crystals: a seminormal crystal `c λ` on `B λ` for every dominant weight
`λ`, with an element `b λ` of weight `λ` from which every element is reached by lowering words,
such that the connected component of `b λ ⊗ b μ` in the tensor product `c λ ⊗ c μ` is strictly
isomorphic to `c (λ + μ)` by a map sending `b λ ⊗ b μ` to `b (λ + μ)`. -/
structure IsClosedFamily {B : D.dominantWeights → Type*}
    (c : ∀ lam, KashiwaraCrystal D (B lam)) (b : ∀ lam, B lam) : Prop where
  /-- Every member of the family is seminormal. -/
  isSeminormal (lam : D.dominantWeights) : (c lam).IsSeminormal
  /-- The distinguished element of `c λ` has weight `λ`. -/
  wt_apply (lam : D.dominantWeights) : (c lam).wt (b lam) = lam
  /-- Every element of `c λ` is reached from the distinguished one by a lowering word. -/
  exists_fWord_eq_some (lam : D.dominantWeights) (x : B lam) :
    ∃ w : List ι, (c lam).fWord w (b lam) = some x
  /-- The component of `b λ ⊗ b μ` in `c λ ⊗ c μ` is `c (λ + μ)`. -/
  exists_strictIso (lam mu : D.dominantWeights) :
    ∃ ψ : StrictIso (((c lam).tensor (c mu)).component
        (((c lam).tensor (c mu)).graph.connectedComponentMk (b lam, b mu))) (c (lam + mu)),
      ψ ⟨(b lam, b mu), SimpleGraph.ConnectedComponent.connectedComponentMk_mem⟩ =
        b (lam + mu)

namespace IsClosedFamily

variable {B : D.dominantWeights → Type*} {c : ∀ lam, KashiwaraCrystal D (B lam)}
  {b : ∀ lam, B lam} (hc : IsClosedFamily c b)
include hc

/-- The distinguished elements are killed by the raising operators. -/
theorem e_eq_none (lam : D.dominantWeights) (i : ι) : (c lam).e i (b lam) = none :=
  e_eq_none_of_forall_exists_fWord_eq_some (hc.exists_fWord_eq_some lam) i

/-- `εᵢ b_λ = 0`. -/
theorem ε_eq_zero (lam : D.dominantWeights) (i : ι) : (c lam).ε i (b lam) = 0 :=
  ((hc.isSeminormal lam).e_eq_none_iff i _).1 (hc.e_eq_none lam i)

/-- `φᵢ b_λ = ⟨λ, hᵢ⟩`. -/
theorem φ_eq_coweight (lam : D.dominantWeights) (i : ι) :
    (c lam).φ i (b lam) = (D.coweight (lam : X) i : WithBot ℤ) := by
  rw [(hc.isSeminormal lam).isUpperSeminormal.φ_eq_pairing_of_e_eq_none (hc.e_eq_none lam i),
    hc.wt_apply, D.coweight_def]

/-- Two words agree on `b_λ ⊗ b_μ` exactly when they agree on `b_(λ+μ)`. -/
theorem fWord_tensor_eq_iff (lam mu : D.dominantWeights) (v w : List ι) :
    ((c lam).tensor (c mu)).fWord v (b lam, b mu) =
        ((c lam).tensor (c mu)).fWord w (b lam, b mu) ↔
      (c (lam + mu)).fWord v (b (lam + mu)) = (c (lam + mu)).fWord w (b (lam + mu)) := by
  obtain ⟨ψ, hψ⟩ := hc.exists_strictIso lam mu
  rw [← hψ]
  exact ((isEmbedding_componentHom _).fWord_eq_fWord_iff (isStrict_componentHom _)
      (componentHom_apply ⟨(b lam, b mu),
        SimpleGraph.ConnectedComponent.connectedComponentMk_mem⟩) v w).symm.trans
    (ψ.isEmbedding_toHom.fWord_eq_fWord_iff ψ.isStrict_toHom (ψ.toHom_apply _) v w)

/-- A word is defined on `b_λ ⊗ b_μ` exactly when it is defined on `b_(λ+μ)`. -/
theorem isSome_fWord_tensor_iff (lam mu : D.dominantWeights) (w : List ι) :
    (((c lam).tensor (c mu)).fWord w (b lam, b mu)).isSome ↔
      ((c (lam + mu)).fWord w (b (lam + mu))).isSome :=
  isSome_fWord_iff_of_forall_fWord_eq_iff (hc.fWord_tensor_eq_iff lam mu) w

/-- Two words agree on `b_λ ⊗ b_μ` exactly when they agree on `b_μ ⊗ b_λ`. -/
theorem fWord_tensor_eq_comm (lam mu : D.dominantWeights) (v w : List ι) :
    ((c lam).tensor (c mu)).fWord v (b lam, b mu) =
        ((c lam).tensor (c mu)).fWord w (b lam, b mu) ↔
      ((c mu).tensor (c lam)).fWord v (b mu, b lam) =
        ((c mu).tensor (c lam)).fWord w (b mu, b lam) := by
  rw [hc.fWord_tensor_eq_iff, hc.fWord_tensor_eq_iff, add_comm lam mu]

/-- A word is defined on `b_λ ⊗ b_μ` exactly when it is defined on `b_μ ⊗ b_λ`. -/
theorem isSome_fWord_tensor_comm (lam mu : D.dominantWeights) (w : List ι) :
    (((c lam).tensor (c mu)).fWord w (b lam, b mu)).isSome ↔
      (((c mu).tensor (c lam)).fWord w (b mu, b lam)).isSome := by
  rw [hc.isSome_fWord_tensor_iff, hc.isSome_fWord_tensor_iff, add_comm lam mu]

/-- A lowering word defined on `b_λ` acts on the left factor of `b_λ ⊗ b_μ`. -/
theorem fWord_tensor_of_fWord_eq_some {lam mu : D.dominantWeights} {w : List ι} {x : B lam}
    (h : (c lam).fWord w (b lam) = some x) :
    ((c lam).tensor (c mu)).fWord w (b lam, b mu) = some (x, b mu) :=
  (hc.isSeminormal lam).fWord_tensor_of_fWord_eq_some (fun i _ => (hc.ε_eq_zero mu i).le) h

/-- `εᵢ (x ⊗ b_μ) = εᵢ x` for `x` in `B_λ`. -/
theorem tensor_ε_eq_left {lam : D.dominantWeights} (mu : D.dominantWeights) (i : ι) (x : B lam) :
    ((c lam).tensor (c mu)).ε i (x, b mu) = (c lam).ε i x :=
  tensor_ε_of_le ((hc.ε_eq_zero mu i).trans_le ((hc.isSeminormal lam).zero_le_φ i x))

/-- `φᵢ (x ⊗ b_μ) = φᵢ x + ⟨μ, hᵢ⟩` for `x` in `B_λ`. -/
theorem tensor_φ_eq_left_add {lam : D.dominantWeights} (mu : D.dominantWeights) (i : ι)
    (x : B lam) : ((c lam).tensor (c mu)).φ i (x, b mu) =
      (c lam).φ i x + (D.coweight (mu : X) i : WithBot ℤ) := by
  rw [tensor_φ_of_ge ((hc.ε_eq_zero mu i).trans_le ((hc.isSeminormal lam).zero_le_φ i x)),
    hc.wt_apply, D.coweight_def]

/-- A lowering word defined on `b_λ ⊗ b_μ` is defined on `b_(λ+μ)`, and the two values have the same
`εᵢ`. -/
private theorem exists_fWord_eq_some_and_ε_eq {lam mu : D.dominantWeights} {w : List ι}
    {z : B lam × B mu} (hz : ((c lam).tensor (c mu)).fWord w (b lam, b mu) = some z) :
    ∃ y, (c (lam + mu)).fWord w (b (lam + mu)) = some y ∧
      ∀ i, ((c lam).tensor (c mu)).ε i z = (c (lam + mu)).ε i y := by
  obtain ⟨ψ, hψ⟩ := hc.exists_strictIso lam mu
  have h := (((c lam).tensor (c mu)).isStrict_componentHom _).map_fWord w
    ⟨(b lam, b mu), SimpleGraph.ConnectedComponent.connectedComponentMk_mem⟩
  rw [componentHom_apply, Option.bind_some, hz, Option.bind_eq_some_iff] at h
  obtain ⟨u, hu, huz⟩ := h
  refine ⟨ψ u, ?_, fun i => ?_⟩
  · rw [← hψ, ψ.fWord_apply, hu, Option.map_some]
  · rw [ψ.ε_apply]
    exact Hom.ε_of_apply_eq_some _ huz

/-- `εᵢ (f_w b_λ)` does not depend on `λ`: a lowering word defined on `b_λ` and on `b_μ` leads to
elements with the same `εᵢ`. -/
theorem ε_eq_of_fWord_eq_some {lam mu : D.dominantWeights} {w : List ι} {x : B lam} {y : B mu}
    (hx : (c lam).fWord w (b lam) = some x) (hy : (c mu).fWord w (b mu) = some y) (i : ι) :
    (c lam).ε i x = (c mu).ε i y := by
  obtain ⟨u, hu, hxu⟩ := hc.exists_fWord_eq_some_and_ε_eq
    (hc.fWord_tensor_of_fWord_eq_some (mu := mu) hx)
  have h := hc.exists_fWord_eq_some_and_ε_eq (hc.fWord_tensor_of_fWord_eq_some (mu := lam) hy)
  rw [add_comm mu lam] at h
  obtain ⟨v, hv, hyv⟩ := h
  obtain rfl : u = v := Option.some_injective _ (hu.symm.trans hv)
  rw [← hc.tensor_ε_eq_left mu, hxu, ← hyv, hc.tensor_ε_eq_left]

/-- A lowering word defined on `b_λ ⊗ b_μ` and on `b_ν` leads to elements with the same `εᵢ`. -/
theorem tensor_ε_eq_of_fWord_eq_some {lam mu nu : D.dominantWeights} {w : List ι}
    {z : B lam × B mu} {y : B nu} (hz : ((c lam).tensor (c mu)).fWord w (b lam, b mu) = some z)
    (hy : (c nu).fWord w (b nu) = some y) (i : ι) :
    ((c lam).tensor (c mu)).ε i z = (c nu).ε i y := by
  obtain ⟨u, hu, hzu⟩ := hc.exists_fWord_eq_some_and_ε_eq hz
  rw [hzu, hc.ε_eq_of_fWord_eq_some hu hy]

end IsClosedFamily

end KashiwaraCrystal

end TauCeti
