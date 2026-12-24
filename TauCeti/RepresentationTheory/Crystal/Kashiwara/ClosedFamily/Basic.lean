/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.LinearAlgebra.Matrix.Cartan.Datum.Dominant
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
factors in different ways. Joseph's uniqueness theorem, in
`TauCeti/RepresentationTheory/Crystal/Kashiwara/ClosedFamily/Uniqueness.lean`, rests on this.

## Main definitions

* `TauCeti.KashiwaraCrystal.IsClosedFamily`: closed families of crystals.

## Main results

* `TauCeti.KashiwaraCrystal.IsClosedFamily.φ_eq_coweight`: `φᵢ b_λ = ⟨λ, hᵢ⟩`.
* `TauCeti.KashiwaraCrystal.IsClosedFamily.fWord_tensor_eq_iff`: two lowering words agree on
  `b_λ ⊗ b_μ` exactly when they agree on `b_(λ+μ)`.
* `TauCeti.KashiwaraCrystal.IsClosedFamily.fWord_tensor_eq_comm`: two lowering words agree on
  `b_λ ⊗ b_μ` exactly when they agree on `b_μ ⊗ b_λ`.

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
      ψ ⟨(b lam, b mu), rfl⟩ = b (lam + mu)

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
  rw [φ_eq_ε_add, hc.ε_eq_zero, hc.wt_apply, zero_add, D.coweight_def]

/-- Lowering words on `b_λ ⊗ b_μ` and on `b_(λ+μ)` are images of the same partial map to the
component of `b_λ ⊗ b_μ`, under two injections. -/
private theorem exists_injective_map_fWord (lam mu : D.dominantWeights) :
    ∃ (C : Set (B lam × B mu)) (g : C → B (lam + mu)) (F : List ι → Option C),
      Function.Injective g ∧
      (∀ w, (F w).map Subtype.val = ((c lam).tensor (c mu)).fWord w (b lam, b mu)) ∧
      ∀ w, (F w).map g = (c (lam + mu)).fWord w (b (lam + mu)) := by
  obtain ⟨ψ, hψ⟩ := hc.exists_strictIso lam mu
  exact ⟨_, ψ, fun w => (((c lam).tensor (c mu)).component _).fWord w ⟨(b lam, b mu), rfl⟩,
    EquivLike.injective ψ, fun w => unattach_component_fWord w _,
    fun w => by rw [← hψ, ψ.fWord_apply]⟩

/-- Two words agree on `b_λ ⊗ b_μ` exactly when they agree on `b_(λ+μ)`. -/
theorem fWord_tensor_eq_iff (lam mu : D.dominantWeights) (v w : List ι) :
    ((c lam).tensor (c mu)).fWord v (b lam, b mu) =
        ((c lam).tensor (c mu)).fWord w (b lam, b mu) ↔
      (c (lam + mu)).fWord v (b (lam + mu)) = (c (lam + mu)).fWord w (b (lam + mu)) := by
  obtain ⟨C, g, F, hg, hF, hF'⟩ := hc.exists_injective_map_fWord lam mu
  rw [← hF, ← hF, ← hF', ← hF', (Option.map_injective Subtype.val_injective).eq_iff,
    (Option.map_injective hg).eq_iff]

/-- A word is defined on `b_λ ⊗ b_μ` exactly when it is defined on `b_(λ+μ)`. -/
theorem isSome_fWord_tensor_iff (lam mu : D.dominantWeights) (w : List ι) :
    (((c lam).tensor (c mu)).fWord w (b lam, b mu)).isSome ↔
      ((c (lam + mu)).fWord w (b (lam + mu))).isSome := by
  obtain ⟨C, g, F, -, hF, hF'⟩ := hc.exists_injective_map_fWord lam mu
  rw [← hF, ← hF', Option.isSome_map, Option.isSome_map]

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
  (hc.isSeminormal lam).fWord_tensor_of_fWord_eq_some (fun i => (hc.ε_eq_zero mu i).le) h

/-- Every element `x` of `B_λ` is `fᵢᵐ f_a b_λ` for some word `a`, with `m = εᵢ x`. -/
theorem exists_fWord_append_replicate (lam : D.dominantWeights) (i : ι) (x : B lam) :
    ∃ (a : List ι) (m : ℕ), (c lam).ε i x = m ∧
      (c lam).fWord (a ++ List.replicate m i) (b lam) = some x := by
  obtain ⟨m, z, hm, hz⟩ := (hc.isSeminormal lam).exists_fWord_replicate_eq_some i x
  obtain ⟨a, ha⟩ := hc.exists_fWord_eq_some lam z
  exact ⟨a, m, hm, by rw [fWord_append, ha, Option.bind_some, hz]⟩

/-- `εᵢ` is at most the depth below the distinguished element. -/
theorem ε_le_length {lam : D.dominantWeights} {w : List ι} {x : B lam}
    (h : (c lam).fWord w (b lam) = some x) (i : ι) : (c lam).ε i x ≤ (w.length : WithBot ℤ) := by
  obtain ⟨a, m, hm, ha⟩ := hc.exists_fWord_append_replicate lam i x
  have hlen := length_eq_of_fWord_eq_some ha h
  rw [List.length_append, List.length_replicate] at hlen
  rw [hm]
  exact WithBot.coe_le_coe.2 (Int.ofNat_le.2 (by omega))

end IsClosedFamily

end KashiwaraCrystal

end TauCeti
