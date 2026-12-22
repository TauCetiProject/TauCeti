/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.LinearAlgebra.ExteriorPower.Basis
public import TauCeti.RingTheory.Isocrystal.DecentBasis
import TauCeti.Algebra.BigOperators.ZPow

/-!
# Newton slopes of exterior powers and of the determinant

Let `Φ` be a `σ`-semilinear map on `V` with Newton slopes `s i`. The semilinear map
`x₁ ∧ ⋯ ∧ xₙ ↦ Φ x₁ ∧ ⋯ ∧ Φ xₙ` on `⋀[L]^n V` has one Newton slope for each set `S` of `n`
indices, namely `∑ i ∈ S, s i`. In particular the determinant, which is the top exterior power,
has the single slope `∑ i, s i`. So the slope of a determinant can be computed from the slopes of
the module.

The wedges of the vectors of a decent basis form a decent basis of the exterior power with the
same period. Therefore `σ` need not fix `π`.

The results hold for every semilinear map with the given values on wedges. Such a map is the
restriction of `ExteriorAlgebra.semilinearMap Φ` to `⋀[L]^n V`.

## Main results

* `LinearMap.HasNewtonSlopes.exteriorPower`: the slopes of an exterior power.
* `LinearMap.HasNewtonSlopes.exteriorPower_of_card_eq`: the slope of the determinant.

## References

* K. S. Kedlaya, *Slope filtrations revisited*, Doc. Math. 10 (2005), 447–525.
-/

public section

open Function Module

namespace LinearMap

variable {L V : Type*} [Field L] [AddCommGroup V] [Module L V] {σ : L →+* L}
  {Φ : V →ₛₗ[σ] V} {n : ℕ} {Δ : ⋀[L]^n V →ₛₗ[σ] ⋀[L]^n V} {ι : Type*} {π : L} {s : ι → ℚ}

/-- **Newton slopes of an exterior power.** Let `π ≠ 0`. If `Φ` has slopes `s`, then the
semilinear map `x₁ ∧ ⋯ ∧ xₙ ↦ Φ x₁ ∧ ⋯ ∧ Φ xₙ` has the slopes `∑ i ∈ S, s i`, where `S` runs over
the sets of `n` indices. -/
theorem HasNewtonSlopes.exteriorPower (hs : Φ.HasNewtonSlopes π s) (hπ : π ≠ 0)
    (hΔ : ∀ v : Fin n → V,
      Δ (_root_.exteriorPower.ιMulti L n v) = _root_.exteriorPower.ιMulti L n (Φ ∘ v)) :
    Δ.HasNewtonSlopes π (fun S : Set.powersetCard ι n => ∑ i ∈ S.val, s i) := by
  classical
  -- The basis of wedges orders the factors of each wedge, so choose an order of the indices.
  let : LinearOrder ι := IsWellOrder.linearOrder WellOrderingRel
  obtain ⟨e, r, a, hr, ha, he⟩ := hasNewtonSlopes_iff.1 hs
  have h : Semiconj (_root_.exteriorPower.ιMulti L n) (Pi.map fun _ => Φ) Δ :=
    fun v => (hΔ v).symm
  refine hasNewtonSlopes_iff.2 ⟨e.exteriorPower n, r, fun S => ∑ i ∈ S.val, a i, hr,
    fun S => by simp only [Int.cast_sum, ha, Finset.mul_sum], fun S => ?_⟩
  have hsum : ∑ k, a (Set.powersetCard.ofFinEmbEquiv.symm S k) = ∑ i ∈ S.val, a i := by
    rw [Set.powersetCard.ofFinEmbEquiv_symm_apply]
    exact (Finset.sum_map Finset.univ (S.val.orderEmbOfFin (Set.powersetCard.card_eq S)).toEmbedding
      a).symm.trans (by rw [Finset.map_orderEmbOfFin_univ])
  have hv : Pi.map (fun _ => Φ^[r]) (e ∘ Set.powersetCard.ofFinEmbEquiv.symm S) = fun k =>
      π ^ a (Set.powersetCard.ofFinEmbEquiv.symm S k) •
        (e ∘ Set.powersetCard.ofFinEmbEquiv.symm S) k :=
    funext fun k => he _
  rw [_root_.exteriorPower.basis_apply, _root_.exteriorPower.ιMulti_family,
    ← h.iterate_right r, Pi.map_iterate, hv, AlternatingMap.map_smul_univ,
    Finset.prod_zpow_eq_zpow_sum_of_isUnit _ hπ.isUnit, hsum]

/-- **The Newton slope of the determinant.** Let `π ≠ 0`. If `Φ` has slopes `s`, indexed by `n`
elements, then the semilinear map `x₁ ∧ ⋯ ∧ xₙ ↦ Φ x₁ ∧ ⋯ ∧ Φ xₙ` on the top exterior power has
the single slope `∑ i, s i`. -/
theorem HasNewtonSlopes.exteriorPower_of_card_eq [Fintype ι] (hs : Φ.HasNewtonSlopes π s)
    (hπ : π ≠ 0) (hn : Fintype.card ι = n)
    (hΔ : ∀ v : Fin n → V,
      Δ (_root_.exteriorPower.ιMulti L n v) = _root_.exteriorPower.ιMulti L n (Φ ∘ v)) :
    Δ.HasNewtonSlopes π (fun _ : Unit => ∑ i, s i) := by
  have hS (S : Set.powersetCard ι n) : S.val = Finset.univ :=
    (Finset.card_eq_iff_eq_univ _).1 ((Set.powersetCard.card_eq S).trans hn.symm)
  let : Unique (Set.powersetCard ι n) :=
    ⟨⟨⟨Finset.univ, Set.powersetCard.mem_iff.2 hn⟩⟩, fun S => Subtype.ext (hS S)⟩
  simpa only [Function.comp_def, hS] using
    (hs.exteriorPower hπ hΔ).comp_equiv (Equiv.ofUnique Unit (Set.powersetCard ι n))

end LinearMap
