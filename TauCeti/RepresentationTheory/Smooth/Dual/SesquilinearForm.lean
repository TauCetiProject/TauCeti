/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RepresentationTheory.OfMulAction.SesquilinearForm
public import TauCeti.RepresentationTheory.Smooth.Dual.Basic
import TauCeti.RepresentationTheory.Smooth.Averaging

/-!
# Fixed linear forms as pairings with fixed vectors

Let `𝕜` be a star-ordered field, for instance `ℚ`, `ℝ` or `ℂ`, and let the smooth representation `ρ`
of `G` embed into a permutation representation `𝕜[X]`. The invariant form
`MonoidAlgebra.sesqForm` on `𝕜[X]` restricts to a definite invariant form on `ρ`. Let `K` be a
compact open subgroup for which the space of vectors fixed by `K` is finite-dimensional. Then the
linear forms on `ρ` fixed by `K` are the pairings with the vectors fixed by `K`: this holds on the
fixed vectors by dimension, and on all of `ρ` by averaging over `K`.

## Main results

* `Representation.exists_sesqForm_eq_of_injective`: a linear form fixed by `K` is the pairing with a
  vector fixed by `K`.

## References

* J. Bernstein, *Representations of p-adic groups*, Harvard lectures 1992, written by
  K. Rumelhart, Chapter I, §5, pp. 22–26.
-/

public section

open Function Module
open MonoidAlgebra (sesqForm sesqForm_self_eq_zero)

namespace Representation

variable {𝕜 G V : Type*} [Field 𝕜] [StarRing 𝕜] [PartialOrder 𝕜] [StarOrderedRing 𝕜]
  [Group G] [TopologicalSpace G] [SeparatelyContinuousMul G] [AddCommGroup V] [Module 𝕜 V]
  {ρ : Representation 𝕜 G V}

/-- Let `i` be an injective intertwining map from a smooth representation `ρ` to a permutation
representation over a star-ordered field. If the vectors fixed by the compact open subgroup `K` form
a finite-dimensional space, then each linear form fixed by `K` is the pairing with a vector fixed by
`K`. -/
theorem exists_sesqForm_eq_of_injective [IsSmooth ρ] {X : Type*} [MulAction G X]
    (i : IntertwiningMap ρ (ofMulAction 𝕜 G X)) (hi : Injective i) (K : OpenSubgroup G)
    [CompactSpace K] [FiniteDimensional 𝕜 (invariants (ρ.comp (K : Subgroup G).subtype))]
    {l : Dual 𝕜 V} (hl : (K : Subgroup G) ≤ ρ.dual.stabilizer l) :
    ∃ v, (K : Subgroup G) ≤ ρ.stabilizer v ∧ ∀ w, sesqForm (i v) (i w) = l w := by
  let F := invariants (ρ.comp (K : Subgroup G).subtype)
  let Ψ : F →ₗ⋆[𝕜] Dual 𝕜 F :=
    (LinearMap.lcomp 𝕜 𝕜 (i.toLinearMap ∘ₗ F.subtype)).comp
      (sesqForm.comp (i.toLinearMap ∘ₗ F.subtype))
  have hΨ (u w : F) : Ψ u w = sesqForm (i u) (i w) := rfl
  -- The form is definite, so no nonzero vector is orthogonal to all of `F`.
  have hbot : (LinearMap.range Ψ).dualCoannihilator = ⊥ := by
    refine (Submodule.eq_bot_iff _).2 fun w hw ↦ Subtype.ext (hi ?_)
    have h := (Submodule.mem_dualCoannihilator _).1 hw (Ψ w) ⟨w, rfl⟩
    simpa using sesqForm_self_eq_zero.1 ((hΨ w w).symm.trans h)
  have htop : LinearMap.range Ψ = ⊤ := by
    rw [← Subspace.dualCoannihilator_dualAnnihilator_eq (W := LinearMap.range Ψ), hbot,
      Submodule.dualAnnihilator_bot]
  obtain ⟨u, hu⟩ := LinearMap.range_eq_top.1 htop (l ∘ₗ F.subtype)
  refine ⟨u, fun k hk ↦ mem_stabilizer.2 (u.property ⟨k, hk⟩), fun w ↦ ?_⟩
  -- Both sides are invariant under `K`, so averaging over `K` reduces to vectors of `F`.
  have : CharZero 𝕜 := AddMonoidWithOne.toCharZero
  have : SeparatelyContinuousMul K := (K : Subgroup G).toSubmonoid.separatelyContinuousMul
  have hK : TauCeti.HasUnitProOrder 𝕜 K := TauCeti.hasUnitProOrder_of_algebra 𝕜
  have h₁ := map_smoothAverage_of_forall_apply_eq (ρ.comp (K : Subgroup G).subtype) hK
    (sesqForm (i u) ∘ₗ i.toLinearMap) (v := w) fun k ↦ by
      have hk : ρ k u = u := u.property k
      calc
        sesqForm (i u) (i (ρ k w)) = sesqForm (i (ρ k u)) (i (ρ k w)) := by rw [hk]
        _ = sesqForm (i u) (i w) := by simp only [i.isIntertwining, sesqForm_ofMulAction]
  have h₂ := map_smoothAverage_of_forall_apply_eq (ρ.comp (K : Subgroup G).subtype) hK l (v := w)
    fun k ↦ by
      have hk := LinearMap.congr_fun (mem_stabilizer.1 (hl (inv_mem k.property))) w
      rwa [dual_apply, Dual.transpose_apply, inv_inv] at hk
  have hw := smoothAverage_apply_mem_invariants (ρ.comp (K : Subgroup G).subtype) hK w
  have h₃ := LinearMap.congr_fun hu ⟨_, hw⟩
  rw [hΨ, LinearMap.comp_apply, Submodule.subtype_apply] at h₃
  exact h₁.symm.trans (h₃.trans h₂)

end Representation
