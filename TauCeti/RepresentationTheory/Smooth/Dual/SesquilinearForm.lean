/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RepresentationTheory.OfMulAction.SesquilinearForm
public import TauCeti.RepresentationTheory.Smooth.Dual.Basic
import TauCeti.LinearAlgebra.SesquilinearForm.Separating
import TauCeti.RepresentationTheory.Smooth.Dual.Invariants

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
open scoped MonoidAlgebra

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
  let j : F →ₗ[𝕜] 𝕜[X] := i.toLinearMap ∘ₗ F.subtype
  have hj : Injective j := hi.comp F.injective_subtype
  -- The form is definite on `F`, so each linear form on `F` is the pairing with a vector of `F`.
  obtain ⟨u, hu⟩ := (LinearMap.bijective_of_apply_self_ne_zero (B := (sesqForm.comp j).compl₂ j)
    fun x hx h ↦ hx ((map_eq_zero_iff j hj).1 (sesqForm_self_eq_zero.1 h))).2 (l ∘ₗ F.subtype)
  refine ⟨u, fun k hk ↦ mem_stabilizer.2 (u.property ⟨k, hk⟩), fun w ↦ ?_⟩
  -- Both sides are fixed by `K`, so it suffices to compare them on `F`.
  have : CharZero 𝕜 := AddMonoidWithOne.toCharZero
  have : SeparatelyContinuousMul K := (K : Subgroup G).toSubmonoid.separatelyContinuousMul
  have hK : TauCeti.HasUnitProOrder 𝕜 K := TauCeti.hasUnitProOrder_of_algebra 𝕜
  have hm : (K : Subgroup G) ≤ ρ.dual.stabilizer (sesqForm (i u) ∘ₗ i.toLinearMap) :=
    fun k hk ↦ mem_stabilizer.2 <| LinearMap.ext fun x ↦ by
      rw [dual_apply, Dual.transpose_apply]
      simp only [LinearMap.comp_apply, IntertwiningMap.toLinearMap_apply]
      have hu' : ρ k⁻¹ u = u := u.property ⟨k⁻¹, inv_mem hk⟩
      calc
        sesqForm (i u) (i (ρ k⁻¹ x)) = sesqForm (i (ρ k⁻¹ u)) (i (ρ k⁻¹ x)) := by rw [hu']
        _ = sesqForm (i u) (i x) := by simp only [i.isIntertwining, sesqForm_ofMulAction]
  let e := ρ.dual.smoothVectorsInvariantsEquiv K
  have h : e.symm ⟨_, mem_invariants_comp_subtype_iff.2 hm⟩ =
      e.symm ⟨l, mem_invariants_comp_subtype_iff.2 hl⟩ :=
    (ρ.smoothDualInvariantsEquiv K hK).injective <| LinearMap.ext fun x ↦ by
      rw [smoothDualInvariantsEquiv_apply, smoothDualInvariantsEquiv_apply,
        smoothVectorsInvariantsEquiv_symm_apply, smoothVectorsInvariantsEquiv_symm_apply]
      exact LinearMap.congr_fun hu x
  exact LinearMap.congr_fun (congrArg Subtype.val (e.symm.injective h)) w

end Representation
