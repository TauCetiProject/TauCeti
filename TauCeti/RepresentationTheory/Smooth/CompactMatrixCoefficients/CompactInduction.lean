/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RepresentationTheory.Smooth.CompactInduction
public import TauCeti.RepresentationTheory.Smooth.CompactMatrixCoefficients
import TauCeti.RepresentationTheory.Smooth.CompactInduction.Sections
import TauCeti.RepresentationTheory.Smooth.Dual.Invariants
import TauCeti.Topology.Algebra.Group.Quotient.Compact

/-!
# Admissible compactly induced representations are compact modulo the centre

Let `H` be a subgroup of a topological group `G` that is compact modulo the centre of `G`, and `σ` a
representation of `H`. Suppose that the compact open subgroups of `G` whose pro-order is invertible
in the coefficients form a neighbourhood basis of `1` (`TauCeti.HasCofinalUnitProOrder`). This file
proves that every admissible representation of `G` that embeds into `c-Ind_H^G σ` is compact modulo
the centre, and in particular `c-Ind_H^G σ` itself if it is admissible. The subgroup `H` need not be
open.

Let `K` be a small compact open subgroup and `e_K` the projector onto the vectors fixed by `K`. By
admissibility the functions in the representation that are fixed by `K` are supported in one compact
set of cosets of `H`. So `e_K (x • f)`, for a fixed `f`, vanishes for `x` outside a subset of `G`
that is compact modulo the centre, and so does `l (x • f)` for a linear form `l` fixed by `K`.

## Main results

* `Representation.HasCompactMatrixCoefficientsModCenter.of_injective_compactInduction`: an
  admissible representation that embeds into `c-Ind_H^G σ` is compact modulo the centre.
* `Representation.hasCompactMatrixCoefficientsModCenter_compactInduction`: so is `c-Ind_H^G σ`, if
  it is admissible.

## References

* C. J. Bushnell and G. Henniart, *The Local Langlands Conjecture for GL(2)*, Grundlehren 335,
  Springer, 2006, §11.4, Remark 2.
-/

public section

open TauCeti Function

namespace Representation

variable {A G V W : Type*} [CommRing A] [Group G] [TopologicalSpace G] [SeparatelyContinuousMul G]
  [AddCommGroup V] [Module A V] [AddCommGroup W] [Module A W] {H : Subgroup G}
  {σ : Representation A H V} {π : Representation A G W}
  [CompactSpace (H ⧸ (Subgroup.center G).subgroupOf H)]

/-- **An admissible representation that embeds into a compactly induced one is compact modulo the
centre.** Let `H` be a subgroup of `G`, compact modulo the centre of `G`, and `π` an admissible
representation of `G` with an injective intertwining map to `c-Ind_H^G σ`. Then the matrix
coefficients of `π` for smooth linear forms are supported in sets that are relatively compact modulo
the centre of `G`. The compact open subgroups of `G` of pro-order invertible in the coefficients are
assumed to form a neighbourhood basis of `1`. -/
theorem HasCompactMatrixCoefficientsModCenter.of_injective_compactInduction [IsAdmissible π]
    (hG : HasCofinalUnitProOrder A G) (j : IntertwiningMap π σ.compactInduction.toRepresentation)
    (hj : Injective j) : HasCompactMatrixCoefficientsModCenter π where
  isCompact_closure_image_support_matrixCoefficient {l} hl f := by
    have := hG.isTopologicalGroup
    have := hG.locallyCompactSpace
    -- `l` does not change when its argument is averaged over a suitable compact open subgroup `K`.
    obtain ⟨U₀, hU₀, hA, -⟩ := hG.exists_openSubgroup_subset Filter.univ_mem
    obtain ⟨K, _, hK, hKl⟩ := π.exists_openSubgroup_comp_smoothAverage_eq hU₀ hA hl
    have hKc : IsCompact (K : Set G) := isCompact_iff_compactSpace.2 ‹_›
    let πK := π.comp (K : Subgroup G).subtype
    have hl' (w : W) : l (smoothAverage πK hK w) = l w := LinearMap.congr_fun hKl w
    -- The functions in the image of the vectors fixed by `K` are supported in one compact set.
    obtain ⟨S, hS, hSK⟩ := exists_isCompact_le_compactInductionIn
      ((Module.Finite.iff_fg.1 (IsAdmissible.finite_invariants (ρ := π) K hKc)).map j.toLinearMap)
    have hC := Subgroup.isCompact_image_mk_preimage_mk (Subgroup.center G) hS
    have hD := Subgroup.isCompact_image_mk_preimage_mk (Subgroup.center G)
      (mem_compactInduction_iff.1 (j f).property).2
    refine (((hKc.image QuotientGroup.continuous_mk).mul hC).mul hD.inv).closure_of_subset ?_
    rintro _ ⟨x, hx, rfl⟩
    -- If the coefficient does not vanish at `x`, the average of `π(x) f` does not vanish at some
    -- `g`, and `j f` does not vanish at `g k x` for some `k` in `K`.
    have h0 : j (smoothAverage πK hK (π x f)) ≠ 0 := fun h0 ↦ hx <| by
      rw [matrixCoefficient_apply, ← hl', hj (h0.trans (map_zero j).symm), map_zero]
    obtain ⟨g, hg⟩ : ∃ g, (j (smoothAverage πK hK (π x f))).val.val g ≠ 0 := by
      by_contra! h
      exact h0 (Subtype.ext (Subtype.ext (funext h)))
    obtain ⟨k, hk⟩ : ∃ k : K, (j f).val.val (g * k * x) ≠ 0 := by
      by_contra! h
      let ev : W →ₗ[A] V :=
        LinearMap.proj g ∘ₗ Submodule.subtype _ ∘ₗ Submodule.subtype _ ∘ₗ j.toLinearMap
      have hev' (w : W) : ev w = (j w).val.val g := by simp [ev]
      have hev (k : K) : ev (πK k (π x f)) = 0 := by
        simpa [hev', πK, j.isIntertwining, compactInduction_apply_apply, mul_assoc] using h k
      have hev1 : ev (π x f) = 0 := by simpa using hev 1
      exact hg ((hev' _).symm.trans <| (map_smoothAverage_of_forall_apply_eq πK hK ev fun k ↦
        (hev k).trans hev1.symm).trans hev1)
    have h1 := Set.mem_image_of_mem (QuotientGroup.mk (s := Subgroup.center G))
      (K.inv_mem k.property)
    have h2 := Set.mem_image_of_mem (QuotientGroup.mk (s := Subgroup.center G))
      (Set.mem_preimage.2 (mem_compactInductionIn_iff_coindSupport_subset.1
        (hSK (Submodule.mem_map_of_mem (smoothAverage_apply_mem_invariants πK hK _)))
        (coindSupport_mk_inv_mem_iff.2 hg)))
    have h3 := Set.mem_image_of_mem (QuotientGroup.mk (s := Subgroup.center G))
      (Set.mem_preimage.2 (coindSupport_mk_inv_mem_iff.2 hk))
    convert Set.mul_mem_mul (Set.mul_mem_mul h1 h2) (Set.inv_mem_inv.2 h3) using 1
    rw [← QuotientGroup.mk_mul, ← QuotientGroup.mk_inv, ← QuotientGroup.mk_mul]
    congr 1
    group

/-- **An admissible compactly induced representation is compact modulo the centre.** Here `H` is
compact modulo the centre of `G`, and the compact open subgroups of `G` of pro-order invertible in
the coefficients form a neighbourhood basis of `1`. This is the case `π = c-Ind_H^G σ` of
`Representation.HasCompactMatrixCoefficientsModCenter.of_injective_compactInduction`. -/
theorem hasCompactMatrixCoefficientsModCenter_compactInduction
    [IsAdmissible (V := σ.compactInduction.toSubmodule) σ.compactInduction.toRepresentation]
    (hG : HasCofinalUnitProOrder A G) :
    HasCompactMatrixCoefficientsModCenter (V := σ.compactInduction.toSubmodule)
      σ.compactInduction.toRepresentation :=
  .of_injective_compactInduction (W := σ.compactInduction.toSubmodule) hG
    (IntertwiningMap.id _) injective_id

end Representation
