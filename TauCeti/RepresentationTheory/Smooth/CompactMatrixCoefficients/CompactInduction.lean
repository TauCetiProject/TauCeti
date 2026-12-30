/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RepresentationTheory.Smooth.CompactInduction
public import TauCeti.RepresentationTheory.Smooth.CompactMatrixCoefficients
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

omit [CompactSpace (H ⧸ (Subgroup.center G).subgroupOf H)] in
/-- The images in `c-Ind_H^G σ` of the vectors of an admissible representation fixed by a compact
open subgroup are supported in one compact set of cosets. -/
private theorem exists_isCompact_forall_mem_invariants [IsAdmissible π]
    (j : IntertwiningMap π σ.compactInduction.toRepresentation) (K : OpenSubgroup G)
    (hK : IsCompact (K : Set G)) :
    ∃ S : Set (G ⧸ H), IsCompact S ∧ ∀ w ∈ invariants (π.comp (K : Subgroup G).subtype), ∀ g : G,
      (j w).val.val g ≠ 0 → ((g⁻¹ : G) : G ⧸ H) ∈ S := by
  obtain ⟨s, hs⟩ := Module.Finite.iff_fg.1 (IsAdmissible.finite_invariants (ρ := π) K hK)
  refine ⟨⋃ w ∈ s, coindSupport (j w).val,
    s.isCompact_biUnion fun w _ ↦ (mem_compactInduction_iff.1 (j w).property).2,
    fun w hw g ↦ not_imp_comm.1 fun hg ↦ ?_⟩
  refine LinearMap.eqOn_span (f := LinearMap.proj g ∘ₗ Submodule.subtype _ ∘ₗ
    Submodule.subtype _ ∘ₗ j.toLinearMap) (g := 0) (fun w hw ↦ ?_) (hs.symm ▸ hw)
  by_contra h
  exact hg (Set.mem_biUnion hw (coindSupport_mk_inv_mem_iff.2 h))

/-- **An admissible representation that embeds into a compactly induced one is compact modulo the
centre.** Let `H` be a subgroup of `G`, compact modulo the centre of `G`, and `π` an admissible
representation of `G` with an injective intertwining map to `c-Ind_H^G σ`. Then the matrix
coefficients of `π` are supported in sets that are relatively compact modulo the centre of `G`. The
compact open subgroups of `G` of pro-order invertible in the coefficients are assumed to form a
neighbourhood basis of `1`. -/
theorem HasCompactMatrixCoefficientsModCenter.of_injective_compactInduction [IsAdmissible π]
    (hG : HasCofinalUnitProOrder A G) (j : IntertwiningMap π σ.compactInduction.toRepresentation)
    (hj : Injective j) : HasCompactMatrixCoefficientsModCenter π where
  isCompact_closure_image_support_matrixCoefficient {l} hl f := by
    have := hG.isTopologicalGroup
    have := hG.locallyCompactSpace
    -- Let `K` be a compact open subgroup that fixes `l`. Then `l` does not see averages over `K`.
    obtain ⟨K, hKc, hK, hKl⟩ := hG.exists_openSubgroup_subset
      ((mem_smoothVectors_iff.1 hl).mem_nhds (Subgroup.one_mem _))
    have : CompactSpace K := isCompact_iff_compactSpace.1 hKc
    let πK := π.comp (K : Subgroup G).subtype
    have hl' (w : W) : l (smoothAverage πK hK w) = l w :=
      map_smoothAverage_of_forall_apply_eq πK hK l fun k ↦
        mem_stabilizer_dual_iff.1 (hKl k.property) w
    obtain ⟨S, hS, hSK⟩ := exists_isCompact_forall_mem_invariants j K hKc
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
      have hev (k : K) : ev (πK k (π x f)) = 0 := by
        simpa [ev, πK, j.isIntertwining, compactInduction_apply_apply, mul_assoc] using h k
      have hev1 : ev (π x f) = 0 := by simpa using hev 1
      exact hg ((map_smoothAverage_of_forall_apply_eq πK hK ev fun k ↦
        (hev k).trans hev1.symm).trans hev1)
    refine ⟨_, ⟨_, ⟨_, K.inv_mem k.property, rfl⟩, _,
      ⟨_, hSK _ (smoothAverage_apply_mem_invariants πK hK _) g hg, rfl⟩, rfl⟩, _,
      Set.inv_mem_inv.2 ⟨_, coindSupport_mk_inv_mem_iff.2 hk, rfl⟩, ?_⟩
    simp only [← QuotientGroup.mk_mul, ← QuotientGroup.mk_inv]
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
