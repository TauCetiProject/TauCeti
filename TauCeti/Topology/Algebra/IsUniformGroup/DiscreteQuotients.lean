/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Topology.Algebra.IsUniformGroup.Defs
public import Mathlib.Topology.UniformSpace.Cauchy

/-!
# Compatible families in the discrete quotients of a complete group

Let `G` be a complete group with surjections `g i : G → Q i` whose kernels form a basis of
neighbourhoods of the identity. Then every family `y i ∈ Q i` compatible along the inclusions
between these kernels is the family of images of an element of `G`
(`TauCeti.exists_forall_monoidHom_eq_of_hasBasis_ker`, additively
`TauCeti.exists_forall_addMonoidHom_eq_of_hasBasis_ker`). This is the surjectivity of the map from
`G` to the inverse limit of the groups `Q i`. No commutativity is needed.
-/

public section

open Filter Topology

namespace TauCeti

/-- **Compatible families in the discrete quotients of a complete group are realized by an
element.** Let `g i : G → Q i` be surjections from a complete group whose kernels form a basis of
neighbourhoods of the identity. A family `y i ∈ Q i` that is compatible, in the sense that
`g i x = y i` implies `g j x = y j` whenever `ker (g i) ≤ ker (g j)`, comes from an element of
`G`. -/
@[to_additive /-- **Compatible families in the discrete quotients of a complete additive group are
realized by an element.** Let `g i : G → Q i` be surjections from a complete additive group whose
kernels form a basis of neighbourhoods of zero. A family `y i ∈ Q i` that is compatible, in the
sense that `g i x = y i` implies `g j x = y j` whenever `ker (g i) ≤ ker (g j)`, comes from an
element of `G`. -/]
theorem exists_forall_monoidHom_eq_of_hasBasis_ker {ι G : Type*} {Q : ι → Type*} [Group G]
    [UniformSpace G] [IsRightUniformGroup G] [CompleteSpace G] [∀ i, Group (Q i)]
    (g : ∀ i, G →* Q i) (hg : ∀ i, Function.Surjective (g i))
    (hb : (𝓝 (1 : G)).HasBasis (fun _ ↦ True) fun i ↦ ((g i).ker : Set G)) (y : ∀ i, Q i)
    (hy : ∀ i j, (g i).ker ≤ (g j).ker → ∀ x, g i x = y i → g j x = y j) :
    ∃ x, ∀ i, g i x = y i := by
  have hd : Directed (· ≥ ·) fun i ↦ {x | g i x = y i} := fun i j ↦ by
    obtain ⟨k, -, hk⟩ := hb.mem_iff.1
      (inter_mem (hb.mem_of_mem (i := i) trivial) (hb.mem_of_mem (i := j) trivial))
    exact ⟨k, hy k i fun x hx ↦ (hk hx).1, hy k j fun x hx ↦ (hk hx).2⟩
  have : Nonempty ι := hb.nonempty
  have hF : (⨅ i, 𝓟 {x | g i x = y i}).HasBasis (fun _ ↦ True) fun i ↦ {x | g i x = y i} :=
    hasBasis_iInf_principal hd
  have hne : (⨅ i, 𝓟 {x | g i x = y i}).NeBot := hF.neBot_iff.2 fun {i} _ ↦ hg i (y i)
  have hc : Cauchy (⨅ i, 𝓟 {x | g i x = y i}) := by
    refine ⟨hne, ?_⟩
    rw [uniformity_eq_comap_nhds_one, ← tendsto_iff_comap, hb.tendsto_right_iff]
    intro i _
    have hi := hF.mem_of_mem (i := i) trivial
    filter_upwards [prod_mem_prod hi hi] with p hp
    rw [SetLike.mem_coe, MonoidHom.mem_ker, map_div, hp.1, hp.2, div_self']
  obtain ⟨x, hx⟩ := CompleteSpace.complete hc
  refine ⟨x, fun i ↦ ?_⟩
  have hx' : {z | g i z = g i x} ∈ 𝓝 x := by
    rw [← map_mul_left_nhds_one x, mem_map]
    filter_upwards [hb.mem_of_mem (i := i) trivial] with z hz
    simpa using hz
  obtain ⟨z, hz, hz'⟩ := hne.nonempty_of_mem (inter_mem (hx hx') (hF.mem_of_mem (i := i) trivial))
  exact hz.symm.trans hz'

end TauCeti
