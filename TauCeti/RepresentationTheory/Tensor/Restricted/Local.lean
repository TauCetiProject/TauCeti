/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RepresentationTheory.Smooth.Admissible
public import TauCeti.RepresentationTheory.Tensor.Restricted.Factor
import TauCeti.Topology.Algebra.RestrictedProduct.TopologicalSpace

/-!
# The local factors of an admissible restricted tensor product

A factor embeds in the restriction to the corresponding group when the tensor
product is nonzero and the factor modules are projective over a domain. For
admissibility, hold the other entries of a pure tensor fixed, and vary one entry
in a space of level vectors. A single compact open subgroup of the adelic group
then fixes all the resulting tensors.

The group acting on the product can be given by a topological isomorphism
with a restricted product. We only need every open subgroup to contain
a compact open subgroup, as holds in the locally compact nonarchimedean case.

## References

* D. Flath, *Decomposition of representations into tensor products* (1979),
  §2, for restricted tensor products of representations.
-/

public section

noncomputable section

open Filter TauCeti TauCeti.RestrictedTensor
open scoped RestrictedProduct

namespace Representation

variable {ι : Type*} [DecidableEq ι]
  {G : ι → Type*} [∀ i, Group (G i)] {K : ∀ i, Subgroup (G i)}
  [∀ i, TopologicalSpace (G i)]
  {D : Type*} [Group D] [TopologicalSpace D] {p : D ≃ₜ* Πʳ i, [G i, K i]}

section Smooth

variable {R : Type*} [CommSemiring R]
  {W : ι → Type*} [∀ i, AddCommMonoid (W i)] [∀ i, Module R (W i)]
  {ρ : ∀ i, Representation R (G i) (W i)} {w : ∀ i, W i}
  {hw : ∀ᶠ i in cofinite, ∀ g ∈ K i, ρ i g (w i) = w i}

/-- Each factor of a nonzero restricted tensor product is smooth if the action is smooth
through a topological group isomorphism with the restricted product. -/
theorem IsSmooth.of_restrictedTensor_comp [IsCancelMulZero R] [∀ i, Module.Projective R (W i)]
    [Nontrivial (RestrictedTensor R W w)]
    [IsSmooth ((restrictedTensor ρ w hw).comp p.toMonoidHom)] (j : ι) : IsSmooth (ρ j) := by
  have h := IsSmooth.comp (ρ := (restrictedTensor ρ w hw).comp p.toMonoidHom)
    (φ := p.symm.toMonoidHom) p.symm.continuous
  have he : ((restrictedTensor ρ w hw).comp p.toMonoidHom).comp p.symm.toMonoidHom =
      restrictedTensor ρ w hw := MonoidHom.ext fun x ↦ by simp
  rw [he] at h
  exact IsSmooth.of_restrictedTensor (hw := hw) j

include hw in
private theorem isOpen_level (f : ∀ i, W i) (hf : {i | f i ≠ w i}.Finite)
    [∀ i, IsSmooth (ρ i)] (j : ι) (J : OpenSubgroup (G j)) :
    IsOpen (integralSubgroupOf K (Function.update (fun i ↦ (ρ i).stabilizer (f i)) j
      J.toSubgroup) : Set (Πʳ i, [G i, K i])) := by
  apply isOpen_integralSubgroupOf_of_eventually_le
  · intro i
    by_cases e : i = j
    · subst i
      rw [Function.update_self]
      exact J.isOpen
    · rw [Function.update_of_ne e]
      exact IsSmooth.isOpen_stabilizer _
  · filter_upwards [hw, hf.compl_mem_cofinite, (Set.finite_singleton j).compl_mem_cofinite]
      with i hi hi' hij g hg
    have hne : i ≠ j := hij
    rw [Function.update_of_ne hne, show f i = w i from not_not.mp hi']
    exact mem_stabilizer.mpr (hi g hg)

end Smooth

variable {R : Type*} [CommRing R]
  {W : ι → Type*} [∀ i, AddCommGroup (W i)] [∀ i, Module R (W i)]
  {ρ : ∀ i, Representation R (G i) (W i)} {w : ∀ i, W i}
  {hw : ∀ᶠ i in cofinite, ∀ g ∈ K i, ρ i g (w i) = w i}

variable [IsCancelMulZero R] [IsNoetherianRing R] [∀ i, Module.Projective R (W i)]
  [Nontrivial (RestrictedTensor R W w)]

/-- Each factor has finitely generated invariants under any open subgroup.
The subgroup of the factor need not be compact. -/
theorem IsAdmissible.finite_invariants_restrictedTensor_comp
    [IsAdmissible ((restrictedTensor ρ w hw).comp p.toMonoidHom)]
    (hD : IsCoinitial {B : OpenSubgroup D | IsCompact (B : Set D)})
    (j : ι) (J : OpenSubgroup (G j)) :
    Module.Finite R (invariants ((ρ j).comp J.toSubgroup.subtype)) := by
  have hs : ∀ i, IsSmooth (ρ i) := IsSmooth.of_restrictedTensor_comp (hw := hw) (p := p)
  obtain ⟨f, hf, hn⟩ := exists_forall_ne_zero R (w := w)
  let L := Function.update (fun i ↦ (ρ i).stabilizer (f i)) j J.toSubgroup
  let U := (integralSubgroupOf K L).comap p.toMonoidHom
  have ho : IsOpen (U : Set D) := (isOpen_level (hw := hw) f hf j J).preimage p.continuous
  obtain ⟨B, hB, hBU⟩ := hD ⟨U, ho⟩
  change IsCompact (B : Set D) at hB
  change B.toSubgroup ≤ U at hBU
  let σ := (restrictedTensor ρ w hw).comp p.toMonoidHom
  have := IsAdmissible.finite_invariants (ρ := σ) B hB
  let P := invariants ((ρ j).comp J.toSubgroup.subtype)
  let Q := invariants (σ.comp B.toSubgroup.subtype)
  have hm (x : W j) (hx : x ∈ P) : tprodUpdate R f hf j x ∈ Q := by
    intro g
    have hg : p g.val ∈ integralSubgroupOf K L := hBU g.property
    rw [mem_integralSubgroupOf] at hg
    rw [tprodUpdate_apply]
    apply restrictedTensor_tprod_eq_self
    intro i
    have hi : p g.val i ∈ L i := hg i
    dsimp only [L] at hi
    by_cases e : i = j
    · subst i
      rw [Function.update_self] at hi ⊢
      exact hx ⟨_, hi⟩
    · rw [Function.update_of_ne e] at hi ⊢
      exact mem_stabilizer.mp hi
  let q := (tprodUpdate R f hf j).restrict hm
  exact Module.Finite.of_injective q fun _ _ e ↦ Subtype.ext
    (tprodUpdate_injective f hf j (fun i _ ↦ hn i) (congrArg Subtype.val e))

/-- Admissibility of a nonzero restricted tensor product descends to each local factor
when the compact open subgroups of the acting group are coinitial. -/
theorem IsAdmissible.of_restrictedTensor_comp
    [IsAdmissible ((restrictedTensor ρ w hw).comp p.toMonoidHom)]
    (hD : IsCoinitial {B : OpenSubgroup D | IsCompact (B : Set D)})
    (j : ι) : IsAdmissible (ρ j) :=
  isAdmissible_iff.mpr ⟨IsSmooth.of_restrictedTensor_comp (hw := hw) (p := p) j,
    fun J _ ↦ finite_invariants_restrictedTensor_comp (hw := hw) (p := p) hD j J⟩

end Representation
