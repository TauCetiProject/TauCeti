/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RepresentationTheory.Smooth.Admissible
public import TauCeti.RepresentationTheory.Tensor.Restricted.Factor

/-!
# The local factors of an admissible restricted tensor product

Consider a nonzero restricted tensor product of projective modules over a commutative
semiring with cancellation away from zero. Smoothness of the product implies smoothness of
each factor. Over a noetherian ring with the same cancellation property, admissibility descends
as well if the compact open subgroups of the acting group are coinitial among open subgroups.

The acting group can be the restricted product itself, or a group mapping to it by a
homomorphism that induces the coinduced topology on the target, for example a quotient map.
In the latter case `Representation.IsSmooth.of_restrictedTensor_comp` and
`Representation.IsAdmissible.of_restrictedTensor_comp` assume smoothness and admissibility
respectively for the pulled-back action.

For an open subgroup of one factor, vary a single entry of a pure tensor through the
invariant vectors. One compact open subgroup of the acting group fixes all these tensors.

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
  {D : Type*} [Group D] [TopologicalSpace D] {p : D →* Πʳ i, [G i, K i]}

section Smooth

variable {R : Type*} [CommSemiring R]
  {W : ι → Type*} [∀ i, AddCommMonoid (W i)] [∀ i, Module R (W i)]
  {ρ : ∀ i, Representation R (G i) (W i)} {w : ∀ i, W i}
  {hw : ∀ᶠ i in cofinite, ∀ g ∈ K i, ρ i g (w i) = w i}

/-- For projective modules over a commutative semiring with cancellation away from zero,
smoothness of a nonzero restricted tensor product pulled back along a homomorphism giving
the target its coinduced topology implies smoothness of every factor. -/
theorem IsSmooth.of_restrictedTensor_comp [IsCancelMulZero R] [∀ i, Module.Projective R (W i)]
    [Nontrivial (RestrictedTensor R W w)] [IsSmooth ((restrictedTensor ρ w hw).comp p)]
    (hp : Topology.IsCoinducing p) (j : ι) : IsSmooth (ρ j) := by
  have := IsSmooth.of_comp_isCoinducing (ρ := restrictedTensor ρ w hw) hp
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
    have hne : i ≠ j := Set.mem_compl_singleton_iff.mp hij
    simp only [Set.mem_compl_iff, Set.mem_ofPred_eq, not_not] at hi'
    rw [Function.update_of_ne hne, hi']
    exact mem_stabilizer.mpr (hi g hg)

end Smooth

variable {R : Type*} [CommRing R]
  {W : ι → Type*} [∀ i, AddCommGroup (W i)] [∀ i, Module R (W i)]
  {ρ : ∀ i, Representation R (G i) (W i)} {w : ∀ i, W i}
  {hw : ∀ᶠ i in cofinite, ∀ g ∈ K i, ρ i g (w i) = w i}

variable [IsCancelMulZero R] [IsNoetherianRing R] [∀ i, Module.Projective R (W i)]
  [Nontrivial (RestrictedTensor R W w)]

/-- For projective modules over a noetherian ring with cancellation away from zero, assume
the pullback of their nonzero restricted tensor product along `p` is admissible. If `p` gives the
target its coinduced topology and every open subgroup of the source contains a compact open
one, the invariants of any factor under any open subgroup are finitely generated. -/
theorem IsAdmissible.finite_invariants_of_restrictedTensor_comp
    [IsAdmissible ((restrictedTensor ρ w hw).comp p)] (hp : Topology.IsCoinducing p)
    (hD : IsCoinitial {B : OpenSubgroup D | IsCompact (B : Set D)})
    (j : ι) (J : OpenSubgroup (G j)) :
    Module.Finite R (invariants ((ρ j).comp J.toSubgroup.subtype)) := by
  have hs : ∀ i, IsSmooth (ρ i) := IsSmooth.of_restrictedTensor_comp (hw := hw) hp
  obtain ⟨f, hf, hn⟩ := exists_forall_ne_zero R (w := w)
  let L := Function.update (fun i ↦ (ρ i).stabilizer (f i)) j J.toSubgroup
  let U := (integralSubgroupOf K L).comap p
  have ho : IsOpen (U : Set D) := (isOpen_level (hw := hw) f hf j J).preimage hp.continuous
  obtain ⟨B, hB, hBU⟩ := hD ⟨U, ho⟩
  rw [Set.mem_ofPred_eq] at hB
  have hBU' : B.toSubgroup ≤ U := OpenSubgroup.toSubgroup_le.mpr hBU
  let σ := (restrictedTensor ρ w hw).comp p
  have := IsAdmissible.finite_invariants (ρ := σ) B hB
  let P := invariants ((ρ j).comp J.toSubgroup.subtype)
  let Q := invariants (σ.comp B.toSubgroup.subtype)
  have hm (x : W j) (hx : x ∈ P) : tprodUpdate R f hf j x ∈ Q := by
    refine (mem_invariants _ _).mpr fun g ↦ ?_
    have hg : p g.val ∈ integralSubgroupOf K L := Subgroup.mem_comap.mp (hBU' g.property)
    rw [mem_integralSubgroupOf] at hg
    rw [tprodUpdate_apply]
    apply restrictedTensor_tprod_eq_self
    intro i
    have hi : p g.val i ∈ L i := hg i
    dsimp only [L] at hi
    by_cases e : i = j
    · subst i
      rw [Function.update_self] at hi ⊢
      exact (mem_invariants _ _).mp hx ⟨_, hi⟩
    · rw [Function.update_of_ne e] at hi ⊢
      exact mem_stabilizer.mp hi
  let q := (tprodUpdate R f hf j).restrict hm
  exact Module.Finite.of_injective q fun _ _ e ↦ Subtype.ext
    (tprodUpdate_injective f hf j (fun i _ ↦ hn i) (congrArg Subtype.val e))

/-- For projective modules over a noetherian ring with cancellation away from zero,
assume the action on the nonzero restricted tensor product pulled back along `p` is admissible.
If `p` gives the target its coinduced topology and each open subgroup of the source contains
a compact open one, every factor is admissible. -/
theorem IsAdmissible.of_restrictedTensor_comp
    [IsAdmissible ((restrictedTensor ρ w hw).comp p)] (hp : Topology.IsCoinducing p)
    (hD : IsCoinitial {B : OpenSubgroup D | IsCompact (B : Set D)})
    (j : ι) : IsAdmissible (ρ j) :=
  isAdmissible_iff.mpr ⟨IsSmooth.of_restrictedTensor_comp (hw := hw) hp j,
    fun J _ ↦ finite_invariants_of_restrictedTensor_comp (hw := hw) hp hD j J⟩

/-- For projective modules over a noetherian ring with cancellation away from zero,
if the nonzero restricted tensor product is admissible and compact open subgroups of the
restricted product are coinitial, every open subgroup of any factor has finitely generated
invariants. The open subgroup need not be compact. -/
theorem IsAdmissible.finite_invariants_of_restrictedTensor
    [IsAdmissible (restrictedTensor ρ w hw)]
    (hG : IsCoinitial {B : OpenSubgroup (Πʳ i, [G i, K i]) |
      IsCompact (B : Set (Πʳ i, [G i, K i]))})
    (j : ι) (J : OpenSubgroup (G j)) :
    Module.Finite R (invariants ((ρ j).comp J.toSubgroup.subtype)) := by
  have : IsAdmissible ((restrictedTensor ρ w hw).comp (MonoidHom.id _)) := by
    rw [MonoidHom.comp_id]
    infer_instance
  exact finite_invariants_of_restrictedTensor_comp (hw := hw) (p := MonoidHom.id _)
    (Topology.IsCoinducing.id _) hG j J

/-- For projective modules over a noetherian ring with cancellation away from zero,
admissibility of a nonzero restricted tensor product descends to every factor if each open
subgroup of the restricted product contains a compact open one. -/
theorem IsAdmissible.of_restrictedTensor
    [IsAdmissible (restrictedTensor ρ w hw)]
    (hG : IsCoinitial {B : OpenSubgroup (Πʳ i, [G i, K i]) |
      IsCompact (B : Set (Πʳ i, [G i, K i]))})
    (j : ι) : IsAdmissible (ρ j) :=
  isAdmissible_iff.mpr ⟨IsSmooth.of_restrictedTensor (hw := hw) j,
    fun J _ ↦ finite_invariants_of_restrictedTensor (hw := hw) hG j J⟩

end Representation
