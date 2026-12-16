/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RepresentationTheory.StratifiedAlgebras.AdaptedOrder.CommonFactor
public import TauCeti.RepresentationTheory.StratifiedAlgebras.AdaptedOrder.Pseudostandard

/-!
# Projective criteria for adaptedness

Comparing the support of each pseudostandard with the lower set of its label gives an
adaptedness test over any ring with labelled covers. When each standard kernel has a
coatomic submodule lattice, it suffices to check its simple quotients. Both tests apply
to Artin algebras without any splitting assumption.

## References

* T. Conde,
  [On certain strongly quasihereditary algebras](https://teresaconde.xyz/files/thesis.pdf),
  Lemma 1.4.4, for refinement.
* A. Rodriguez Rasmussen, [Quasi-hereditary skew group algebras](https://arxiv.org/abs/2305.06825),
  Lemma 2.10. The proof here uses the maximal labels in the image of a covering projective.
-/

public section

open CategoryTheory

namespace TauCeti.StratifiedAlgebras

universe u v w

variable {R : Type u} [Ring R] {I : Type w} [r : Preorder I] {D : LabelledCovers.{u, v} R I}

/-- Under an adapted order, excluding only strictly higher labels already gives
the standard quotient. -/
theorem IsAdapted.isIso_pseudostandardComparison (h : IsAdapted D) (i : I) :
    IsIso (pseudostandardComparison D.P i) := by
  refine (isIso_pseudostandardComparison_iff D.P i).mpr
    (le_antisymm (pseudostandardKernel_le_standardKernel D.P i) ?_)
  have hmax (k : I) (hk : ∃ g : D.P k ⟶ pseudostandardQuotient D.P i, g ≠ 0) : ¬ i < k := by
    obtain ⟨g, hg⟩ := hk
    intro hik
    exact hg (hom_pseudostandardQuotient_eq_zero D.P i k hik g)
  have hk := (standardKernel_le_ker_iff_supportedOn_range D i _).mpr
    (h.supportedOn_of_maximal (pseudostandardQuotientπ D.P i) hmax)
  rwa [ker_pseudostandardQuotientπ] at hk

/-- **Pseudostandard criterion for adaptedness.** The canonical comparisons are all
isomorphisms exactly for adapted orders. -/
theorem isAdapted_iff_isIso_pseudostandardComparison :
    IsAdapted D ↔ ∀ i, IsIso (pseudostandardComparison D.P i) := by
  refine ⟨IsAdapted.isIso_pseudostandardComparison, fun h ↦
    isAdapted_iff_supportedOn_of_maximal.mpr ?_⟩
  intro i M f hmax
  rw [← standardKernel_le_ker_iff_supportedOn_range,
    ← (isIso_pseudostandardComparison_iff D.P i).mp (h i)]
  obtain ⟨g, rfl, -⟩ := existsUnique_pseudostandardQuotientπ_comp_eq D.P i M
    (fun k hik u ↦ Classical.byContradiction fun hu ↦ hmax k ⟨u, hu⟩ hik) f
  rw [← ker_pseudostandardQuotientπ, ModuleCat.hom_comp]
  exact LinearMap.ker_le_ker_comp _ _

/-- Under an adapted order all simple quotients of the standard kernels have
strictly higher labels. -/
theorem IsAdapted.higherKernelHeads (h : IsAdapted D) : HigherKernelHeads D :=
  (higherKernelHeads_def D).mpr fun i ↦
    forall_lt_of_isIso_pseudostandardComparison (D := D) i (h.isIso_pseudostandardComparison i)

/-- **Simple quotient criterion for adaptedness.** The coatomicity hypothesis holds,
in particular, for finitely generated kernels and hence for all Artin algebras. -/
theorem isAdapted_iff_higherKernelHeads
    [∀ i, IsCoatomic (Submodule R (standardKernel D.P i))] :
    IsAdapted D ↔ HigherKernelHeads D :=
  isAdapted_iff_isIso_pseudostandardComparison.trans
    (higherKernelHeads_iff_isIso_pseudostandardComparison D).symm

namespace IsAdapted

/-- Every refining preorder remains adapted, even if it identifies labels. -/
theorem mono (h : IsAdapted D) (s : Preorder I) (hrs : r.le ≤ s.le) :
    @IsAdapted R _ I D s := by
  apply (@isAdapted_def R _ I D s).mpr
  intro i j hij hji M p t hp ht
  obtain ⟨k, hk, hik, hjk⟩ := (@isAdapted_iff_exists_common_factor R _ I D r).mp h i j
    (fun e ↦ hij (hrs i j e)) (fun e ↦ hji (hrs j i e)) M p t hp ht
  have hik' := (r.lt_iff_le_not_ge i k).mp hik
  have hjk' := (r.lt_iff_le_not_ge j k).mp hjk
  exact ⟨k, hk, .inl ((s.lt_iff_le_not_ge i k).mpr
    ⟨hrs _ _ hik'.1, fun hki ↦ hji (s.le_trans _ _ _ (hrs _ _ hjk'.1) hki)⟩)⟩

variable (h : IsAdapted D)

section Preorder

variable (s : Preorder I) (hle : r.le ≤ s.le) (hlt : r.lt ≤ s.lt)

include h hle hlt in
/-- Refinement preserves standard kernels if strict comparisons remain strict. Each new
kernel lies between the old pseudostandard kernel and the old standard kernel. -/
theorem standardKernel_eq_of_le_of_lt_le (i : I) :
    @standardKernel R _ I s.toLE D.P i = @standardKernel R _ I r.toLE D.P i := by
  refine le_antisymm (@standardKernel_le_of_le R _ I r.toLE D.P s.le i fun j ↦ hle j i) ?_
  rw [← (@isIso_pseudostandardComparison_iff R _ I r D.P i).mp
    (@isIso_pseudostandardComparison R _ I r D h i)]
  exact @standardKernel_le_of_le R _ I s.toLE D.P (@LE.ofLT I r.toLT).le i
    fun j hji hij ↦ ((s.lt_iff_le_not_ge i j).mp (hlt i j hij)).2 hji

/-- The canonical isomorphism from the standard for a refining preorder that preserves
strict comparisons to the original standard. -/
noncomputable def standardQuotientPreorderRefinementIso (i : I) :
    @standardQuotient R _ I s.toLE D.P i ≅ @standardQuotient R _ I r.toLE D.P i :=
  @standardQuotientIsoOfKerEq R _ I s.toLE D.P i _ (@standardQuotientπ R _ I r.toLE D.P i) _
    ((@ker_standardQuotientπ R _ I r.toLE D.P i).trans
      (@standardKernel_eq_of_le_of_lt_le R _ I r D h s hle hlt i).symm)

/-- The preorder refinement isomorphism identifies the standard projections. -/
@[reassoc (attr := simp)]
theorem standardQuotientπ_standardQuotientPreorderRefinementIso_hom (i : I) :
    @standardQuotientπ R _ I s.toLE D.P i ≫
      (@standardQuotientPreorderRefinementIso R _ I r D h s hle hlt i).hom =
      @standardQuotientπ R _ I r.toLE D.P i := by
  unfold standardQuotientPreorderRefinementIso
  rw [@standardQuotientπ_standardQuotientIsoOfKerEq_hom R _ I s.toLE]

end Preorder

variable (s : PartialOrder I) (hrs : r.le ≤ s.le)

/-- The canonical isomorphism from the standard for a refining partial order to the original one. -/
noncomputable def standardQuotientRefinementIso (i : I) :
    @standardQuotient R _ I s.toPreorder.toLE D.P i ≅ standardQuotient D.P i :=
  h.standardQuotientPreorderRefinementIso s.toPreorder hrs
    (fun _ _ ↦ @Monotone.strictMono_of_injective I I r s id (fun {_ _} ↦ hrs _ _)
      Function.injective_id _ _) i

/-- The refinement isomorphism commutes with the projections of the covering projective. -/
@[reassoc (attr := simp)]
theorem standardQuotientπ_standardQuotientRefinementIso_hom (i : I) :
    @standardQuotientπ R _ I s.toPreorder.toLE D.P i ≫
      (h.standardQuotientRefinementIso s hrs i).hom = standardQuotientπ D.P i := by
  unfold standardQuotientRefinementIso
  apply h.standardQuotientπ_standardQuotientPreorderRefinementIso_hom s.toPreorder hrs

include h hrs in
/-- Refinement to a partial order automatically preserves strict comparisons and hence
standard kernels. -/
theorem standardKernel_eq_of_le (i : I) :
    @standardKernel R _ I s.toPreorder.toLE D.P i = standardKernel D.P i :=
  ((nonempty_iso_standardQuotient_iff_standardKernel_eq D.P s.le i).mp
    ⟨(h.standardQuotientRefinementIso s hrs i).symm⟩).symm

end IsAdapted

end TauCeti.StratifiedAlgebras
