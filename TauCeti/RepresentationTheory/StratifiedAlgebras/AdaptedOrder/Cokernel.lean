/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RepresentationTheory.StratifiedAlgebras.AdaptedOrder.Pseudocostandard
import TauCeti.CategoryTheory.Abelian.Injective.SimpleSocle

/-!
# Simple submodules of costandard cokernels

The socle of the quotient of each envelope by its costandard detects adaptedness
when the quotient has an atomic submodule lattice. This holds in particular for
Artinian envelopes. The forward implication requires no atomicity. This is the
injective counterpart of `TauCeti.StratifiedAlgebras.isAdapted_iff_higherKernelHeads`
in `AdaptedOrder.Criterion`.
-/

public section

open CategoryTheory CategoryTheory.Limits

namespace TauCeti.StratifiedAlgebras

universe u v w

variable {R : Type u} [Ring R] {I : Type w} [Preorder I]
  {D : LabelledCovers.{u, v} R I} {E : I → ModuleCat.{v} R}
  {ι : ∀ i, D.L i ⟶ E i} (hι : ∀ i, IsEssentialMono (ι i))

/-- The simple submodules of the costandard cokernel at each label lie strictly above it. -/
def HigherCokernelSocles (D : LabelledCovers.{u, v} R I) (E : I → ModuleCat.{v} R) : Prop :=
  ∀ i j, ∀ f : D.L j ⟶ cokernel (costandardι E i), f ≠ 0 → i < j

/-- The socle test expressed by maps from labelled simples. -/
theorem higherCokernelSocles_def :
    HigherCokernelSocles D E ↔
      ∀ i j, ∀ f : D.L j ⟶ cokernel (costandardι E i), f ≠ 0 → i < j := Iff.rfl

/-- Suppose each strictly higher ambient module is an essential extension of its labelled
simple. If the comparison is invertible, every simple submodule of the costandard
cokernel has a strictly higher label. -/
theorem forall_lt_of_isIso_pseudocostandardComparison (i : I)
    (hu : ∀ k, i < k → ∃ u : D.L k ⟶ E k, IsEssentialMono u)
    (h : IsIso (pseudocostandardComparison E i)) (j : I)
    (f : D.L j ⟶ cokernel (costandardι E i)) (hf : f ≠ 0) : i < j := by
  by_contra hij
  let q := cokernel.π (costandardι E i)
  obtain ⟨g, hg⟩ := Projective.factors (D.projection j ≫ f) q
  obtain ⟨a, ha, -⟩ := (existsUnique_comp_pseudocostandardι_iff E i g).mpr (by
    intro k hki u
    let v := cokernel.desc (costandardι E i) u (costandardι_comp_eq_zero E i hki.not_ge u)
    have hv : q ≫ v = u := cokernel.π_desc _ _ _
    obtain ⟨_, hm⟩ := hu k hki
    have hz : f ≫ v = 0 := hm.hom_eq_zero_of_not_iso
      (fun e ↦ hij (by rwa [D.distinct j k e])) _
    rw [← hv, ← Category.assoc, hg, Category.assoc, hz, comp_zero])
  obtain ⟨b, hb⟩ := (isIso_pseudocostandardComparison_iff E i).mp h
  have ha' : a ≫ pseudocostandardι E i = g := ha
  have hq : costandardι E i ≫ q = 0 := cokernel.condition _
  apply hf
  apply zero_of_epi_comp (D.projection j)
  rw [← hg, ← ha', ← hb, Category.assoc, Category.assoc, hq, comp_zero, comp_zero]

/-- The comparison at i is invertible if the cokernel has an atomic submodule lattice
and its simple submodules have strictly higher labels, provided the ambient modules
at strictly higher labels are injective and contain their labelled simples. -/
theorem isIso_pseudocostandardComparison_of_forall_lt (i : I)
    (hu : ∀ j, i < j → ∃ u : D.L j ⟶ E j, Mono u)
    (hE : ∀ j, i < j → Injective (E j))
    [IsAtomic (Submodule R (cokernel (costandardι E i) : ModuleCat R))]
    (h : ∀ j, ∀ f : D.L j ⟶ cokernel (costandardι E i), f ≠ 0 → i < j) :
    IsIso (pseudocostandardComparison E i) := by
  have hz : pseudocostandardι E i ≫ cokernel.π (costandardι E i) = 0 := by
    by_contra hn
    obtain ⟨j, hj, g, hg⟩ :=
      D.exists_hom_ne_zero_of_supportedOn_of_ne_zero
        (supportedOn_pseudocostandard i hu hE) hn
    exact hj (h j g hg)
  exact (isIso_pseudocostandardComparison_iff E i).mpr
    ⟨Abelian.monoLift _ _ hz, Abelian.monoLift_comp _ _ hz⟩

include hι in
/-- For an adapted preorder, each simple in the socle of a costandard cokernel
has a strictly higher label. -/
theorem IsAdapted.higherCokernelSocles [∀ i, Injective (E i)] (h : IsAdapted D) :
    HigherCokernelSocles D E :=
  fun i ↦ forall_lt_of_isIso_pseudocostandardComparison i (fun k _ ↦ ⟨ι k, hι k⟩)
    (h.isIso_pseudocostandardComparison i (hι i)
      (fun j _ ↦ ⟨ι j, hι j⟩) (fun _ _ ↦ inferInstance))

include hι in
/-- **Socle criterion for adaptedness.** It suffices to test the simple submodules
of the costandard cokernels if their submodule lattices are atomic. -/
theorem isAdapted_iff_higherCokernelSocles [∀ i, Injective (E i)]
    [∀ i, IsAtomic (Submodule R (cokernel (costandardι E i) : ModuleCat R))] :
    IsAdapted D ↔ HigherCokernelSocles D E :=
  ⟨fun h ↦ h.higherCokernelSocles hι, fun h ↦
    (isAdapted_iff_isIso_pseudocostandardComparison hι).mpr fun i ↦
      isIso_pseudocostandardComparison_of_forall_lt i
        (fun j _ ↦ ⟨ι j, (hι j).mono⟩) (fun _ _ ↦ inferInstance) (h i)⟩

end TauCeti.StratifiedAlgebras
