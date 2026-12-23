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

include hι in
/-- If the comparison at a label is invertible, all simple submodules of the
corresponding cokernel have strictly higher labels. -/
theorem forall_lt_of_isIso_pseudocostandardComparison (i : I)
    (h : IsIso (pseudocostandardComparison E i)) (j : I)
    (f : D.L j ⟶ cokernel (costandardι E i)) (hf : f ≠ 0) : i < j := by
  by_contra hij
  let q := cokernel.π (costandardι E i)
  obtain ⟨g, hg⟩ := Projective.factors (D.projection j ≫ f) q
  obtain ⟨a, ha, -⟩ := (existsUnique_comp_pseudocostandardι_iff E i g).mpr (by
    intro k hki u
    let v := cokernel.desc (costandardι E i) u (costandardι_comp_eq_zero E i hki.not_ge u)
    have hv : q ≫ v = u := cokernel.π_desc _ _ _
    have hz : f ≫ v = 0 := (hι k).hom_eq_zero_of_not_iso
      (fun e ↦ hij (by rwa [D.distinct j k e])) _
    rw [← hv, ← Category.assoc, hg, Category.assoc, hz, comp_zero])
  obtain ⟨b, hb⟩ := (isIso_pseudocostandardComparison_iff E i).mp h
  have ha' : a ≫ pseudocostandardι E i = g := ha
  have hq : costandardι E i ≫ q = 0 := cokernel.condition _
  apply hf
  apply zero_of_epi_comp (D.projection j)
  rw [← hg, ← ha', ← hb, Category.assoc, Category.assoc, hq, comp_zero, comp_zero]

omit [Preorder I] in
/-- A nonzero map into a module with atomic submodule lattice exhibits a simple
submodule of its target whose label occurs in the source. -/
private theorem exists_simple_of_supportedOn_of_ne_zero
    {M N : ModuleCat.{v} R} [IsAtomic (Submodule R N)]
    {s : Set I} (hm : D.supportedOn s M) {f : M ⟶ N} (hf : f ≠ 0) :
    ∃ j ∈ s, ∃ g : D.L j ⟶ N, g ≠ 0 := by
  have hn : LinearMap.range f.hom ≠ ⊥ :=
    fun e ↦ hf (ModuleCat.hom_ext (LinearMap.range_eq_bot.mp e))
  obtain ⟨U, hU, hle⟩ := (eq_bot_or_exists_atom_le _).resolve_left hn
  have := isSimpleModule_iff_isAtom.mpr hU
  obtain ⟨j, ⟨e⟩⟩ := D.complete (ModuleCat.of R U)
  let p : M ⟶ ModuleCat.of R (LinearMap.range f.hom) := ModuleCat.ofHom f.hom.rangeRestrict
  have : Epi p := (ModuleCat.epi_iff_surjective p).mpr f.hom.surjective_rangeRestrict
  let a := ModuleCat.ofHom (Submodule.inclusion hle)
  have : Mono a := (ModuleCat.mono_iff_injective _).mpr (Submodule.inclusion_injective hle)
  have hs := (D.supportedOn s).prop_of_mono (e.inv ≫ a) ((D.supportedOn s).prop_of_epi p hm)
  let u := ModuleCat.ofHom U.subtype
  have : Mono u := (ModuleCat.mono_iff_injective _).mpr (Submodule.injective_subtype _)
  exact ⟨j, (D.supportedOn_simple_iff _ _).mp hs, e.inv ≫ u, fun hz ↦
    Simple.not_isZero (D.L j) (IsZero.of_mono_eq_zero _ hz)⟩

/-- If the socle test holds at one label, the image of its pseudocostandard in
the costandard cokernel is zero by atomicity. -/
theorem isIso_pseudocostandardComparison_of_forall_lt (i : I)
    (hu : ∀ j, i < j → ∃ u : D.L j ⟶ E j, Mono u)
    (hE : ∀ j, i < j → Injective (E j))
    [IsAtomic (Submodule R (cokernel (costandardι E i) : ModuleCat R))]
    (h : ∀ j, ∀ f : D.L j ⟶ cokernel (costandardι E i), f ≠ 0 → i < j) :
    IsIso (pseudocostandardComparison E i) := by
  have hz : pseudocostandardι E i ≫ cokernel.π (costandardι E i) = 0 := by
    by_contra hn
    obtain ⟨j, hj, g, hg⟩ :=
      exists_simple_of_supportedOn_of_ne_zero (supportedOn_pseudocostandard i hu hE) hn
    exact hj (h j g hg)
  exact (isIso_pseudocostandardComparison_iff E i).mpr
    ⟨Abelian.monoLift _ _ hz, Abelian.monoLift_comp _ _ hz⟩

include hι in
/-- For an adapted preorder, each simple in the socle of a costandard cokernel
has a strictly higher label. -/
theorem IsAdapted.higherCokernelSocles [∀ i, Injective (E i)] (h : IsAdapted D) :
    HigherCokernelSocles D E :=
  fun i ↦ forall_lt_of_isIso_pseudocostandardComparison hι i
    (h.isIso_pseudocostandardComparison hι i)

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
